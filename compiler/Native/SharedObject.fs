/// Package relocatable RBT sections and native entry stubs as a single ELF DSO or PE DLL.
module Js.Native.SharedObject

open System
open System.Collections.Generic
open System.Diagnostics
open System.IO
open System.Text
open Js.Asm.AotObject
open Js.Asm.BackendInterface

/// Escape the escape character too, so even generated F# names map injectively.
let private mangle (prefix: string) (name: string) =
    let b = StringBuilder(prefix)
    for c in name do
        if Char.IsAsciiLetterOrDigit c then b.Append c |> ignore
        else b.Append('_').Append((int c).ToString("X4")) |> ignore
    b.ToString()

/// Shared by every module and stub, but local to the assembly unit, including
/// symbols marked exported in the RBT bundle. The 'g' (generated) keeps these
/// disjoint from handwritten runtime labels such as .Lrbt_owner and .Lrbt_busy.
let symbol (name: string) : string = mangle ".Lrbtg_" name

/// Private to one module. The 'm' after ".Lrbt" keeps these disjoint from `symbol`
/// and from the handwritten ".Lrbt_" runtime labels.
let private moduleSymbol (index: int) name = mangle (".Lrbtm" + string index + "_") name

let private address (label: string) (addend: int64) =
    if addend = 0L then label
    elif addend > 0L then label + "+" + string addend
    else label + string addend

let private regs =
    [| "rax"; "rcx"; "rdx"; "rbx"; "rsp"; "rbp"; "rsi"; "rdi"
       "r8"; "r9"; "r10"; "r11"; "r12"; "r13"; "r14"; "r15" |]

// Each directive replaces exactly its original byte count. In particular, do not
// move a branch target, return PC or inline constant in already laid-out code.
let private textPatch (label: string -> string) (code: byte[]) (r: SymbolReloc) =
    let pos = r.Site.Pos
    let target = address (label r.Symbol) r.Addend
    match r.Kind, r.Site.Kind with
    | CallRel, LongBranch | LeaRel, AddressOf ->
        struct (pos, 4, ".long " + target + " - . - 4")
    | Abs64, Imm64 ->
        // MovImm64Fixed: REX.W[B] B8+rd imm64. LEA has the same flag and
        // register effects and needs no absolute relocation in executable pages.
        if pos <> r.Offset || pos < 0 || pos > code.Length - 10 ||
           (code[pos] &&& 0xFEuy) <> 0x48uy || (code[pos + 1] &&& 0xF8uy) <> 0xB8uy then
            failwithf "shared: expected movabs for Abs64 at .text+%d (%s)" pos r.Symbol
        let reg = int (code[pos] &&& 1uy) * 8 + int (code[pos + 1] &&& 7uy)
        struct (pos, 10, "leaq " + target + "(%rip), %" + regs[reg] + "\n.byte 0x0f,0x1f,0x00")
    | _ -> failwithf "shared: unsupported x86-64 relocation %A/%A at .text+%d (%s)" r.Kind r.Site.Kind pos r.Symbol

let private rawBytes (b: StringBuilder) (bytes: byte[]) start finish =
    let mutable i = start
    while i < finish do
        let mutable zeros = i
        while zeros < finish && bytes[zeros] = 0uy do zeros <- zeros + 1
        if zeros - i >= 16 then
            b.Append(".zero ").Append(zeros - i).AppendLine() |> ignore
            i <- zeros
        else
            let last = min (finish - 1) (i + 31)
            b.Append(".byte ").Append(bytes[i]) |> ignore
            for j = i + 1 to last do b.Append(',').Append(bytes[j]) |> ignore
            b.AppendLine() |> ignore
            i <- last + 1

let emit (windows: bool) (modules: Js.Asm.AotObject.AotModule list) : string =
    let b = StringBuilder()
    let exported = HashSet<string>(StringComparer.Ordinal)
    let patches = ResizeArray<struct (int * int * string)>()
    for index, m in List.indexed modules do
        if m.Arch <> Js.Asm.Target.X64 then failwithf "shared: expected x86-64 module, got %A" m.Arch
        let labels = Dictionary<string, string>(StringComparer.Ordinal)
        for s in m.Symbols do
            if s.Section <> ".text" && s.Section <> ".data" && s.Section <> ".rodata" then
                failwithf "shared: unsupported section %s for '%s'" s.Section s.Name
            let label = if s.IsExported then symbol s.Name else moduleSymbol index s.Name
            if not (labels.TryAdd(s.Name, label)) || (s.IsExported && not (exported.Add s.Name)) then
                failwithf "shared: duplicate symbol '%s'" s.Name
        for r in m.DataRelocations do
            if r.Section <> ".data" && r.Section <> ".rodata" then
                failwithf "shared: invalid pointer relocation in %s for '%s'" r.Section r.Symbol

        // Names this module does not define refer to another module's export or a stub.
        let label name =
            match labels.TryGetValue name with
            | true, label -> label
            | _ -> symbol name

        let section name (bytes: byte[]) =
            patches.Clear()
            let mutable align = if name = ".text" then 16 else 8
            for s in m.Symbols do
                if s.Section = name then
                    if s.Size < 0 || s.Offset < 0 || s.Offset > bytes.Length - s.Size ||
                       s.Align < 0 || (s.Align &&& (s.Align - 1)) <> 0 || (s.Align > 1 && s.Offset % s.Align <> 0) then
                        failwithf "shared: invalid extent or alignment for '%s' in %s" s.Name name
                    align <- max align s.Align
                    patches.Add(struct (s.Offset, 0, label s.Name + ":"))
            let mutable hasPointers = false
            if name = ".text" then
                for r in m.Relocations do patches.Add(textPatch label bytes r)
            else
                for r in m.DataRelocations do
                    if r.Section = name then
                        hasPointers <- true
                        patches.Add(struct (r.Offset, 8, ".quad " + address (label r.Symbol) r.Addend))
            if bytes.Length > 0 || patches.Count > 0 then
                let directive =
                    if name <> ".rodata" then name
                    elif windows then ".section .rdata,\"dr\""
                    // The ELF loader fixes up pointers before making RELRO read-only.
                    elif hasPointers then ".section .data.rel.ro,\"aw\",@progbits"
                    else ".section .rodata,\"a\",@progbits"
                b.AppendLine(directive).Append(".balign ").Append(align).AppendLine() |> ignore
                // Sort zero-width labels before replacements at the same offset.
                patches.Sort()
                let mutable cursor = 0
                for struct (offset, width, directive) in patches do
                    if offset < cursor || offset > bytes.Length - width then
                        failwithf "shared: overlapping or out-of-bounds directive at %s+%d: %s" name offset directive
                    rawBytes b bytes cursor offset
                    b.AppendLine(directive) |> ignore
                    cursor <- offset + width
                rawBytes b bytes cursor bytes.Length
        section ".text" m.Text
        section ".rodata" m.Rodata
        section ".data" m.Data
    b.ToString()

/// Bridges from the compiler's stack-only calling convention to linked Win64 C functions, one per
/// symbol TypedLower.tryWin64Call recognises. The C functions stay undefined for the linker. They
/// preserve every register the compiler expects a callee to (RBP, R12-R15); RBT code saves the
/// volatile ones it uses around each call.
/// When `managed` is true, each bridge releases the shared-heap lock across the C call
/// (__rbt_suspend / __rbt_resume) so foreign code or callbacks never hold or starve the heap lock.
let emitWin64Calls (managed: bool) (bridges: string list) : string =
    let argRegs = [| "rcx"; "rdx"; "r8"; "r9" |]
    let b = StringBuilder()
    let line (s: string) = b.AppendLine s |> ignore
    if not bridges.IsEmpty then line ".text"
    for bridge in bridges do
        match Rbt.Compiler.FSharpFrontend.TypedLower.tryWin64Call bridge with
        | None -> failwithf "shared: '%s' is not a Win64 bridge symbol" bridge
        | Some(arity, target) ->
            let label = symbol bridge
            // The 32-byte home area and the stack arguments. RSP is 16-byte aligned at the internal
            // call, and so again once RBP is pushed.
            let outgoing = (max 4 arity + 1) / 2 * 16
            let token = sprintf "%d(%%rsp)" outgoing
            let result = sprintf "%d(%%rsp)" (outgoing + 8)
            let frameSize = outgoing + (if managed then 16 else 0)
            line ".p2align 4"
            line (".seh_proc " + label)
            line (label + ":")
            line " pushq %rbp"
            line " .seh_pushreg %rbp"
            line " movq %rsp, %rbp"
            line (sprintf " subq $%d, %%rsp" frameSize)
            line (sprintf " .seh_stackalloc %d" frameSize)
            line " .seh_endprologue"
            if managed then
                line " callq __rbt_suspend"
                line (" movq %rax, " + token)
            // Internal arguments start above the saved RBP and return address.
            for i in 0 .. arity - 1 do
                let source = sprintf "%d(%%rbp)" (16 + 8 * i)
                if i < argRegs.Length then line (sprintf " movq %s, %%%s" source argRegs[i])
                else
                    line (sprintf " movq %s, %%rax" source)
                    line (sprintf " movq %%rax, %d(%%rsp)" (8 * i))
            line (" callq " + target)
            if managed then
                line (" movq %rax, " + result)
                line (" movq " + token + ", %rax")
                line " callq __rbt_resume"
                line (" movq " + result + ", %rax")
            line (sprintf " addq $%d, %%rsp" frameSize)
            line " popq %rbp"
            line " retq"
            line ".seh_endproc"
    b.ToString()

let private run (tool: string) (args: string list) =
    let psi = ProcessStartInfo(tool, UseShellExecute = false, RedirectStandardOutput = true, RedirectStandardError = true)
    for arg in args do psi.ArgumentList.Add arg
    use proc =
        try Process.Start psi
        with :? System.ComponentModel.Win32Exception as ex ->
            failwithf "shared: cannot start %s; install Clang and LLD on PATH: %s" tool ex.Message
    let stdout = proc.StandardOutput.ReadToEndAsync()
    let stderr = proc.StandardError.ReadToEnd()
    proc.WaitForExit()
    if proc.ExitCode <> 0 then
        failwithf "shared: %s failed (exit %d)\n%s%s" tool proc.ExitCode stdout.Result stderr

let private checkExports (exports: string list) =
    if List.isEmpty exports then failwith "shared: no native exports"
    for name in exports do
        if String.IsNullOrEmpty name || Char.IsAsciiDigit name[0] ||
           not (String.forall (fun c -> c = '_' || Char.IsAsciiLetterOrDigit c) name) then
            failwithf "shared: invalid native export name '%s' (expected a C identifier)" name

let private assemble (windows: bool) (dir: string) (obj: string) (assembly: string) =
    let source = Path.Combine(dir, "library.s")
    File.WriteAllText(source, assembly)
    let triple = if windows then "x86_64-pc-windows-msvc" else "x86_64-unknown-linux-gnu"
    run "clang" [ "-target"; triple; "-integrated-as"; "-c"; source; "-o"; obj ]

/// Assemble to the COFF object `output` without linking. The public wrappers are global symbols with
/// no export directives, and native imports stay undefined: the user's own link supplies both.
let emitObject (output: string) (exports: string list) (assembly: string) : unit =
    checkExports exports
    let dir = Directory.CreateTempSubdirectory("rbtc-shared-")
    try assemble true dir.FullName (Path.GetFullPath output) assembly
    finally dir.Delete true

/// `linkObjects` (Windows only) are further COFF objects and libraries to link in.
let link (windows: bool) (linkObjects: string list) (output: string) (exports: string list) (assembly: string) : unit =
    checkExports exports
    let outputPath = Path.GetFullPath output
    let dir = Directory.CreateTempSubdirectory("rbtc-shared-")
    try
        let obj = Path.Combine(dir.FullName, if windows then "library.obj" else "library.o")
        assemble windows dir.FullName obj assembly
        if windows then
            // Provide a fallback kernel32.dll import library for SharedRuntime's Windows
            // scheduler yield / TLS=0 TID fallback (SwitchToThread, Sleep, GetCurrentThreadId).
            // COFF archives are lazy: --no-heap DLLs pull zero imports, and caller-supplied
            // linkObjects take precedence over this trailing fallback archive.
            let k32Def = Path.Combine(dir.FullName, "rbt_kernel32.def")
            let k32Lib = Path.Combine(dir.FullName, "rbt_kernel32.lib")
            File.WriteAllText(k32Def, "LIBRARY kernel32.dll\nEXPORTS\n    SwitchToThread\n    Sleep\n    GetCurrentThreadId\n")
            run "lld-link" [ "/lib"; "/machine:x64"; "/def:" + k32Def; "/out:" + k32Lib ]
            run "lld-link"
                [ "/dll"; "/machine:x64"; "/noentry"; "/nodefaultlib"; "/noimplib"; "/dynamicbase"; "/fixed:no"; "/nxcompat"
                  "/out:" + outputPath; obj
                  for path in linkObjects do Path.GetFullPath path
                  k32Lib
                  for name in exports do "/export:" + name ]
        else
            let script = Path.Combine(dir.FullName, "exports.map")
            File.WriteAllText(script, "{ global: " + String.concat "; " exports + "; local: *; };\n")
            run "ld.lld"
                [ "-shared"; "--no-undefined"; "--no-undefined-version"; "--version-script=" + script
                  "-z"; "text"; "-z"; "separate-code"; "-z"; "relro"; "-z"; "now"; "-z"; "noexecstack"
                  "-o"; outputPath; obj ]
    finally
        dir.Delete true
