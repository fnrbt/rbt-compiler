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
let private textPatchX64 (label: string -> string) (code: byte[]) (r: SymbolReloc) =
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

let private textPatchArm64 (label: string -> string) (code: byte[]) (r: SymbolReloc) =
    let pos = r.Site.Pos
    let target = address (label r.Symbol) r.Addend
    let checkExtent size =
        if pos < 0 || pos % 4 <> 0 || pos > code.Length - size then
            failwithf "shared: misaligned or out-of-bounds ARM64 relocation %A/%A at .text+%d (%s)" r.Kind r.Site.Kind pos r.Symbol
    match r.Kind, r.Site.Kind with
    | CallRel, LongBranch ->
        checkExtent 4
        match Js.Asm.Arm64Asm.readWord code pos &&& 0xFC000000u with
        | 0x94000000u -> struct (pos, 4, "bl " + target)
        | 0x14000000u -> struct (pos, 4, "b " + target)
        | _ -> failwithf "shared: expected ARM64 B/BL for CallRel at .text+%d (%s)" pos r.Symbol
    | LeaRel, AddressOf ->
        checkExtent 4
        let word = Js.Asm.Arm64Asm.readWord code pos
        let reg = int (word &&& 31u)
        if (word &&& 0x9F000000u) <> 0x10000000u || reg = 31 then
            failwithf "shared: expected ARM64 ADR for LeaRel at .text+%d (%s)" pos r.Symbol
        struct (pos, 4, sprintf "adr x%d, %s" reg target)
    | Abs64, Imm64 ->
        checkExtent Js.Asm.Arm64Asm.MovImm64FixedSize
        let reg = int (Js.Asm.Arm64Asm.readWord code pos &&& 31u)
        let isSeq =
            Js.Asm.Arm64Asm.movImm64Fixed reg 0UL
            |> Array.indexed
            |> Array.forall (fun (i, expected) ->
                (Js.Asm.Arm64Asm.readWord code (pos + 4 * i) &&& ~~~(0xFFFFu <<< 5)) = expected)
        if not isSeq || reg = 31 then
            failwithf "shared: expected ARM64 MOVZ/MOVK*3 for Abs64 at .text+%d (%s)" pos r.Symbol
        // 16-byte PIC replacement: ADRP + ADD :lo12: + NOP + NOP (zero absolute relocations in .text).
        let asm = sprintf "adrp x%d, %s\nadd x%d, x%d, :lo12:%s\nnop\nnop" reg target reg reg target
        struct (pos, Js.Asm.Arm64Asm.MovImm64FixedSize, asm)
    | _ -> failwithf "shared: unsupported ARM64 relocation %A/%A at .text+%d (%s)" r.Kind r.Site.Kind pos r.Symbol

let private rawWordsArm64 (b: StringBuilder) (bytes: byte[]) start finish =
    let mutable line = start
    while line < finish do
        let stop = min finish (line + 32)
        b.Append(".inst ") |> ignore
        let mutable pos = line
        while pos < stop do
            if pos > line then b.Append(',') |> ignore
            b.Append("0x").Append((Js.Asm.Arm64Asm.readWord bytes pos).ToString("x8")) |> ignore
            pos <- pos + 4
        b.AppendLine() |> ignore
        line <- stop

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

let emitForArch (arch: Js.Asm.Target.Arch) (windows: bool) (modules: Js.Asm.AotObject.AotModule list) : string =
    if arch <> Js.Asm.Target.X64 && arch <> Js.Asm.Target.Arm64 then
        failwithf "shared: unsupported target architecture %A" arch
    let isArm64 = arch = Js.Asm.Target.Arm64
    let b = StringBuilder()
    let exported = HashSet<string>(StringComparer.Ordinal)
    let patches = ResizeArray<struct (int * int * string)>()
    for index, m in List.indexed modules do
        if m.Arch <> arch then failwithf "shared: expected %A module, got %A" arch m.Arch
        if isArm64 && m.Text.Length % 4 <> 0 then
            failwithf "shared: ARM64 .text size %d is not a multiple of 4" m.Text.Length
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
                let patchFn = if isArm64 then textPatchArm64 else textPatchX64
                for r in m.Relocations do patches.Add(patchFn label bytes r)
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
                let emitChunk = if isArm64 && name = ".text" then rawWordsArm64 else rawBytes
                let mutable cursor = 0
                for struct (offset, width, directive) in patches do
                    if offset < cursor || offset > bytes.Length - width then
                        failwithf "shared: overlapping or out-of-bounds directive at %s+%d: %s" name offset directive
                    emitChunk b bytes cursor offset
                    b.AppendLine(directive) |> ignore
                    cursor <- offset + width
                emitChunk b bytes cursor bytes.Length
        section ".text" m.Text
        section ".rodata" m.Rodata
        section ".data" m.Data
    b.ToString()

let emit (windows: bool) (modules: Js.Asm.AotObject.AotModule list) : string =
    emitForArch Js.Asm.Target.X64 windows modules

/// Bridges from the compiler's stack-only calling convention to linked Windows C functions, one per
/// symbol TypedLower.tryWin64Call recognises. The C functions stay undefined for the linker. They
/// preserve every register the compiler expects a callee to (RBP, R12-R15 on x64; x19-x29 on ARM64);
/// RBT code saves the volatile ones it uses around each call.
/// When `managed` is true, each bridge releases the shared-heap lock across the C call
/// (__rbt_suspend / __rbt_resume) so foreign code or callbacks never hold or starve the heap lock.
let emitWin64CallsForArch (arch: Js.Asm.Target.Arch) (managed: bool) (bridges: string list) : string =
    let b = StringBuilder()
    let line (s: string) = b.AppendLine s |> ignore
    if not bridges.IsEmpty then line ".text"
    match arch with
    | Js.Asm.Target.Arm64 ->
        for bridge in bridges do
            match Rbt.Compiler.FSharpFrontend.TypedLower.tryWin64Call bridge with
            | None -> failwithf "shared: '%s' is not a Win64 bridge symbol" bridge
            | Some(arity, target) ->
                let label = symbol bridge
                // ARM64 Windows ABI (AAPCS64): x0..x7, then stack at [sp + 8*(i-8)].
                // No 32-byte shadow space. Preserves x18 (TEB) and x19..x28.
                let stackArgs = max 0 (arity - 8)
                let outgoing = ((stackArgs + 1) / 2) * 16
                let tokenOff = outgoing
                let resultOff = outgoing + 8
                let frameSize = outgoing + (if managed then 16 else 0)
                line ".p2align 4"
                line (".seh_proc " + label)
                line (label + ":")
                line " stp x29, x30, [sp, #-16]!"
                line " .seh_save_fplr_x 16"
                line " mov x29, sp"
                line " .seh_set_fp"
                if frameSize > 0 then
                    line (sprintf " sub sp, sp, #%d" frameSize)
                    line (sprintf " .seh_stackalloc %d" frameSize)
                line " .seh_endprologue"
                if managed then
                    line " bl __rbt_suspend"
                    line (sprintf " str x0, [sp, #%d]" tokenOff)
                for i in 0 .. arity - 1 do
                    let srcOff = 16 + 8 * i
                    if i < 8 then
                        line (sprintf " ldr x%d, [x29, #%d]" i srcOff)
                    else
                        line (sprintf " ldr x9, [x29, #%d]" srcOff)
                        line (sprintf " str x9, [sp, #%d]" (8 * (i - 8)))
                line (" bl " + target)
                if managed then
                    line (sprintf " str x0, [sp, #%d]" resultOff)
                    line (sprintf " ldr x0, [sp, #%d]" tokenOff)
                    line " bl __rbt_resume"
                    line (sprintf " ldr x0, [sp, #%d]" resultOff)
                // RBT internal return register is R0 = x8 on ARM64.
                line " mov x8, x0"
                if frameSize > 0 then
                    line (sprintf " add sp, sp, #%d" frameSize)
                line " ldp x29, x30, [sp], #16"
                line " ret"
                line ".seh_endproc"
    | Js.Asm.Target.X64 ->
        let argRegs = [| "rcx"; "rdx"; "r8"; "r9" |]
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
    | other -> failwithf "shared: unsupported architecture %A for win64 bridges" other
    b.ToString()

let emitWin64Calls (managed: bool) (bridges: string list) : string =
    emitWin64CallsForArch Js.Asm.Target.X64 managed bridges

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

let private assemble (arch: Js.Asm.Target.Arch) (windows: bool) (dir: string) (obj: string) (assembly: string) =
    let source = Path.Combine(dir, "library.s")
    File.WriteAllText(source, assembly)
    let triple =
        match arch, windows with
        | Js.Asm.Target.X64, true -> "x86_64-pc-windows-msvc"
        | Js.Asm.Target.X64, false -> "x86_64-unknown-linux-gnu"
        | Js.Asm.Target.Arm64, true -> "aarch64-pc-windows-msvc"
        | Js.Asm.Target.Arm64, false -> "aarch64-unknown-linux-gnu"
        | _ -> failwithf "shared: unsupported architecture %A" arch
    run "clang" [ "-target"; triple; "-integrated-as"; "-c"; source; "-o"; obj ]

/// Assemble to the COFF object `output` without linking. The public wrappers are global symbols with
/// no export directives, and native imports stay undefined: the user's own link supplies both.
let emitObjectForArch (arch: Js.Asm.Target.Arch) (output: string) (exports: string list) (assembly: string) : unit =
    checkExports exports
    let dir = Directory.CreateTempSubdirectory("rbtc-shared-")
    try assemble arch true dir.FullName (Path.GetFullPath output) assembly
    finally dir.Delete true

let emitObject (output: string) (exports: string list) (assembly: string) : unit =
    emitObjectForArch Js.Asm.Target.X64 output exports assembly

/// `linkObjects` (Windows only) are further COFF objects and libraries to link in.
let linkForArch (arch: Js.Asm.Target.Arch) (windows: bool) (linkObjects: string list) (output: string) (exports: string list) (assembly: string) : unit =
    checkExports exports
    let outputPath = Path.GetFullPath output
    let dir = Directory.CreateTempSubdirectory("rbtc-shared-")
    try
        let obj = Path.Combine(dir.FullName, if windows then "library.obj" else "library.o")
        assemble arch windows dir.FullName obj assembly
        if windows then
            let machineFlag =
                match arch with
                | Js.Asm.Target.X64 -> "/machine:x64"
                | Js.Asm.Target.Arm64 -> "/machine:arm64"
                | _ -> failwithf "shared: unsupported Windows architecture %A" arch
            // Provide a fallback kernel32.dll import library for SharedRuntime's Windows
            // scheduler yield / TLS=0 TID fallback (SwitchToThread, Sleep, GetCurrentThreadId).
            // COFF archives are lazy: --no-heap DLLs pull zero imports, and caller-supplied
            // linkObjects take precedence over this trailing fallback archive.
            let k32Def = Path.Combine(dir.FullName, "rbt_kernel32.def")
            let k32Lib = Path.Combine(dir.FullName, "rbt_kernel32.lib")
            File.WriteAllText(k32Def, "LIBRARY kernel32.dll\nEXPORTS\n    SwitchToThread\n    Sleep\n    GetCurrentThreadId\n")
            run "lld-link" [ "/lib"; machineFlag; "/def:" + k32Def; "/out:" + k32Lib ]
            run "lld-link"
                [ "/dll"; machineFlag; "/noentry"; "/nodefaultlib"; "/noimplib"; "/dynamicbase"; "/fixed:no"; "/nxcompat"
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

let link (windows: bool) (linkObjects: string list) (output: string) (exports: string list) (assembly: string) : unit =
    linkForArch Js.Asm.Target.X64 windows linkObjects output exports assembly
