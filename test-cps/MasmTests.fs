/// Semantic tests of the IMasm backend of the HOST target (X64Masm on x64,
/// Arm64Masm on AArch64). Each case is a small Masm program run inside a
/// harness that loads every abstract register (and F0..F15) with a known value,
/// runs the body, and records every register: the declared outputs must hold
/// the expected values and every other register (and SP, FP) must be intact.
/// See docs/BACKENDS.md ("Masm semantic tests").
module TestCps.MasmTests

open System
open System.Numerics
open System.Runtime.InteropServices
open Js.Asm
open Js.Asm.Machine
open Js.Asm.BackendInterface
open Js.Asm.Masm

// ============================================================================
// Cases
// ============================================================================

/// Expected value of a float register (low 32 bits for Single).
type FExp =
    | FBits of Prec * int64
    | FNaN of Prec

type Case =
    { Name: string
      /// Initial register values (others get sentinels).
      In: (Reg * int64) list
      /// Initial float registers, as bits (Single in the low 32 bits).
      FIn: (FReg * int64) list
      /// Initial scratch memory, 8-byte words at byte offsets.
      Mem: (int * int64) list
      Body: Asm -> unit
      Out: (Reg * int64) list
      FOut: (FReg * FExp) list
      /// Expected scratch memory words after the body.
      MemOut: (int * int64) list
      /// Registers whose final value is unspecified.
      Clob: Reg list }

let case name ins body outs =
    { Name = name; In = ins; FIn = []; Mem = []; Body = body; Out = outs; FOut = []; MemOut = []; Clob = [] }

/// Scratch memory (fixed for the process): 4 KiB.
let scratchSize = 4096
let scratch : nativeint = Marshal.AllocHGlobal(scratchSize)
let scratchAddr = int64 scratch

let dataRegs =
    [ Reg.R0; Reg.R1; Reg.R2; Reg.R3; Reg.R6; Reg.R7; Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R12; Reg.R13; Reg.R14; Reg.R15 ]

let fregs = [ for i in 0 .. 15 -> enum<FReg> i ]

let sentinel (r: Reg) = 0x5E00_0000_0000_0000L ||| (int64 r <<< 40) ||| 0x1234_5678L
let fsentinel (f: FReg) = BitConverter.DoubleToInt64Bits(1000.25 + float (int f))

let dbits (x: float) = BitConverter.DoubleToInt64Bits x
let sbits (x: float32) = int64 (uint32 (BitConverter.SingleToInt32Bits x))
let fbitsOf (p: Prec) (x: float) = if p = Double then dbits x else sbits (float32 x)
let fexp (p: Prec) (x: float) = if Double.IsNaN x then FNaN p else FBits(p, fbitsOf p x)

// ============================================================================
// Harness
// ============================================================================

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type Entry = delegate of nativeint -> unit

// Block layout (8-byte slots).
let private slotIn (r: Reg) = int r
let private slotOut (r: Reg) = 16 + int r
let private slotFIn (f: FReg) = 32 + int f
let private slotFOut (f: FReg) = 48 + int f
let private slotSpBefore = 64
let private slotSpAfter = 65
let private slotFpBefore = 66
let private slotFpAfter = 67
let private slotFSave (f: FReg) = 80 + int f
let private blockSlots = 96

let private jit = lazy (new Jit.JitCompiler(16 <<< 20))

let private buildHarness (c: Case) : Asm =
    let a = Asm()
    let at (b: Reg) slot = Mem.at b (slot * 8)
    let blk = Abi.arg 0
    let tmp = if blk = Reg.R0 then Reg.R1 else Reg.R0
    a.Emit(enterFrame ())
    a.Emit(push (Abi.calleeSaved ()))
    a.Emit(push [ blk ])
    for f in fregs do a.Emit(fStore Double (at blk (slotFSave f)) f)
    a.Emit(mov W64 tmp Reg.SP)
    a.Emit(store W64 (at blk slotSpBefore) tmp)
    a.Emit(store W64 (at blk slotFpBefore) Reg.FP)
    for f in fregs do a.Emit(fLoad Double f (at blk (slotFIn f)))
    for r in (dataRegs |> List.filter ((<>) blk)) @ [ blk ] do
        a.Emit(load W64 false r (at blk (slotIn r)))
    // ---- body ----
    c.Body a
    // ---- record ----
    let n = dataRegs.Length
    a.Emit(push dataRegs)
    a.Emit(load W64 false Reg.R0 (Mem.at Reg.SP (Abi.pushSize n)))
    dataRegs |> List.iteri (fun k r ->
        a.Emit(load W64 false Reg.R1 (Mem.at Reg.SP (8 * (n - 1 - k))))
        a.Emit(store W64 (at Reg.R0 (slotOut r)) Reg.R1))
    for f in fregs do a.Emit(fStore Double (at Reg.R0 (slotFOut f)) f)
    a.Emit(mov W64 Reg.R1 Reg.SP)
    a.Emit(store W64 (at Reg.R0 slotSpAfter) Reg.R1)
    a.Emit(store W64 (at Reg.R0 slotFpAfter) Reg.FP)
    for f in fregs do a.Emit(fLoad Double f (at Reg.R0 (slotFSave f)))
    a.Emit(adjustSp (Abi.pushSize n))
    a.Emit(adjustSp (Abi.pushSize 1))
    a.Emit(pop (Abi.calleeSaved ()))
    a.Emit(leaveFrame ())
    a.Emit(ret ())
    a.CheckResolved()
    a

let private writeCode (a: Asm) : nativeint =
    jit.Force().WriteCodeWithSites(a.Buffer.ToArray(), a.ExternalSites)

/// Run one case; returns the list of mismatches (empty = pass).
let runCase (c: Case) : string list =
    let block = Marshal.AllocHGlobal(blockSlots * 8)
    try
        let wr slot (v: int64) = Marshal.WriteInt64(block, slot * 8, v)
        let rd slot = Marshal.ReadInt64(block, slot * 8)
        let inputs = dict [ for (r, v) in c.In -> r, v ]
        let finputs = dict [ for (f, v) in c.FIn -> f, v ]
        for r in dataRegs do
            wr (slotIn r) (match inputs.TryGetValue r with | true, v -> v | _ -> sentinel r)
        for f in fregs do
            wr (slotFIn f) (match finputs.TryGetValue f with | true, v -> v | _ -> fsentinel f)
        for i in 0 .. scratchSize / 8 - 1 do Marshal.WriteInt64(scratch, i * 8, 0L)
        for (off, v) in c.Mem do Marshal.WriteInt64(scratch, off, v)
        let code = buildHarness c
        let addr = writeCode code
        let f = Marshal.GetDelegateForFunctionPointer<Entry>(addr)
        f.Invoke(block)
        GC.KeepAlive f
        let errs = ResizeArray<string>()
        let outs = dict [ for (r, v) in c.Out -> r, v ]
        for r in dataRegs do
            let got = rd (slotOut r)
            match outs.TryGetValue r with
            | true, v -> if got <> v then errs.Add(sprintf "%A = 0x%X, expected 0x%X" r got v)
            | _ ->
                if not (List.contains r c.Clob) then
                    let init = rd (slotIn r)
                    if got <> init then errs.Add(sprintf "%A clobbered: 0x%X (was 0x%X)" r got init)
        let fouts = dict [ for (f, e) in c.FOut -> f, e ]
        for f in fregs do
            let got = rd (slotFOut f)
            match fouts.TryGetValue f with
            | true, FBits(Double, v) -> if got <> v then errs.Add(sprintf "%A = %g (0x%X), expected %g (0x%X)" f (BitConverter.Int64BitsToDouble got) got (BitConverter.Int64BitsToDouble v) v)
            | true, FBits(Single, v) ->
                let g = got &&& 0xFFFFFFFFL
                if g <> (v &&& 0xFFFFFFFFL) then
                    errs.Add(sprintf "%A = %g (0x%X), expected %g (0x%X)" f (BitConverter.Int32BitsToSingle(int g)) g (BitConverter.Int32BitsToSingle(int v)) v)
            | true, FNaN Double -> if not (Double.IsNaN(BitConverter.Int64BitsToDouble got)) then errs.Add(sprintf "%A = 0x%X, expected NaN" f got)
            | true, FNaN Single -> if not (Single.IsNaN(BitConverter.Int32BitsToSingle(int got))) then errs.Add(sprintf "%A = 0x%X, expected NaN" f got)
            | _ ->
                let init = rd (slotFIn f)
                if got <> init then errs.Add(sprintf "%A clobbered: 0x%X (was 0x%X)" f got init)
        let spBefore = rd slotSpBefore
        let spAfter = rd slotSpAfter
        if spAfter <> spBefore - int64 (Abi.pushSize dataRegs.Length) then
            errs.Add(sprintf "SP changed by %d" (spAfter - (spBefore - int64 (Abi.pushSize dataRegs.Length))))
        if rd slotFpAfter <> rd slotFpBefore then errs.Add "FP clobbered"
        for (off, v) in c.MemOut do
            let got = Marshal.ReadInt64(scratch, off)
            if got <> v then errs.Add(sprintf "mem[%d] = 0x%X, expected 0x%X" off got v)
        List.ofSeq errs
    finally
        Marshal.FreeHGlobal block

// ============================================================================
// Reference semantics
// ============================================================================

let MIN = Int64.MinValue
let MAX = Int64.MaxValue

let mask (w: Width) (v: int64) =
    match w with
    | W64 -> v
    | W32 -> v &&& 0xFFFFFFFFL
    | W16 -> v &&& 0xFFFFL
    | W8 -> v &&& 0xFFL

let aluRef (op: AluOp) (w: Width) (a: int64) (b: int64) : int64 =
    match w with
    | W64 ->
        let ua = uint64 a
        let c = int (b &&& 63L)
        match op with
        | Add -> a + b | Sub -> a - b | And -> a &&& b | Or -> a ||| b | Xor -> a ^^^ b | Mul -> a * b
        | Shl -> a <<< c
        | Shr -> int64 (ua >>> c)
        | Sar -> a >>> c
        | Rol -> int64 (BitOperations.RotateLeft(ua, c))
        | Ror -> int64 (BitOperations.RotateRight(ua, c))
    | _ ->
        let x = int32 a
        let y = int32 b
        let ux = uint32 a
        let c = int (b &&& 31L)
        let r =
            match op with
            | Add -> uint32 (x + y) | Sub -> uint32 (x - y) | And -> uint32 (x &&& y) | Or -> uint32 (x ||| y)
            | Xor -> uint32 (x ^^^ y) | Mul -> uint32 (x * y)
            | Shl -> ux <<< c
            | Shr -> ux >>> c
            | Sar -> uint32 (x >>> c)
            | Rol -> BitOperations.RotateLeft(ux, c)
            | Ror -> BitOperations.RotateRight(ux, c)
        int64 r

let unaryRef (op: UnaryOp) (w: Width) (a: int64) : int64 =
    match w with
    | W64 ->
        let u = uint64 a
        match op with
        | Neg -> -a | Not -> ~~~a
        | Clz -> int64 (BitOperations.LeadingZeroCount u)
        | Ctz -> int64 (BitOperations.TrailingZeroCount u)
        | Popcnt -> int64 (BitOperations.PopCount u)
        | Bswap -> int64 (Buffers.Binary.BinaryPrimitives.ReverseEndianness u)
    | W32 ->
        let u = uint32 a
        let r =
            match op with
            | Neg -> uint32 (-(int32 u)) | Not -> ~~~u
            | Clz -> uint32 (BitOperations.LeadingZeroCount u)
            | Ctz -> uint32 (BitOperations.TrailingZeroCount u)
            | Popcnt -> uint32 (BitOperations.PopCount u)
            | Bswap -> Buffers.Binary.BinaryPrimitives.ReverseEndianness u
        int64 r
    | W16 -> int64 (Buffers.Binary.BinaryPrimitives.ReverseEndianness(uint16 a))
    | W8 -> int64 (byte a)

let cmpRef (c: Cmp) (w: Width) (a: int64) (b: int64) =
    let sa, sb, ua, ub =
        match w with
        | W64 -> a, b, uint64 a, uint64 b
        | W32 -> int64 (int32 a), int64 (int32 b), uint64 (uint32 a), uint64 (uint32 b)
        | W16 -> int64 (int16 a), int64 (int16 b), uint64 (uint16 a), uint64 (uint16 b)
        | W8 -> int64 (sbyte a), int64 (sbyte b), uint64 (byte a), uint64 (byte b)
    match c with
    | Eq -> ua = ub | Ne -> ua <> ub
    | Lt -> sa < sb | Le -> sa <= sb | Gt -> sa > sb | Ge -> sa >= sb
    | LtU -> ua < ub | LeU -> ua <= ub | GtU -> ua > ub | GeU -> ua >= ub

let fcmpRef (c: FCmp) (a: float) (b: float) =
    match c with
    | FEq -> a = b | FNe -> not (a = b) | FLt -> a < b | FLe -> a <= b | FGt -> a > b | FGe -> a >= b
    | FUnordered -> Double.IsNaN a || Double.IsNaN b
    | FOrdered -> not (Double.IsNaN a || Double.IsNaN b)

let roundP (p: Prec) (x: float) = if p = Single then float (float32 x) else x

let fbinRef (op: FBinOp) (p: Prec) (a: float) (b: float) =
    match p with
    | Double ->
        match op with
        | FAdd -> a + b | FSub -> a - b | FMul -> a * b | FDiv -> a / b
        | FMin -> Math.Min(a, b) | FMax -> Math.Max(a, b)
    | Single ->
        let a, b = float32 a, float32 b
        float (match op with
               | FAdd -> a + b | FSub -> a - b | FMul -> a * b | FDiv -> a / b
               | FMin -> MathF.Min(a, b) | FMax -> MathF.Max(a, b))

let funaryRef (op: FUnaryOp) (p: Prec) (a: float) =
    let r =
        match op with
        | FNeg -> -a | FAbs -> Math.Abs a | FSqrt -> Math.Sqrt a
        | FRoundNearestEven -> Math.Round(a, MidpointRounding.ToEven)
        | FFloor -> Math.Floor a | FCeil -> Math.Ceiling a | FTrunc -> Math.Truncate a
    if p = Single && op = FSqrt then float (MathF.Sqrt(float32 a)) else roundP p r

/// TruncMode semantics (Machine.fs).
let ftoiRef (mode: TruncMode) (signed: bool) (w: Width) (x: float) : int64 =
    let bits = Width.bits w
    let t = Math.Truncate x
    let lo, hi = if signed then -(2.0 ** float (bits - 1)), 2.0 ** float (bits - 1) else 0.0, 2.0 ** float bits
    let minPattern = if w = W64 then MIN else 0x80000000L
    if not (Double.IsNaN x) && t >= lo && t < hi then
        if signed then mask w (int64 t)
        elif w = W64 then int64 (uint64 t)
        else int64 (uint32 t)
    else
        match mode with
        | MinOnInvalid -> minPattern
        | Saturate ->
            if Double.IsNaN x then 0L
            elif x < 0.0 then (if signed then minPattern else 0L)
            elif signed then (if w = W64 then MAX else 0x7FFFFFFFL)
            else (if w = W64 then -1L else 0xFFFFFFFFL)

let itofRef (signed: bool) (w: Width) (p: Prec) (v: int64) : float =
    match p, signed, w with
    | Double, true, W64 -> float v
    | Double, false, W64 -> float (uint64 v)
    | Double, true, _ -> float (int32 v)
    | Double, false, _ -> float (uint32 v)
    | Single, true, W64 -> float (float32 v)
    | Single, false, W64 -> float (float32 (uint64 v))
    | Single, true, _ -> float (float32 (int32 v))
    | Single, false, _ -> float (float32 (uint32 v))

// ============================================================================
// Case generators
// ============================================================================

let ops = [ Add; Sub; And; Or; Xor; Mul; Shl; Shr; Sar; Rol; Ror ]
let pool = [ Reg.R0; Reg.R1; Reg.R2 ]
let triples = [ for d in pool do for a in pool do for b in pool -> d, a, b ]

let regPairs =
    [ 5L, 3L; -1L, 1L; MIN, -1L; MAX, 1L; 0x123456789ABCDEF0L, 0x0FEDCBA987654321L
      0x80000000L, 33L; 7L, 64L; -8L, 65L; 0xFFFFFFFFL, 0x100000001L; 0x7FFFFFFFL, 31L ]

let immVals = [ 0L; 1L; -1L; 31L; 32L; 63L; 127L; 128L; 0x7FFFFFFFL; 0x80000000L; MIN; 0x123456789AL; -129L ]

/// Inputs for registers a, b (equal registers share a's value).
let ins2 (a: Reg) va (b: Reg) vb = if a = b then [ a, va ] else [ a, va; b, vb ]

let aluCases =
    [ for op in ops do
        for w in [ W32; W64 ] do
          for (d, a, b) in triples do
            for (va, vb) in regPairs do
              let vb = if a = b then va else vb
              yield case (sprintf "alu %A %A %A=%A op %A (0x%X, 0x%X)" op w d a b va vb) (ins2 a va b vb)
                        (fun m -> m.Emit(alu op w d a (Rg b))) [ d, aluRef op w va vb ]
          for d in pool do
            for a in pool do
              for imm in immVals do
                for va in [ 0x0123456789ABCDEFL; -5L ] do
                  yield case (sprintf "alu %A %A %A=%A op imm 0x%X (a=0x%X)" op w d a imm va) [ a, va ]
                            (fun m -> m.Emit(alu op w d a (Imm imm))) [ d, aluRef op w va imm ] ]

let unaryCases =
    [ for op in [ Neg; Not; Clz; Ctz; Popcnt; Bswap ] do
        for w in [ W32; W64 ] @ (if op = Bswap then [ W16 ] else []) do
          for (d, s) in [ Reg.R0, Reg.R0; Reg.R0, Reg.R3; Reg.R9, Reg.R12 ] do
            for v in [ 0L; 1L; -1L; MIN; 0x80L; 0x0102030405060708L; 0x80000000L; 0xF0L ] do
              yield case (sprintf "unary %A %A %A<-%A 0x%X" op w d s v) [ s, v ]
                        (fun m -> m.Emit(unary op w d s)) [ d, unaryRef op w v ] ]

let movCases =
    [ for w in [ W8; W16; W32; W64 ] do
        for (d, s) in [ Reg.R0, Reg.R3; Reg.R8, Reg.R15; Reg.R13, Reg.R13; Reg.R6, Reg.R1 ] do
          yield case (sprintf "mov %A %A<-%A" w d s) [ s, 0x8899AABBCCDDEEFFL ] (fun m -> m.Emit(mov w d s))
                    [ d, mask w 0x8899AABBCCDDEEFFL ]
      for w in [ W32; W64 ] do
        for d in [ Reg.R0; Reg.R8; Reg.R12; Reg.R13; Reg.R15 ] do
          for v in [ 0L; 1L; -1L; 0x7FFFFFFFL; 0x80000000L; 0xFFFFFFFFL; 0x100000000L; MIN; MAX; 0x123456789ABCDEF0L; -2147483648L ] do
            yield case (sprintf "movImm %A %A 0x%X" w d v) [] (fun m -> m.Emit(movImm w d v)) [ d, mask w v ]
      for d in [ Reg.R0; Reg.R11 ] do
        yield case (sprintf "Asm.MovAddr %A" d) [] (fun m -> m.MovAddr(d, 0x7123456789ABCDEFL)) [ d, 0x7123456789ABCDEFL ]
        yield case (sprintf "movImm64Fixed %A" d) [] (fun m -> m.Emit(fst (movImm64Fixed d 0xFEDCBA9876543210UL))) [ d, 0xFEDCBA9876543210L ]
      for (signed, from) in [ for s in [ false; true ] do for f in [ W8; W16; W32; W64 ] -> s, f ] do
        for (d, s) in [ Reg.R0, Reg.R0; Reg.R6, Reg.R7; Reg.R14, Reg.R2 ] do
          for v in [ 0x80L; 0x7FL; 0xFFFFL; 0x8000L; 0x80000000L; 0x1_7FFFFFFFL; -1L ] do
            let exp =
                match signed, from with
                | true, W8 -> int64 (sbyte v) | true, W16 -> int64 (int16 v) | true, W32 -> int64 (int32 v)
                | _, W64 -> v | false, w -> mask w v
            yield case (sprintf "extend %b %A %A<-%A 0x%X" signed from d s v) [ s, v ] (fun m -> m.Emit(extend signed from d s)) [ d, exp ] ]

let memWord = 0x8091A2B3C4D5E6F7L

let memCases =
    let bases = [ Reg.R3; Reg.R12; Reg.R13; Reg.R0; Reg.R9 ]
    [ // Mix direct instructions with a retained encoding across buffer growth.
      yield { case "buffer growth with indexed stores and signed load" [ Reg.R13, scratchAddr ]
                  (fun a ->
                      let saved = movImm W64 Reg.R2 7L
                      a.MovImm(W64, Reg.R12, 1L)
                      a.Lea(Reg.R9, Mem.idx Reg.R13 Reg.R12 8 128)
                      a.StoreImm(W64, Mem.at Reg.R9 0, 0x1234_5678_9ABC_DEF0L)
                      a.Load(W8, true, Reg.R6, Mem.at Reg.R9 0)
                      a.Mov(W64, Reg.R7, Reg.R6)
                      for _ = 1 to 96 do a.Alu(Add, W64, Reg.R7, Reg.R7, Imm 1L)
                      a.Store(W64, Mem.at Reg.R9 8, Reg.R7)
                      a.Emit(saved))
                  [ Reg.R12, 1L; Reg.R9, scratchAddr + 136L; Reg.R6, -16L; Reg.R7, 80L; Reg.R2, 7L ]
              with MemOut = [ 136, 0x1234_5678_9ABC_DEF0L; 144, 80L ] }
      for b in bases do
        for disp in [ 0; 8; 120; 1024 ] do
          for w in [ W8; W16; W32; W64 ] do
            for signed in [ false; true ] do
              let exp =
                  match w, signed with
                  | W64, _ -> memWord
                  | W32, true -> int64 (int32 memWord) | W16, true -> int64 (int16 memWord) | W8, true -> int64 (sbyte memWord)
                  | _ -> mask w memWord
              for d in [ Reg.R1; b ] do
                yield { case (sprintf "load %A %b %A<-[%A+%d]" w signed d b disp) [ b, scratchAddr + 256L - int64 disp ]
                              (fun m -> m.Emit(load w signed d (Mem.at b disp))) [ d, exp ] with Mem = [ 256, memWord ] }
            yield { case (sprintf "store %A [%A+%d]" w b disp) [ b, scratchAddr + 256L - int64 disp; Reg.R1, 0x1122334455667788L ]
                          (fun m -> m.Emit(store w (Mem.at b disp) Reg.R1)) []
                      with MemOut = [ 256, mask w 0x1122334455667788L ] }
            for imm in [ -1L; 0x55L; 0x12345678L; 0x123456789AL ] do
              if w = W64 || imm <> 0x123456789AL then
                yield { case (sprintf "storeImm %A [%A+%d] 0x%X" w b disp imm) [ b, scratchAddr + 256L - int64 disp ]
                              (fun m -> m.Emit(storeImm w (Mem.at b disp) imm)) []
                          with MemOut = [ 256, mask w imm ] }
      // negative displacement, indexed forms
      for (b, i) in [ Reg.R3, Reg.R1; Reg.R13, Reg.R12; Reg.R12, Reg.R13; Reg.R0, Reg.R0 ] do
        for scale in [ 1; 2; 4; 8 ] do
          for disp in [ -16; 0; 40; 4000 ] do
            let ib, ii = (if b = i then [ b, scratchAddr + 64L ] else [ b, scratchAddr + 64L; i, 3L ]), (if b = i then scratchAddr + 64L else 3L)
            let addr = scratchAddr + 64L + ii * int64 scale + int64 disp
            let b0 = if b = i then scratchAddr + 64L else scratchAddr + 64L
            let addr = b0 + ii * int64 scale + int64 disp
            if addr >= scratchAddr && addr + 8L <= scratchAddr + int64 scratchSize && (addr - scratchAddr) % 8L = 0L then
              let off = int (addr - scratchAddr)
              yield { case (sprintf "load [%A+%A*%d%+d]" b i scale disp) ib (fun m -> m.Emit(load W64 false Reg.R2 (Mem.idx b i scale disp))) [ Reg.R2, memWord ]
                        with Mem = [ off, memWord ] }
              yield { case (sprintf "store [%A+%A*%d%+d]" b i scale disp) (ib @ [ Reg.R2, 42L ]) (fun m -> m.Emit(store W64 (Mem.idx b i scale disp) Reg.R2)) []
                        with MemOut = [ off, 42L ] }
            yield case (sprintf "lea [%A+%A*%d%+d]" b i scale disp) ib (fun m -> m.Emit(lea Reg.R6 (Mem.idx b i scale disp))) [ Reg.R6, addr ]
      yield case "lea [R12+disp]" [ Reg.R12, 1000L ] (fun m -> m.Emit(lea Reg.R12 (Mem.at Reg.R12 -24))) [ Reg.R12, 976L ]
      // AluMem
      for op in [ Add; Sub; And; Or; Xor ] do
        for w in [ W8; W16; W32; W64 ] do
          for bv in [ 0x0F0F0F0F0F0F0F0FL; -1L ] do
            let exp = (memWord &&& ~~~(mask w -1L)) ||| mask w (aluRef op W64 memWord bv)
            yield { case (sprintf "aluMem %A %A reg" op w) [ Reg.R3, scratchAddr; Reg.R1, bv ] (fun m -> m.Emit(aluMem op w (Mem.at Reg.R3 128) (Rg Reg.R1))) []
                      with Mem = [ 128, memWord ]; MemOut = [ 128, exp ] }
          for imm in [ 5L; -3L; 300L; 0x12345678L ] @ (if w = W64 then [ 0x123456789AL ] else []) do
            let exp = (memWord &&& ~~~(mask w -1L)) ||| mask w (aluRef op W64 memWord imm)
            yield { case (sprintf "aluMem %A %A imm 0x%X" op w imm) [ Reg.R0, scratchAddr ] (fun m -> m.Emit(aluMem op w (Mem.at Reg.R0 128) (Imm imm))) []
                      with Mem = [ 128, memWord ]; MemOut = [ 128, exp ] } ]

let mulDivCases =
    let pool4 = [ Reg.R0; Reg.R2; Reg.R1; Reg.R3 ]
    [ for signed in [ false; true ] do
        for d in pool4 do
          for a in pool4 do
            for b in pool4 do
              for (va, vb) in [ 0x123456789ABCDEF0L, 0x0FEDCBA987654321L; -1L, -1L; MIN, 3L; -7L, 9L ] do
                let vb = if a = b then va else vb
                let exp =
                    if signed then int64 (Math.BigMul(va, vb) >>> 64 |> fun (x: Int128) -> int64 x)
                    else int64 (UInt128.op_Explicit(UInt128.op_Implicit(uint64 va) * UInt128.op_Implicit(uint64 vb) >>> 64) : uint64)
                yield case (sprintf "mulHigh %b %A=%A*%A (0x%X,0x%X)" signed d a b va vb) (ins2 a va b vb) (fun m -> m.Emit(mulHigh signed d a b)) [ d, exp ]
      for signed in [ false; true ] do
        for w in [ W32; W64 ] do
          for q in [ ValueNone; ValueSome Reg.R0; ValueSome Reg.R2; ValueSome Reg.R1; ValueSome Reg.R3 ] do
            for r in [ ValueNone; ValueSome Reg.R0; ValueSome Reg.R2; ValueSome Reg.R1; ValueSome Reg.R6 ] do
              if not (q.IsSome && q = r) && (q.IsSome || r.IsSome) then
                for a in pool4 do
                  for b in pool4 do
                    if a <> b then
                      for (va, vb) in [ 100L, 7L; -100L, 7L; 0x123456789ABCL, -3L; MIN, 2L; 0xFFFFFFFFL, 0x10L ] do
                        let qv, rv =
                            match signed, w with
                            | true, W64 -> va / vb, va % vb
                            | false, W64 -> int64 (uint64 va / uint64 vb), int64 (uint64 va % uint64 vb)
                            | true, _ -> mask W32 (int64 (int32 va / int32 vb)), mask W32 (int64 (int32 va % int32 vb))
                            | false, _ -> int64 (uint32 va / uint32 vb), int64 (uint32 va % uint32 vb)
                        let outs = [ match q with ValueSome q -> yield q, qv | _ -> ()
                                     match r with ValueSome r -> yield r, rv | _ -> () ]
                        yield case (sprintf "divRem %b %A q=%A r=%A %A/%A (%d,%d)" signed w q r a b va vb) (ins2 a va b vb)
                                  (fun m -> m.Emit(divRem signed w q r a b)) outs ]

// ---- conditions: each consumer (short branch, long branch, set, select) ----

let condConsumers (name: string) (cond: Cond) (ins: (Reg * int64) list) (fins: (FReg * int64) list) (expected: bool) (extraOut: (Reg * int64) list) (out: Reg) =
    let r = if expected then 1L else 0L
    let withF c = { c with FIn = fins }
    [ for long in [ false; true ] do
        yield withF (case (sprintf "branch(long=%b) %s" long name) ins (fun m ->
                    let l = m.NewLabel()
                    m.Emit(movImm W64 out 1L)
                    m.Branch(cond, l, long)
                    m.Emit(movImm W64 out 0L)
                    if long then m.Emit(nops 200)
                    m.Bind l) ((out, r) :: extraOut))
      yield withF (case (sprintf "setCond %s" name) ins (fun m -> m.Emit(setCond cond out)) ((out, r) :: extraOut))
      yield withF { case (sprintf "select %s" name) (ins @ [ Reg.R14, 111L; Reg.R15, 222L ]) (fun m -> m.Emit(select cond W64 out Reg.R14 Reg.R15))
                        ((out, (if expected then 111L else 222L)) :: extraOut) with Clob = [] } ]

let cmpVals = [ 0L, 0L; 1L, 2L; 2L, 1L; -1L, 1L; 1L, -1L; MIN, MAX; 0x1_00000005L, 5L; 0x80000000L, 0x7FFFFFFFL; 5L, 5L ]

let condCases =
    [ for c in [ Eq; Ne; Lt; Le; Gt; Ge; LtU; LeU; GtU; GeU ] do
        for w in [ W32; W64 ] do
          for (va, vb) in cmpVals do
            yield! condConsumers (sprintf "CCmp %A %A 0x%X 0x%X" c w va vb) (CCmp(c, w, Reg.R1, Rg Reg.R2)) [ Reg.R1, va; Reg.R2, vb ] [] (cmpRef c w va vb) [] Reg.R0
            yield! condConsumers (sprintf "CCmp %A %A 0x%X imm 0x%X" c w va vb) (CCmp(c, w, Reg.R1, Imm vb)) [ Reg.R1, va ] [] (cmpRef c w va vb) [] Reg.R0
            yield! condConsumers (sprintf "CCmpMem %A %A 0x%X 0x%X" c w va vb) (CCmpMem(c, w, Reg.R1, Mem.at Reg.R3 8)) [ Reg.R1, va; Reg.R3, scratchAddr ] [] (cmpRef c w va vb) [] Reg.R0
            |> List.map (fun x -> { x with Mem = [ 8, vb ] })
          for big in [ 0x123456789AL; MIN ] do
            yield! condConsumers (sprintf "CCmp %A W64 big imm 0x%X" c big) (CCmp(c, W64, Reg.R1, Imm big)) [ Reg.R1, 0x1234L ] [] (cmpRef c W64 0x1234L big) [] Reg.R0
      for w in [ W8; W16; W32; W64 ] do
        for n in [ 0; 255; 65535; -1; Int32.MinValue ] do
          for equal in [true; false] do
            let value = int64 n ^^^ (if w = W64 then 0L else 0x100000000L)
            let expected = (mask w value = mask w (int64 n)) = equal
            yield! condConsumers (sprintf "CMemEq %A %d %b" w n equal) (CMemEq(equal, w, Mem.at Reg.R3 8, n))
                       [ Reg.R3, scratchAddr ] [] expected [] Reg.R0
            |> List.map (fun x -> { x with Mem = [ 8, value ] })
      // condition operand aliasing the destination
      for (va, vb) in cmpVals do
        yield case (sprintf "setCond dst=operand LeU 0x%X imm 0x%X" va vb) [ Reg.R1, va ] (fun m -> m.Emit(setCond (CCmp(LeU, W64, Reg.R1, Imm vb)) Reg.R1)) [ Reg.R1, (if cmpRef LeU W64 va vb then 1L else 0L) ]
        yield case (sprintf "select dst=operand Lt 0x%X 0x%X" va vb) [ Reg.R1, va; Reg.R2, vb ] (fun m -> m.Emit(select (CCmp(Lt, W64, Reg.R1, Rg Reg.R2)) W64 Reg.R1 Reg.R2 Reg.R1))
                  [ Reg.R1, (if va < vb then vb else va) ]
        for w in [ W32; W64 ] do
          for (d, t, f) in [ Reg.R0, Reg.R3, Reg.R6; Reg.R3, Reg.R3, Reg.R6; Reg.R6, Reg.R3, Reg.R6; Reg.R3, Reg.R3, Reg.R3 ] do
            let tv, fv = 0xAAAA_0000_0000_0011L, 0xBBBB_0000_0000_0022L
            let fv = if t = f then tv else fv
            yield case (sprintf "select %A %A<-%A:%A Gt 0x%X 0x%X" w d t f va vb) (ins2 t tv f fv @ [ Reg.R1, va; Reg.R2, vb ])
                      (fun m -> m.Emit(select (CCmp(Gt, W64, Reg.R1, Rg Reg.R2)) w d t f)) [ d, mask w (if va > vb then tv else fv) ]
      for z in [ true; false ] do
        for w in [ W8; W32; W64 ] do
          for (va, vb) in [ 0L, 0L; 1L, 1L; 0x100L, 0xFFL; 0x1_00000000L, 0x1_00000000L; -1L, 0x80L ] do
            let r = mask w (va &&& vb) = 0L
            yield! condConsumers (sprintf "CTest %b %A 0x%X 0x%X" z w va vb) (CTest(z, w, Reg.R1, Rg Reg.R2)) [ Reg.R1, va; Reg.R2, vb ] [] (if z then r else not r) [] Reg.R0
            yield! condConsumers (sprintf "CTest %b %A 0x%X imm 0x%X" z w va vb) (CTest(z, w, Reg.R1, Imm vb)) [ Reg.R1, va ] [] (if z then r else not r) [] Reg.R0
      for (name, c, ins, exp) in
            [ "CZero 0", CZero Reg.R3, [ Reg.R3, 0L ], true
              "CZero 1", CZero Reg.R3, [ Reg.R3, 0x100000000L ], false
              "CNotZero", CNotZero Reg.R3, [ Reg.R3, 1L ], true
              "CLess", CLess(Reg.R3, Reg.R6), [ Reg.R3, -1L; Reg.R6, 0L ], true
              "CBelow", CBelow(Reg.R3, Reg.R6), [ Reg.R3, -1L; Reg.R6, 0L ], false
              "CAbove32", CAbove32(Reg.R3, Reg.R6), [ Reg.R3, 0x1_00000001L; Reg.R6, 2L ], false
              // "Imm32" names the immediate: the compare is 64-bit against the sign-extended imm.
              "CLessImm32 64-bit", CLessImm32(Reg.R3, 5), [ Reg.R3, 0xFFFFFFFFL ], false
              "CLessImm32 negative", CLessImm32(Reg.R3, 5), [ Reg.R3, -1L ], true
              "CEqualImm32 high half", CEqualImm32(Reg.R3, -1), [ Reg.R3, 0x5_FFFFFFFFL ], false
              "CEqualImm32 sign-extended", CEqualImm32(Reg.R3, -1), [ Reg.R3, -1L ], true
              "CNotEqualImm32 high half", CNotEqualImm32(Reg.R3, 7), [ Reg.R3, 0x1_00000007L ], true
              "CGreaterImm32 high half", CGreaterImm32(Reg.R3, 0x7FFFFFFF), [ Reg.R3, 0x1_00000000L ], true
              "CBelowImm32 high half", CBelowImm32(Reg.R3, 10), [ Reg.R3, 0x1_00000001L ], false
              "CAboveImm32 sign-extended", CAboveImm32(Reg.R3, -2), [ Reg.R3, 0xFFFFFFFFL ], false ] do
        yield! condConsumers name c ins [] exp [] Reg.R0
      // overflow conditions (they perform the operation)
      for w in [ W32; W64 ] do
        let lim = if w = W64 then MAX else 0x7FFFFFFFL
        let minv = if w = W64 then MIN else 0x80000000L
        for (kind, va, vb) in
              [ "add", lim, 1L; "add", 5L, 6L; "add", minv, -1L; "add", -1L, -1L
                "sub", minv, 1L; "sub", 5L, 6L; "sub", 0L, minv; "sub", -1L, minv
                "mul", lim, 2L; "mul", 3L, -4L; "mul", minv, -1L; "mul", 0x10000L, 0x10000L ] do
          let op = match kind with "add" -> Add | "sub" -> Sub | _ -> Mul
          let res = aluRef op w va vb
          let exact =
              let bva = if w = W64 then BigInteger va else BigInteger(int32 va)
              let bvb = if w = W64 then BigInteger vb else BigInteger(int32 vb)
              match op with Add -> bva + bvb | Sub -> bva - bvb | _ -> bva * bvb
          let ovf = if w = W64 then exact <> BigInteger res else exact <> BigInteger(int32 res)
          for (d, a, b) in [ Reg.R3, Reg.R1, Reg.R2; Reg.R1, Reg.R1, Reg.R2; Reg.R2, Reg.R1, Reg.R2 ] do
            let cond =
                match op with
                | Add -> CAddOverflows(w, d, a, Rg b) | Sub -> CSubOverflows(w, d, a, Rg b) | _ -> CMulOverflows(w, d, a, Rg b)
            yield! condConsumers (sprintf "C%sOverflows %A %A=%A,%A 0x%X 0x%X" kind w d a b va vb) cond [ a, va; b, vb ] [] ovf [ d, res ] Reg.R0
          let condI = match op with Add -> CAddOverflows(w, Reg.R3, Reg.R1, Imm vb) | Sub -> CSubOverflows(w, Reg.R3, Reg.R1, Imm vb) | _ -> CMulOverflows(w, Reg.R3, Reg.R1, Imm vb)
          yield! condConsumers (sprintf "C%sOverflows %A imm 0x%X 0x%X" kind w va vb) condI [ Reg.R1, va ] [] ovf [ Reg.R3, res ] Reg.R0 ]

let fvals = [ nan; 0.0; -0.0; 1.5; -2.0; infinity; -infinity ]

let floatCondCases =
    [ for p in [ Double; Single ] do
        for c in [ FEq; FNe; FLt; FLe; FGt; FGe; FUnordered; FOrdered ] do
          for a in fvals do
            for b in fvals do
              yield! condConsumers (sprintf "CFloat %A %A %g %g" p c a b) (CFloat(c, p, FReg.F1, FReg.F2)) [] [ FReg.F1, fbitsOf p a; FReg.F2, fbitsOf p b ] (fcmpRef c a b) [] Reg.R0
          // float select with dst = ifTrue / ifFalse
          for (d, t, f) in [ Reg.R3, Reg.R3, Reg.R6; Reg.R6, Reg.R3, Reg.R6 ] do
            for (a, b) in [ 1.0, 1.0; nan, 1.0; 1.0, 2.0 ] do
              for w in [ W32; W64 ] do
                let tv, fv = 0xAAAA_0000_0000_0011L, 0xBBBB_0000_0000_0022L
                yield { case (sprintf "select %A %A %A<-%A:%A FEq/FNe %g %g" p w d t f a b) [ t, tv; f, fv ]
                              (fun m -> m.Emit(select (CFloat(FNe, p, FReg.F1, FReg.F2)) w Reg.R0 t f)
                                        m.Emit(select (CFloat(FEq, p, FReg.F1, FReg.F2)) w d t f))
                              [ d, mask w (if a = b then tv else fv); Reg.R0, mask w (if a = b then fv else tv) ]
                          with FIn = [ FReg.F1, fbitsOf p a; FReg.F2, fbitsOf p b ] } ]

let floatCases =
    let fpool = [ FReg.F0; FReg.F1; FReg.F2 ]
    let ftriples = [ for d in fpool do for a in fpool do for b in fpool -> d, a, b ]
    [ for p in [ Double; Single ] do
        for op in [ FAdd; FSub; FMul; FDiv; FMin; FMax ] do
          // every aliasing pattern
          for (d, a, b) in ftriples do
            for (va, vb) in [ 1.5, -2.0; -0.0, 0.0; 0.0, -0.0; nan, 1.0; 3.0, nan ] do
              let vb = if a = b then va else vb
              let fins = if a = b then [ a, fbitsOf p va ] else [ a, fbitsOf p va; b, fbitsOf p vb ]
              yield { case (sprintf "fBin %A %A %A=%A,%A (%g,%g)" p op d a b va vb) [] (fun m -> m.Emit(fBin op p d a b)) []
                        with FIn = fins; FOut = [ d, fexp p (fbinRef op p va vb) ] }
          // every value pair
          for va in fvals @ [ 7.25; -1e30 ] do
            for vb in fvals @ [ 7.25; -1e30 ] do
              yield { case (sprintf "fBin %A %A F3=F4,F5 (%g,%g)" p op va vb) [] (fun m -> m.Emit(fBin op p FReg.F3 FReg.F4 FReg.F5)) []
                        with FIn = [ FReg.F4, fbitsOf p va; FReg.F5, fbitsOf p vb ]; FOut = [ FReg.F3, fexp p (fbinRef op p va vb) ] }
        for op in [ FNeg; FAbs; FSqrt; FRoundNearestEven; FFloor; FCeil; FTrunc ] do
          for (d, s) in [ FReg.F1, FReg.F1; FReg.F1, FReg.F9; FReg.F15, FReg.F0 ] do
            for v in [ nan; 0.0; -0.0; 2.5; -2.5; 0.5; -0.5; 1.5; 3.7; -3.7; 4.0; infinity; -infinity; 1e300 ] do
              yield { case (sprintf "fUnary %A %A %A<-%A %g" p op d s v) [] (fun m -> m.Emit(fUnary op p d s)) []
                        with FIn = [ s, fbitsOf p v ]; FOut = [ d, fexp p (funaryRef op p v) ] }
        for (d, s) in [ FReg.F3, FReg.F7; FReg.F8, FReg.F8 ] do
          yield { case (sprintf "fMov %A %A<-%A" p d s) [] (fun m -> m.Emit(fMov p d s)) [] with FIn = [ s, fbitsOf p 6.5 ]; FOut = [ d, fexp p 6.5 ] }
          yield { case (sprintf "fLoad %A %A" p d) [ Reg.R3, scratchAddr ] (fun m -> m.Emit(fLoad p d (Mem.at Reg.R3 16))) []
                    with Mem = [ 16, fbitsOf p -9.5 ]; FOut = [ d, fexp p -9.5 ] }
          yield { case (sprintf "fStore %A %A" p s) [ Reg.R13, scratchAddr ] (fun m -> m.Emit(fStore p (Mem.at Reg.R13 24) s)) []
                    with FIn = [ s, fbitsOf p 2.75 ]; MemOut = [ 24, fbitsOf p 2.75 ] }
          yield { case (sprintf "fBitsToReg %A" p) [] (fun m -> m.Emit(fBitsToReg p Reg.R12 s)) [ Reg.R12, fbitsOf p -1.25 ] with FIn = [ s, fbitsOf p -1.25 ] }
          yield { case (sprintf "regToFBits %A" p) [ Reg.R12, fbitsOf p 1e10 ] (fun m -> m.Emit(regToFBits p d Reg.R12)) [] with FOut = [ d, fexp p 1e10 ] }
      for v in [ 1.0 / 3.0; -0.0; nan; 1e300; 1e-300; 16777217.0 ] do
        yield { case (sprintf "fConvert ->Single %g" v) [] (fun m -> m.Emit(fConvert Single FReg.F2 FReg.F3)) [] with FIn = [ FReg.F3, dbits v ]; FOut = [ FReg.F2, fexp Single (float (float32 v)) ] }
        let s = float32 v
        yield { case (sprintf "fConvert ->Double %g" v) [] (fun m -> m.Emit(fConvert Double FReg.F2 FReg.F3)) [] with FIn = [ FReg.F3, sbits s ]; FOut = [ FReg.F2, fexp Double (float s) ] }
      for p in [ Double; Single ] do
        for signed in [ false; true ] do
          for w in [ W32; W64 ] do
            for v in [ 0L; 1L; -1L; MIN; MAX; 0xFFFFFFFFL; 0x80000000L; 0x7FFFFFFFL; (1L <<< 53) + 1L; 0x1_00000005L; -0x7FFFFFFFFFFFFC00L ] do
              for (d, s) in [ FReg.F0, Reg.R0; FReg.F5, Reg.R12 ] do
                yield { case (sprintf "intToFloat %b %A %A 0x%X" signed w p v) [ s, v ] (fun m -> m.Emit(intToFloat signed w p d s)) []
                          with FOut = [ d, fexp p (itofRef signed w p v) ] }
        let two n = 2.0 ** float n
        let edge =
            [ nan; infinity; -infinity; 0.0; -0.0; 0.9; -0.5; -0.9; -1.0; 1.5; 2.0 ** 31.0 - 0.5; two 31; two 31 - 1.0; -(two 31); -(two 31) - 1.0
              two 32 - 1.0; two 32; two 63; two 63 - 1024.0; -(two 63); two 64; two 64 - 4096.0; two 87 + two 64; two 116 + two 64; 1e300; -1e300 ]
        for mode in [ Saturate; MinOnInvalid ] do
          for signed in [ false; true ] do
            for w in [ W32; W64 ] do
              for v in edge do
                let v = roundP p v
                for (d, s) in [ Reg.R0, FReg.F0; Reg.R13, FReg.F9 ] do
                  yield { case (sprintf "floatToInt %A %b %A %A %g" mode signed w p v) [] (fun m -> m.Emit(floatToInt mode signed w p d s)) [ d, ftoiRef mode signed w v ]
                            with FIn = [ s, fbitsOf p v ] } ]

let atomicCases =
    let word = 0x0F0F_1234_8765_F0F0L
    [ for w in [ W8; W16; W32; W64 ] do
        let keep (v: int64) = (word &&& ~~~(mask w -1L)) ||| mask w v
        for b in [ Reg.R0; Reg.R3 ] do
          yield { case (sprintf "atomicLoad %A [%A]" w b) [ b, scratchAddr ] (fun m -> m.Emit(atomicLoad w Reg.R1 (Mem.at b 32))) [ Reg.R1, mask w word ] with Mem = [ 32, word ] }
          for src in [ Reg.R0; Reg.R2 ] do
            yield { case (sprintf "atomicStore %A [%A] %A" w b src) (ins2 b scratchAddr src 0x1111_2222_3333_4444L) (fun m -> m.Emit(atomicStore w (Mem.at b 32) src)) []
                      with Mem = [ 32, word ]; MemOut = [ 32, keep (if src = b then scratchAddr else 0x1111_2222_3333_4444L) ] }
        for op in [ AAdd; ASub; AAnd; ANand; AOr; AXor; AXchg; AMax; AMin; AUMax; AUMin ] do
          for old in [ Reg.R0; Reg.R1; Reg.R6 ] do
            for src in [ Reg.R0; Reg.R2 ] do
              for b in [ Reg.R0; Reg.R3 ] do
                if old <> src && old <> b then
                  let sv = if src = b then scratchAddr else 0x0303_0505_7777_1111L
                  let sextW (x: int64) =
                      match w with
                      | W8 -> int64 (sbyte x)
                      | W16 -> int64 (int16 x)
                      | W32 -> int64 (int32 x)
                      | W64 -> x
                  let nv =
                      match op with
                      | AAdd -> word + sv | ASub -> word - sv | AAnd -> word &&& sv | ANand -> ~~~(word &&& sv)
                      | AOr -> word ||| sv | AXor -> word ^^^ sv | AXchg -> sv
                      | AMax -> if sextW word > sextW sv then word else sv
                      | AMin -> if sextW word < sextW sv then word else sv
                      | AUMax -> if uint64 (mask w word) > uint64 (mask w sv) then word else sv
                      | AUMin -> if uint64 (mask w word) < uint64 (mask w sv) then word else sv
                  yield { case (sprintf "atomicRmw %A %A old=%A src=%A base=%A" op w old src b) (ins2 b scratchAddr src sv)
                                (fun m -> m.Emit(atomicRmw op w old (Mem.at b 40) src)) [ old, mask w word ]
                            with Mem = [ 40, word ]; MemOut = [ 40, keep nv ] }
        for old in [ Reg.R0; Reg.R1 ] do
          for (e, dsr) in [ Reg.R2, Reg.R6; Reg.R0, Reg.R6; Reg.R2, Reg.R0; Reg.R1, Reg.R2 ] do
            for success in [ true; false ] do
              let ev = if success then mask w word else 77L
              let dv = 0x5A5A_5A5A_5A5A_5A5AL
              let ins = [ Reg.R3, scratchAddr ] @ (if e = dsr then [ e, ev ] else [ e, ev; dsr, dv ])
              let dv = if e = dsr then ev else dv
              yield { case (sprintf "compareExchange %A old=%A exp=%A des=%A success=%b" w old e dsr success) ins
                            (fun m -> m.Emit(compareExchange w old (Mem.at Reg.R3 48) e dsr)) [ old, mask w word ]
                        with Mem = [ 48, word ]; MemOut = [ 48, (if success then keep dv else word) ] }
      yield case "fence + spinHint" [] (fun m -> m.Emit(fence ()); m.Emit(spinHint ())) [] ]

let stackCases =
    [ for n in [ 1; 2; 3; 5 ] do
        let regs = [ Reg.R1; Reg.R2; Reg.R3; Reg.R12; Reg.R9 ] |> List.take n
        let vals = regs |> List.mapi (fun i r -> r, 100L + int64 i)
        // regs.[k] at [SP + 8(n-1-k)]
        yield case (sprintf "push/pop %d layout" n) vals (fun m ->
                    m.Emit(push regs)
                    m.Emit(load W64 false Reg.R0 (Mem.at Reg.SP 0))
                    m.Emit(load W64 false Reg.R6 (Mem.at Reg.SP (8 * (n - 1))))
                    for r in regs do m.Emit(movImm W64 r 0L)
                    m.Emit(pop regs)) [ Reg.R0, 100L + int64 (n - 1); Reg.R6, 100L ]
      for opsv in [ [ Imm 5L ]; [ Imm -200L; Rg Reg.R1 ]; [ Imm 0x123456789ABCL; Imm MIN; Imm 0x80000000L ]; [ Rg Reg.R1; Imm -1L; Rg Reg.R2; Imm 0x7FFFFFFFL; Imm 0xFFFFFFFFL ] ] do
        let n = opsv.Length
        let vals = opsv |> List.map (function Rg r -> (if r = Reg.R1 then 11L else 22L) | Imm i -> i)
        yield case (sprintf "pushOps %A" opsv) [ Reg.R1, 11L; Reg.R2, 22L ] (fun m ->
                    m.Emit(pushOps opsv)
                    m.Emit(load W64 false Reg.R0 (Mem.at Reg.SP 0))
                    m.Emit(load W64 false Reg.R6 (Mem.at Reg.SP (8 * (n - 1))))
                    m.Emit(adjustSp (Abi.pushSize n))) [ Reg.R0, List.last vals; Reg.R6, List.head vals ]
      yield case "adjustSp + [SP+8k]" [ Reg.R1, 11L; Reg.R2, 22L ] (fun m ->
                let g = Abi.roundStack 32
                m.Emit(adjustSp (-g))
                m.Emit(store W64 (Mem.at Reg.SP 0) Reg.R1)
                m.Emit(store W64 (Mem.at Reg.SP 24) Reg.R2)
                m.Emit(storeImm W64 (Mem.at Reg.SP 8) 0x123456789AL)
                m.Emit(aluMem Add W64 (Mem.at Reg.SP 8) (Imm 0x100000000AL))
                m.Emit(load W64 false Reg.R3 (Mem.at Reg.SP 24))
                m.Emit(load W64 false Reg.R6 (Mem.at Reg.SP 8))
                m.Emit(lea Reg.R7 (Mem.at Reg.SP 16))
                m.Emit(alu Sub W64 Reg.R7 Reg.R7 (Imm 16L))
                m.Emit(mov W64 Reg.R8 Reg.SP)
                m.Emit(alu Sub W64 Reg.R7 Reg.R7 (Rg Reg.R8))
                m.Emit(adjustSp g)) [ Reg.R3, 22L; Reg.R6, 0x123456789AL + 0x100000000AL; Reg.R7, 0L ]
                |> fun c -> { c with Clob = [ Reg.R8 ] }
      yield { case "dynamic sub SP, SP, reg; stores at [SP+8k]" [ Reg.R1, 48L ] (fun m ->
                m.Emit(mov W64 Reg.R12 Reg.SP)
                m.Emit(alu Sub W64 Reg.SP Reg.SP (Rg Reg.R1))
                for k in 0 .. 5 do m.Emit(storeImm W64 (Mem.at Reg.SP (8 * k)) (int64 k * 3L))
                m.Emit(load W64 false Reg.R0 (Mem.at Reg.SP 40))
                m.Emit(mov W64 Reg.R2 Reg.R12)
                m.Emit(alu Sub W64 Reg.R2 Reg.R2 (Rg Reg.R1))
                m.Emit(mov W64 Reg.R3 Reg.SP)
                m.Emit(alu Sub W64 Reg.R3 Reg.R3 (Rg Reg.R2))
                m.Emit(alu Add W64 Reg.SP Reg.SP (Rg Reg.R1))
                m.Emit(alu Add W64 Reg.SP Reg.SP (Imm 16L))
                m.Emit(alu Sub W64 Reg.SP Reg.SP (Imm 16L))
                m.Emit(mov W64 Reg.R6 Reg.SP)
                m.Emit(alu Sub W64 Reg.R6 Reg.R6 (Rg Reg.R12))) [ Reg.R0, 15L; Reg.R3, 0L; Reg.R6, 0L ] with Clob = [ Reg.R12; Reg.R2 ] }
      yield { case "alignSp" [] (fun m ->
                m.Emit(mov W64 Reg.R3 Reg.SP)
                m.Emit(adjustSp (-(Abi.current ()).StackGranule))
                m.Emit(alignSp ())
                m.Emit(mov W64 Reg.R0 Reg.SP)
                m.Emit(alu And W64 Reg.R0 Reg.R0 (Imm 15L))
                m.Emit(mov W64 Reg.SP Reg.R3)) [ Reg.R0, 0L ] with Clob = [ Reg.R3 ] }
      // frames: [FP+16] = caller's pushed slot; [FP] = caller FP
      yield { case "enterFrame/leaveFrame, call label, caller slot" [ Reg.R1, 77L ] (fun m ->
                let f = m.NewLabel()
                let over = m.NewLabel()
                m.Emit(mov W64 Reg.R12 Reg.FP)
                m.Emit(push [ Reg.R1 ])
                m.Call f
                m.Emit(adjustSp (Abi.pushSize 1))
                m.Jump over
                m.Bind f
                m.Emit(enterFrame ())
                m.Emit(load W64 false Reg.R0 (Mem.at Reg.FP 16))
                m.Emit(load W64 false Reg.R2 (Mem.at Reg.FP 0))
                m.Emit(alu Sub W64 Reg.R2 Reg.R2 (Rg Reg.R12))
                m.Emit(mov W64 Reg.R3 Reg.SP)
                m.Emit(alu Sub W64 Reg.R3 Reg.R3 (Rg Reg.FP))
                m.Emit(leaveFrame ())
                m.Emit(ret ())
                m.Bind over) [ Reg.R0, 77L; Reg.R2, 0L; Reg.R3, 0L ] with Clob = [ Reg.R12 ] } ]

/// A leaf JIT function: R0 := R0 + 1; ret.
let private helperAddr =
    lazy
        (let a = Asm()
         a.Emit(alu Add W64 Reg.R0 Reg.R0 (Imm 1L))
         a.Emit(ret ())
         int64 (writeCode a))

let callCases =
    [ yield case "Asm.CallAbs" [ Reg.R0, 41L ] (fun m -> m.CallAbs(helperAddr.Force())) [ Reg.R0, 42L ]
      yield case "MovAddr + callReg" [ Reg.R0, 1L ] (fun m -> m.MovAddr(Reg.R9, helperAddr.Force()); m.Emit(callReg Reg.R9); m.Emit(callReg Reg.R9)) [ Reg.R0, 3L; Reg.R9, helperAddr.Force() ]
      yield case "JumpAbs (tail)" [ Reg.R0, 5L ] (fun m ->
                let f = m.NewLabel()
                let over = m.NewLabel()
                m.Call f
                m.Jump(over, false)
                m.Bind f
                m.JumpAbs(helperAddr.Force())
                m.Bind over) [ Reg.R0, 6L ]
      yield case "jumpReg (tail) + leaLabel" [ Reg.R0, 5L ] (fun m ->
                let f = m.NewLabel()
                let g = m.NewLabel()
                let over = m.NewLabel()
                m.LeaLabel(Reg.R11, g)
                m.Call f
                m.Jump over
                m.Bind f
                m.Emit(jumpReg Reg.R11)
                m.Bind g
                m.Emit(alu Add W64 Reg.R0 Reg.R0 (Imm 10L))
                m.Emit(ret ())
                m.Bind over) [ Reg.R0, 15L ] |> fun c -> { c with Clob = [ Reg.R11 ] }
      yield case "backward branch loop" [ Reg.R1, 10L ] (fun m ->
                let top = m.NewLabel()
                m.Emit(movImm W64 Reg.R0 0L)
                m.Bind top
                m.Emit(alu Add W64 Reg.R0 Reg.R0 (Imm 3L))
                m.Emit(alu Sub W64 Reg.R1 Reg.R1 (Imm 1L))
                m.Branch(CNotZero Reg.R1, top, false)) [ Reg.R0, 30L; Reg.R1, 0L ]
      yield case "long forward/backward jumps" [ Reg.R1, 2L ] (fun m ->
                let top = m.NewLabel()
                let fin = m.NewLabel()
                m.Emit(movImm W64 Reg.R0 0L)
                m.Bind top
                m.Branch(CZero Reg.R1, fin)
                m.Emit(nops 300)
                m.Emit(alu Add W64 Reg.R0 Reg.R0 (Imm 1L))
                m.Emit(alu Sub W64 Reg.R1 Reg.R1 (Imm 1L))
                m.Jump top
                m.Bind fin) [ Reg.R0, 2L; Reg.R1, 0L ] ]

let blockCases =
    let pattern = [ for i in 0 .. 7 -> 256 + 8 * i, 0x0102030405060708L * int64 (i + 1) ]
    [ for (d, s, c) in [ Reg.R7, Reg.R6, Reg.R1; Reg.R1, Reg.R7, Reg.R6; Reg.R0, Reg.R2, Reg.R3; Reg.R6, Reg.R1, Reg.R7; Reg.R12, Reg.R13, Reg.R14 ] do
        for n in [ 0; 1; 13; 64 ] do
          let words = [ for (off, v) in pattern -> off - 256 + 1024, v ]
          let copied =
              let src = Array.zeroCreate<byte> 64
              for (off, v) in pattern do BitConverter.GetBytes(v).CopyTo(src, off - 256)
              let dst = Array.zeroCreate<byte> 64
              Array.blit src 0 dst 0 n
              [ for i in 0 .. 7 -> 1024 + 8 * i, BitConverter.ToInt64(dst, 8 * i) ]
          yield { case (sprintf "copyBytes %A<-%A n=%A %d" d s c n) [ d, scratchAddr + 1024L; s, scratchAddr + 256L; c, int64 n ]
                        (fun m -> m.Emit(copyBytes d s c)) []
                    with Mem = pattern; MemOut = copied @ pattern; Clob = [ d; s; c ] }
          ignore words
      for (d, v, c) in [ Reg.R7, Reg.R0, Reg.R1; Reg.R0, Reg.R7, Reg.R1; Reg.R1, Reg.R2, Reg.R0; Reg.R3, Reg.R1, Reg.R7; Reg.R12, Reg.R12, Reg.R13 ] do
        if d <> v then
          for n in [ 0; 5; 17 ] do
            let bytes = Array.zeroCreate<byte> 24
            for i in 0 .. n - 1 do bytes.[i] <- 0xABuy
            yield { case (sprintf "fillBytes %A val=%A n=%A %d" d v c n) [ d, scratchAddr + 512L; v, 0x77AB; c, int64 n ] (fun m -> m.Emit(fillBytes d v c)) []
                      with MemOut = [ for i in 0 .. 2 -> 512 + 8 * i, BitConverter.ToInt64(bytes, 8 * i) ]; Clob = [ d; c ] }
      yield { case "readCycleCounter" [] (fun m ->
                m.Emit(readCycleCounter Reg.R1)
                m.Emit(readCycleCounter Reg.R2)
                m.Emit(setCond (CCmp(LeU, W64, Reg.R1, Rg Reg.R2)) Reg.R0)) [ Reg.R0, 1L ] with Clob = [ Reg.R1; Reg.R2 ] } ]

// ---- sites (no execution) ----

let siteChecks () : (string * bool) list =
    let m = Masm.current ()
    let roundTrip name (bytes: byte[], site: Site) (target: int64) =
        let code = Array.zeroCreate<byte> (bytes.Length + 16)
        Array.blit bytes 0 code 8 bytes.Length
        let siteAddr = 0x10000L + int64 site.Pos
        m.PatchSite(code, 8, site, siteAddr, target)
        name, (m.ReadSite(code, 8, site, siteAddr) = target && m.SiteReaches(site, siteAddr, target))
    let near = 0x10000L + 64L
    [ roundTrip "site branch short" (m.Branch(CZero Reg.R1, false)) near
      roundTrip "site branch long" (m.Branch(CFloat(FNe, Double, FReg.F0, FReg.F1), true)) (near + 0x100000L)
      roundTrip "site jump short back" (m.Jump false) (0x10000L - 40L)
      roundTrip "site callRel" (m.CallRel()) (near + 0x7000000L)
      roundTrip "site leaRel" (m.LeaRel Reg.R3) near
      roundTrip "site movImm64Fixed" (m.MovImm64Fixed(Reg.R9, 0UL)) 0x7FFF_1234_5678_9ABCL
      roundTrip "site callAbs" (m.CallAbs()) 0x7FFF_0000_1111_2222L
      roundTrip "site jumpAbs" (m.JumpAbs()) 0x0000_7000_1111_2222L
      "site short out of reach", not (m.SiteReaches(snd (m.Branch(CZero Reg.R1, false)), 0x10000L, 0x10000L + int64 (m.ShortReach) * 4L + 64L))
      "site patch out of reach throws",
        (try
            let (b, s) = m.Jump false
            m.PatchSite(b, 0, s, 0L, 1L <<< 40)
            false
         with _ -> true)
      "nops length", [ 0; 1; 4; 8; 12 ] |> List.forall (fun n -> n % m.InstrAlign <> 0 || (m.Nops n).Length = n)
      "trap/breakpoint encodable", (m.Trap 7).Length > 0 && (m.Breakpoint()).Length > 0 ]

// --- section: arm64 ---
// Cases contributed by the arm64 backend owner (run on every host target).
// Edges that stress immediate / displacement materialization, wide stack
// operations, long branches and narrow atomics: on AArch64 each of these takes
// a different encoding path (12-bit / shifted-12 / 24-bit / movz-movk
// immediates, scaled / unscaled / register-offset addressing, b.cond vs
// b.!cond-over-b, stp pairs vs str, ldxr-free LSE forms).
let arm64Cases : Case list =
    let r0, r1, r2, r3, r9, r12, r13 = Reg.R0, Reg.R1, Reg.R2, Reg.R3, Reg.R9, Reg.R12, Reg.R13
    // add/sub immediates on every encoding boundary
    let addImms = [ 4095L; 4096L; 4097L; 0xFFF000L; 0xFFFFFFL; 0x1000000L; -4095L; -4096L; -0xFFFFFFL; -0x1000001L; 0x7FFFFFFFL; MIN; MAX ]
    // logical immediates: bitmask-encodable and not
    let logImms = [ 0xFFL; 0xFF00L; -16L; 0x5555555555555555L; 0x00FF00FF00FF00FFL; 0x12345L; 0x8000000000000001L; 0xFFFFFFFF00000000L ]
    let vals = [ 0L; 1L; -1L; 0x7FFFFFFFL; 0x80000000L; MIN; MAX; 0x123456789ABCDEF0L ]
    // base register value so that [base + disp] = scratch + off
    let baseFor off (disp: int) = scratchAddr + int64 off - int64 disp
    let bigDisps = [ -100000; -4097; -257; -256; 255; 256; 257; 4095; 4096; 32760; 32768; 100000; 0x7FFFF8 ]
    [ // ---- alu immediates ----
      for w in [ W32; W64 ] do
        for op in [ Add; Sub ] do
          for i in addImms do
            for a in vals do
              yield case (sprintf "a64 alu %A %A imm 0x%X a=0x%X" op w i a) [ r1, a ] (fun m -> m.Emit(alu op w r0 r1 (Imm i))) [ r0, aluRef op w a i ]
              yield case (sprintf "a64 alu %A %A imm 0x%X a=0x%X dst=a" op w i a) [ r1, a ] (fun m -> m.Emit(alu op w r1 r1 (Imm i))) [ r1, aluRef op w a i ]
        for op in [ And; Or; Xor; Mul ] do
          for i in logImms @ [ 0L; -1L ] do
            for a in vals do
              yield case (sprintf "a64 alu %A %A imm 0x%X a=0x%X" op w i a) [ r1, a ] (fun m -> m.Emit(alu op w r0 r1 (Imm i))) [ r0, aluRef op w a i ]
        for op in [ Rol; Ror; Shl; Shr; Sar ] do
          for i in [ 0L; 1L; 31L; 32L; 33L; 63L; 64L; 65L; -1L ] do
            yield case (sprintf "a64 alu %A %A imm %d" op w i) [ r1, 0x8123456789ABCDEFL ] (fun m -> m.Emit(alu op w r0 r1 (Imm i))) [ r0, aluRef op w 0x8123456789ABCDEFL i ]
            yield case (sprintf "a64 alu %A %A reg %d" op w i) [ r1, 0x8123456789ABCDEFL; r2, i ] (fun m -> m.Emit(alu op w r2 r1 (Rg r2))) [ r2, aluRef op w 0x8123456789ABCDEFL i ]
      // ---- movImm boundaries ----
      for i in addImms @ logImms @ [ 0xFFFF0000L; 0xFFFF_FFFF_0000_FFFFL; 0x0001_0000_0000_0000L; -65536L ] do
        yield case (sprintf "a64 movImm W64 0x%X" i) [] (fun m -> m.Emit(movImm W64 r12 i)) [ r12, i ]
        yield case (sprintf "a64 movImm W32 0x%X" i) [] (fun m -> m.Emit(movImm W32 r12 i)) [ r12, mask W32 i ]
      // ---- compare immediates (cmp / cmn / materialized) ----
      for w in [ W32; W64 ] do
        for cmp in [ Eq; Lt; GtU; Ge ] do
          for i in [ 4095L; 4096L; -4095L; -4096L; 0x12345L; MIN; 0x80000000L ] do
            for a in [ 4095L; 4096L; -4096L; 0x12345L; MIN; 0L ] do
              yield! condConsumers (sprintf "a64 CCmp %A %A 0x%X imm 0x%X" cmp w a i) (CCmp(cmp, w, r1, Imm i)) [ r1, a ] [] (cmpRef cmp w a i) [] r0
      // ---- test immediates (bitmask / not / zero) ----
      for w in [ W32; W64 ] do
        for i in [ 0x12345L; 0x8000000000000001L; 0xFFFFFFFF00000000L; 0L ] do
          for a in [ 0x12345L; MIN; 0x100000000L ] do
            let r = mask w (a &&& i) = 0L
            yield! condConsumers (sprintf "a64 CTest %A 0x%X imm 0x%X" w a i) (CTest(true, w, r1, Imm i)) [ r1, a ] [] r [] r0
      // ---- overflow conditions with immediates ----
      for w in [ W32; W64 ] do
        for i in [ 1L; -1L; 4095L; -4095L; 0x12345678L; MIN ] do
          for a in [ 0x7FFFFFFFL; 0x80000000L; MAX; MIN; 0L; -1L ] do
            let bits = Width.bits w
            let sx (v: int64) = if w = W64 then v else int64 (int32 v)
            let wide = System.Numerics.BigInteger(sx a) + System.Numerics.BigInteger(sx i)
            let lim = System.Numerics.BigInteger.Pow(2I, bits - 1)
            let ov = wide >= lim || wide < -lim
            yield { case (sprintf "a64 CAddOverflows %A 0x%X + 0x%X" w a i) [ r1, a ] (fun m -> m.Emit(setCond (CAddOverflows(w, r2, r1, Imm i)) r0))
                        [ r0, (if ov then 1L else 0L); r2, aluRef Add w a i ] with Clob = [] }
            let wideS = System.Numerics.BigInteger(sx a) - System.Numerics.BigInteger(sx i)
            let ovS = wideS >= lim || wideS < -lim
            yield case (sprintf "a64 CSubOverflows %A 0x%X - 0x%X" w a i) [ r1, a ] (fun m -> m.Emit(setCond (CSubOverflows(w, r2, r1, Imm i)) r0))
                        [ r0, (if ovS then 1L else 0L); r2, aluRef Sub w a i ]
            let wideM = System.Numerics.BigInteger(sx a) * System.Numerics.BigInteger(sx i)
            let ovM = wideM >= lim || wideM < -lim
            yield case (sprintf "a64 CMulOverflows %A 0x%X * 0x%X" w a i) [ r1, a ] (fun m -> m.Emit(setCond (CMulOverflows(w, r2, r1, Imm i)) r0))
                        [ r0, (if ovM then 1L else 0L); r2, aluRef Mul w a i ]
      // ---- addressing: large / negative / unaligned displacements, index + disp ----
      for disp in bigDisps do
        for w in [ W8; W16; W32; W64 ] do
          let exp = mask w memWord
          yield { case (sprintf "a64 load %A [b%+d]" w disp) [ r3, baseFor 512 disp ] (fun m -> m.Emit(load w false r1 (Mem.at r3 disp))) [ r1, exp ] with Mem = [ 512, memWord ] }
          yield { case (sprintf "a64 store %A [b%+d]" w disp) [ r3, baseFor 512 disp; r1, 0x1122334455667788L ] (fun m -> m.Emit(store w (Mem.at r3 disp) r1)) []
                    with MemOut = [ 512, mask w 0x1122334455667788L ] }
          yield { case (sprintf "a64 storeImm %A [b%+d]" w disp) [ r3, baseFor 512 disp ] (fun m -> m.Emit(storeImm w (Mem.at r3 disp) 0x123456789AL)) []
                    with MemOut = [ 512, mask w 0x123456789AL ] }
          yield { case (sprintf "a64 aluMem Xor %A [b%+d]" w disp) [ r3, baseFor 512 disp ] (fun m -> m.Emit(aluMem Xor w (Mem.at r3 disp) (Imm 0x0F0F0F0F0F0F0F0FL))) []
                    with Mem = [ 512, memWord ]; MemOut = [ 512, (memWord &&& ~~~(mask w -1L)) ||| mask w (memWord ^^^ 0x0F0F0F0F0F0F0F0FL) ] }
        yield { case (sprintf "a64 fLoad Double [b%+d]" disp) [ r3, baseFor 512 disp ] (fun m -> m.Emit(fLoad Double FReg.F2 (Mem.at r3 disp))) []
                  with Mem = [ 512, dbits -3.25 ]; FOut = [ FReg.F2, FBits(Double, dbits -3.25) ] }
        yield { case (sprintf "a64 atomicRmw AAdd W32 [b%+d]" disp) [ r3, baseFor 512 disp; r2, 5L ] (fun m -> m.Emit(atomicRmw AAdd W32 r1 (Mem.at r3 disp) r2)) [ r1, mask W32 memWord ]
                  with Mem = [ 512, memWord ]; MemOut = [ 512, (memWord &&& ~~~0xFFFFFFFFL) ||| mask W32 (memWord + 5L) ] }
        yield { case (sprintf "a64 CCmpMem [b%+d]" disp) [ r3, baseFor 512 disp; r1, memWord ] (fun m -> m.Emit(setCond (CCmpMem(Eq, W64, r1, Mem.at r3 disp)) r0)) [ r0, 1L ]
                  with Mem = [ 512, memWord ] }
        yield case (sprintf "a64 lea [b%+d]" disp) [ r3, 1000000000L ] (fun m -> m.Emit(lea r1 (Mem.at r3 disp))) [ r1, 1000000000L + int64 disp ]
        for scale in [ 1; 2; 4; 8 ] do
          for ix in [ -3L; 5L ] do
            let d2 = disp % 4096
            yield { case (sprintf "a64 load W64 [b+i*%d%+d] i=%d" scale d2 ix) [ r3, baseFor 512 d2 - ix * int64 scale; r9, ix ]
                          (fun m -> m.Emit(load W64 false r9 (Mem.idx r3 r9 scale d2))) [ r9, memWord ] with Mem = [ 512, memWord ] }
            yield case (sprintf "a64 lea [b+i*%d%+d] i=%d" scale disp ix) [ r3, 1000000000L; r9, ix ] (fun m -> m.Emit(lea r3 (Mem.idx r3 r9 scale disp)))
                    [ r3, 1000000000L + ix * int64 scale + int64 disp ]
      // ---- SP arithmetic with large immediates / registers ----
      for d in [ 16L; 4096L; 0x12340L; 0x100000L ] do
        yield case (sprintf "a64 SP sub/add imm 0x%X" d) [] (fun m ->
                  m.Emit(mov W64 r0 Reg.SP)
                  m.Emit(alu Sub W64 Reg.SP Reg.SP (Imm d))
                  m.Emit(storeImm W64 (Mem.at Reg.SP 0) 7L)
                  m.Emit(mov W64 r1 Reg.SP)
                  m.Emit(alu Add W64 Reg.SP Reg.SP (Imm d))
                  m.Emit(alu Sub W64 r0 r0 (Rg r1))) [ r0, d ] |> fun c -> { c with Clob = [ r1 ] }
        yield case (sprintf "a64 SP sub/add reg 0x%X" d) [ r2, d ] (fun m ->
                  m.Emit(mov W64 r0 Reg.SP)
                  m.Emit(alu Sub W64 Reg.SP Reg.SP (Rg r2))
                  m.Emit(mov W64 r1 Reg.SP)
                  m.Emit(alu Add W64 Reg.SP Reg.SP (Rg r2))
                  m.Emit(alu Sub W64 r0 r0 (Rg r1))) [ r0, d ] |> fun c -> { c with Clob = [ r1 ] }
        yield case (sprintf "a64 adjustSp 0x%X + [SP+big]" d) [] (fun m ->
                  m.Emit(adjustSp (int -d))
                  m.Emit(storeImm W64 (Mem.at Reg.SP (int d - 8)) 0x55L)
                  m.Emit(load W64 false r0 (Mem.at Reg.SP (int d - 8)))
                  m.Emit(adjustSp (int d))) [ r0, 0x55L ]
      // ---- wide push / pop / pushOps (stp pairs, > 512 bytes) ----
      let pregs = [ Reg.R0; Reg.R1; Reg.R2; Reg.R3; Reg.R6; Reg.R8; Reg.R9; Reg.R10; Reg.R11; Reg.R12; Reg.R13 ]
      for n in [ 4; 7; 11 ] do
        let regs = pregs |> List.take n
        let ins = regs |> List.mapi (fun i r -> r, 1000L + int64 i)
        yield case (sprintf "a64 push/pop %d" n) ins (fun m ->
                  m.Emit(push regs)
                  for r in regs do m.Emit(movImm W64 r -1L)
                  m.Emit(load W64 false Reg.R15 (Mem.at Reg.SP 8))
                  m.Emit(pop regs)) [ Reg.R15, 1000L + int64 (n - 2) ]
      for n in [ 63; 64; 65; 70 ] do
        let opsv = [ for i in 0 .. n - 1 -> match i % 3 with 0 -> Imm 0L | 1 -> Rg r1 | _ -> Imm (0x1234_5678_0000L + int64 i) ]
        let v k = match k % 3 with 0 -> 0L | 1 -> 77L | _ -> 0x1234_5678_0000L + int64 k
        yield case (sprintf "a64 pushOps %d" n) [ r1, 77L ] (fun m ->
                  m.Emit(pushOps opsv)
                  m.Emit(load W64 false r0 (Mem.at Reg.SP 0))
                  m.Emit(load W64 false r2 (Mem.at Reg.SP (8 * (n - 1))))
                  m.Emit(load W64 false r9 (Mem.at Reg.SP (8 * (n - 3))))
                  m.Emit(adjustSp (Abi.pushSize n))) [ r0, v (n - 1); r2, v 0; r9, v 2 ]
      // ---- long branches beyond the short reach (b.cond ±1 MiB, cbz ±1 MiB) ----
      for (name, cond, a, taken) in [ "CCmp", CCmp(Eq, W64, r1, Imm 7L), 7L, true; "CCmp", CCmp(Eq, W64, r1, Imm 7L), 8L, false
                                      "CZero", CZero r1, 0L, true; "CZero", CZero r1, 1L, false ] do
        yield case (sprintf "a64 branch long over 2 MiB %s a=%d" name a) [ r1, a ] (fun m ->
                  let l = m.NewLabel()
                  m.Emit(movImm W64 r0 1L)
                  m.Branch(cond, l, true)
                  m.Emit(movImm W64 r0 0L)
                  let skip = m.NewLabel()
                  m.Jump(skip, true)
                  m.Emit(nops (2 <<< 20))
                  m.Bind skip
                  m.Bind l) [ r0, (if taken then 1L else 0L) ]
      // ---- narrow compare-exchange: only the low bits of `expected` take part ----
      for w in [ W8; W16; W32 ] do
        let word = 0x0F0F_1234_8765_F0F0L
        let expHigh = mask w word ||| 0x7700_0000_0000_0000L
        yield { case (sprintf "a64 compareExchange %A high bits of expected ignored" w) [ r3, scratchAddr; r1, expHigh; r2, 0x5AL ]
                      (fun m -> m.Emit(compareExchange w r0 (Mem.at r3 64) r1 r2)) [ r0, mask w word ]
                  with Mem = [ 64, word ]; MemOut = [ 64, (word &&& ~~~(mask w -1L)) ||| 0x5AL ] }
      // ---- divRem aliasing, MulHigh extremes ----
      for signed in [ true; false ] do
        for w in [ W32; W64 ] do
          for (a, b) in [ 100L, 7L; -100L, 7L; MAX, 3L; 0x80000001L, 0x10L ] do
            let q, r =
                match signed, w with
                | true, W64 -> a / b, a % b
                | false, W64 -> int64 (uint64 a / uint64 b), int64 (uint64 a % uint64 b)
                | true, _ -> mask W32 (int64 (int32 a / int32 b)), mask W32 (int64 (int32 a % int32 b))
                | false, _ -> int64 (uint32 a / uint32 b), int64 (uint32 a % uint32 b)
            yield case (sprintf "a64 divRem %b %A quot=b rem=a" signed w) [ r1, a; r2, b ] (fun m -> m.Emit(divRem signed w (ValueSome r2) (ValueSome r1) r1 r2)) [ r2, q; r1, r]
      // ---- copy / fill lengths around the 8-byte loop ----
      for n in [ 7; 8; 9; 15; 16; 17; 255 ] do
        yield { case (sprintf "a64 fillBytes %d" n) [ r1, scratchAddr + 1024L; r2, 0x1C3L; r3, int64 n ] (fun m -> m.Emit(fillBytes r1 r2 r3)) []
                  with Clob = [ r1; r3 ]; MemOut = [ (1024 + (n / 8) * 8, (if n % 8 = 0 then 0L else (1L <<< (8 * (n % 8))) - 1L) &&& 0xC3C3C3C3C3C3C3C3L) ] }
        yield { case (sprintf "a64 copyBytes %d" n) [ r1, scratchAddr + 2048L; r2, scratchAddr + 1024L; r3, int64 n ] (fun m -> m.Emit(copyBytes r1 r2 r3)) []
                  with Clob = [ r1; r2; r3 ]; Mem = [ (1024 + (n / 8) * 8, -1L) ]; MemOut = [ (2048 + (n / 8) * 8, (if n % 8 = 0 then 0L else (1L <<< (8 * (n % 8))) - 1L)) ] } ]
// --- end section: arm64 ---

// ---- multi-limb carry-chain & 128-bit SIMD ----
let private carryAndSimdCases =
    let r0, r1, r2, r3, r6, r7, r8, r9 = Reg.R0, Reg.R1, Reg.R2, Reg.R3, Reg.R6, Reg.R7, Reg.R8, Reg.R9
    let rotl32 (x: uint32) (n: int) =
        let c = n &&& 31
        if c = 0 then x else (x <<< c) ||| (x >>> (32 - c))
    let pack2 (lo: uint32) (hi: uint32) = int64 ((uint64 hi <<< 32) ||| uint64 lo)
    [ // 128-bit addition with carry propagation: (0xFFFFFFFFFFFFFFFF, 1) + (1, 2) = (0, 4), carry=0
      yield case "carry 128-bit add propagate" [ r0, -1L; r1, 1L; r2, 1L; r3, 2L ] (fun m ->
          m.Emit(addFlags W64 r6 r0 (Rg r2))
          m.Emit(adc W64 r7 r1 (Rg r3))
          m.Emit(carryToReg r8)) [ r6, 0L; r7, 4L; r8, 0L ]
      // 128-bit addition with carry-out: (-1, -1) + (1, 0) = (0, 0), carry=1
      yield case "carry 128-bit add overflow" [ r0, -1L; r1, -1L; r2, 1L; r3, 0L ] (fun m ->
          m.Emit(addFlags W64 r6 r0 (Rg r2))
          m.Emit(adc W64 r7 r1 (Rg r3))
          m.Emit(carryToReg r8)) [ r6, 0L; r7, 0L; r8, 1L ]
      // 128-bit addition with immediate and dst=b aliasing
      yield case "carry 128-bit add imm + alias" [ r0, -2L; r1, 5L; r2, 10L ] (fun m ->
          m.Emit(addFlags W64 r0 r0 (Imm 5L))
          m.Emit(adc W64 r2 r1 (Rg r2))
          m.Emit(carryToReg r8)) [ r0, 3L; r2, 16L; r8, 0L ]
      // 128-bit subtraction with borrow propagation: (0, 5) - (1, 2) = (-1, 2), borrow=0
      yield case "borrow 128-bit sub propagate" [ r0, 0L; r1, 5L; r2, 1L; r3, 2L ] (fun m ->
          m.Emit(subFlags W64 r6 r0 (Rg r2))
          m.Emit(sbb W64 r7 r1 (Rg r3))
          m.Emit(borrowToReg r8)) [ r6, -1L; r7, 2L; r8, 0L ]
      // 128-bit subtraction with borrow-out: (0, 0) - (1, 0) = (-1, -1), borrow=1
      yield case "borrow 128-bit sub underflow" [ r0, 0L; r1, 0L; r2, 1L; r3, 0L ] (fun m ->
          m.Emit(subFlags W64 r6 r0 (Rg r2))
          m.Emit(sbb W64 r7 r1 (Rg r3))
          m.Emit(borrowToReg r8)) [ r6, -1L; r7, -1L; r8, 1L ]
      // 128-bit subtraction with dst=b aliasing (non-commutative SBB!)
      yield case "borrow 128-bit sbb dst=b alias" [ r0, 0L; r1, 10L; r2, 1L; r3, 3L ] (fun m ->
          m.Emit(subFlags W64 r2 r0 (Rg r2))
          m.Emit(sbb W64 r3 r1 (Rg r3))
          m.Emit(borrowToReg r8)) [ r2, -1L; r3, 6L; r8, 0L ]
      // W32 carry chain
      yield case "carry W32 add + adc" [ r0, 0xFFFFFFFFL; r1, 10L; r2, 1L; r3, 20L ] (fun m ->
          m.Emit(addFlags W32 r6 r0 (Rg r2))
          m.Emit(adc W32 r7 r1 (Rg r3))
          m.Emit(carryToReg r8)) [ r6, 0L; r7, 31L; r8, 0L ]
      // 128-bit SIMD: VLoad, VStore, VXor, VAnd, VOr, VAdd32, VAdd64, VSub32, VSub64
      let aLo = pack2 0x11223344u 0x55667788u
      let aHi = pack2 0x99AABBCCu 0xDDEEFF00u
      let bLo = pack2 0x01020304u 0xF0000001u
      let bHi = pack2 0x00000001u 0x11111111u
      yield { case "simd vLoad/vXor/vStore" [ r3, scratchAddr ] (fun m ->
                  m.Emit(vLoad VReg.V0 (Mem.at r3 0))
                  m.Emit(vLoad VReg.V1 (Mem.at r3 16))
                  m.Emit(vXor VReg.V2 VReg.V0 VReg.V1)
                  m.Emit(vStore (Mem.at r3 32) VReg.V2)) []
              with Mem = [ 0, aLo; 8, aHi; 16, bLo; 24, bHi ]
                   FOut = [ FReg.F0, FBits(Double, aLo); FReg.F1, FBits(Double, bLo); FReg.F2, FBits(Double, aLo ^^^ bLo) ]
                   MemOut = [ 32, aLo ^^^ bLo; 40, aHi ^^^ bHi ] }
      yield { case "simd vAnd/vOr" [ r3, scratchAddr ] (fun m ->
                  m.Emit(vLoad VReg.V0 (Mem.at r3 0))
                  m.Emit(vLoad VReg.V1 (Mem.at r3 16))
                  m.Emit(vAnd VReg.V2 VReg.V0 VReg.V1)
                  m.Emit(vOr VReg.V3 VReg.V0 VReg.V1)
                  m.Emit(vStore (Mem.at r3 32) VReg.V2)
                  m.Emit(vStore (Mem.at r3 48) VReg.V3)) []
              with Mem = [ 0, aLo; 8, aHi; 16, bLo; 24, bHi ]
                   FOut = [ FReg.F0, FBits(Double, aLo); FReg.F1, FBits(Double, bLo)
                            FReg.F2, FBits(Double, aLo &&& bLo); FReg.F3, FBits(Double, aLo ||| bLo) ]
                   MemOut = [ 32, aLo &&& bLo; 40, aHi &&& bHi; 48, aLo ||| bLo; 56, aHi ||| bHi ] }
      let add32Lo = pack2 (0x11223344u + 0x01020304u) (0x55667788u + 0xF0000001u)
      let add32Hi = pack2 (0x99AABBCCu + 0x00000001u) (0xDDEEFF00u + 0x11111111u)
      yield { case "simd vAdd32/vAdd64" [ r3, scratchAddr ] (fun m ->
                  m.Emit(vLoad VReg.V0 (Mem.at r3 0))
                  m.Emit(vLoad VReg.V1 (Mem.at r3 16))
                  m.Emit(vAdd32 VReg.V2 VReg.V0 VReg.V1)
                  m.Emit(vAdd64 VReg.V3 VReg.V0 VReg.V1)
                  m.Emit(vStore (Mem.at r3 32) VReg.V2)
                  m.Emit(vStore (Mem.at r3 48) VReg.V3)) []
              with Mem = [ 0, aLo; 8, aHi; 16, bLo; 24, bHi ]
                   FOut = [ FReg.F0, FBits(Double, aLo); FReg.F1, FBits(Double, bLo)
                            FReg.F2, FBits(Double, add32Lo); FReg.F3, FBits(Double, aLo + bLo) ]
                   MemOut = [ 32, add32Lo; 40, add32Hi; 48, aLo + bLo; 56, aHi + bHi ] }
      let sub32Lo = pack2 (0x11223344u - 0x01020304u) (0x55667788u - 0xF0000001u)
      let sub32Hi = pack2 (0x99AABBCCu - 0x00000001u) (0xDDEEFF00u - 0x11111111u)
      yield { case "simd vSub32/vSub64 dst=b alias" [ r3, scratchAddr ] (fun m ->
                  m.Emit(vLoad VReg.V0 (Mem.at r3 0))
                  m.Emit(vLoad VReg.V1 (Mem.at r3 16))
                  m.Emit(vSub32 VReg.V1 VReg.V0 VReg.V1)
                  m.Emit(vStore (Mem.at r3 32) VReg.V1)
                  m.Emit(vLoad VReg.V1 (Mem.at r3 16))
                  m.Emit(vSub64 VReg.V1 VReg.V0 VReg.V1)
                  m.Emit(vStore (Mem.at r3 48) VReg.V1)) []
              with Mem = [ 0, aLo; 8, aHi; 16, bLo; 24, bHi ]
                   FOut = [ FReg.F0, FBits(Double, aLo); FReg.F1, FBits(Double, aLo - bLo) ]
                   MemOut = [ 32, sub32Lo; 40, sub32Hi; 48, aLo - bLo; 56, aHi - bHi ] }
      // VShl / VShr / VRotl32 (including dst = src and dst <> src!)
      let shl32Lo = pack2 (0x11223344u <<< 7) (0x55667788u <<< 7)
      let shl32Hi = pack2 (0x99AABBCCu <<< 7) (0xDDEEFF00u <<< 7)
      let shr32Lo = pack2 (0x11223344u >>> 5) (0x55667788u >>> 5)
      let shr32Hi = pack2 (0x99AABBCCu >>> 5) (0xDDEEFF00u >>> 5)
      let rot7Lo = pack2 (rotl32 0x11223344u 7) (rotl32 0x55667788u 7)
      let rot7Hi = pack2 (rotl32 0x99AABBCCu 7) (rotl32 0xDDEEFF00u 7)
      let rot16Lo = pack2 (rotl32 0x11223344u 16) (rotl32 0x55667788u 16)
      let rot16Hi = pack2 (rotl32 0x99AABBCCu 16) (rotl32 0xDDEEFF00u 16)
      yield { case "simd vShl/vShr/vRotl32" [ r3, scratchAddr ] (fun m ->
                  m.Emit(vLoad VReg.V0 (Mem.at r3 0))
                  m.Emit(vShl V32x4 VReg.V1 VReg.V0 7)
                  m.Emit(vShr V32x4 VReg.V2 VReg.V0 5)
                  m.Emit(vRotl32 VReg.V3 VReg.V0 7)
                  m.Emit(vRotl32 VReg.V0 VReg.V0 16)
                  m.Emit(vStore (Mem.at r3 16) VReg.V1)
                  m.Emit(vStore (Mem.at r3 32) VReg.V2)
                  m.Emit(vStore (Mem.at r3 48) VReg.V3)
                  m.Emit(vStore (Mem.at r3 64) VReg.V0)) []
              with Mem = [ 0, aLo; 8, aHi ]
                   FOut = [ FReg.F0, FBits(Double, rot16Lo); FReg.F1, FBits(Double, shl32Lo)
                            FReg.F2, FBits(Double, shr32Lo); FReg.F3, FBits(Double, rot7Lo) ]
                   MemOut = [ 16, shl32Lo; 24, shl32Hi; 32, shr32Lo; 40, shr32Hi
                              48, rot7Lo; 56, rot7Hi; 64, rot16Lo; 72, rot16Hi ] }
      // VShl / VShr 64-bit lanes and zeroing on count >= laneBits
      yield { case "simd vShl/vShr V64x2 + oversize" [ r3, scratchAddr ] (fun m ->
                  m.Emit(vLoad VReg.V0 (Mem.at r3 0))
                  m.Emit(vShl V64x2 VReg.V1 VReg.V0 13)
                  m.Emit(vShr V64x2 VReg.V2 VReg.V0 13)
                  m.Emit(vShl V32x4 VReg.V3 VReg.V0 32)
                  m.Emit(vStore (Mem.at r3 16) VReg.V1)
                  m.Emit(vStore (Mem.at r3 32) VReg.V2)
                  m.Emit(vStore (Mem.at r3 48) VReg.V3)) []
              with Mem = [ 0, aLo; 8, aHi ]
                   FOut = [ FReg.F0, FBits(Double, aLo)
                            FReg.F1, FBits(Double, int64 (uint64 aLo <<< 13))
                            FReg.F2, FBits(Double, int64 (uint64 aLo >>> 13))
                            FReg.F3, FBits(Double, 0L) ]
                   MemOut = [ 16, int64 (uint64 aLo <<< 13); 24, int64 (uint64 aHi <<< 13)
                              32, int64 (uint64 aLo >>> 13); 40, int64 (uint64 aHi >>> 13)
                              48, 0L; 56, 0L ] } ]

let groups () =
    [ "mov/movImm/extend", movCases
      "alu", aluCases
      "unary", unaryCases
      "memory", memCases
      "mulHigh/divRem", mulDivCases
      "conditions", condCases
      "float conditions", floatCondCases
      "float", floatCases
      "atomics", atomicCases
      "stack/frames", stackCases
      "calls/branches", callCases
      "copy/fill/counter", blockCases
      "carry/simd", carryAndSimdCases
      "arm64 section", arm64Cases ]

let runAll () =
    printfn "Masm semantic tests (%s on %A):" (Masm.name ()) Target.current
    let mutable failures = 0
    let mutable total = 0
    for (name, cases) in groups () do
        let mutable bad = 0
        for c in cases do
            total <- total + 1
            let errs =
                try runCase c
                with ex -> [ sprintf "exception: %s" ex.Message ]
            if not errs.IsEmpty then
                bad <- bad + 1
                if bad <= 20 then printfn "    FAIL %s: %s" c.Name (String.Join("; ", errs))
        if bad = 0 then printfn "  PASS: masm %s (%d cases)" name cases.Length
        else printfn "  FAIL: masm %s (%d of %d cases failed)" name bad cases.Length
        failures <- failures + bad
    for (name, ok) in siteChecks () do
        total <- total + 1
        if ok then printfn "  PASS: masm %s" name
        else
            failures <- failures + 1
            printfn "  FAIL: masm %s" name
    printfn "  Masm tests: %d cases, %d failed" total failures
    failures
