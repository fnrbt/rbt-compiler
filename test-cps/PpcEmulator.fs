/// Pure-F# Big-Endian PowerPC ISA Emulator (PPC64-BE 970/Cell PPE & PPC32-BE 7447A G4)
/// plus a freestanding multi-module `.rbo` Big-Endian flat image linker.
///
/// In `Ppc32` mode, every GPR is strictly masked to 32 bits and ANY 64-bit-only
/// PowerPC instruction immediately throws an illegal-instruction fault, proving
/// that `Target.Ppc32BE` emits 100% pure 32-bit PowerPC 7447A ISA.
module TestCps.PpcEmulator

open System
open System.Collections.Generic
open Js.Asm
open Js.Asm.AotObject

type PpcMode =
    | Ppc64
    | Ppc32

type TrapException(pc: uint64, code: int) =
    inherit Exception(sprintf "PowerPC trap 0x%X at PC=0x%X" code pc)
    member _.Pc = pc
    member _.Code = code

type PpcCpu(mode: PpcMode, memSize: int) =
    let mem = Array.zeroCreate<byte> memSize
    let gpr = Array.zeroCreate<uint64> 32
    let fpr = Array.zeroCreate<uint64> 32 // stored as raw IEEE-754 / integer-in-FPR 64-bit patterns!
    let is64 = (mode = Ppc64)
    let maskGpr (v: uint64) = if is64 then v else v &&& 0xFFFFFFFFUL

    let mutable pc = 0UL
    let mutable lr = 0UL
    let mutable ctr = 0UL
    let mutable cr = 0u
    let mutable xer = 0u
    let mutable tb = 1000UL
    let mutable reserved = false
    let mutable reservedAddr = 0UL
    let mutable steps = 0L
    let mutable halted = false
    let mutable trapCode : int option = None
    let mutable syscallCount = 0
    let tracePc = Array.zeroCreate<uint64> 16
    let traceInsn = Array.zeroCreate<uint32> 16
    let mutable traceIdx = 0

    let dumpTrace () =
        let sb = Text.StringBuilder()
        sb.Append(sprintf " [steps=%d LR=0x%X CTR=0x%X SP=0x%X FP=0x%X CR=0x%08X r3=0x%X r9=0x%X r14=0x%X r15=0x%X r17=0x%X | last PCs:"
            steps lr ctr gpr.[1] gpr.[31] cr gpr.[3] gpr.[9] gpr.[14] gpr.[15] gpr.[17]) |> ignore
        for k = 0 to 15 do
            let j = (traceIdx + k) &&& 15
            if tracePc.[j] <> 0UL then
                sb.Append(sprintf " 0x%X(0x%08X)" tracePc.[j] traceInsn.[j]) |> ignore
        sb.Append("]") |> ignore
        sb.ToString()

    let checkAddr (addr: uint64) (len: int) =
        if addr > uint64 memSize || int addr + len > memSize then
            failwithf "PPC mem fault at PC=0x%X: access [0x%X..+0x%X) out of bounds (memSize=0x%X)" pc addr len memSize

    let readU8 (addr: uint64) : byte =
        checkAddr addr 1
        mem.[int addr]

    let writeU8 (addr: uint64) (v: byte) =
        checkAddr addr 1
        mem.[int addr] <- v

    let readU16BE (addr: uint64) : uint16 =
        checkAddr addr 2
        let i = int addr
        (uint16 mem.[i] <<< 8) ||| uint16 mem.[i + 1]

    let writeU16BE (addr: uint64) (v: uint16) =
        checkAddr addr 2
        let i = int addr
        mem.[i] <- byte (v >>> 8)
        mem.[i + 1] <- byte v

    let readU32BE (addr: uint64) : uint32 =
        checkAddr addr 4
        let i = int addr
        (uint32 mem.[i] <<< 24)
        ||| (uint32 mem.[i + 1] <<< 16)
        ||| (uint32 mem.[i + 2] <<< 8)
        ||| uint32 mem.[i + 3]

    let writeU32BE (addr: uint64) (v: uint32) =
        checkAddr addr 4
        let i = int addr
        mem.[i] <- byte (v >>> 24)
        mem.[i + 1] <- byte (v >>> 16)
        mem.[i + 2] <- byte (v >>> 8)
        mem.[i + 3] <- byte v

    let readU64BE (addr: uint64) : uint64 =
        checkAddr addr 8
        let i = int addr
        (uint64 mem.[i] <<< 56)
        ||| (uint64 mem.[i + 1] <<< 48)
        ||| (uint64 mem.[i + 2] <<< 40)
        ||| (uint64 mem.[i + 3] <<< 32)
        ||| (uint64 mem.[i + 4] <<< 24)
        ||| (uint64 mem.[i + 5] <<< 16)
        ||| (uint64 mem.[i + 6] <<< 8)
        ||| uint64 mem.[i + 7]

    let writeU64BE (addr: uint64) (v: uint64) =
        checkAddr addr 8
        let i = int addr
        mem.[i] <- byte (v >>> 56)
        mem.[i + 1] <- byte (v >>> 48)
        mem.[i + 2] <- byte (v >>> 40)
        mem.[i + 3] <- byte (v >>> 32)
        mem.[i + 4] <- byte (v >>> 24)
        mem.[i + 5] <- byte (v >>> 16)
        mem.[i + 6] <- byte (v >>> 8)
        mem.[i + 7] <- byte v

    let readU16LE (addr: uint64) : uint16 =
        checkAddr addr 2
        let i = int addr
        uint16 mem.[i] ||| (uint16 mem.[i + 1] <<< 8)

    let writeU16LE (addr: uint64) (v: uint16) =
        checkAddr addr 2
        let i = int addr
        mem.[i] <- byte v
        mem.[i + 1] <- byte (v >>> 8)

    let readU32LE (addr: uint64) : uint32 =
        checkAddr addr 4
        let i = int addr
        uint32 mem.[i]
        ||| (uint32 mem.[i + 1] <<< 8)
        ||| (uint32 mem.[i + 2] <<< 16)
        ||| (uint32 mem.[i + 3] <<< 24)

    let writeU32LE (addr: uint64) (v: uint32) =
        checkAddr addr 4
        let i = int addr
        mem.[i] <- byte v
        mem.[i + 1] <- byte (v >>> 8)
        mem.[i + 2] <- byte (v >>> 16)
        mem.[i + 3] <- byte (v >>> 24)

    let setGpr (r: int) (v: uint64) = gpr.[r] <- maskGpr v
    let getRaOrZero (ra: int) = if ra = 0 then 0UL else gpr.[ra]
    let getFprDouble (r: int) = BitConverter.Int64BitsToDouble(int64 fpr.[r])
    let setFprDouble (r: int) (d: float) = fpr.[r] <- uint64 (BitConverter.DoubleToInt64Bits d)

    let getCa () : uint64 = if (xer &&& 0x20000000u) <> 0u then 1UL else 0UL
    let setCa (c: bool) =
        if c then xer <- xer ||| 0x20000000u
        else xer <- xer &&& ~~~0x20000000u

    let setCrField (bf: int) (bits4: uint32) =
        let shift = (7 - bf) * 4
        cr <- (cr &&& ~~~(0xFu <<< shift)) ||| ((bits4 &&& 0xFu) <<< shift)

    let getCrBit (bi: int) : bool =
        ((cr >>> (31 - bi)) &&& 1u) <> 0u

    let setCrBit (bi: int) (v: bool) =
        let mask = 1u <<< (31 - bi)
        if v then cr <- cr ||| mask else cr <- cr &&& ~~~mask

    let setCr0Signed (v: uint64) =
        let so = if (xer &&& 0x80000000u) <> 0u then 1u else 0u
        let c =
            if is64 then
                let s = int64 v
                if s < 0L then 8u elif s > 0L then 4u else 2u
            else
                let s = int32 (uint32 v)
                if s < 0 then 8u elif s > 0 then 4u else 2u
        setCrField 0 (c ||| so)

    let setCmpSigned (bf: int) (l64: bool) (a: uint64) (b: uint64) =
        let so = if (xer &&& 0x80000000u) <> 0u then 1u else 0u
        let c =
            if l64 then
                let sa, sb = int64 a, int64 b
                if sa < sb then 8u elif sa > sb then 4u else 2u
            else
                let sa, sb = int32 (uint32 a), int32 (uint32 b)
                if sa < sb then 8u elif sa > sb then 4u else 2u
        setCrField bf (c ||| so)

    let setCmpUnsigned (bf: int) (l64: bool) (a: uint64) (b: uint64) =
        let so = if (xer &&& 0x80000000u) <> 0u then 1u else 0u
        let c =
            if l64 then
                if a < b then 8u elif a > b then 4u else 2u
            else
                let ua, ub = uint32 a, uint32 b
                if ua < ub then 8u elif ua > ub then 4u else 2u
        setCrField bf (c ||| so)

    let require64 (name: string) =
        if not is64 then
            failwithf "PPC32 illegal 64-bit instruction '%s' at PC=0x%X" name pc

    let mask32 (mb: int) (me: int) : uint32 =
        let m1 = 0xFFFFFFFFu >>> mb
        let m2 = 0xFFFFFFFFu <<< (31 - me)
        if mb <= me then m1 &&& m2 else m1 ||| m2

    let rotl32 (v: uint32) (sh: int) : uint32 =
        let s = sh &&& 31
        if s = 0 then v else (v <<< s) ||| (v >>> (32 - s))

    let rotl64 (v: uint64) (sh: int) : uint64 =
        let s = sh &&& 63
        if s = 0 then v else (v <<< s) ||| (v >>> (64 - s))

    let clz32 (v: uint32) : uint64 =
        let mutable n = 0
        let mutable x = v
        if x = 0u then 32UL
        else
            while (x &&& 0x80000000u) = 0u do
                n <- n + 1
                x <- x <<< 1
            uint64 n

    let clz64 (v: uint64) : uint64 =
        let mutable n = 0
        let mutable x = v
        if x = 0UL then 64UL
        else
            while (x &&& 0x8000000000000000UL) = 0UL do
                n <- n + 1
                x <- x <<< 1
            uint64 n

    let mulHighU64 (a: uint64) (b: uint64) : uint64 =
        let aLo = a &&& 0xFFFFFFFFUL
        let aHi = a >>> 32
        let bLo = b &&& 0xFFFFFFFFUL
        let bHi = b >>> 32
        let p0 = aLo * bLo
        let p1 = aLo * bHi
        let p2 = aHi * bLo
        let p3 = aHi * bHi
        let mid = (p0 >>> 32) + (p1 &&& 0xFFFFFFFFUL) + (p2 &&& 0xFFFFFFFFUL)
        p3 + (p1 >>> 32) + (p2 >>> 32) + (mid >>> 32)

    let mulHighS64 (a: uint64) (b: uint64) : uint64 =
        let mutable hi = mulHighU64 a b
        if (int64 a) < 0L then hi <- hi - b
        if (int64 b) < 0L then hi <- hi - a
        hi

    member _.Mode = mode
    member _.Mem = mem
    member _.Gpr = gpr
    member _.Fpr = fpr
    member _.Pc with get() = pc and set(v) = pc <- maskGpr v
    member _.Lr with get() = lr and set(v) = lr <- maskGpr v
    member _.Ctr with get() = ctr and set(v) = ctr <- maskGpr v
    member _.Cr with get() = cr and set(v) = cr <- v
    member _.Xer with get() = xer and set(v) = xer <- v
    member _.Steps = steps
    member _.Halted = halted
    member _.TrapCode = trapCode
    member _.SyscallCount = syscallCount

    member _.ReadU8(a) = readU8 a
    member _.WriteU8(a, v) = writeU8 a v
    member _.ReadU16BE(a) = readU16BE a
    member _.WriteU16BE(a, v) = writeU16BE a v
    member _.ReadU32BE(a) = readU32BE a
    member _.WriteU32BE(a, v) = writeU32BE a v
    member _.ReadU64BE(a) = readU64BE a
    member _.WriteU64BE(a, v) = writeU64BE a v

    member _.LoadBytes(addr: uint64, bytes: byte[]) =
        checkAddr addr bytes.Length
        Array.blit bytes 0 mem (int addr) bytes.Length

    /// Execute one 32-bit Big-Endian PowerPC instruction.
    member _.Step() : unit =
        let instr = readU32BE pc
        tracePc.[traceIdx] <- pc
        traceInsn.[traceIdx] <- instr
        traceIdx <- (traceIdx + 1) &&& 15
        let op = int (instr >>> 26)
        let rd = int ((instr >>> 21) &&& 31u)
        let ra = int ((instr >>> 16) &&& 31u)
        let rb = int ((instr >>> 11) &&& 31u)
        let rc = (instr &&& 1u) <> 0u
        let simm = int64 (int16 (instr &&& 0xFFFFu))
        let uimm = uint64 (instr &&& 0xFFFFu)
        let mutable nextPc = maskGpr (pc + 4UL)
        steps <- steps + 1L
        tb <- tb + 1UL

        let evalBoBi (bo: int) (bi: int) : bool =
            let ctrOk =
                if (bo &&& 4) <> 0 then true
                else
                    ctr <- maskGpr (ctr - 1UL)
                    if (bo &&& 2) <> 0 then ctr = 0UL else ctr <> 0UL
            let condOk =
                if (bo &&& 16) <> 0 then true
                else
                    let bit = getCrBit bi
                    if (bo &&& 8) <> 0 then bit else not bit
            ctrOk && condOk

        match op with
        | 3 -> // twi to, ra, simm
            let toBits = rd
            let a = int32 (uint32 gpr.[ra])
            let b = int32 simm
            let ua = uint32 a
            let ub = uint32 b
            let trig =
                (((toBits &&& 16) <> 0) && a < b)
                || (((toBits &&& 8) <> 0) && a > b)
                || (((toBits &&& 4) <> 0) && a = b)
                || (((toBits &&& 2) <> 0) && ua < ub)
                || (((toBits &&& 1) <> 0) && ua > ub)
            if trig then
                trapCode <- Some (int (instr &&& 0xFFFFu))
                halted <- true
                raise (TrapException(pc, int (instr &&& 0xFFFFu)))
        | 7 -> // mulli
            setGpr rd (uint64 (int64 gpr.[ra] * simm))
        | 8 -> // subfic rd, ra, simm  (rd = simm - ra, sets CA)
            let a = gpr.[ra]
            let b = maskGpr (uint64 simm)
            if is64 then
                let res = b - a
                setGpr rd res
                setCa (b >= a)
            else
                let ua, ub = uint32 a, uint32 b
                let res = uint64 (ub - ua)
                setGpr rd res
                setCa (ub >= ua)
        | 10 -> // cmplwi / cmpldi
            let bf = rd >>> 2
            let lBit = (rd &&& 1) <> 0
            if lBit then require64 "cmpldi"
            setCmpUnsigned bf lBit gpr.[ra] uimm
        | 11 -> // cmpwi / cmpdi
            let bf = rd >>> 2
            let lBit = (rd &&& 1) <> 0
            if lBit then require64 "cmpdi"
            setCmpSigned bf lBit gpr.[ra] (uint64 simm)
        | 12 | 13 -> // addic / addic.
            let a = gpr.[ra]
            let b = maskGpr (uint64 simm)
            if is64 then
                let res = a + b
                setGpr rd res
                setCa (res < a)
            else
                let sum = uint64 (uint32 a) + uint64 (uint32 b)
                setGpr rd sum
                setCa ((sum >>> 32) <> 0UL)
            if op = 13 then setCr0Signed gpr.[rd]
        | 14 -> // addi / li
            setGpr rd (getRaOrZero ra + uint64 simm)
        | 15 -> // addis / lis
            setGpr rd (getRaOrZero ra + uint64 (simm <<< 16))
        | 16 -> // bc / bcl / bca / bcla
            let aa = (instr &&& 2u) <> 0u
            let lk = rc
            let bd = int64 (int16 (instr &&& 0xFFFCu))
            if lk then lr <- nextPc
            if evalBoBi rd ra then
                nextPc <- maskGpr (if aa then uint64 bd else pc + uint64 bd)
        | 17 -> // sc
            syscallCount <- syscallCount + 1
        | 18 -> // b / bl / ba / bla
            let aa = (instr &&& 2u) <> 0u
            let lk = rc
            let liRaw = int32 (instr &&& 0x03FFFFFCu)
            let disp = int64 ((liRaw <<< 6) >>> 6)
            if lk then lr <- nextPc
            nextPc <- maskGpr (if aa then uint64 disp else pc + uint64 disp)
        | 19 -> // XL-form (bclr, bcctr, cr*, isync)
            let xo = int ((instr >>> 1) &&& 0x3FFu)
            match xo with
            | 16 -> // bclr / bclrl
                let target = lr &&& ~~~3UL
                if rc then lr <- nextPc
                if evalBoBi rd ra then nextPc <- maskGpr target
            | 528 -> // bcctr / bcctrl
                let target = ctr &&& ~~~3UL
                if rc then lr <- nextPc
                if evalBoBi rd ra then nextPc <- maskGpr target
            | 150 -> () // isync
            | 33 -> setCrBit rd (not (getCrBit ra || getCrBit rb))       // crnor
            | 129 -> setCrBit rd (getCrBit ra && not (getCrBit rb))      // crandc
            | 193 -> setCrBit rd (getCrBit ra <> getCrBit rb)            // crxor
            | 225 -> setCrBit rd (not (getCrBit ra && getCrBit rb))      // crnand
            | 257 -> setCrBit rd (getCrBit ra && getCrBit rb)            // crand
            | 289 -> setCrBit rd (getCrBit ra = getCrBit rb)             // creqv
            | 417 -> setCrBit rd (getCrBit ra || not (getCrBit rb))      // crorc
            | 449 -> setCrBit rd (getCrBit ra || getCrBit rb)            // cror
            | _ -> failwithf "PPC unknown XL-form xo=%d (0x%08X) at PC=0x%X" xo instr pc
        | 20 -> // rlwimi ra, rs, sh, mb, me
            let sh = rb
            let mb = int ((instr >>> 6) &&& 31u)
            let me = int ((instr >>> 1) &&& 31u)
            let r = rotl32 (uint32 gpr.[rd]) sh
            let m = mask32 mb me
            let res = (r &&& m) ||| (uint32 gpr.[ra] &&& ~~~m)
            setGpr ra (uint64 res)
            if rc then setCr0Signed gpr.[ra]
        | 21 -> // rlwinm ra, rs, sh, mb, me
            let sh = rb
            let mb = int ((instr >>> 6) &&& 31u)
            let me = int ((instr >>> 1) &&& 31u)
            let r = rotl32 (uint32 gpr.[rd]) sh
            let m = mask32 mb me
            setGpr ra (uint64 (r &&& m))
            if rc then setCr0Signed gpr.[ra]
        | 23 -> // rlwnm ra, rs, rb, mb, me
            let sh = int (gpr.[rb] &&& 31UL)
            let mb = int ((instr >>> 6) &&& 31u)
            let me = int ((instr >>> 1) &&& 31u)
            let r = rotl32 (uint32 gpr.[rd]) sh
            let m = mask32 mb me
            setGpr ra (uint64 (r &&& m))
            if rc then setCr0Signed gpr.[ra]
        | 24 -> // ori ra, rs, uimm
            setGpr ra (gpr.[rd] ||| uimm)
        | 25 -> // oris ra, rs, uimm
            setGpr ra (gpr.[rd] ||| (uimm <<< 16))
        | 26 -> // xori ra, rs, uimm
            setGpr ra (gpr.[rd] ^^^ uimm)
        | 27 -> // xoris ra, rs, uimm
            setGpr ra (gpr.[rd] ^^^ (uimm <<< 16))
        | 28 -> // andi. ra, rs, uimm
            setGpr ra (gpr.[rd] &&& uimm)
            setCr0Signed gpr.[ra]
        | 29 -> // andis. ra, rs, uimm
            setGpr ra (gpr.[rd] &&& (uimm <<< 16))
            setCr0Signed gpr.[ra]
        | 30 -> // MD / MDS-form (64-bit rotates!)
            require64 "rld*"
            let m = int (((instr >>> 6) &&& 31u) ||| (((instr >>> 5) &&& 1u) <<< 5))
            let bit4 = (instr >>> 4) &&& 1u
            if bit4 = 0u then
                // MD-form
                let xo = int ((instr >>> 2) &&& 7u)
                let sh = rb ||| (int ((instr >>> 1) &&& 1u) <<< 5)
                let r = rotl64 gpr.[rd] sh
                match xo with
                | 0 -> // rldicl (mask m..63)
                    let mask = UInt64.MaxValue >>> m
                    setGpr ra (r &&& mask)
                | 1 -> // rldicr (mask 0..m)
                    let mask = UInt64.MaxValue <<< (63 - m)
                    setGpr ra (r &&& mask)
                | 2 -> // rldic (mask m .. 63-sh)
                    let me = 63 - sh
                    let mask = (UInt64.MaxValue >>> m) &&& (UInt64.MaxValue <<< (63 - me))
                    setGpr ra (r &&& mask)
                | 3 -> // rldimi (insert mask m .. 63-sh)
                    let me = 63 - sh
                    let mask = (UInt64.MaxValue >>> m) &&& (UInt64.MaxValue <<< (63 - me))
                    setGpr ra ((r &&& mask) ||| (gpr.[ra] &&& ~~~mask))
                | _ -> failwithf "PPC unknown MD xo=%d (0x%08X) at PC=0x%X" xo instr pc
            else
                // MDS-form
                let xo = int ((instr >>> 1) &&& 0xFu)
                let sh = int (gpr.[rb] &&& 63UL)
                let r = rotl64 gpr.[rd] sh
                match xo with
                | 8 -> // rldcl
                    let mask = UInt64.MaxValue >>> m
                    setGpr ra (r &&& mask)
                | 9 -> // rldcr
                    let mask = UInt64.MaxValue <<< (63 - m)
                    setGpr ra (r &&& mask)
                | _ -> failwithf "PPC unknown MDS xo=%d (0x%08X) at PC=0x%X" xo instr pc
            if rc then setCr0Signed gpr.[ra]
        | 31 -> // X / XO-form
            let xo10 = int ((instr >>> 1) &&& 0x3FFu)
            let xo9 = xo10 &&& 0x1FF
            let handled =
                match xo10 with
                | 0 -> // cmpw / cmpd
                    let bf = rd >>> 2
                    let lBit = (rd &&& 1) <> 0
                    if lBit then require64 "cmpd"
                    setCmpSigned bf lBit gpr.[ra] gpr.[rb]
                    true
                | 4 -> // tw
                    let toBits = rd
                    let a = int32 (uint32 gpr.[ra])
                    let b = int32 (uint32 gpr.[rb])
                    let ua, ub = uint32 a, uint32 b
                    let trig =
                        (((toBits &&& 16) <> 0) && a < b)
                        || (((toBits &&& 8) <> 0) && a > b)
                        || (((toBits &&& 4) <> 0) && a = b)
                        || (((toBits &&& 2) <> 0) && ua < ub)
                        || (((toBits &&& 1) <> 0) && ua > ub)
                    if trig then
                        trapCode <- Some 0
                        halted <- true
                        raise (TrapException(pc, 0))
                    true
                | 19 -> // mfcr
                    setGpr rd (uint64 cr)
                    true
                | 20 -> // lwarx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    reserved <- true
                    reservedAddr <- ea
                    setGpr rd (uint64 (readU32BE ea))
                    true
                | 21 -> // ldx
                    require64 "ldx"
                    let ea = getRaOrZero ra + gpr.[rb]
                    setGpr rd (readU64BE ea)
                    true
                | 23 -> // lwzx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    setGpr rd (uint64 (readU32BE ea))
                    true
                | 24 -> // slw
                    let sh = int (gpr.[rb] &&& 63UL)
                    let v = if sh >= 32 then 0u else (uint32 gpr.[rd]) <<< sh
                    setGpr ra (uint64 v)
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 26 -> // cntlzw
                    setGpr ra (clz32 (uint32 gpr.[rd]))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 27 -> // sld
                    require64 "sld"
                    let sh = int (gpr.[rb] &&& 127UL)
                    let v = if sh >= 64 then 0UL else gpr.[rd] <<< sh
                    setGpr ra v
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 28 -> // and
                    setGpr ra (gpr.[rd] &&& gpr.[rb])
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 32 -> // cmplw / cmpld
                    let bf = rd >>> 2
                    let lBit = (rd &&& 1) <> 0
                    if lBit then require64 "cmpld"
                    setCmpUnsigned bf lBit gpr.[ra] gpr.[rb]
                    true
                | 58 -> // cntlzd
                    require64 "cntlzd"
                    setGpr ra (clz64 gpr.[rd])
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 60 -> // andc
                    setGpr ra (gpr.[rd] &&& ~~~gpr.[rb])
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 84 -> // ldarx
                    require64 "ldarx"
                    let ea = getRaOrZero ra + gpr.[rb]
                    reserved <- true
                    reservedAddr <- ea
                    setGpr rd (readU64BE ea)
                    true
                | 87 -> // lbzx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    setGpr rd (uint64 (readU8 ea))
                    true
                | 124 -> // nor
                    setGpr ra (~~~(gpr.[rd] ||| gpr.[rb]))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 144 -> // mtcrf
                    let fxm = int ((instr >>> 12) &&& 0xFFu)
                    let src = uint32 gpr.[rd]
                    for i = 0 to 7 do
                        if ((fxm >>> (7 - i)) &&& 1) <> 0 then
                            let shift = (7 - i) * 4
                            setCrField i ((src >>> shift) &&& 0xFu)
                    true
                | 149 -> // stdx
                    require64 "stdx"
                    let ea = getRaOrZero ra + gpr.[rb]
                    writeU64BE ea gpr.[rd]
                    true
                | 150 -> // stwcx.
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    let so = if (xer &&& 0x80000000u) <> 0u then 1u else 0u
                    if reserved && reservedAddr = ea then
                        writeU32BE ea (uint32 gpr.[rd])
                        setCrField 0 (2u ||| so) // EQ = 1 (success!)
                    else
                        setCrField 0 so          // EQ = 0 (failed)
                    reserved <- false
                    true
                | 151 -> // stwx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    writeU32BE ea (uint32 gpr.[rd])
                    true
                | 214 -> // stdcx.
                    require64 "stdcx."
                    let ea = getRaOrZero ra + gpr.[rb]
                    let so = if (xer &&& 0x80000000u) <> 0u then 1u else 0u
                    if reserved && reservedAddr = ea then
                        writeU64BE ea gpr.[rd]
                        setCrField 0 (2u ||| so)
                    else
                        setCrField 0 so
                    reserved <- false
                    true
                | 215 -> // stbx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    writeU8 ea (byte gpr.[rd])
                    true
                | 279 -> // lhzx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    setGpr rd (uint64 (readU16BE ea))
                    true
                | 284 -> // eqv
                    setGpr ra (~~~(gpr.[rd] ^^^ gpr.[rb]))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 316 -> // xor
                    setGpr ra (gpr.[rd] ^^^ gpr.[rb])
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 339 | 371 -> // mfspr / mftb
                    let spr = ((rb &&& 31) <<< 5) ||| (ra &&& 31)
                    let v =
                        match spr with
                        | 1 -> uint64 xer
                        | 8 -> lr
                        | 9 -> ctr
                        | 268 -> if is64 then tb else (tb &&& 0xFFFFFFFFUL)
                        | 269 -> tb >>> 32
                        | _ -> failwithf "PPC unsupported mfspr %d at PC=0x%X" spr pc
                    setGpr rd v
                    true
                | 341 -> // lwax
                    require64 "lwax"
                    let ea = getRaOrZero ra + gpr.[rb]
                    setGpr rd (uint64 (int64 (int32 (readU32BE ea))))
                    true
                | 343 -> // lhax
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    setGpr rd (uint64 (int64 (int16 (readU16BE ea))))
                    true
                | 407 -> // sthx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    writeU16BE ea (uint16 gpr.[rd])
                    true
                | 412 -> // orc
                    setGpr ra (gpr.[rd] ||| ~~~gpr.[rb])
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 444 -> // or
                    setGpr ra (gpr.[rd] ||| gpr.[rb])
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 467 -> // mtspr
                    let spr = ((rb &&& 31) <<< 5) ||| (ra &&& 31)
                    match spr with
                    | 1 -> xer <- uint32 gpr.[rd]
                    | 8 -> lr <- maskGpr gpr.[rd]
                    | 9 -> ctr <- maskGpr gpr.[rd]
                    | _ -> failwithf "PPC unsupported mtspr %d at PC=0x%X" spr pc
                    true
                | 476 -> // nand
                    setGpr ra (~~~(gpr.[rd] &&& gpr.[rb]))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 534 -> // lwbrx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    setGpr rd (uint64 (readU32LE ea))
                    true
                | 535 -> // lfsx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    let f = BitConverter.Int32BitsToSingle(int32 (readU32BE ea))
                    setFprDouble rd (float f)
                    true
                | 536 -> // srw
                    let sh = int (gpr.[rb] &&& 63UL)
                    let v = if sh >= 32 then 0u else (uint32 gpr.[rd]) >>> sh
                    setGpr ra (uint64 v)
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 539 -> // srd
                    require64 "srd"
                    let sh = int (gpr.[rb] &&& 127UL)
                    let v = if sh >= 64 then 0UL else gpr.[rd] >>> sh
                    setGpr ra v
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 598 -> true // sync / lwsync
                | 599 -> // lfdx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    fpr.[rd] <- readU64BE ea
                    true
                | 662 -> // stwbrx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    writeU32LE ea (uint32 gpr.[rd])
                    true
                | 663 -> // stfsx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    let bits = uint32 (BitConverter.SingleToInt32Bits(float32 (getFprDouble rd)))
                    writeU32BE ea bits
                    true
                | 727 -> // stfdx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    writeU64BE ea fpr.[rd]
                    true
                | 790 -> // lhbrx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    setGpr rd (uint64 (readU16LE ea))
                    true
                | 792 -> // sraw
                    let sh = int (gpr.[rb] &&& 63UL)
                    let sv = int32 (uint32 gpr.[rd])
                    let res = if sh >= 32 then (if sv < 0 then -1 else 0) else sv >>> sh
                    setGpr ra (uint64 (int64 res))
                    setCa (sv < 0 && sh > 0 && ((if sh >= 32 then uint32 sv else (uint32 sv &&& ((1u <<< sh) - 1u))) <> 0u))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 794 -> // srad
                    require64 "srad"
                    let sh = int (gpr.[rb] &&& 127UL)
                    let sv = int64 gpr.[rd]
                    let res = if sh >= 64 then (if sv < 0L then -1L else 0L) else sv >>> sh
                    setGpr ra (uint64 res)
                    setCa (sv < 0L && sh > 0 && ((if sh >= 64 then uint64 sv else (uint64 sv &&& ((1UL <<< sh) - 1UL))) <> 0UL))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 824 -> // srawi
                    let sh = rb
                    let sv = int32 (uint32 gpr.[rd])
                    let res = sv >>> sh
                    setGpr ra (uint64 (int64 res))
                    setCa (sv < 0 && sh > 0 && ((uint32 sv &&& ((1u <<< sh) - 1u)) <> 0u))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 826 | 827 -> // sradi (xo9 = 413, bit 1 is sh[5]!)
                    require64 "sradi"
                    let sh = rb ||| (int ((instr >>> 1) &&& 1u) <<< 5)
                    let sv = int64 gpr.[rd]
                    let res = sv >>> sh
                    setGpr ra (uint64 res)
                    setCa (sv < 0L && sh > 0 && ((uint64 sv &&& ((1UL <<< sh) - 1UL)) <> 0UL))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 854 -> true // eieio
                | 918 -> // sthbrx
                    let ea = maskGpr (getRaOrZero ra + gpr.[rb])
                    writeU16LE ea (uint16 gpr.[rd])
                    true
                | 922 -> // extsh
                    setGpr ra (uint64 (int64 (int16 (uint16 gpr.[rd]))))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 954 -> // extsb
                    setGpr ra (uint64 (int64 (sbyte (byte gpr.[rd]))))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | 986 -> // extsw
                    require64 "extsw"
                    setGpr ra (uint64 (int64 (int32 (uint32 gpr.[rd]))))
                    if rc then setCr0Signed gpr.[ra]
                    true
                | _ -> false
            if not handled then
                // XO-form arithmetic (xo9)
                match xo9 with
                | 8 -> // subfc
                    let a, b = gpr.[ra], gpr.[rb]
                    if is64 then
                        setGpr rd (b - a)
                        setCa (b >= a)
                    else
                        let ua, ub = uint32 a, uint32 b
                        setGpr rd (uint64 (ub - ua))
                        setCa (ub >= ua)
                    if rc then setCr0Signed gpr.[rd]
                | 9 -> // mulhdu
                    require64 "mulhdu"
                    setGpr rd (mulHighU64 gpr.[ra] gpr.[rb])
                    if rc then setCr0Signed gpr.[rd]
                | 10 -> // addc
                    let a, b = gpr.[ra], gpr.[rb]
                    if is64 then
                        let res = a + b
                        setGpr rd res
                        setCa (res < a)
                    else
                        let sum = uint64 (uint32 a) + uint64 (uint32 b)
                        setGpr rd sum
                        setCa ((sum >>> 32) <> 0UL)
                    if rc then setCr0Signed gpr.[rd]
                | 11 -> // mulhwu
                    let p = uint64 (uint32 gpr.[ra]) * uint64 (uint32 gpr.[rb])
                    setGpr rd (p >>> 32)
                    if rc then setCr0Signed gpr.[rd]
                | 40 -> // subf
                    setGpr rd (gpr.[rb] - gpr.[ra])
                    if rc then setCr0Signed gpr.[rd]
                | 73 -> // mulhd
                    require64 "mulhd"
                    setGpr rd (mulHighS64 gpr.[ra] gpr.[rb])
                    if rc then setCr0Signed gpr.[rd]
                | 75 -> // mulhw
                    let p = int64 (int32 (uint32 gpr.[ra])) * int64 (int32 (uint32 gpr.[rb]))
                    setGpr rd (uint64 (p >>> 32))
                    if rc then setCr0Signed gpr.[rd]
                | 104 -> // neg
                    setGpr rd (0UL - gpr.[ra])
                    if rc then setCr0Signed gpr.[rd]
                | 136 -> // subfe: ~ra + rb + CA
                    let ca = getCa ()
                    let a, b = gpr.[ra], gpr.[rb]
                    if is64 then
                        let invA = ~~~a
                        let s1 = invA + b
                        let c1 = s1 < invA
                        let s2 = s1 + ca
                        let c2 = s2 < s1
                        setGpr rd s2
                        setCa (c1 || c2)
                    else
                        let sum = uint64 (~~~(uint32 a)) + uint64 (uint32 b) + ca
                        setGpr rd sum
                        setCa ((sum >>> 32) <> 0UL)
                    if rc then setCr0Signed gpr.[rd]
                | 138 -> // adde: ra + rb + CA
                    let ca = getCa ()
                    let a, b = gpr.[ra], gpr.[rb]
                    if is64 then
                        let s1 = a + b
                        let c1 = s1 < a
                        let s2 = s1 + ca
                        let c2 = s2 < s1
                        setGpr rd s2
                        setCa (c1 || c2)
                    else
                        let sum = uint64 (uint32 a) + uint64 (uint32 b) + ca
                        setGpr rd sum
                        setCa ((sum >>> 32) <> 0UL)
                    if rc then setCr0Signed gpr.[rd]
                | 200 -> // subfze: ~ra + CA
                    let ca = getCa ()
                    let a = gpr.[ra]
                    if is64 then
                        let invA = ~~~a
                        let s = invA + ca
                        setGpr rd s
                        setCa (s < invA)
                    else
                        let sum = uint64 (~~~(uint32 a)) + ca
                        setGpr rd sum
                        setCa ((sum >>> 32) <> 0UL)
                    if rc then setCr0Signed gpr.[rd]
                | 202 -> // addze: ra + CA
                    let ca = getCa ()
                    let a = gpr.[ra]
                    if is64 then
                        let s = a + ca
                        setGpr rd s
                        setCa (s < a)
                    else
                        let sum = uint64 (uint32 a) + ca
                        setGpr rd sum
                        setCa ((sum >>> 32) <> 0UL)
                    if rc then setCr0Signed gpr.[rd]
                | 232 -> // subfme: ~ra - 1 + CA
                    let ca = getCa ()
                    let a = gpr.[ra]
                    if is64 then
                        let invA = ~~~a
                        let s1 = invA + UInt64.MaxValue
                        let c1 = s1 < invA
                        let s2 = s1 + ca
                        let c2 = s2 < s1
                        setGpr rd s2
                        setCa (c1 || c2)
                    else
                        let sum = uint64 (~~~(uint32 a)) + 0xFFFFFFFFUL + ca
                        setGpr rd sum
                        setCa ((sum >>> 32) <> 0UL)
                    if rc then setCr0Signed gpr.[rd]
                | 233 -> // mulld
                    require64 "mulld"
                    setGpr rd (uint64 (int64 gpr.[ra] * int64 gpr.[rb]))
                    if rc then setCr0Signed gpr.[rd]
                | 234 -> // addme: ra - 1 + CA
                    let ca = getCa ()
                    let a = gpr.[ra]
                    if is64 then
                        let s1 = a + UInt64.MaxValue
                        let c1 = s1 < a
                        let s2 = s1 + ca
                        let c2 = s2 < s1
                        setGpr rd s2
                        setCa (c1 || c2)
                    else
                        let sum = uint64 (uint32 a) + 0xFFFFFFFFUL + ca
                        setGpr rd sum
                        setCa ((sum >>> 32) <> 0UL)
                    if rc then setCr0Signed gpr.[rd]
                | 235 -> // mullw
                    let p = int64 (int32 (uint32 gpr.[ra])) * int64 (int32 (uint32 gpr.[rb]))
                    setGpr rd (uint64 p)
                    if rc then setCr0Signed gpr.[rd]
                | 266 -> // add
                    setGpr rd (gpr.[ra] + gpr.[rb])
                    if rc then setCr0Signed gpr.[rd]
                | 457 -> // divdu
                    require64 "divdu"
                    let b = gpr.[rb]
                    setGpr rd (if b = 0UL then 0UL else gpr.[ra] / b)
                    if rc then setCr0Signed gpr.[rd]
                | 459 -> // divwu
                    let b = uint32 gpr.[rb]
                    setGpr rd (if b = 0u then 0UL else uint64 ((uint32 gpr.[ra]) / b))
                    if rc then setCr0Signed gpr.[rd]
                | 489 -> // divd
                    require64 "divd"
                    let a, b = int64 gpr.[ra], int64 gpr.[rb]
                    let q = if b = 0L || (a = Int64.MinValue && b = -1L) then 0L else a / b
                    setGpr rd (uint64 q)
                    if rc then setCr0Signed gpr.[rd]
                | 491 -> // divw
                    let a, b = int32 (uint32 gpr.[ra]), int32 (uint32 gpr.[rb])
                    let q = if b = 0 || (a = Int32.MinValue && b = -1) then 0 else a / b
                    setGpr rd (uint64 (uint32 q))
                    if rc then setCr0Signed gpr.[rd]
                | _ -> failwithf "PPC unknown op=31 xo10=%d xo9=%d (0x%08X) at PC=0x%X" xo10 xo9 instr pc
        | 32 -> // lwz
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            setGpr rd (uint64 (readU32BE ea))
        | 33 -> // lwzu
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            setGpr rd (uint64 (readU32BE ea))
            setGpr ra ea
        | 34 -> // lbz
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            setGpr rd (uint64 (readU8 ea))
        | 35 -> // lbzu
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            setGpr rd (uint64 (readU8 ea))
            setGpr ra ea
        | 36 -> // stw
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            writeU32BE ea (uint32 gpr.[rd])
        | 37 -> // stwu
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            writeU32BE ea (uint32 gpr.[rd])
            setGpr ra ea
        | 38 -> // stb
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            writeU8 ea (byte gpr.[rd])
        | 39 -> // stbu
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            writeU8 ea (byte gpr.[rd])
            setGpr ra ea
        | 40 -> // lhz
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            setGpr rd (uint64 (readU16BE ea))
        | 41 -> // lhzu
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            setGpr rd (uint64 (readU16BE ea))
            setGpr ra ea
        | 42 -> // lha
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            setGpr rd (uint64 (int64 (int16 (readU16BE ea))))
        | 43 -> // lhau
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            setGpr rd (uint64 (int64 (int16 (readU16BE ea))))
            setGpr ra ea
        | 44 -> // sth
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            writeU16BE ea (uint16 gpr.[rd])
        | 45 -> // sthu
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            writeU16BE ea (uint16 gpr.[rd])
            setGpr ra ea
        | 48 -> // lfs
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            let f = BitConverter.Int32BitsToSingle(int32 (readU32BE ea))
            setFprDouble rd (float f)
        | 49 -> // lfsu
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            let f = BitConverter.Int32BitsToSingle(int32 (readU32BE ea))
            setFprDouble rd (float f)
            setGpr ra ea
        | 50 -> // lfd
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            fpr.[rd] <- readU64BE ea
        | 51 -> // lfdu
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            fpr.[rd] <- readU64BE ea
            setGpr ra ea
        | 52 -> // stfs
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            let bits = uint32 (BitConverter.SingleToInt32Bits(float32 (getFprDouble rd)))
            writeU32BE ea bits
        | 53 -> // stfsu
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            let bits = uint32 (BitConverter.SingleToInt32Bits(float32 (getFprDouble rd)))
            writeU32BE ea bits
            setGpr ra ea
        | 54 -> // stfd
            let ea = maskGpr (getRaOrZero ra + uint64 simm)
            writeU64BE ea fpr.[rd]
        | 55 -> // stfdu
            let ea = maskGpr (gpr.[ra] + uint64 simm)
            writeU64BE ea fpr.[rd]
            setGpr ra ea
        | 58 -> // DS-form loads: ld / ldu / lwa (PPC64 only!)
            require64 "ld/ldu/lwa"
            let ds = int64 (int16 (instr &&& 0xFFFCu))
            match int (instr &&& 3u) with
            | 0 -> // ld
                let ea = getRaOrZero ra + uint64 ds
                setGpr rd (readU64BE ea)
            | 1 -> // ldu
                let ea = gpr.[ra] + uint64 ds
                setGpr rd (readU64BE ea)
                setGpr ra ea
            | 2 -> // lwa
                let ea = getRaOrZero ra + uint64 ds
                setGpr rd (uint64 (int64 (int32 (readU32BE ea))))
            | x -> failwithf "PPC unknown op=58 xo=%d at PC=0x%X" x pc
        | 59 -> // Single-precision FP (A-form)
            let frc = int ((instr >>> 6) &&& 31u)
            let xo5 = int ((instr >>> 1) &&& 31u)
            let a = float32 (getFprDouble ra)
            let b = float32 (getFprDouble rb)
            let c = float32 (getFprDouble frc)
            let res =
                match xo5 with
                | 18 -> a / b
                | 20 -> a - b
                | 21 -> a + b
                | 22 -> float32 (Math.Sqrt(float b))
                | 25 -> a * c
                | 28 -> a * c - b
                | 29 -> a * c + b
                | 30 -> -(a * c - b)
                | 31 -> -(a * c + b)
                | _ -> failwithf "PPC unknown op=59 xo=%d at PC=0x%X" xo5 pc
            setFprDouble rd (float res)
        | 62 -> // DS-form stores: std / stdu (PPC64 only!)
            require64 "std/stdu"
            let ds = int64 (int16 (instr &&& 0xFFFCu))
            match int (instr &&& 3u) with
            | 0 -> // std
                let ea = getRaOrZero ra + uint64 ds
                writeU64BE ea gpr.[rd]
            | 1 -> // stdu
                let ea = gpr.[ra] + uint64 ds
                writeU64BE ea gpr.[rd]
                setGpr ra ea
            | x -> failwithf "PPC unknown op=62 xo=%d at PC=0x%X" x pc
        | 63 -> // Double-precision FP (A-form & X-form)
            let xo10 = int ((instr >>> 1) &&& 0x3FFu)
            let xo5 = xo10 &&& 31
            let frc = int ((instr >>> 6) &&& 31u)
            match xo10 with
            | 0 | 32 -> // fcmpu / fcmpo
                let bf = rd >>> 2
                let a = getFprDouble ra
                let b = getFprDouble rb
                let bits =
                    if Double.IsNaN a || Double.IsNaN b then 1u
                    elif a < b then 8u
                    elif a > b then 4u
                    else 2u
                setCrField bf bits
            | 12 -> // frsp
                setFprDouble rd (float (float32 (getFprDouble rb)))
            | 14 | 15 -> // fctiw / fctiwz
                let d = getFprDouble rb
                let i32 =
                    if Double.IsNaN d then Int32.MinValue
                    elif d >= 2147483647.0 then Int32.MaxValue
                    elif d <= -2147483648.0 then Int32.MinValue
                    else
                        let t = if xo10 = 15 then Math.Truncate d else Math.Round d
                        int32 t
                fpr.[rd] <- uint64 (uint32 i32)
            | 40 -> // fneg
                fpr.[rd] <- fpr.[rb] ^^^ 0x8000000000000000UL
            | 72 -> // fmr
                fpr.[rd] <- fpr.[rb]
            | 136 -> // fnabs
                fpr.[rd] <- fpr.[rb] ||| 0x8000000000000000UL
            | 264 -> // fabs
                fpr.[rd] <- fpr.[rb] &&& 0x7FFFFFFFFFFFFFFFUL
            | 814 | 815 -> // fctid / fctidz (PPC64 only!)
                require64 "fctid/fctidz"
                let d = getFprDouble rb
                let i64 =
                    if Double.IsNaN d then Int64.MinValue
                    elif d >= 9223372036854775808.0 then Int64.MaxValue
                    elif d <= -9223372036854775808.0 then Int64.MinValue
                    else
                        let t = if xo10 = 815 then Math.Truncate d else Math.Round d
                        int64 t
                fpr.[rd] <- uint64 i64
            | 846 -> // fcfid (PPC64 only!)
                require64 "fcfid"
                let i64 = int64 fpr.[rb]
                setFprDouble rd (float i64)
            | _ ->
                let a = getFprDouble ra
                let b = getFprDouble rb
                let c = getFprDouble frc
                match xo5 with
                | 18 -> setFprDouble rd (a / b)
                | 20 -> setFprDouble rd (a - b)
                | 21 -> setFprDouble rd (a + b)
                | 22 -> setFprDouble rd (Math.Sqrt b)
                | 25 -> setFprDouble rd (a * c)
                | 28 -> setFprDouble rd (a * c - b)
                | 29 -> setFprDouble rd (a * c + b)
                | 30 -> setFprDouble rd (-(a * c - b))
                | 31 -> setFprDouble rd (-(a * c + b))
                | _ -> failwithf "PPC unknown op=63 xo10=%d (0x%08X) at PC=0x%X" xo10 instr pc
        | _ ->
            failwithf "PPC unknown opcode %d (0x%08X) at PC=0x%X%s" op instr pc (dumpTrace ())

        pc <- nextPc

    /// Run until PC reaches `stopPc` or `maxSteps` is exceeded.
    member this.RunUntil(stopPc: uint64, maxSteps: int64) =
        let stop = maskGpr stopPc
        let mutable n = 0L
        while pc <> stop && not halted do
            if n >= maxSteps then
                failwithf "PPC emulator exceeded maxSteps=%d at PC=0x%X (LR=0x%X, r1=0x%X, r3=0x%X)"
                    maxSteps pc lr gpr.[1] gpr.[3]
            this.Step()
            n <- n + 1L

    /// Read the native 64-bit return value (`r3` on PPC64, `(r3 << 32) | r4` on PPC32).
    member _.ReturnValue64() : int64 =
        if is64 then int64 gpr.[3]
        else int64 ((gpr.[3] <<< 32) ||| (gpr.[4] &&& 0xFFFFFFFFUL))

    /// Set native argument `i` (0..3) as a 64-bit value (`r3+i` on PPC64, `r(3+2i):r(4+2i)` on PPC32).
    member _.SetArg64(i: int, v: int64) =
        let u = uint64 v
        if is64 then
            setGpr (3 + i) u
        else
            setGpr (3 + i * 2) (u >>> 32)
            setGpr (4 + i * 2) (u &&& 0xFFFFFFFFUL)

// ============================================================================
// Multi-Module Big-Endian `.rbo` Flat Image Linker & Runner
// ============================================================================

type LinkedImage = {
    Arch: Target.Arch
    Cpu: PpcCpu
    Symbols: Map<string, uint64>
    CodeEnd: uint64
    DataEnd: uint64
}

let private alignUp (v: int) (a: int) =
    if a <= 1 then v else ((v + a - 1) / a) * a

/// Link one or more `AotModule`s (compiled for `Ppc64BE` or `Ppc32BE`) into a flat
/// Big-Endian emulator address space, resolving all `.text` and `.data`/`.rodata` relocations.
let linkModulesIntoCpu (arch: Target.Arch) (memSize: int) (modules: AotModule list) : LinkedImage =
    let mode =
        match arch with
        | Target.Ppc64BE -> Ppc64
        | Target.Ppc32BE -> Ppc32
        | other -> failwithf "PpcEmulator.linkModulesIntoCpu: expected Ppc64BE or Ppc32BE, got %A" other
    let is64 = (arch = Target.Ppc64BE)
    let cpu = PpcCpu(mode, memSize)
    let symAddr = Dictionary<string, uint64>(StringComparer.Ordinal)

    // Assign base addresses for each module's .text, .rodata, .data starting at 0x10000
    let mutable cursor = 0x10000
    let textBases = Array.zeroCreate<int> modules.Length
    let roBases = Array.zeroCreate<int> modules.Length
    let dataBases = Array.zeroCreate<int> modules.Length

    modules |> List.iteri (fun i m ->
        if m.Arch <> arch then
            failwithf "PpcEmulator.linkModulesIntoCpu: module %d has arch %A, expected %A" i m.Arch arch
        cursor <- alignUp cursor 16
        textBases.[i] <- cursor
        cpu.LoadBytes(uint64 cursor, m.Text)
        cursor <- cursor + m.Text.Length)

    let codeEnd = uint64 (alignUp cursor 4096)
    cursor <- int codeEnd

    modules |> List.iteri (fun i m ->
        cursor <- alignUp cursor 16
        roBases.[i] <- cursor
        cpu.LoadBytes(uint64 cursor, m.Rodata)
        cursor <- cursor + m.Rodata.Length)

    modules |> List.iteri (fun i m ->
        cursor <- alignUp cursor 16
        dataBases.[i] <- cursor
        cpu.LoadBytes(uint64 cursor, m.Data)
        cursor <- cursor + m.Data.Length)

    let dataEnd = uint64 (alignUp cursor 4096)

    // Collect all defined symbol addresses
    modules |> List.iteri (fun i m ->
        for s in m.Symbols do
            let baseAddr =
                match s.Section with
                | ".text" -> textBases.[i]
                | ".rodata" -> roBases.[i]
                | ".data" -> dataBases.[i]
                | sec -> failwithf "Unknown section '%s' for symbol '%s'" sec s.Name
            let addr = uint64 (baseAddr + s.Offset)
            if not (symAddr.ContainsKey s.Name) then
                symAddr.[s.Name] <- addr)

    // Patch all .text relocations
    modules |> List.iteri (fun i m ->
        let tBase = textBases.[i]
        for r in m.Relocations do
            match symAddr.TryGetValue r.Symbol with
            | false, _ ->
                failwithf "PpcEmulator.linkModulesIntoCpu: unresolved .text symbol '%s'" r.Symbol
            | true, target ->
                let siteAddr = int64 tBase + int64 r.Site.Pos
                let targetAddr = int64 target + r.Addend
                PpcReloc.patchSite is64 cpu.Mem tBase r.Site siteAddr targetAddr)

    // Patch all .data / .rodata relocations (Big-Endian 64-bit absolute addresses!)
    modules |> List.iteri (fun i m ->
        for r in m.DataRelocations do
            match symAddr.TryGetValue r.Symbol with
            | false, _ ->
                failwithf "PpcEmulator.linkModulesIntoCpu: unresolved data symbol '%s'" r.Symbol
            | true, target ->
                let secBase =
                    match r.Section with
                    | ".rodata" -> roBases.[i]
                    | ".data" -> dataBases.[i]
                    | sec -> failwithf "Unknown data reloc section '%s'" sec
                let finalTarget = uint64 (int64 target + r.Addend)
                PpcReloc.patchDataRelocBE cpu.Mem (secBase + r.Offset) finalTarget)

    let symMap = symAddr |> Seq.map (fun kv -> kv.Key, kv.Value) |> Map.ofSeq
    { Arch = arch; Cpu = cpu; Symbols = symMap; CodeEnd = codeEnd; DataEnd = dataEnd }
