/// End-to-end JS-free Dinah compiler and execution engine targeting
/// `rbt-compiler`'s shared `HighLang -> CPS -> LowIR -> LowCodeGen -> Masm`
/// pipeline, `SemispaceRuntime` (JIT), and `AotObject` (`.rbo` AOT).
module Dinah.Engine

#nowarn "9"

open System
open System.Runtime.InteropServices
open Js.IR
open Js.IR.CompileTarget
open Js.IR.Ident
open Js.IR.SemanticDomains
open Js.IR.Types
open Js.Asm
open Js.Asm.Jit
open Js.Asm.AotObject
open Js.Runtime.SemispaceRuntime
module HL = Js.IR.HighLang
open Dinah.Layout
open Dinah.Shapes
open Dinah.ToHighLang

[<UnmanagedFunctionPointer(CallingConvention.Cdecl)>]
type private ResolveSlowDelegate = delegate of int64 * int64 * int64 * int64 * int64 -> int64

/// Result of running a Dinah script on `SemispaceRuntime`.
type DinahEvalResult = {
    RawValue: int64
    Collections: int
    LiveBytesAfterLastGc: int64
    PicMissCalls: int64
    PicNormalFills: int64
    PicProxyFills: int64
    PicSlowFills: int64
    /// Heap reader helpers valid for inspecting `RawValue` after execution.
    HeapBase: int64
}

/// Read an exact Dinah integer (`Smi` or canonical `BigIntCore`) back into .NET `bigint`.
let readBigInt (heapBase: int64) (raw: int64) : bigint =
    if isSmi raw then
        bigint (decodeSmi (int64 (int32 raw)))
    elif raw <> 0L && (raw &&& 7L) = 0L then
        let abs = heapBase + int64 (uint32 raw)
        let hdr = Marshal.ReadInt32(nativeint abs)
        if hdr = BigIntHeader then
            let size = Marshal.ReadInt32(nativeint (abs + 8L))
            let neg = size < 0
            let count = if neg then ~~~size else size
            if count = 0 then 0I
            else
                let bytes = Array.zeroCreate<byte> (count * 4 + 1)
                for i = 0 to count - 1 do
                    let limb = Marshal.ReadInt32(nativeint (abs + 12L + int64 (i * 4)))
                    let bs = BitConverter.GetBytes(limb)
                    Array.blit bs 0 bytes (i * 4) 4
                bytes.[count * 4] <- if neg then 0xFFuy else 0x00uy
                bigint bytes
        else
            failwithf "Dinah.Engine: expected integer, got heap object header 0x%X" hdr
    else
        failwithf "Dinah.Engine: expected integer, got raw value 0x%X" raw

/// Read a Dinah `HeapTag.String` back into a .NET `string`.
let readString (heapBase: int64) (raw: int64) : string =
    if raw <> 0L && (raw &&& 7L) = 0L then
        let abs = heapBase + int64 (uint32 raw)
        let hdr = uint32 (Marshal.ReadInt32(nativeint abs))
        if int64 (hdr &&& 0xFFu) = StringTag then
            let len = int (hdr >>> 8)
            let chars = Array.zeroCreate<char> len
            for i = 0 to len - 1 do
                chars.[i] <- char (uint16 (Marshal.ReadInt16(nativeint (abs + 4L + int64 (i * 2)))))
            String chars
        else
            failwithf "Dinah.Engine: expected string, got heap object header 0x%X" hdr
    else
        failwithf "Dinah.Engine: expected string, got raw value 0x%X" raw

let readBool (raw: int64) : bool =
    raw <> ValFalse

/// A self-contained JS-free Dinah JIT session owning its `DinahWorld`,
/// `SemispaceRuntime`, `JitCompiler`, and pre-compiled runtime builtins.
type DinahSession(?semispaceBytes: int, ?poisonOldSpace: bool, ?gcPolicy: GcPolicy) =
    let spaceBytes = defaultArg semispaceBytes (1024 * 1024)
    let poison = defaultArg poisonOldSpace false
    let policy = defaultArg gcPolicy GcPolicy.semispaceCheney
    let world = new DinahWorld()
    let runtime = new SemispaceRuntime(spaceBytes, poison)
    let jit = new JitCompiler(4 * 1024 * 1024)
    let slowOutBuf : nativeint =
        let raw = NativeMemory.AlignedAlloc(32un, 8un)
        Microsoft.FSharp.NativeInterop.NativePtr.toNativeInt (Microsoft.FSharp.NativeInterop.NativePtr.ofVoidPtr<byte> raw)
    let literalBuffers = ResizeArray<nativeint>()
    let mutable disposed = false

    let sweepHook (toStart: int64) (free: int64) =
        let liveShapeIds = System.Collections.Generic.HashSet<int>()
        runtime.ForEachLiveObject(toStart, free, fun objAddr hdr ->
            let tag = int64 (hdr &&& 0xFFu)
            if tag = SlotsBlockTag then
                let cap = int (uint32 (Marshal.ReadInt32(nativeint (objAddr + 4L))))
                if cap >= 3 then
                    let s0 = int64 (Marshal.ReadInt32(nativeint (objAddr + int64 ObjShapeIdOffset)))
                    if isSmi s0 then
                        let sid = int (decodeSmi s0)
                        if sid >= ShapeUserStart && sid < world.ShapeCount then
                            liveShapeIds.Add sid |> ignore)
        world.SweepDeadShapes liveShapeIds |> ignore

    do runtime.SetPostCollectionHook(Some sweepHook)

    let dinahRtBuiltin name args =
        HL.SemanticBuiltin(semanticBuiltinRef DinahSemantics name, args)

    let rawLit (n: int64) = HL.Lit(HL.LInt n)
    let smiLit (n: int64) = HL.Lit(HL.LInt (mkSmi n))
    let valId prefix = Ident.genStated (Dinah.Util.gensym prefix) ValueKind.Value
    let intId prefix = Ident.genStated (Dinah.Util.gensym prefix) ValueKind.Int
    let runtimeValCall fn args =
        let r = valId "rcres"
        HL.Let([ r ], HL.RuntimeCall(fn, args), HL.Var r)

    let internStrBuf (s: string) : nativeint * int64 =
        let p = Marshal.StringToHGlobalUni s
        literalBuffers.Add p
        p, int64 s.Length

    let emitStrLit (s: string) =
        let p, len = internStrBuf s
        dinahRtBuiltin "dinah_string_from_utf16" [ rawLit (int64 p); rawLit len ]

    // Follow proxy hops and resolve slow targets (rest params, case...else fallback, messages interceptor).
    let handleResolveSlow (heapBase: int64) (recv64: int64) (selId64: int64) (arityFlags64: int64) (outPtr64: int64) : int64 =
        let mutable recv = uint32 recv64
        let selId = int selId64
        let arityFlags = uint32 arityFlags64
        let outPtr = nativeint outPtr64
        let classifyRecv (r: uint32) : int =
            if (r &&& 7u) = 1u then ShapeInt
            elif (r &&& 7u) <> 0u then
                if int64 r = ValTrue || int64 r = ValFalse then ShapeBool
                elif int64 r = ValNull || int64 r = ValVoid then ShapeNull
                else ShapeInvalid
            elif r = 0u then ShapeInvalid
            else
                let abs = heapBase + int64 r
                let hdr = uint32 (Marshal.ReadInt32(nativeint abs))
                if int hdr = BigIntHeader then ShapeInt
                elif int64 (hdr &&& 0xFFu) = StringTag then ShapeString
                elif int64 (hdr &&& 0xFFu) = SlotsBlockTag then
                    int (decodeSmi (int64 (Marshal.ReadInt32(nativeint (abs + int64 ObjShapeIdOffset)))))
                else ShapeInvalid
        let mutable hops = 0
        let mutable done' = false
        let mutable resultKind = -1L
        while not done' do
            let sid = classifyRecv recv
            if sid = ShapeInvalid then
                resultKind <- -1L
                done' <- true
            else
                match world.Resolve(sid, selId, arityFlags) with
                | ProxyHop proxyOff ->
                    hops <- hops + 1
                    if hops > 64 then
                        resultKind <- -1L
                        done' <- true
                    else
                        let abs = heapBase + int64 recv
                        recv <- uint32 (Marshal.ReadInt32(nativeint (abs + int64 proxyOff)))
                | _ ->
                    match world.TryFindSlowTarget(sid, selId, arityFlags) with
                    | Choice1Of4 (layerIdx, mFlags, entryAddr) ->
                        let envOff = layerEnvOffset layerIdx
                        let layerEnv =
                            if recv <> 0u && (recv &&& 7u) = 0u then
                                let hdr = uint32 (Marshal.ReadInt32(nativeint (heapBase + int64 recv)))
                                if int64 (hdr &&& 0xFFu) = SlotsBlockTag then
                                    int64 (uint32 (Marshal.ReadInt32(nativeint (heapBase + int64 recv + int64 envOff))))
                                else ValNull
                            else ValNull
                        // outBuf: [0]=entryAddr, [8]=layerEnv, [16]=methodArityFlags, [24]=effRecv
                        Marshal.WriteInt64(outPtr, 0, entryAddr)
                        Marshal.WriteInt64(outPtr, 8, layerEnv)
                        Marshal.WriteInt64(outPtr, 16, int64 mFlags)
                        Marshal.WriteInt64(outPtr, 24, int64 recv)
                        resultKind <- 1L
                    | Choice2Of4 (layerIdx, fbEntryAddr) ->
                        let envOff = layerEnvOffset layerIdx
                        let layerEnv =
                            if recv <> 0u && (recv &&& 7u) = 0u then
                                let hdr = uint32 (Marshal.ReadInt32(nativeint (heapBase + int64 recv)))
                                if int64 (hdr &&& 0xFFu) = SlotsBlockTag then
                                    int64 (uint32 (Marshal.ReadInt32(nativeint (heapBase + int64 recv + int64 envOff))))
                                else ValNull
                            else ValNull
                        Marshal.WriteInt64(outPtr, 0, fbEntryAddr)
                        Marshal.WriteInt64(outPtr, 8, layerEnv)
                        Marshal.WriteInt64(outPtr, 16, 0L)
                        Marshal.WriteInt64(outPtr, 24, int64 recv)
                        resultKind <- 3L
                    | Choice3Of4 (_layerIdx, envOff) ->
                        let layerEnv = int64 (uint32 (Marshal.ReadInt32(nativeint (heapBase + int64 recv + envOff))))
                        let selName = world.SelectorName selId
                        let p, len = internStrBuf selName
                        Marshal.WriteInt64(outPtr, 0, int64 p)
                        Marshal.WriteInt64(outPtr, 8, layerEnv)
                        Marshal.WriteInt64(outPtr, 16, len)
                        Marshal.WriteInt64(outPtr, 24, int64 recv)
                        resultKind <- 2L
                    | Choice4Of4 err ->
                        resultKind <- int64 err
                    done' <- true
        resultKind

    let resolveSlowDel = ResolveSlowDelegate(fun hb r s a o -> handleResolveSlow hb r s a o)
    let resolveSlowPin = GCHandle.Alloc resolveSlowDel
    let resolveSlowAddr = int64 (Marshal.GetFunctionPointerForDelegate resolveSlowDel)

    let emitListOfExprs (elemExprs: HL.Expr list) : HL.Expr =
        let lId = valId "slist"
        let alloc = dinahRtBuiltin "dinah_list_new" [ rawLit (int64 (max 4 elemExprs.Length)) ]
        let pushes = elemExprs |> List.fold (fun acc e -> HL.Seq(acc, dinahRtBuiltin "dinah_list_push" [ HL.Var lId; e ])) (HL.Var lId)
        HL.Let([ lId ], alloc, pushes)

    let loadOut (off: int) kind =
        HL.Load(W64, LoadKind.stated kind, rawLit (int64 slowOutBuf + int64 off))

    /// Build HighLang expression that handles slow dispatch (rest params, `case...else` fallback,
    /// `messages(handle)` interceptor, and errors) after `dinah_pic_probe` returns 0.
    let rec emitSlowDispatch (recvExpr: HL.Expr) (selId: int) (arityFlags: uint32) (argExprs: HL.Expr list) : HL.Expr =
        let kindId = intId "skind"
        let entryId = intId "sentry"
        let envId = valId "senv"
        let mFlagsId = intId "smflags"
        let effRecvId = valId "srecv"
        let minId = intId "smin"
        let isSetter = arityIsSetter arityFlags

        // Normal or rest-parameter dispatch:
        let normalOrRest =
            HL.Let([ entryId ], loadOut 0 ValueKind.Int,
                HL.Let([ envId ], loadOut 8 ValueKind.Value,
                    HL.Let([ mFlagsId ], loadOut 16 ValueKind.Int,
                        HL.Let([ effRecvId ], loadOut 24 ValueKind.Value,
                            HL.IfRawBool(
                                HL.Op(ICmp(W64, Ne), [ HL.Op(IAnd W64, [ HL.Var mFlagsId; rawLit (int64 ArityRestFlag) ]); rawLit 0L ]),
                                HL.Let([ minId ], HL.Op(IAnd W64, [ HL.Var mFlagsId; rawLit (int64 ArityCountMask) ]),
                                    // Pack all args past minArity into a fresh Dinah list (supports minArity 0..4).
                                    let maxFixed = min 4 argExprs.Length
                                    let rec chain k =
                                        if k > maxFixed then
                                            HL.Throw(0, [ emitStrLit "rest arity mismatch" ])
                                        else
                                            let fixedArgs = argExprs |> List.take k
                                            let restArgs = argExprs |> List.skip k
                                            let restList = emitListOfExprs restArgs
                                            let call = runtimeValCall (HL.Var entryId) (HL.Var effRecvId :: HL.Var envId :: (fixedArgs @ [ restList ]))
                                            if k = maxFixed then call
                                            else
                                                HL.IfRawBool(
                                                    HL.Op(ICmp(W64, Eq), [ HL.Var minId; rawLit (int64 k) ]),
                                                    call,
                                                    chain (k + 1))
                                    chain 0),
                                runtimeValCall (HL.Var entryId) (HL.Var effRecvId :: HL.Var envId :: argExprs))))))

        // `messages(handle)` interceptor dispatch:
        //   outBuf[0] = selName UTF-16 ptr, outBuf[8] = layerEnv (slot 0 = handle), outBuf[16] = selName len
        let interceptorDispatch =
            let ptrId = intId "mptr"
            let lenId = intId "mlen"
            let nameStrId = valId "mname"
            let argsListId = valId "margs"
            let msgId = valId "msg"
            let handleId = valId "mhandle"
            let hEntryId = intId "hentry"
            let hRecvId = valId "hrecv"
            let hEnvId = valId "henv"
            let picSlot = world.PicArena.AllocSlot()
            let callSelId = world.InternSelector "call"
            let callArity = encodeArity 1 false false
            HL.Let([ ptrId ], loadOut 0 ValueKind.Int,
                HL.Let([ envId ], loadOut 8 ValueKind.Value,
                    HL.Let([ lenId ], loadOut 16 ValueKind.Int,
                        HL.Let([ nameStrId ], dinahRtBuiltin "dinah_string_from_utf16" [ HL.Var ptrId; HL.Var lenId ],
                            HL.Let([ argsListId ], emitListOfExprs argExprs,
                                HL.Let([ msgId ], dinahRtBuiltin "dinah_message_new" [ HL.Var nameStrId; rawLit (if isSetter then ValTrue else ValFalse); HL.Var argsListId; rawLit (int64 selId) ],
                                    HL.Let([ handleId ], dinahRtBuiltin "dinah_env_get" [ HL.Var envId; rawLit 0L ],
                                        HL.Let([ hEntryId ],
                                            dinahRtBuiltin Pack.picProbeBuiltinName [
                                                HL.Var handleId
                                                rawLit picSlot
                                                rawLit (int64 callSelId)
                                                rawLit (int64 callArity)
                                                rawLit world.PicMissCallbackAddress ],
                                            HL.Let([ hRecvId ], dinahRtBuiltin Pack.picRecvBuiltinName [],
                                                HL.IfRawBool(
                                                    HL.Op(ICmp(W64, Ne), [ HL.Var hEntryId; rawLit 0L ]),
                                                    HL.Let([ hEnvId ], dinahRtBuiltin Pack.picEnvBuiltinName [],
                                                        runtimeValCall (HL.Var hEntryId) [ HL.Var hRecvId; HL.Var hEnvId; HL.Var msgId ]),
                                                    HL.Throw(0, [ emitStrLit "interceptor handle is not callable" ])))))))))))

        // `case ... else` miss-only fallback dispatch:
        let fallbackDispatch =
            HL.Let([ entryId ], loadOut 0 ValueKind.Int,
                HL.Let([ envId ], loadOut 8 ValueKind.Value,
                    HL.Let([ effRecvId ], loadOut 24 ValueKind.Value,
                        runtimeValCall (HL.Var entryId) [ HL.Var effRecvId; HL.Var envId ])))

        HL.Let([ kindId ],
            dinahRtBuiltin Pack.resolveSlowBuiltinName [
                recvExpr
                rawLit (int64 selId)
                rawLit (int64 arityFlags)
                rawLit (int64 slowOutBuf)
                rawLit resolveSlowAddr ],
            HL.IfRawBool(
                HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 1L ]),
                normalOrRest,
                HL.IfRawBool(
                    HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 2L ]),
                    interceptorDispatch,
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 3L ]),
                        fallbackDispatch,
                        HL.Throw(0, [ emitStrLit (sprintf "cannot dispatch '%s'" (world.SelectorName selId)) ])))))

    /// Build HighLang expression dispatching an arbitrary `ShapeList` of arguments (used for
    /// trailing spread `f(a, ...xs)` / `obj.m(a, ...xs)` and `message(target)` replays).
    let emitDynamicArgsDispatch (targetExpr: HL.Expr) (selIdExpr: HL.Expr) (isSetterExpr: HL.Expr) (argsListExpr: HL.Expr) : HL.Expr =
        let tId = valId "dtgt"
        let sId = intId "dsel"
        let setId = valId "dset"
        let argsId = valId "dargs"
        let szId = intId "dsz"
        let arityId = intId "darity"
        let kindId = intId "dkind"
        let entryId = intId "dentry"
        let envId = valId "denv"
        let effId = valId "deff"
        let mFlagsId = intId "dmflags"
        let minId = intId "dmin"
        let callFixed k =
            let args = List.init k (fun i -> dinahRtBuiltin "dinah_list_get" [ HL.Var argsId; smiLit (int64 i) ])
            runtimeValCall (HL.Var entryId) (HL.Var effId :: HL.Var envId :: args)
        let callWithRest (minK: int) =
            let fixedArgs = List.init minK (fun i -> dinahRtBuiltin "dinah_list_get" [ HL.Var argsId; smiLit (int64 i) ])
            let restId = valId "drest"
            let riId = intId "dri"
            let buildRest =
                HL.Let([ restId ], dinahRtBuiltin "dinah_list_new" [ rawLit 4L ],
                    HL.Let([ riId ], rawLit (int64 minK),
                        HL.Seq(
                            HL.Loop(
                                HL.IfRawBool(
                                    HL.Op(ICmp(W64, Lt), [ HL.Var riId; HL.Var szId ]),
                                    HL.Seq(
                                        dinahRtBuiltin "dinah_list_push" [ HL.Var restId; dinahRtBuiltin "dinah_list_get" [ HL.Var argsId; HL.Op(IOr W64, [ HL.Op(IShl W64, [ HL.Var riId; rawLit 3L ]); rawLit 1L ]) ] ],
                                        HL.Seq(HL.Set(riId, HL.Op(IAdd W64, [ HL.Var riId; rawLit 1L ])), HL.Continue 0)),
                                    HL.Break(0, [ rawLit ValVoid ]))),
                            runtimeValCall (HL.Var entryId) (HL.Var effId :: HL.Var envId :: (fixedArgs @ [ HL.Var restId ])))))
            buildRest
        let rec byFixedCount k =
            if k > 6 then HL.Throw(0, [ emitStrLit "dynamic/spread call supports at most 6 args" ])
            else
                HL.IfRawBool(HL.Op(ICmp(W64, Eq), [ HL.Var szId; rawLit (int64 k) ]), callFixed k, byFixedCount (k + 1))
        let rec byMinCount k =
            if k > 4 then HL.Throw(0, [ emitStrLit "dynamic/spread rest arity > 4 unsupported" ])
            else
                HL.IfRawBool(HL.Op(ICmp(W64, Eq), [ HL.Var minId; rawLit (int64 k) ]), callWithRest k, byMinCount (k + 1))
        let normalOrRest =
            HL.Let([ entryId ], loadOut 0 ValueKind.Int,
                HL.Let([ envId ], loadOut 8 ValueKind.Value,
                    HL.Let([ mFlagsId ], loadOut 16 ValueKind.Int,
                        HL.Let([ effId ], loadOut 24 ValueKind.Value,
                            HL.IfRawBool(
                                HL.Op(ICmp(W64, Ne), [ HL.Op(IAnd W64, [ HL.Var mFlagsId; rawLit (int64 ArityRestFlag) ]); rawLit 0L ]),
                                HL.Let([ minId ], HL.Op(IAnd W64, [ HL.Var mFlagsId; rawLit (int64 ArityCountMask) ]), byMinCount 0),
                                byFixedCount 0)))))
        let fallbackCall =
            HL.Let([ entryId ], loadOut 0 ValueKind.Int,
                HL.Let([ envId ], loadOut 8 ValueKind.Value,
                    HL.Let([ effId ], loadOut 24 ValueKind.Value,
                        runtimeValCall (HL.Var entryId) [ HL.Var effId; HL.Var envId ])))
        let interceptorCall =
            let ptrId = intId "dmptr"
            let lenId = intId "dmlen"
            let nameStrId = valId "dmname"
            let msgId = valId "dmsg"
            let handleId = valId "dmhandle"
            let hEntryId = intId "dmhentry"
            let hRecvId = valId "dmhrecv"
            let hEnvId = valId "dmhenv"
            let picSlot = world.PicArena.AllocSlot()
            let callSelId = world.InternSelector "call"
            let callArity = encodeArity 1 false false
            HL.Let([ ptrId ], loadOut 0 ValueKind.Int,
                HL.Let([ envId ], loadOut 8 ValueKind.Value,
                    HL.Let([ lenId ], loadOut 16 ValueKind.Int,
                        HL.Let([ nameStrId ], dinahRtBuiltin "dinah_string_from_utf16" [ HL.Var ptrId; HL.Var lenId ],
                            HL.Let([ msgId ], dinahRtBuiltin "dinah_message_new" [ HL.Var nameStrId; HL.Var setId; HL.Var argsId; HL.Var sId ],
                                HL.Let([ handleId ], dinahRtBuiltin "dinah_env_get" [ HL.Var envId; rawLit 0L ],
                                    HL.Let([ hEntryId ],
                                        dinahRtBuiltin Pack.picProbeBuiltinName [
                                            HL.Var handleId
                                            rawLit picSlot
                                            rawLit (int64 callSelId)
                                            rawLit (int64 callArity)
                                            rawLit world.PicMissCallbackAddress ],
                                        HL.Let([ hRecvId ], dinahRtBuiltin Pack.picRecvBuiltinName [],
                                            HL.IfRawBool(
                                                HL.Op(ICmp(W64, Ne), [ HL.Var hEntryId; rawLit 0L ]),
                                                HL.Let([ hEnvId ], dinahRtBuiltin Pack.picEnvBuiltinName [],
                                                    runtimeValCall (HL.Var hEntryId) [ HL.Var hRecvId; HL.Var hEnvId; HL.Var msgId ]),
                                                HL.Throw(0, [ emitStrLit "interceptor handle is not callable" ]))))))))))
        HL.Let([ tId ], targetExpr,
            HL.Let([ sId ], selIdExpr,
                HL.Let([ setId ], isSetterExpr,
                    HL.Let([ argsId ], argsListExpr,
                        HL.Let([ szId ], HL.Op(IShr W64, [ dinahRtBuiltin "dinah_list_size" [ HL.Var argsId ]; rawLit 3L ]),
                            HL.Let([ arityId ],
                                HL.IfRawBool(
                                    HL.Op(ICmp(W64, Eq), [ HL.Var setId; rawLit ValTrue ]),
                                    HL.Op(IOr W64, [ HL.Var szId; rawLit (int64 AritySetterFlag) ]),
                                    HL.Var szId),
                                HL.Let([ kindId ],
                                    dinahRtBuiltin Pack.resolveSlowBuiltinName [
                                        HL.Var tId
                                        HL.Var sId
                                        HL.Var arityId
                                        rawLit (int64 slowOutBuf)
                                        rawLit resolveSlowAddr ],
                                    HL.IfRawBool(
                                        HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 1L ]),
                                        normalOrRest,
                                        HL.IfRawBool(
                                            HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 2L ]),
                                            interceptorCall,
                                            HL.IfRawBool(
                                                HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 3L ]),
                                                fallbackCall,
                                                HL.Throw(0, [ emitStrLit "dynamic/spread dispatch failed" ])))))))))))

    let emitSpreadDispatch (recvExpr: HL.Expr) (selId: int) (isSetter: bool) (argsListExpr: HL.Expr) : HL.Expr =
        emitDynamicArgsDispatch recvExpr (rawLit (int64 selId)) (rawLit (if isSetter then ValTrue else ValFalse)) argsListExpr

    /// Build `iterate(visitor)` helper method for built-in collections (`ShapeList`, `ShapeTuple`, `ShapeMap`, `ShapeString`).
    let makeIterateMethod (shapeId: int) (liftedName: string) (sizeFn: string) (itemFn: string) : TemplateMethod * LowIR.FunDef =
        let rId = valId "irecv"
        let eId = valId "ienv"
        let visId = valId "ivis"
        let szId = valId "isz"
        let iId = valId "ii"
        let vEntryId = intId "iventry"
        let vRecvId = valId "ivrecv"
        let vEnvId = valId "ivenv"
        let picSlot = world.PicArena.AllocSlot()
        let callSelId = world.InternSelector "call"
        let callArity = encodeArity 1 false false
        let callVisitor itemExpr =
            HL.Let([ vEntryId ],
                dinahRtBuiltin Pack.picProbeBuiltinName [
                    HL.Var visId
                    rawLit picSlot
                    rawLit (int64 callSelId)
                    rawLit (int64 callArity)
                    rawLit world.PicMissCallbackAddress ],
                HL.Let([ vRecvId ], dinahRtBuiltin Pack.picRecvBuiltinName [],
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Ne), [ HL.Var vEntryId; rawLit 0L ]),
                        HL.Let([ vEnvId ], dinahRtBuiltin Pack.picEnvBuiltinName [],
                            runtimeValCall (HL.Var vEntryId) [ HL.Var vRecvId; HL.Var vEnvId; itemExpr ]),
                        emitSlowDispatch (HL.Var vRecvId) callSelId callArity [ itemExpr ])))
        let body =
            HL.Let([ szId ], dinahRtBuiltin sizeFn [ HL.Var rId ],
                HL.Let([ iId ], smiLit 0L,
                    HL.Loop(
                        HL.IfRawBool(
                            dinahRtBuiltin Pack.isTruthyBuiltinName [ dinahRtBuiltin "dinah_int_lt" [ HL.Var iId; HL.Var szId ] ],
                            HL.Seq(
                                callVisitor (dinahRtBuiltin itemFn [ HL.Var rId; HL.Var iId ]),
                                HL.Seq(
                                    HL.Set(iId, dinahRtBuiltin "dinah_int_add" [ HL.Var iId; smiLit 1L ]),
                                    HL.Continue 0)),
                            HL.Break(0, [ rawLit ValVoid ])))))
        let mDef : TemplateMethod =
            { SelectorId = world.InternSelector "iterate"
              ArityFlags = encodeArity 1 false false
              LiftedName = liftedName
              EntryAddr = 0L }
        let fn = Dinah.Runtime.compileHlToLowFunction liftedName [ rId; eId; visId ] body
        ignore shapeId
        mDef, fn

    // Build `ShapeMessage.call(target)` replay method + compile runtime builtins once.
    let target = { Arch = Target.current; Gc = policy; Link = JitAbsolute }
    let mutable builtinRegistry : BuiltinRegistry = BuiltinRegistry.empty

    let mutable runtimeBootstrapped = false
    let bootstrapRuntime () =
        if not runtimeBootstrapped then
            runtimeBootstrapped <- true
            Dinah.Runtime.ensureRegistered ()
            let savedGc = LowCodeGen.getGcTrampoline ()
            let savedEx = LowCodeGen.getHeapExhaustedHandler ()
            CompileTarget.withTarget target (fun () ->
                try
                    LowCodeGen.setGcTrampoline runtime.GcTrampolineAddress
                    LowCodeGen.setHeapExhaustedHandler runtime.HeapExhaustedAddress

                    // 1. Compile QuoteLang runtime builtins in 3 ordered stages so cross-stage
                    //    [<QuoteBuiltin>] calls resolve to exact addresses in BuiltinRegistry:
                    //      stage A: allocators (heap_slots_alloc, heap_bytes_alloc)
                    //      stage B: BigIntCore (bi_*)
                    //      stage C: Dinah coreOperations (dinah_*)
                    let mutable addrMap = Map.empty<string, int64>
                    let compileStage (quots: Microsoft.FSharp.Quotations.Expr list) =
                        let reg = BuiltinRegistry.fromMap addrMap
                        let named, extra = Dinah.Runtime.compileQuotationStage quots
                        let prog : LowIR.Program =
                            { Functions = (named |> List.map snd) @ extra
                              Main = LowIR.Return(LowIR.Lit 0L) }
                        let bytes, sites, labels =
                            LowCodeGen.compileProgramToBytesWithSites (Backend.current ()) reg prog false
                        let baseAddr = int64 (jit.WriteCodeWithSites(bytes, sites))
                        for (name, fn) in named do
                            match Map.tryFind fn.Name labels with
                            | Some off -> addrMap <- Map.add name (baseAddr + int64 off) addrMap
                            | None -> failwithf "Dinah bootstrap: missing label '%s' for builtin '%s'" fn.Name name
                    compileStage [ Dinah.Runtime.allocators ]
                    compileStage [ Js.Runtime.BigIntCore.operations.Raw ]
                    compileStage [ Dinah.Runtime.coreOperations.Raw ]
                    builtinRegistry <- BuiltinRegistry.fromMap addrMap

                    // 2. Register & compile built-in shapes (int, string, bool, null, list, tuple, map, symbol, dyn, msg).
                    let shapeFuns = Dinah.Runtime.registerBuiltinShapes world emitStrLit

                    // Also add `ShapeMessage.call(target)` which replays the message dynamically onto `target`.
                    let msgCallRecv = valId "mcrecv"
                    let msgCallEnv = valId "mcenv"
                    let msgCallTarget = valId "mctarget"
                    let msgCallBody =
                        emitDynamicArgsDispatch
                            (HL.Var msgCallTarget)
                            (HL.Op(IShr W64, [ dinahRtBuiltin "dinah_env_get" [ HL.Var msgCallEnv; rawLit 3L ]; rawLit 3L ]))
                            (dinahRtBuiltin "dinah_env_get" [ HL.Var msgCallEnv; rawLit 1L ])
                            (dinahRtBuiltin "dinah_env_get" [ HL.Var msgCallEnv; rawLit 2L ])
                    let msgCallFn = Dinah.Runtime.compileHlToLowFunction "dinah_m_msg_call" [ msgCallRecv; msgCallEnv; msgCallTarget ] msgCallBody
                    let msgShape = world.GetShape ShapeMessage
                    let msgTmpl = world.GetTemplate msgShape.TemplateId
                    let msgCallDef : TemplateMethod =
                        { SelectorId = world.InternSelector "call"
                          ArityFlags = encodeArity 1 false false
                          LiftedName = "dinah_m_msg_call"
                          EntryAddr = 0L }
                    let newMsgMethods = Array.append msgTmpl.Methods [| msgCallDef |]
                    ignore (world.RegisterBuiltinShape(ShapeMessage, newMsgMethods))

                    // Add `iterate(visitor)` on ShapeList, ShapeTuple, ShapeString (fixing initial length).
                    let addIterate shapeId name sizeFn itemFn =
                        let mDef, fn = makeIterateMethod shapeId name sizeFn itemFn
                        let s = world.GetShape shapeId
                        let t = world.GetTemplate s.TemplateId
                        ignore (world.RegisterBuiltinShape(shapeId, Array.append t.Methods [| mDef |]))
                        fn
                    let iterListFn = addIterate ShapeList "dinah_m_list_iterate" "dinah_list_size" "dinah_list_get"
                    let iterTupleFn = addIterate ShapeTuple "dinah_m_tuple_iterate" "dinah_tuple_size" "dinah_tuple_get"
                    let iterStrFn = addIterate ShapeString "dinah_m_str_iterate" "dinah_string_size" "dinah_string_at"

                    // Also add `iterate(visitor)` on ShapeMap (yields keys in insertion order).
                    let mapIterFn =
                        let rId = valId "mirecv"
                        let eId = valId "mienv"
                        let visId = valId "mivis"
                        let keysId = valId "mikeys"
                        let szId = valId "misz"
                        let iId = valId "mii"
                        let vEntryId = intId "miventry"
                        let vRecvId = valId "mivrecv"
                        let vEnvId = valId "mivenv"
                        let picSlot = world.PicArena.AllocSlot()
                        let callSelId = world.InternSelector "call"
                        let callArity = encodeArity 1 false false
                        let body =
                            HL.Let([ szId ], dinahRtBuiltin "dinah_env_get" [ HL.Var eId; rawLit 0L ],
                                HL.Let([ keysId ], dinahRtBuiltin "dinah_env_get" [ HL.Var eId; rawLit 1L ],
                                    HL.Let([ iId ], smiLit 0L,
                                        HL.Loop(
                                            HL.IfRawBool(
                                                dinahRtBuiltin Pack.isTruthyBuiltinName [ dinahRtBuiltin "dinah_int_lt" [ HL.Var iId; HL.Var szId ] ],
                                                (let keyExpr = dinahRtBuiltin "dinah_env_get" [ HL.Var keysId; HL.Op(IShr W64, [ HL.Var iId; rawLit 3L ]) ]
                                                 HL.Seq(
                                                    HL.Let([ vEntryId ],
                                                        dinahRtBuiltin Pack.picProbeBuiltinName [
                                                            HL.Var visId; rawLit picSlot; rawLit (int64 callSelId); rawLit (int64 callArity); rawLit world.PicMissCallbackAddress ],
                                                        HL.Let([ vRecvId ], dinahRtBuiltin Pack.picRecvBuiltinName [],
                                                            HL.IfRawBool(
                                                                HL.Op(ICmp(W64, Ne), [ HL.Var vEntryId; rawLit 0L ]),
                                                                HL.Let([ vEnvId ], dinahRtBuiltin Pack.picEnvBuiltinName [],
                                                                    runtimeValCall (HL.Var vEntryId) [ HL.Var vRecvId; HL.Var vEnvId; keyExpr ]),
                                                                emitSlowDispatch (HL.Var vRecvId) callSelId callArity [ keyExpr ]))),
                                                    HL.Seq(
                                                        HL.Set(iId, dinahRtBuiltin "dinah_int_add" [ HL.Var iId; smiLit 1L ]),
                                                        HL.Continue 0))),
                                                HL.Break(0, [ rawLit ValVoid ]))))))
                        let mDef : TemplateMethod =
                            { SelectorId = world.InternSelector "iterate"
                              ArityFlags = encodeArity 1 false false
                              LiftedName = "dinah_m_map_iterate"
                              EntryAddr = 0L }
                        let ms = world.GetShape ShapeMap
                        let mt = world.GetTemplate ms.TemplateId
                        ignore (world.RegisterBuiltinShape(ShapeMap, Array.append mt.Methods [| mDef |]))
                        Dinah.Runtime.compileHlToLowFunction "dinah_m_map_iterate" [ rId; eId; visId ] body

                    let throwErrMsgId = valId "errMsg"
                    let throwErrFn = Dinah.Runtime.compileHlToLowFunction "dinah_throw_error" [ throwErrMsgId ] (HL.Throw(0, [ HL.Var throwErrMsgId ]))

                    let allShapeFuns = shapeFuns @ [ msgCallFn; iterListFn; iterTupleFn; iterStrFn; mapIterFn; throwErrFn ]
                    let shapeProg : LowIR.Program =
                        { Functions = allShapeFuns
                          Main = LowIR.Return(LowIR.Lit 0L) }
                    let shBytes, shSites, shLabels =
                        LowCodeGen.compileProgramToBytesWithSites (Backend.current ()) builtinRegistry shapeProg false
                    let shBase = int64 (jit.WriteCodeWithSites(shBytes, shSites))
                    world.PatchTemplateEntries(shBase, shLabels)
                finally
                    LowCodeGen.setGcTrampoline savedGc
                    LowCodeGen.setHeapExhaustedHandler savedEx)

    /// Compile a parsed Dinah `Core.Expr` into a `LowIR.Program` (lifted direct-call methods + main).
    let compileCoreToLow (reqs: string list) (coreExpr: Dinah.Core.Expr) : LoweredProgram * LowIR.Program =
        let lowered = ToHighLang.lowerProgram world reqs coreExpr emitSlowDispatch emitSpreadDispatch
        for p in lowered.LiteralCleanup do
            literalBuffers.Add p
        let methodFuns =
            lowered.Methods
            |> Array.toList
            |> List.map (fun m ->
                Dinah.Runtime.compileHlToLowFunction m.Name m.Params m.Body)
        let mainMod : HL.Module = { Main = lowered.Main }
        let mainLow = mainMod |> Pipeline.compile |> Linearity.linearizeProgram |> (fun p -> LowerToLowIR.lowerProgram p false true) |> LowIROptimize.optimizeProgram
        let combined : LowIR.Program =
            { Functions = methodFuns @ mainLow.Functions
              Main = mainLow.Main }
        lowered, combined

    member _.World = world
    member _.Runtime = runtime
    member _.ForceCollect() = runtime.ForceCollect()
    member _.BuiltinRegistry =
        bootstrapRuntime ()
        builtinRegistry

    /// Parse, compile, JIT-load, and execute a Dinah script on `SemispaceRuntime`.
    member this.EvalScript(source: string) : DinahEvalResult =
        this.EvalCore([], Dinah.LowerSyntax.lowerExpr (
            let ast = Dinah.Parser.parseScript source
            let errs = Dinah.Validate.validateExpr ast
            if not errs.IsEmpty then failwithf "Dinah validation error(s): %s" (String.concat "; " errs)
            ast))

    /// Parse and evaluate a `require a, b` source unit against an explicit provider expression
    /// (evaluated in Dinah syntax, e.g. `"{a: 10, b: 20}"`). Only declared requirements are projected.
    member this.EvalUnit(label: string, unitSource: string, providerSource: string) : string list * DinahEvalResult =
        let reqs, bodyAst = Dinah.Parser.parseUnit label unitSource
        let bodyCore = Dinah.LowerSyntax.lowerExpr bodyAst
        let providerCore = Dinah.LowerSyntax.lowerExpr (Dinah.Parser.parseScript providerSource)
        let envName = "$unit_env"
        let wrapped =
            Dinah.Core.Let(
                envName,
                providerCore,
                List.foldBack
                    (fun req acc -> Dinah.Core.Let(req, Dinah.Core.Send(Dinah.Core.Ident envName, req, [], None), acc))
                    reqs
                    bodyCore)
        reqs, this.EvalCore(reqs, wrapped)

    member private _.EvalCore(reqs: string list, core: Dinah.Core.Expr) : DinahEvalResult =
        bootstrapRuntime ()
        let shapesBefore = world.ShapeCount
        let _lowered, prog = compileCoreToLow reqs core
        let shapesAfter = world.ShapeCount
        for sid = shapesBefore to shapesAfter - 1 do
            world.PinShape sid
        let savedGc = LowCodeGen.getGcTrampoline ()
        let savedEx = LowCodeGen.getHeapExhaustedHandler ()
        CompileTarget.withTarget target (fun () ->
            try
                LowCodeGen.setGcTrampoline runtime.GcTrampolineAddress
                LowCodeGen.setHeapExhaustedHandler runtime.HeapExhaustedAddress
                let code, sites, labels =
                    LowCodeGen.compileProgramToBytesWithSites (Backend.current ()) builtinRegistry prog false
                let baseAddr = jit.WriteCodeWithSites(code, sites)
                world.PatchTemplateEntries(int64 baseAddr, labels)
                let mainOff = Map.find "<main>" labels
                let rawRes = runtime.RunEntry(baseAddr + nativeint mainOff)
                { RawValue = rawRes
                  Collections = runtime.CollectionCount
                  LiveBytesAfterLastGc = runtime.LiveBytesAfterLastGc
                  PicMissCalls = world.PicMissCalls
                  PicNormalFills = world.PicNormalFills
                  PicProxyFills = world.PicProxyFills
                  PicSlowFills = world.PicSlowFills
                  HeapBase = runtime.HeapBase }
            finally
                world.ClearPendingExtendShape()
                for sid = shapesBefore to shapesAfter - 1 do
                    world.UnpinShape sid
                LowCodeGen.setGcTrampoline savedGc
                LowCodeGen.setHeapExhaustedHandler savedEx)

    /// Compile a Dinah script to a relocatable `AotModule` (`.rbo`-ready) for `arch`.
    member _.CompileToAotModule(arch: Target.Arch, source: string) : AotModule =
        Dinah.Runtime.ensureRegistered ()
        let ast = Dinah.Parser.parseScript source
        let core = Dinah.LowerSyntax.lowerExpr ast
        let lowered, prog = compileCoreToLow [] core
        let aotTarget = { Arch = arch; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
        let aotOpts : LowCodeGen.AotCompileOptions =
            { Target = aotTarget
              ExportedSymbols = Set.ofList ("<main>" :: lowered.MethodNames)
              ExternalBuiltinSymbols = Map.empty
              GcTrampolineSymbol = Some "rt_gc_collect"
              HeapExhaustedSymbol = Some "rt_heap_exhausted"
              OldAllocSymbol = None
              DropUnreachableFunctions = false
              NoAllocSysVExports = [] }
        CompileTarget.withTarget aotTarget (fun () ->
            LowCodeGen.compileProgramToAotModule builtinRegistry prog false aotOpts)

    interface IDisposable with
        member _.Dispose() =
            if not disposed then
                disposed <- true
                if resolveSlowPin.IsAllocated then resolveSlowPin.Free()
                NativeMemory.Free(slowOutBuf.ToPointer())
                for p in literalBuffers do
                    Marshal.FreeHGlobal p
                literalBuffers.Clear()
                (world :> IDisposable).Dispose()
                (runtime :> IDisposable).Dispose()
                (jit :> IDisposable).Dispose()

// ============================================================================
// Standalone AOT Dynamic `.rbo` Emission (Ring-0 `rbt-os` + Zero-Copy F# Interop)
// ============================================================================

/// Encode a UTF-16 `HeapTag.String` object (8-byte aligned, matching `TypedPtr.StringObject.encode`).
let private encodeDinahStringObject (s: string) : byte[] =
    let hdr = 1u ||| (uint32 s.Length <<< 8)
    let rawLen = 4 + s.Length * 2
    let padded = (rawLen + 7) &&& ~~~7
    let buf = Array.zeroCreate<byte> padded
    BitConverter.GetBytes(hdr).CopyTo(buf, 0)
    for i = 0 to s.Length - 1 do
        BitConverter.GetBytes(uint16 s.[i]).CopyTo(buf, 4 + i * 2)
    buf

/// Encode a canonical `BigIntCore` object (`Header = 0x1040D`, 8-byte aligned).
let private encodeDinahBigIntObject (n: bigint) : byte[] =
    let isNeg = n < 0I
    let bytes = n.ToByteArray()
    let limbCount = (bytes.Length + 3) / 4
    let padded = Array.zeroCreate<byte> (limbCount * 4)
    Array.blit bytes 0 padded 0 bytes.Length
    if isNeg then
        for i = bytes.Length to padded.Length - 1 do
            padded.[i] <- 0xFFuy
    let limbs = Array.init limbCount (fun i -> BitConverter.ToInt32(padded, i * 4))
    let fill = if isNeg then -1 else 0
    let mutable count = limbs.Length
    while count > 0 && limbs.[count - 1] = fill do
        count <- count - 1
    let sizeWord = if isNeg then ~~~count else count
    let rawLen = 12 + count * 4
    let alignedLen = (rawLen + 7) &&& ~~~7
    let buf = Array.zeroCreate<byte> alignedLen
    BitConverter.GetBytes(BigIntHeader).CopyTo(buf, 0)
    BitConverter.GetBytes(count + 1).CopyTo(buf, 4)
    BitConverter.GetBytes(sizeWord).CopyTo(buf, 8)
    for i = 0 to count - 1 do
        BitConverter.GetBytes(limbs.[i]).CopyTo(buf, 12 + i * 4)
    buf

type private DinahRelLitPool() =
    let strCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let biCache = System.Collections.Generic.Dictionary<string, int64>(StringComparer.Ordinal)
    let blob = ResizeArray<byte>()
    let append (bytes: byte[]) : int64 =
        let off = int64 blob.Count
        blob.AddRange bytes
        while blob.Count % 8 <> 0 do blob.Add 0uy
        off
    member _.InternString(s: string) : int64 =
        match strCache.TryGetValue s with
        | true, off -> off
        | false, _ ->
            let off = append (encodeDinahStringObject s)
            strCache.[s] <- off
            off
    member _.InternBigInt(n: bigint) : int64 =
        let key = n.ToString()
        match biCache.TryGetValue key with
        | true, off -> off
        | false, _ ->
            let off = append (encodeDinahBigIntObject n)
            biCache.[key] <- off
            off
    member _.Bytes = blob.ToArray()

let private appendRodataBlob (m: AotModule) (name: string) (blob: byte[]) : AotModule =
    let align8 n = (n + 7) &&& ~~~7
    let off = align8 m.Rodata.Length
    let rodata = Array.zeroCreate<byte> (off + blob.Length)
    Array.blit m.Rodata 0 rodata 0 m.Rodata.Length
    Array.blit blob 0 rodata off blob.Length
    let sym =
        { Name = name; Section = ".rodata"; Offset = off; Size = blob.Length
          IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 8 }
    { m with Rodata = rodata; Symbols = Array.append m.Symbols [| sym |] }

let private appendHeapLiteralsBlob (m: AotModule) (blob: byte[]) : AotModule =
    let align8 n = (n + 7) &&& ~~~7
    let sizeOff = align8 m.Rodata.Length
    let blobOff = sizeOff + 8
    let rodata = Array.zeroCreate<byte> (blobOff + blob.Length)
    Array.blit m.Rodata 0 rodata 0 m.Rodata.Length
    BitConverter.GetBytes(int64 blob.Length).CopyTo(rodata, sizeOff)
    Array.blit blob 0 rodata blobOff blob.Length
    let sym n o sz =
        { Name = n; Section = ".rodata"; Offset = o; Size = sz
          IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 8 }
    { m with
        Rodata = rodata
        Symbols = Array.append m.Symbols [| sym "__rbt_heap_literals_size" sizeOff 8; sym "__rbt_heap_literals" blobOff blob.Length |] }

let private appendRodataPatchSlots (m: AotModule) (names: string list) : AotModule =
    let align8 n = (n + 7) &&& ~~~7
    let baseOff = align8 m.Rodata.Length
    let rodata = Array.zeroCreate<byte> (baseOff + names.Length * 8)
    Array.blit m.Rodata 0 rodata 0 m.Rodata.Length
    let syms =
        names
        |> List.mapi (fun i n ->
            { Name = n; Section = ".rodata"; Offset = baseOff + i * 8; Size = 8
              IsExported = true; IsNoAllocSysV = false; IsNoAllocSysVHelper = false; Align = 8 })
        |> Array.ofList
    { m with Rodata = rodata; Symbols = Array.append m.Symbols syms }

let private buildDinahMetaBlob (world: DinahWorld) (m: AotModule) (picCount: int) (reqs: string list) (isRuntime: bool) : byte[] =
    let textOffByName =
        m.Symbols
        |> Seq.filter (fun s -> s.Section = ".text")
        |> Seq.map (fun s -> s.Name, uint32 s.Offset)
        |> dict
    let lookupOff (name: string) =
        match textOffByName.TryGetValue name with
        | true, off -> off
        | false, _ -> failwithf "Dinah AOT meta: missing .text symbol '%s'" name
    use ms = new IO.MemoryStream()
    use bw = new IO.BinaryWriter(ms, Text.Encoding.UTF8, true)
    let selCount = world.SelectorCount
    let tmplCount = world.TemplateCount
    bw.Write(DinahMetaMagic)
    bw.Write(1u)
    bw.Write(uint32 picCount)
    bw.Write(uint32 selCount)
    bw.Write(uint32 tmplCount)
    bw.Write(uint32 reqs.Length)
    bw.Write(if isRuntime then 1u else 0u)
    bw.Write(0u)
    for i = 1 to selCount do
        let utf8 = Text.Encoding.UTF8.GetBytes(world.SelectorName i)
        bw.Write(uint16 utf8.Length)
        bw.Write(utf8)
    for r in reqs do
        let utf8 = Text.Encoding.UTF8.GetBytes(r)
        bw.Write(uint16 utf8.Length)
        bw.Write(utf8)
    for tid = 0 to tmplCount - 1 do
        let tmpl = world.GetTemplate tid
        let isBuiltin = tmpl.StaticShapeId > 0 && tmpl.StaticShapeId < ShapeUserStart
        let hasFb = tmpl.Fallback.IsSome
        let flags =
            (if tmpl.HasProxy then 1u else 0u)
            ||| (if tmpl.IsInterceptor then 2u else 0u)
            ||| (if isBuiltin then 4u else 0u)
            ||| (if hasFb then 8u else 0u)
        bw.Write(uint32 tmpl.EnvSize)
        bw.Write(flags)
        bw.Write(if isBuiltin then uint32 tmpl.StaticShapeId else 0u)
        bw.Write(uint32 tmpl.Methods.Length)
        let fbOff =
            match tmpl.Fallback with
            | Some (fbName, _) -> lookupOff fbName
            | None -> 0u
        bw.Write(fbOff)
        for meth in tmpl.Methods do
            bw.Write(uint32 meth.SelectorId)
            bw.Write(meth.ArityFlags)
            bw.Write(lookupOff meth.LiftedName)
    bw.Flush()
    ms.ToArray()

let private makeAotDispatchHelpers (world: DinahWorld) (aot: AotEmitHooks) =
    let dinahRtBuiltin name args = HL.SemanticBuiltin(semanticBuiltinRef DinahSemantics name, args)
    let rawLit (n: int64) = HL.Lit(HL.LInt n)
    let smiLit (n: int64) = HL.Lit(HL.LInt (mkSmi n))
    let valId prefix = Ident.genStated (Dinah.Util.gensym prefix) ValueKind.Value
    let intId prefix = Ident.genStated (Dinah.Util.gensym prefix) ValueKind.Int
    let runtimeValCall fn args =
        let r = valId "rcres"
        HL.Let([ r ], HL.RuntimeCall(fn, args), HL.Var r)
    let emitStrLit s =
        let pId = Ident.genStated (Dinah.Util.gensym "dlitp") ValueKind.RawAddr
        let bId = intId "dlitb"
        let rId = valId "dlitr"
        HL.Let([ pId ], HL.Intrinsic(SymbolAddress DinahDynLitBaseSymbol, []),
            HL.Let([ bId ], HL.Load(W64, LoadKind.stated ValueKind.Int, HL.Var pId),
                HL.Let([ rId ], HL.Op(IAdd W64, [ HL.Var bId; rawLit (aot.EncodeStringLiteral s) ]),
                    HL.Var rId)))
    let loadSlowOut (off: int) kind =
        let cId = intId "smctx"
        let pId = intId "soutp"
        HL.Let([ cId ], aot.LoadModCtx,
            HL.Let([ pId ], HL.Load(W64, LoadKind.stated ValueKind.Int, HL.Op(IAdd W64, [ HL.Var cId; rawLit (int64 ModCtxSlowOutOff) ])),
                HL.Load(W64, LoadKind.stated kind, HL.Op(IAdd W64, [ HL.Var pId; rawLit (int64 off) ]))))
    let emitListOfExprs (elemExprs: HL.Expr list) : HL.Expr =
        let lId = valId "slist"
        let alloc = dinahRtBuiltin "dinah_list_new" [ rawLit (int64 (max 4 elemExprs.Length)) ]
        let pushes = elemExprs |> List.fold (fun acc e -> HL.Seq(acc, dinahRtBuiltin "dinah_list_push" [ HL.Var lId; e ])) (HL.Var lId)
        HL.Let([ lId ], alloc, pushes)
    let emitAotPicProbe recvExpr selId arityFlags =
        let picIdx = aot.AllocPicIndex ()
        dinahRtBuiltin Pack.picProbeAotBuiltinName [
            recvExpr
            aot.LoadPicBase
            aot.LoadModCtx
            aot.PicMissCbAddr
            rawLit picIdx
            rawLit (int64 selId)
            rawLit (int64 arityFlags) ]
    let rec emitSlowDispatch (recvExpr: HL.Expr) (selId: int) (arityFlags: uint32) (argExprs: HL.Expr list) : HL.Expr =
        let kindId = intId "skind"
        let entryId = intId "sentry"
        let envId = valId "senv"
        let mFlagsId = intId "smflags"
        let effRecvId = valId "srecv"
        let minId = intId "smin"
        let isSetter = arityIsSetter arityFlags
        let normalOrRest =
            HL.Let([ entryId ], loadSlowOut 0 ValueKind.Int,
                HL.Let([ envId ], loadSlowOut 8 ValueKind.Value,
                    HL.Let([ mFlagsId ], loadSlowOut 16 ValueKind.Int,
                        HL.Let([ effRecvId ], loadSlowOut 24 ValueKind.Value,
                            HL.IfRawBool(
                                HL.Op(ICmp(W64, Ne), [ HL.Op(IAnd W64, [ HL.Var mFlagsId; rawLit (int64 ArityRestFlag) ]); rawLit 0L ]),
                                HL.Let([ minId ], HL.Op(IAnd W64, [ HL.Var mFlagsId; rawLit (int64 ArityCountMask) ]),
                                    let maxFixed = min 4 argExprs.Length
                                    let rec chain k =
                                        if k > maxFixed then
                                            HL.Throw(0, [ emitStrLit "rest arity mismatch" ])
                                        else
                                            let fixedArgs = argExprs |> List.take k
                                            let restArgs = argExprs |> List.skip k
                                            let restList = emitListOfExprs restArgs
                                            let call = runtimeValCall (HL.Var entryId) (HL.Var effRecvId :: HL.Var envId :: (fixedArgs @ [ restList ]))
                                            if k = maxFixed then call
                                            else
                                                HL.IfRawBool(
                                                    HL.Op(ICmp(W64, Eq), [ HL.Var minId; rawLit (int64 k) ]),
                                                    call,
                                                    chain (k + 1))
                                    chain 0),
                                runtimeValCall (HL.Var entryId) (HL.Var effRecvId :: HL.Var envId :: argExprs))))))
        let interceptorDispatch =
            let ptrId = intId "mptr"
            let lenId = intId "mlen"
            let nameStrId = valId "mname"
            let argsListId = valId "margs"
            let msgId = valId "msg"
            let handleId = valId "mhandle"
            let hEntryId = intId "hentry"
            let hRecvId = valId "hrecv"
            let hEnvId = valId "henv"
            let callSelId = world.InternSelector "call"
            let callArity = encodeArity 1 false false
            HL.Let([ ptrId ], loadSlowOut 0 ValueKind.Int,
                HL.Let([ envId ], loadSlowOut 8 ValueKind.Value,
                    HL.Let([ lenId ], loadSlowOut 16 ValueKind.Int,
                        HL.Let([ nameStrId ], dinahRtBuiltin "dinah_string_from_utf16" [ HL.Var ptrId; HL.Var lenId ],
                            HL.Let([ argsListId ], emitListOfExprs argExprs,
                                HL.Let([ msgId ], dinahRtBuiltin "dinah_message_new" [ HL.Var nameStrId; rawLit (if isSetter then ValTrue else ValFalse); HL.Var argsListId; rawLit (int64 selId) ],
                                    HL.Let([ handleId ], dinahRtBuiltin "dinah_env_get" [ HL.Var envId; rawLit 0L ],
                                        HL.Let([ hEntryId ], emitAotPicProbe (HL.Var handleId) callSelId callArity,
                                            HL.Let([ hRecvId ], dinahRtBuiltin Pack.picRecvBuiltinName [],
                                                HL.IfRawBool(
                                                    HL.Op(ICmp(W64, Ne), [ HL.Var hEntryId; rawLit 0L ]),
                                                    HL.Let([ hEnvId ], dinahRtBuiltin Pack.picEnvBuiltinName [],
                                                        runtimeValCall (HL.Var hEntryId) [ HL.Var hRecvId; HL.Var hEnvId; HL.Var msgId ]),
                                                    HL.Throw(0, [ emitStrLit "interceptor handle is not callable" ])))))))))))
        let fallbackDispatch =
            HL.Let([ entryId ], loadSlowOut 0 ValueKind.Int,
                HL.Let([ envId ], loadSlowOut 8 ValueKind.Value,
                    HL.Let([ effRecvId ], loadSlowOut 24 ValueKind.Value,
                        runtimeValCall (HL.Var entryId) [ HL.Var effRecvId; HL.Var envId ])))
        HL.Let([ kindId ],
            dinahRtBuiltin Pack.resolveSlowAotBuiltinName [
                recvExpr
                rawLit (int64 selId)
                rawLit (int64 arityFlags)
                rawLit 0L
                aot.LoadModCtx
                aot.ResolveSlowCbAddr ],
            HL.IfRawBool(
                HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 1L ]),
                normalOrRest,
                HL.IfRawBool(
                    HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 2L ]),
                    interceptorDispatch,
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 3L ]),
                        fallbackDispatch,
                        HL.Throw(0, [ emitStrLit (sprintf "cannot dispatch '%s'" (world.SelectorName selId)) ])))))
    let emitDynamicArgsDispatch (targetExpr: HL.Expr) (selIdExpr: HL.Expr) (isSetterExpr: HL.Expr) (argsListExpr: HL.Expr) (isWorldSel: int64) : HL.Expr =
        let tId = valId "dtgt"
        let sId = intId "dsel"
        let setId = valId "dset"
        let argsId = valId "dargs"
        let szId = intId "dsz"
        let arityId = intId "darity"
        let kindId = intId "dkind"
        let entryId = intId "dentry"
        let envId = valId "denv"
        let effId = valId "deff"
        let mFlagsId = intId "dmflags"
        let minId = intId "dmin"
        let callFixed k =
            let args = List.init k (fun i -> dinahRtBuiltin "dinah_list_get" [ HL.Var argsId; smiLit (int64 i) ])
            runtimeValCall (HL.Var entryId) (HL.Var effId :: HL.Var envId :: args)
        let callWithRest (minK: int) =
            let fixedArgs = List.init minK (fun i -> dinahRtBuiltin "dinah_list_get" [ HL.Var argsId; smiLit (int64 i) ])
            let restId = valId "drest"
            let riId = intId "dri"
            HL.Let([ restId ], dinahRtBuiltin "dinah_list_new" [ rawLit 4L ],
                HL.Let([ riId ], rawLit (int64 minK),
                    HL.Seq(
                        HL.Loop(
                            HL.IfRawBool(
                                HL.Op(ICmp(W64, Lt), [ HL.Var riId; HL.Var szId ]),
                                HL.Seq(
                                    dinahRtBuiltin "dinah_list_push" [ HL.Var restId; dinahRtBuiltin "dinah_list_get" [ HL.Var argsId; HL.Op(IOr W64, [ HL.Op(IShl W64, [ HL.Var riId; rawLit 3L ]); rawLit 1L ]) ] ],
                                    HL.Seq(HL.Set(riId, HL.Op(IAdd W64, [ HL.Var riId; rawLit 1L ])), HL.Continue 0)),
                                HL.Break(0, [ rawLit ValVoid ]))),
                        runtimeValCall (HL.Var entryId) (HL.Var effId :: HL.Var envId :: (fixedArgs @ [ HL.Var restId ])))))
        let rec byFixedCount k =
            if k > 6 then HL.Throw(0, [ emitStrLit "dynamic/spread call supports at most 6 args" ])
            else HL.IfRawBool(HL.Op(ICmp(W64, Eq), [ HL.Var szId; rawLit (int64 k) ]), callFixed k, byFixedCount (k + 1))
        let rec byMinCount k =
            if k > 4 then HL.Throw(0, [ emitStrLit "dynamic/spread rest arity > 4 unsupported" ])
            else HL.IfRawBool(HL.Op(ICmp(W64, Eq), [ HL.Var minId; rawLit (int64 k) ]), callWithRest k, byMinCount (k + 1))
        let normalOrRest =
            HL.Let([ entryId ], loadSlowOut 0 ValueKind.Int,
                HL.Let([ envId ], loadSlowOut 8 ValueKind.Value,
                    HL.Let([ mFlagsId ], loadSlowOut 16 ValueKind.Int,
                        HL.Let([ effId ], loadSlowOut 24 ValueKind.Value,
                            HL.IfRawBool(
                                HL.Op(ICmp(W64, Ne), [ HL.Op(IAnd W64, [ HL.Var mFlagsId; rawLit (int64 ArityRestFlag) ]); rawLit 0L ]),
                                HL.Let([ minId ], HL.Op(IAnd W64, [ HL.Var mFlagsId; rawLit (int64 ArityCountMask) ]), byMinCount 0),
                                byFixedCount 0)))))
        let fallbackCall =
            HL.Let([ entryId ], loadSlowOut 0 ValueKind.Int,
                HL.Let([ envId ], loadSlowOut 8 ValueKind.Value,
                    HL.Let([ effId ], loadSlowOut 24 ValueKind.Value,
                        runtimeValCall (HL.Var entryId) [ HL.Var effId; HL.Var envId ])))
        let interceptorCall =
            let ptrId = intId "dmptr"
            let lenId = intId "dmlen"
            let nameStrId = valId "dmname"
            let msgId = valId "dmsg"
            let handleId = valId "dmhandle"
            let hEntryId = intId "dmhentry"
            let hRecvId = valId "dmhrecv"
            let hEnvId = valId "dmhenv"
            let callSelId = world.InternSelector "call"
            let callArity = encodeArity 1 false false
            HL.Let([ ptrId ], loadSlowOut 0 ValueKind.Int,
                HL.Let([ envId ], loadSlowOut 8 ValueKind.Value,
                    HL.Let([ lenId ], loadSlowOut 16 ValueKind.Int,
                        HL.Let([ nameStrId ], dinahRtBuiltin "dinah_string_from_utf16" [ HL.Var ptrId; HL.Var lenId ],
                            HL.Let([ msgId ], dinahRtBuiltin "dinah_message_new" [ HL.Var nameStrId; HL.Var setId; HL.Var argsId; HL.Var sId ],
                                HL.Let([ handleId ], dinahRtBuiltin "dinah_env_get" [ HL.Var envId; rawLit 0L ],
                                    HL.Let([ hEntryId ], emitAotPicProbe (HL.Var handleId) callSelId callArity,
                                        HL.Let([ hRecvId ], dinahRtBuiltin Pack.picRecvBuiltinName [],
                                            HL.IfRawBool(
                                                HL.Op(ICmp(W64, Ne), [ HL.Var hEntryId; rawLit 0L ]),
                                                HL.Let([ hEnvId ], dinahRtBuiltin Pack.picEnvBuiltinName [],
                                                    runtimeValCall (HL.Var hEntryId) [ HL.Var hRecvId; HL.Var hEnvId; HL.Var msgId ]),
                                                HL.Throw(0, [ emitStrLit "interceptor handle is not callable" ]))))))))))
        HL.Let([ tId ], targetExpr,
            HL.Let([ sId ], selIdExpr,
                HL.Let([ setId ], isSetterExpr,
                    HL.Let([ argsId ], argsListExpr,
                        HL.Let([ szId ], HL.Op(IShr W64, [ dinahRtBuiltin "dinah_list_size" [ HL.Var argsId ]; rawLit 3L ]),
                            HL.Let([ arityId ],
                                HL.IfRawBool(
                                    HL.Op(ICmp(W64, Eq), [ HL.Var setId; rawLit ValTrue ]),
                                    HL.Op(IOr W64, [ HL.Var szId; rawLit (int64 AritySetterFlag) ]),
                                    HL.Var szId),
                                HL.Let([ kindId ],
                                    dinahRtBuiltin Pack.resolveSlowAotBuiltinName [
                                        HL.Var tId
                                        HL.Var sId
                                        HL.Var arityId
                                        rawLit isWorldSel
                                        aot.LoadModCtx
                                        aot.ResolveSlowCbAddr ],
                                    HL.IfRawBool(
                                        HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 1L ]),
                                        normalOrRest,
                                        HL.IfRawBool(
                                            HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 2L ]),
                                            interceptorCall,
                                            HL.IfRawBool(
                                                HL.Op(ICmp(W64, Eq), [ HL.Var kindId; rawLit 3L ]),
                                                fallbackCall,
                                                HL.Throw(0, [ emitStrLit "dynamic/spread dispatch failed" ])))))))))))
    let emitSpreadDispatch recvExpr selId isSetter argsListExpr =
        emitDynamicArgsDispatch recvExpr (rawLit (int64 selId)) (rawLit (if isSetter then ValTrue else ValFalse)) argsListExpr 0L
    emitStrLit, emitAotPicProbe, emitSlowDispatch, emitDynamicArgsDispatch, emitSpreadDispatch

let private makeAotHooks (relPool: DinahRelLitPool) =
    let mutable picCounter = 0L
    let allocPic () =
        let i = picCounter
        picCounter <- picCounter + 1L
        i
    let loadSymWord (sym: string) =
        HL.Load(W64, LoadKind.stated ValueKind.Int, HL.Intrinsic(SymbolAddress sym, []))
    let hooks : AotEmitHooks =
        { AllocPicIndex = allocPic
          EncodeStringLiteral = relPool.InternString
          EncodeBigIntLiteral = relPool.InternBigInt
          LoadPicBase = loadSymWord DinahPicBaseSymbol
          LoadModCtx = loadSymWord DinahModCtxSymbol
          PicMissCbAddr = HL.Intrinsic(SymbolAddress DinahRtPicMissSymbol, [])
          InternExtendCbAddr = HL.Intrinsic(SymbolAddress DinahRtInternExtendSymbol, [])
          ResolveSlowCbAddr = HL.Intrinsic(SymbolAddress DinahRtResolveSlowSymbol, []) }
    hooks, (fun () -> int picCounter)

let private rewriteLowCalls (renameMap: Map<string, string>) (expr: LowIR.Expr) : LowIR.Expr =
    let mapName n = Map.tryFind n renameMap |> Option.defaultValue n
    let rec go e =
        match e with
        | LowIR.Call(v, n, args, b) -> LowIR.Call(v, mapName n, args, go b)
        | LowIR.TailCall(n, args) -> LowIR.TailCall(mapName n, args)
        | LowIR.CallIndirect(v, f, args, b) -> LowIR.CallIndirect(v, f, args, go b)
        | LowIR.CallDirect(v, a, args, b) -> LowIR.CallDirect(v, a, args, go b)
        | LowIR.JsCall(v, n, t, args, b) -> LowIR.JsCall(v, mapName n, t, args, go b)
        | LowIR.JsCallIndirect(v, f, t, args, b) -> LowIR.JsCallIndirect(v, f, t, args, go b)
        | LowIR.LetAtom(v, a, b) -> LowIR.LetAtom(v, a, go b)
        | LowIR.LetPrim(v, p, args, b) -> LowIR.LetPrim(v, p, args, go b)
        | LowIR.LetLoad(v, w, p, b) -> LowIR.LetLoad(v, w, p, go b)
        | LowIR.Store(w, p, a, b) -> LowIR.Store(w, p, a, go b)
        | LowIR.LetPtrAdd(v, p, o, b) -> LowIR.LetPtrAdd(v, p, o, go b)
        | LowIR.LetAllocPtr(v, b) -> LowIR.LetAllocPtr(v, go b)
        | LowIR.SetAllocPtr(a, b) -> LowIR.SetAllocPtr(a, go b)
        | LowIR.LetStackAlloc(v, bytes, b) -> LowIR.LetStackAlloc(v, bytes, go b)
        | LowIR.LetArgCount(v, b) -> LowIR.LetArgCount(v, go b)
        | LowIR.LetArgsBase(v, b) -> LowIR.LetArgsBase(v, go b)
        | LowIR.LetHeapLoad(v, w, o, off, b) -> LowIR.LetHeapLoad(v, w, o, off, go b)
        | LowIR.HeapStore(w, o, off, a, b) -> LowIR.HeapStore(w, o, off, a, go b)
        | LowIR.LetHeapRecord(v, r, args, b) -> LowIR.LetHeapRecord(v, r, args, go b)
        | LowIR.LetJsNewArray(v, args, b) -> LowIR.LetJsNewArray(v, args, go b)
        | LowIR.LetFuncAddr(v, n, b) -> LowIR.LetFuncAddr(v, mapName n, go b)
        | LowIR.LetICGet(v, o, h, ic, b) -> LowIR.LetICGet(v, o, h, ic, go b)
        | LowIR.LetICSet(v, o, k, a, h, ic, s, b) -> LowIR.LetICSet(v, o, k, a, h, ic, s, go b)
        | LowIR.CaseTaggedBool(c, t, f) -> LowIR.CaseTaggedBool(c, go t, go f)
        | LowIR.CaseRawBool(c, t, f) -> LowIR.CaseRawBool(c, go t, go f)
        | LowIR.Switch(w, s, cases, def) -> LowIR.Switch(w, s, cases |> List.map (fun (k, arm) -> k, go arm), go def)
        | LowIR.Label(n, body) -> LowIR.Label(n, go body)
        | LowIR.MultiLabel blocks -> LowIR.MultiLabel(blocks |> List.map (fun (n, vs, b) -> n, vs, go b))
        | LowIR.Loop(vs, inits, cond, body, after) -> LowIR.Loop(vs, inits, cond, go body, go after)
        | LowIR.PushCatch(n, b) -> LowIR.PushCatch(n, go b)
        | LowIR.PushCatchFrame(ctx, n, body, after) -> LowIR.PushCatchFrame(ctx, n, go body, go after)
        | LowIR.PopCatch b -> LowIR.PopCatch(go b)
        | LowIR.Goto _ | LowIR.GotoArgs _ | LowIR.Return _ | LowIR.TailCall _ | LowIR.TailJump _ | LowIR.Throw _ | LowIR.ThrowWithUnwind _ -> e
    go expr

/// Compile the standalone Dinah runtime (`DinahRuntime.rbo`):
///   * `heap_slots_alloc`, `heap_bytes_alloc` (internal helpers)
///   * `BigIntCore` (`bi_*`) and `Dinah.Runtime.coreOperations` (`dinah_*`) exported by name
///   * All built-in shape methods (`ShapeInt..ShapeBytes`, `ShapeMessage.call`, `iterate`)
///   * `__rbt_dinah_meta` (`"DNM1"`, flags=1), `__rbt_dinah_pic_base`, `__rbt_dinah_mod_ctx`,
///     `__rbt_dyn_lit_base`, `__rbt_dyn_func_base`, `__rbt_heap_literals`
let compileRuntimeToAotModule (arch: Target.Arch) : AotModule =
    Dinah.Runtime.ensureRegistered ()
    use world = new DinahWorld()
    let relPool = DinahRelLitPool()
    let aotHooks, getPicCount = makeAotHooks relPool
    let emitStrLit, emitAotPicProbe, emitSlowDispatch, emitDynamicArgsDispatch, _ =
        makeAotDispatchHelpers world aotHooks
    let valId prefix = Ident.genStated (Dinah.Util.gensym prefix) ValueKind.Value
    let intId prefix = Ident.genStated (Dinah.Util.gensym prefix) ValueKind.Int
    let rawLit (n: int64) = HL.Lit(HL.LInt n)
    let smiLit (n: int64) = HL.Lit(HL.LInt (mkSmi n))
    let dinahRtBuiltin name args = HL.SemanticBuiltin(semanticBuiltinRef DinahSemantics name, args)
    let runtimeValCall fn args =
        let r = valId "rcres"
        HL.Let([ r ], HL.RuntimeCall(fn, args), HL.Var r)

    // 1. Compile allocators + BigIntCore + Dinah coreOperations in one stage so sibling calls stay local.
    let namedCore, extraCore =
        Dinah.Runtime.compileQuotationStage
            [ Dinah.Runtime.allocators
              Js.Runtime.BigIntCore.operations.Raw
              Dinah.Runtime.coreOperations.Raw ]
    let renameMap =
        namedCore
        |> List.filter (fun (orig, fn) -> fn.Name <> orig)
        |> List.map (fun (orig, fn) -> fn.Name, orig)
        |> Map.ofList
    let renamedCoreFuns =
        (namedCore |> List.map (fun (orig, fn) -> { fn with Name = orig; Body = rewriteLowCalls renameMap fn.Body }))
        @ (extraCore |> List.map (fun fn -> { fn with Body = rewriteLowCalls renameMap fn.Body }))
    let coreExports = namedCore |> List.map fst

    // 2. Register & compile built-in shapes (ShapeInt..ShapeMessage).
    let shapeFuns = Dinah.Runtime.registerBuiltinShapes world emitStrLit

    let msgCallRecv = valId "mcrecv"
    let msgCallEnv = valId "mcenv"
    let msgCallTarget = valId "mctarget"
    let msgCallBody =
        emitDynamicArgsDispatch
            (HL.Var msgCallTarget)
            (HL.Op(IShr W64, [ dinahRtBuiltin "dinah_env_get" [ HL.Var msgCallEnv; rawLit 3L ]; rawLit 3L ]))
            (dinahRtBuiltin "dinah_env_get" [ HL.Var msgCallEnv; rawLit 1L ])
            (dinahRtBuiltin "dinah_env_get" [ HL.Var msgCallEnv; rawLit 2L ])
            1L
    let msgCallFn = Dinah.Runtime.compileHlToLowFunction "dinah_m_msg_call" [ msgCallRecv; msgCallEnv; msgCallTarget ] msgCallBody
    let msgTmpl = world.GetTemplate (world.GetShape ShapeMessage).TemplateId
    ignore (world.RegisterBuiltinShape(ShapeMessage, Array.append msgTmpl.Methods [| { SelectorId = world.InternSelector "call"; ArityFlags = encodeArity 1 false false; LiftedName = "dinah_m_msg_call"; EntryAddr = 0L } |]))

    let makeAotIterate shapeId liftedName sizeFn itemFn =
        let rId = valId "irecv"
        let eId = valId "ienv"
        let visId = valId "ivis"
        let szId = valId "isz"
        let iId = valId "ii"
        let vEntryId = intId "iventry"
        let vRecvId = valId "ivrecv"
        let vEnvId = valId "ivenv"
        let callSelId = world.InternSelector "call"
        let callArity = encodeArity 1 false false
        let callVisitor itemExpr =
            HL.Let([ vEntryId ], emitAotPicProbe (HL.Var visId) callSelId callArity,
                HL.Let([ vRecvId ], dinahRtBuiltin Pack.picRecvBuiltinName [],
                    HL.IfRawBool(
                        HL.Op(ICmp(W64, Ne), [ HL.Var vEntryId; rawLit 0L ]),
                        HL.Let([ vEnvId ], dinahRtBuiltin Pack.picEnvBuiltinName [],
                            runtimeValCall (HL.Var vEntryId) [ HL.Var vRecvId; HL.Var vEnvId; itemExpr ]),
                        emitSlowDispatch (HL.Var vRecvId) callSelId callArity [ itemExpr ])))
        let body =
            HL.Let([ szId ], dinahRtBuiltin sizeFn [ HL.Var rId ],
                HL.Let([ iId ], smiLit 0L,
                    HL.Loop(
                        HL.IfRawBool(
                            dinahRtBuiltin Pack.isTruthyBuiltinName [ dinahRtBuiltin "dinah_int_lt" [ HL.Var iId; HL.Var szId ] ],
                            HL.Seq(
                                callVisitor (dinahRtBuiltin itemFn [ HL.Var rId; HL.Var iId ]),
                                HL.Seq(HL.Set(iId, dinahRtBuiltin "dinah_int_add" [ HL.Var iId; smiLit 1L ]), HL.Continue 0)),
                            HL.Break(0, [ rawLit ValVoid ])))))
        let s = world.GetShape shapeId
        let t = world.GetTemplate s.TemplateId
        ignore (world.RegisterBuiltinShape(shapeId, Array.append t.Methods [| { SelectorId = world.InternSelector "iterate"; ArityFlags = encodeArity 1 false false; LiftedName = liftedName; EntryAddr = 0L } |]))
        Dinah.Runtime.compileHlToLowFunction liftedName [ rId; eId; visId ] body

    let iterListFn = makeAotIterate ShapeList "dinah_m_list_iterate" "dinah_list_size" "dinah_list_get"
    let iterTupleFn = makeAotIterate ShapeTuple "dinah_m_tuple_iterate" "dinah_tuple_size" "dinah_tuple_get"
    let iterStrFn = makeAotIterate ShapeString "dinah_m_str_iterate" "dinah_string_size" "dinah_string_at"

    let mapIterFn =
        let rId = valId "mirecv"
        let eId = valId "mienv"
        let visId = valId "mivis"
        let keysId = valId "mikeys"
        let szId = valId "misz"
        let iId = valId "mii"
        let vEntryId = intId "miventry"
        let vRecvId = valId "mivrecv"
        let vEnvId = valId "mivenv"
        let callSelId = world.InternSelector "call"
        let callArity = encodeArity 1 false false
        let body =
            HL.Let([ szId ], dinahRtBuiltin "dinah_env_get" [ HL.Var eId; rawLit 0L ],
                HL.Let([ keysId ], dinahRtBuiltin "dinah_env_get" [ HL.Var eId; rawLit 1L ],
                    HL.Let([ iId ], smiLit 0L,
                        HL.Loop(
                            HL.IfRawBool(
                                dinahRtBuiltin Pack.isTruthyBuiltinName [ dinahRtBuiltin "dinah_int_lt" [ HL.Var iId; HL.Var szId ] ],
                                (let keyExpr = dinahRtBuiltin "dinah_env_get" [ HL.Var keysId; HL.Op(IShr W64, [ HL.Var iId; rawLit 3L ]) ]
                                 HL.Seq(
                                    HL.Let([ vEntryId ], emitAotPicProbe (HL.Var visId) callSelId callArity,
                                        HL.Let([ vRecvId ], dinahRtBuiltin Pack.picRecvBuiltinName [],
                                            HL.IfRawBool(
                                                HL.Op(ICmp(W64, Ne), [ HL.Var vEntryId; rawLit 0L ]),
                                                HL.Let([ vEnvId ], dinahRtBuiltin Pack.picEnvBuiltinName [],
                                                    runtimeValCall (HL.Var vEntryId) [ HL.Var vRecvId; HL.Var vEnvId; keyExpr ]),
                                                emitSlowDispatch (HL.Var vRecvId) callSelId callArity [ keyExpr ]))),
                                    HL.Seq(HL.Set(iId, dinahRtBuiltin "dinah_int_add" [ HL.Var iId; smiLit 1L ]), HL.Continue 0))),
                                HL.Break(0, [ rawLit ValVoid ]))))))
        let ms = world.GetShape ShapeMap
        let mt = world.GetTemplate ms.TemplateId
        ignore (world.RegisterBuiltinShape(ShapeMap, Array.append mt.Methods [| { SelectorId = world.InternSelector "iterate"; ArityFlags = encodeArity 1 false false; LiftedName = "dinah_m_map_iterate"; EntryAddr = 0L } |]))
        Dinah.Runtime.compileHlToLowFunction "dinah_m_map_iterate" [ rId; eId; visId ] body

    let throwErrMsgId = valId "errMsg"
    let throwErrFn = Dinah.Runtime.compileHlToLowFunction "dinah_throw_error" [ throwErrMsgId ] (HL.Throw(0, [ HL.Var throwErrMsgId ]))

    let allShapeFuns = shapeFuns @ [ msgCallFn; iterListFn; iterTupleFn; iterStrFn; mapIterFn; throwErrFn ]
    let shapeExports = allShapeFuns |> List.map (fun f -> f.Name)
    let rtMainHl : HL.Module =
        { Main =
            dinahRtBuiltin "dinah_set_root"
                [ rawLit 0L
                  dinahRtBuiltin "dinah_make_object"
                      [ dinahRtBuiltin "dinah_get_root" [ rawLit 0L ]
                        rawLit ValNull
                        rawLit ValNull ] ] }
    let rtMainLow = rtMainHl |> Pipeline.compile |> Linearity.linearizeProgram |> (fun p -> LowerToLowIR.lowerProgram p false true) |> LowIROptimize.optimizeProgram
    let prog : LowIR.Program =
        { Functions = renamedCoreFuns @ allShapeFuns @ rtMainLow.Functions
          Main = rtMainLow.Main }
    let aotTarget = { Arch = arch; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
    let aotOpts : LowCodeGen.AotCompileOptions =
        { Target = aotTarget
          ExportedSymbols = Set.ofList ("<main>" :: coreExports @ shapeExports)
          ExternalBuiltinSymbols = Map.empty
          GcTrampolineSymbol = Some "rt_gc"
          HeapExhaustedSymbol = Some "rt_oom"
          OldAllocSymbol = None
          DropUnreachableFunctions = false
          NoAllocSysVExports = [] }
    let m =
        CompileTarget.withTarget aotTarget (fun () ->
            LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty prog false aotOpts)
    let meta = buildDinahMetaBlob world m (getPicCount ()) [] true
    let m = appendHeapLiteralsBlob m relPool.Bytes
    let m = appendRodataBlob m DinahMetaSymbol meta
    if arch = Target.X64 then
        lowerToPurePicGot [ DinahDynFuncBaseSymbol; DinahDynLitBaseSymbol; DinahPicBaseSymbol; DinahModCtxSymbol ] m
    else
        appendRodataPatchSlots m [ DinahDynFuncBaseSymbol; DinahDynLitBaseSymbol; DinahPicBaseSymbol; DinahModCtxSymbol ]

/// Compile a Dinah `require ...` unit to a relocatable dynamic `.rbo` module.
/// `<main>` reads the provider object from strong root slot `0` (`dinah_get_root 0L`),
/// projects only its declared `require` bindings, runs the unit body, and writes the
/// return value back to strong root slot `0` (`dinah_set_root 0L result`).
let compileUnitToDynamicRbo (arch: Target.Arch) (label: string) (unitSource: string) : AotModule =
    Dinah.Runtime.ensureRegistered ()
    use world = new DinahWorld()
    let relPool = DinahRelLitPool()
    let aotHooks, getPicCount = makeAotHooks relPool
    let _, _, emitSlowDispatch, _, emitSpreadDispatch = makeAotDispatchHelpers world aotHooks
    let reqs, bodyAst = Dinah.Parser.parseUnit label unitSource
    let errs = Dinah.Validate.validateExpr bodyAst
    if not errs.IsEmpty then failwithf "Dinah validation error(s): %s" (String.concat "; " errs)
    let bodyCore = Dinah.LowerSyntax.lowerExpr bodyAst
    let envName = "$unit_env"
    let envBind =
        List.foldBack
            (fun req acc -> Dinah.Core.Let(req, Dinah.Core.Send(Dinah.Core.Ident envName, req, [], None), acc))
            reqs
            bodyCore
    let dinahRtBuiltin name args = HL.SemanticBuiltin(semanticBuiltinRef DinahSemantics name, args)
    let loweredUnit = ToHighLang.lowerProgramAot world reqs (Dinah.Core.Let(envName, Dinah.Core.Literal Dinah.Literal.Null, envBind)) emitSlowDispatch emitSpreadDispatch aotHooks
    // Replace the top-level `Let([unitEnvId], Lit ValNull, rest)` with `Let([unitEnvId], dinah_get_root 0L, rest)`
    // and wrap the whole expression with `dinah_set_root 0L (...)`.
    let patchedMain =
        match loweredUnit.Main with
        | HL.Let(names, HL.Lit(HL.LInt v), rest) when v = ValNull ->
            HL.Let(names, dinahRtBuiltin "dinah_get_root" [ HL.Lit(HL.LInt 0L) ],
                dinahRtBuiltin "dinah_set_root" [ HL.Lit(HL.LInt 0L); rest ])
        | other ->
            dinahRtBuiltin "dinah_set_root" [ HL.Lit(HL.LInt 0L); other ]
    let methodFuns =
        loweredUnit.Methods
        |> Array.toList
        |> List.map (fun m -> Dinah.Runtime.compileHlToLowFunction m.Name m.Params m.Body)
    let mainMod : HL.Module = { Main = patchedMain }
    let mainLow = mainMod |> Pipeline.compile |> Linearity.linearizeProgram |> (fun p -> LowerToLowIR.lowerProgram p false true) |> LowIROptimize.optimizeProgram
    let combined : LowIR.Program =
        { Functions = methodFuns @ mainLow.Functions
          Main = mainLow.Main }
    let aotTarget = { Arch = arch; Gc = GcPolicy.semispaceCheney; Link = AotSymbolic }
    let aotOpts : LowCodeGen.AotCompileOptions =
        { Target = aotTarget
          ExportedSymbols = Set.ofList ("<main>" :: loweredUnit.MethodNames)
          ExternalBuiltinSymbols = Map.empty
          GcTrampolineSymbol = Some "rt_gc"
          HeapExhaustedSymbol = Some "rt_oom"
          OldAllocSymbol = None
          DropUnreachableFunctions = false
          NoAllocSysVExports = [] }
    let m =
        CompileTarget.withTarget aotTarget (fun () ->
            LowCodeGen.compileProgramToAotModule BuiltinRegistry.empty combined false aotOpts)
    let meta = buildDinahMetaBlob world m (getPicCount ()) reqs false
    let m = appendHeapLiteralsBlob m relPool.Bytes
    let m = appendRodataBlob m DinahMetaSymbol meta
    if arch = Target.X64 then
        lowerToPurePicGot [ DinahDynFuncBaseSymbol; DinahDynLitBaseSymbol; DinahPicBaseSymbol; DinahModCtxSymbol ] m
    else
        appendRodataPatchSlots m [ DinahDynFuncBaseSymbol; DinahDynLitBaseSymbol; DinahPicBaseSymbol; DinahModCtxSymbol ]
