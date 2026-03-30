module Js.Runtime.HostInterop

/// Small shared host ABI for JS-facing native values.
/// This is intentionally below any specific compiler tier:
/// - baseline-v2 can interpret through it
/// - existing/optimizing paths can target the same contracts later

type HostRef = {
    Kind: string
    Id: int64
}

type HostCallContext<'Value> = {
    InvokeJs: 'Value -> 'Value -> 'Value list -> 'Value
}

type HostCallable<'Value> = {
    Name: string option
    Call: HostCallContext<'Value> -> 'Value -> 'Value list -> 'Value
    Construct: (HostCallContext<'Value> -> 'Value list -> 'Value) option
}

type HostObject<'Value> = {
    Ref: HostRef
    Name: string option
    TryGet: string -> 'Value option
    Prototype: 'Value option
    Set: (string -> 'Value -> unit) option
}
