module Rejected

[<System.Runtime.InteropServices.UnmanagedCallersOnly(EntryPoint="rejected")>]
let rejected (text: string) : int = text.Length
