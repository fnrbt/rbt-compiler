module Js.Runtime.HostInteropRegistry

type DomHooks = {
    mutable GetElementById: (string -> int) option
    mutable GetBody: (unit -> int) option
    mutable QuerySelector: (string -> int) option
    mutable QuerySelectorAllCount: (int -> string -> int) option
    mutable QuerySelectorAllNth: (int -> string -> int -> int) option
    mutable Matches: (int -> string -> bool) option
    mutable GetComputedStyle: (int -> string -> string option) option
    mutable GetAttribute: (int -> string -> string option) option
    mutable SetAttribute: (int -> string -> string -> bool) option
    mutable GetTextContent: (int -> string) option
    mutable SetTextContent: (int -> string -> bool) option
}

let private domHooks = {
    GetElementById = None
    GetBody = None
    QuerySelector = None
    QuerySelectorAllCount = None
    QuerySelectorAllNth = None
    Matches = None
    GetComputedStyle = None
    GetAttribute = None
    SetAttribute = None
    GetTextContent = None
    SetTextContent = None
}

let getDomHooks () = domHooks

let clearDomHooks () =
    domHooks.GetElementById <- None
    domHooks.GetBody <- None
    domHooks.QuerySelector <- None
    domHooks.QuerySelectorAllCount <- None
    domHooks.QuerySelectorAllNth <- None
    domHooks.Matches <- None
    domHooks.GetComputedStyle <- None
    domHooks.GetAttribute <- None
    domHooks.SetAttribute <- None
    domHooks.GetTextContent <- None
    domHooks.SetTextContent <- None
