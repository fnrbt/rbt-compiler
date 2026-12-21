local function nuget(id)
    return function(_)
        return {
            output = "package",
            base = "set -euo pipefail; python3 .forge/publish-nuget " .. id,
            packages = {
                read = { { registry = "41021897", ecosystem = "nuget" } },
                publish = { { registry = "41021897", ecosystem = "nuget", mode = "explicit", prefix = id } },
            },
        }
    end
end

return {
    select = function(ctx)
        if string.match(ctx.ref_name, "^refs/tags/v%d+%.%d+%.%d+") then
            return {
                "publish-asm",
                "publish-core",
                "publish-fsharp",
                "publish-fsharp-frontend-core",
                "publish-fsharp-frontend",
                "publish-javascript",
                "publish-js-quote-runtime",
                "publish-js",
                "publish-fsharp-runtime",
                "publish-wasm",
                "publish-stdlib",
            }
        end
        return {}
    end,
    ["publish-asm"] = nuget("Rbt.Compiler.Asm"),
    ["publish-core"] = nuget("Rbt.Compiler.Core"),
    ["publish-fsharp"] = nuget("Rbt.Compiler.FSharp"),
    ["publish-fsharp-frontend-core"] = nuget("Rbt.Compiler.FSharpFrontend.Core"),
    ["publish-fsharp-frontend"] = nuget("Rbt.Compiler.FSharpFrontend"),
    ["publish-javascript"] = nuget("Rbt.Compiler.JavaScript"),
    ["publish-js-quote-runtime"] = nuget("Rbt.Compiler.JsQuoteRuntime"),
    ["publish-js"] = nuget("Rbt.Compiler.Js"),
    ["publish-fsharp-runtime"] = nuget("Rbt.Compiler.FSharpRuntime"),
    ["publish-wasm"] = nuget("Rbt.Compiler.Wasm"),
    ["publish-stdlib"] = nuget("Rbt.Stdlib"),
}
