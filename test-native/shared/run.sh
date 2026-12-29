#!/usr/bin/env bash
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
rbtc=${RBTC:-$here/../../rbtc/bin/Debug/net10.0/rbtc}
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

run_consumer() {
    local label=$1 status=0
    shift
    (cd "$tmp" && "$@") || status=$?
    if ((status)); then
        echo "FAIL $label: exit $status (consumer.c line $((status + 40)) if exit is below 126)" >&2
        exit 1
    fi
    echo "PASS $label"
}

status=0
"$rbtc" --shared --target x86_64-linux -o "$tmp/rejected.so" \
    "$here/Rejected.fs" >"$tmp/rejected.log" 2>&1 || status=$?
if ((status == 0)) || ! grep -Fq 'unsupported ABI type' "$tmp/rejected.log"; then
    echo "FAIL rejected: exit $status, expected failure with 'unsupported ABI type'" >&2
    cat "$tmp/rejected.log" >&2
    exit 1
fi
echo "PASS rejected"

"$rbtc" --shared --target x86_64-linux -o "$tmp/lib.so" "$here/Shared.fs"
clang -O1 -Wall "$here/consumer.c" -o "$tmp/consumer" -pthread -ldl
run_consumer x86_64-linux ./consumer

"$rbtc" --shared --target x86_64-linux --abi win64 -o "$tmp/lib.so" "$here/Shared.fs"
clang -O1 -Wall '-DDEFAULT_ABI=__attribute__((ms_abi))' \
    "$here/consumer.c" -o "$tmp/consumer" -pthread -ldl
run_consumer "x86_64-linux --abi win64" ./consumer

"$rbtc" --shared --target x86_64-windows -o "$tmp/example.dll" "$here/Shared.fs"
cat >"$tmp/kernel32.def" <<'EOF'
LIBRARY kernel32.dll
EXPORTS
LoadLibraryA
GetProcAddress
ExitProcess
EOF
llvm-dlltool -m i386:x86-64 -d "$tmp/kernel32.def" -l "$tmp/kernel32.lib"
clang --target=x86_64-pc-windows-msvc -ffreestanding -O1 -Wall \
    -c "$here/consumer.c" -o "$tmp/consumer.obj"
lld-link /nodefaultlib /entry:start /subsystem:console \
    "/out:$tmp/consumer.exe" "$tmp/consumer.obj" "$tmp/kernel32.lib"
run_consumer x86_64-windows "${WINE:-wine}" ./consumer.exe
