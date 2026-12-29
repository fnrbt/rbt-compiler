#!/usr/bin/env bash
# Heap-free Windows DLLs with C glue: linked by rbtc, and linked externally from
# rbtc's object file at a fixed base.
set -euo pipefail

here=$(cd -- "$(dirname -- "${BASH_SOURCE[0]}")" && pwd)
rbtc=${RBTC:-$here/../../rbtc/bin/Debug/net10.0/rbtc}
base=0x8000e00000
tmp=$(mktemp -d)
trap 'rm -rf -- "$tmp"' EXIT

compile_c() {
    clang --target=x86_64-pc-windows-msvc -ffreestanding -O1 -Wall -c "$@"
}

# Runs $tmp/$1/consumer.exe against $tmp/$1/tiny.dll. The remaining arguments go to clang.
run_consumer() {
    local label=$1 status=0
    local dir=$tmp/$label
    shift
    compile_c "$@" "$here/tiny_consumer.c" -o "$dir/consumer.obj"
    lld-link /nodefaultlib /entry:start /subsystem:console \
        "/out:$dir/consumer.exe" "$dir/consumer.obj" "$tmp/kernel32.lib"
    (cd "$dir" && timeout -s KILL 180 "${WINE:-wine}" ./consumer.exe) || status=$?
    if ((status)); then
        echo "FAIL $label: exit $status (137 is a timeout)" >&2
        exit 1
    fi
    echo "PASS $label"
}

# Exit 1 is a compile error; 2 would be a usage error. The control shows that
# only --no-heap makes the source invalid.
reject() {
    local label=$1 status=0
    shift
    "$rbtc" --shared --target x86_64-windows "$@" \
        -o "$tmp/control.dll" "$here/TinyRejected.fs"
    "$rbtc" --shared --no-heap --target x86_64-windows "$@" \
        -o "$tmp/rejected.dll" "$here/TinyRejected.fs" >"$tmp/rejected.log" 2>&1 || status=$?
    if ((status != 1)) || ! grep -Eiq 'alloc|heap' "$tmp/rejected.log" || [[ -e $tmp/rejected.dll ]]; then
        echo "FAIL $label: exit $status, expected exit 1, an allocation error and no DLL" >&2
        cat "$tmp/rejected.log" >&2
        exit 1
    fi
    echo "PASS $label"
}

reject rejected-allocation
reject rejected-initializer --define INITIALIZER

cat >"$tmp/kernel32.def" <<'EOF'
LIBRARY kernel32.dll
EXPORTS
LoadLibraryA
GetProcAddress
CreateEventA
SetEvent
CreateThread
WaitForSingleObject
GetExitCodeThread
GetStdHandle
WriteFile
ExitProcess
EOF
llvm-dlltool -m i386:x86-64 -d "$tmp/kernel32.def" -l "$tmp/kernel32.lib"
compile_c "$here/tiny_glue.c" -o "$tmp/glue.obj"

mkdir "$tmp/link-object" "$tmp/emit-obj"

"$rbtc" --shared --no-heap --target x86_64-windows --link-object "$tmp/glue.obj" \
    -o "$tmp/link-object/tiny.dll" "$here/Tiny.fs"
run_consumer link-object

"$rbtc" --shared --no-heap --target x86_64-windows --emit-obj \
    -o "$tmp/emit-obj/tiny.obj" "$here/Tiny.fs"
cat >"$tmp/emit-obj/tiny.def" <<'EOF'
LIBRARY tiny.dll
EXPORTS
tiny_fill_vtable
tiny_meet
tiny_mix5
tiny_mix8
tiny_via_export
tiny_weigh
EOF
lld-link /dll /machine:x64 /fixed "/base:$base" /noentry /nodefaultlib /noimplib \
    "/def:$tmp/emit-obj/tiny.def" "/out:$tmp/emit-obj/tiny.dll" \
    "$tmp/emit-obj/tiny.obj" "$tmp/glue.obj"
run_consumer emit-obj "-DFIXED_BASE=${base}ull"
