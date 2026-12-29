// COM-like object shared by Tiny.fs, tiny_glue.c and tiny_consumer.c.
typedef long long i64;
typedef i64 (*hook_fn)(void *);
typedef struct Tiny Tiny;

// Filled by tiny_fill_vtable with private F# callbacks.
typedef struct {
    i64 (*scale)(Tiny *, i64 x);
    i64 (*nest)(Tiny *, i64 depth, i64 x, i64 a, i64 b, i64 c);
    i64 (*meet)(Tiny *, hook_fn, void *arg, i64 a, i64 b, i64 c);
} TinyVtbl;

struct Tiny {
    TinyVtbl *vtbl;
    i64 factor;
    i64 entries;
};
