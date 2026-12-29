// Freestanding Windows client of tiny.dll. Prints the line of the first failed
// CHECK and exits 1. run-noheap.sh defines FIXED_BASE for the /fixed library.
#include "tiny.h"

#define IMPORT __declspec(dllimport)
IMPORT void *LoadLibraryA(const char *);
IMPORT void *GetProcAddress(void *, const char *);
IMPORT void *CreateEventA(void *, int manual, int signaled, const char *);
IMPORT int SetEvent(void *);
IMPORT void *CreateThread(void *, unsigned long long stack, unsigned (*)(void *), void *, unsigned flags, unsigned *id);
IMPORT unsigned WaitForSingleObject(void *, unsigned ms);
IMPORT int GetExitCodeThread(void *, unsigned *);
IMPORT void *GetStdHandle(unsigned);
IMPORT int WriteFile(void *, const void *, unsigned, unsigned *, void *);
IMPORT __attribute__((noreturn)) void ExitProcess(unsigned);

#define CHECK(x) do { if (!(x)) return __LINE__; } while (0)

enum { THREADS = 4, ROUNDS = 2000, DEPTH = 12, MEET_MS = 10000, JOIN_MS = 60000 };
enum { MAX_IMAGE = 0x10000 }; // no room for a heap window

static i64 (*tiny_mix5)(i64, i64, i64, i64, i64);
static i64 (*tiny_mix8)(i64, i64, i64, i64, i64, i64, i64, i64);
static i64 (*tiny_weigh)(i64, i64);
static i64 (*tiny_via_export)(i64, i64, i64, i64, i64, i64);
static i64 (*tiny_meet)(Tiny *, hook_fn, void *, i64, i64, i64);
static void (*tiny_fill_vtable)(TinyVtbl *);
static TinyVtbl vtable;

// C models of Tiny.fs and tiny_glue.c.
static i64 mix5(i64 a, i64 b, i64 c, i64 d, i64 e) {
    return a + 2 * b + 4 * c + 8 * d + 16 * e;
}
static i64 mix8(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f, i64 g, i64 h) {
    return mix5(a, b, c, d, e) + 32 * f + 64 * g + 128 * h;
}
static i64 expect_mix5(i64 a, i64 b, i64 c, i64 d, i64 e) {
    return 3 * mix5(a, b, c, d, e) + mix5(e, d, c, b, a) + a - e;
}
static i64 expect_mix8(i64 a, i64 b, i64 c, i64 d, i64 e, i64 f, i64 g, i64 h) {
    return 3 * mix8(a, b, c, d, e, f, g, h) + mix8(h, g, f, e, d, c, b, a) + a - h;
}
static i64 weigh(i64 x, i64 y) { return 5 * x - y; }
static i64 expect_nest(i64 *count, i64 depth, i64 x, i64 a, i64 b, i64 c) {
    i64 entries = ++*count;
    if (depth == 0) return x + a - 2 * b + 4 * c;
    i64 inner = expect_nest(count, depth - 1, 3 * x + entries, b, c, a) + 1000;
    return 2 * inner + 7 * depth + x - a + 3 * b - 5 * c + entries;
}

// Every thread must be inside F# at once for a meeting to succeed. A library
// that serializes entry keeps the others out, so the wait times out.
typedef struct {
    int arrived;
    void *all_here;
} Meeting;

typedef struct {
    Tiny object;
    i64 id;
} Worker;

static Meeting meetings[2];
static Worker workers[THREADS];

static i64 rendezvous(void *arg) {
    Meeting *meeting = arg;
    if (__atomic_add_fetch(&meeting->arrived, 1, __ATOMIC_SEQ_CST) == THREADS)
        SetEvent(meeting->all_here);
    return WaitForSingleObject(meeting->all_here, MEET_MS) == 0;
}

static unsigned work(void *arg) {
    Worker *worker = arg;
    Tiny *object = &worker->object;
    i64 a = 100 + worker->id, b = -200 - 3 * worker->id, c = 300 + 7 * worker->id;
    // A met hook returns 1 and glue_call_hook adds 1.
    i64 met = 2 * 1000 + 3 * a + 5 * b - c + object->factor;
    CHECK(tiny_meet(object, rendezvous, &meetings[0], a, b, c) == met);
    CHECK(object->vtbl->meet(object, rendezvous, &meetings[1], a, b, c) == met + 1);

    i64 entries = object->entries;
    for (i64 i = 0; i < ROUNDS; i++) {
        i64 expected = expect_nest(&entries, DEPTH, i, a, b, c);
        CHECK(object->vtbl->nest(object, DEPTH, i, a, b, c) == expected);
        CHECK(object->entries == entries);
        CHECK(tiny_mix8(a, b, c, i, -i, c, b, a) == expect_mix8(a, b, c, i, -i, c, b, a));
    }
    return 0;
}

static unsigned check_image(const char *image) {
    const char *pe = image + *(const int *)(image + 0x3c);
    CHECK(*(const unsigned *)pe == 0x4550); // "PE\0\0"
    const char *optional = pe + 24;
    CHECK(*(const unsigned short *)optional == 0x20b); // PE32+
    unsigned size_of_image = *(const unsigned *)(optional + 56);
    CHECK(size_of_image > 0 && size_of_image <= MAX_IMAGE);
#ifdef FIXED_BASE
    CHECK((unsigned long long)image == FIXED_BASE);
#endif
    return 0;
}

static unsigned run(void) {
    void *library = LoadLibraryA("tiny.dll");
    CHECK(library);
    unsigned line = check_image(library);
    if (line) return line;

    CHECK((tiny_mix5 = GetProcAddress(library, "tiny_mix5")));
    CHECK((tiny_mix8 = GetProcAddress(library, "tiny_mix8")));
    CHECK((tiny_weigh = GetProcAddress(library, "tiny_weigh")));
    CHECK((tiny_via_export = GetProcAddress(library, "tiny_via_export")));
    CHECK((tiny_meet = GetProcAddress(library, "tiny_meet")));
    CHECK((tiny_fill_vtable = GetProcAddress(library, "tiny_fill_vtable")));
    CHECK(!GetProcAddress(library, "scaleMethod"));
    CHECK(!GetProcAddress(library, "glue_mix8"));

    const i64 big = 0x123456789abLL; // needs all 64-bit paths
    CHECK(tiny_mix5(11, -12, 13, -14, 15) == expect_mix5(11, -12, 13, -14, 15));
    CHECK(tiny_mix5(big, -big, 3, big + 1, -big - 2) == expect_mix5(big, -big, 3, big + 1, -big - 2));
    CHECK(tiny_mix8(11, -12, 13, -14, 15, -16, 17, -18) == expect_mix8(11, -12, 13, -14, 15, -16, 17, -18));
    CHECK(tiny_mix8(1, 2, 3, 4, big, -big, big + 5, -big - 6) ==
          expect_mix8(1, 2, 3, 4, big, -big, big + 5, -big - 6));

    CHECK(tiny_weigh(big, 7) == weigh(big, 7));
    CHECK(tiny_via_export(2, -3, 5, -7, 11, -13) ==
          2 * (weigh(2, -3) + 2 * weigh(5, -7) + 3 * weigh(11, -13)) + 2 + 13);

    tiny_fill_vtable(&vtable);
    CHECK(vtable.scale && vtable.nest && vtable.meet);
    static Tiny object;
    object.vtbl = &vtable;
    object.factor = -9;
    CHECK(object.vtbl->scale(&object, big) == 1 - 9 * big);
    CHECK(object.vtbl->scale(&object, -4) == 2 + 36);
    CHECK(object.entries == 2);
    i64 entries = 2;
    i64 expected = expect_nest(&entries, DEPTH, 17, 19, -23, 29);
    CHECK(object.vtbl->nest(&object, DEPTH, 17, 19, -23, 29) == expected);
    CHECK(object.entries == entries && entries == 2 + DEPTH + 1);

    for (int i = 0; i < 2; i++)
        CHECK((meetings[i].all_here = CreateEventA(0, 1, 0, 0)));
    void *threads[THREADS];
    for (int i = 0; i < THREADS; i++) {
        workers[i].id = i;
        workers[i].object.vtbl = &vtable;
        workers[i].object.factor = 40 + i;
        CHECK((threads[i] = CreateThread(0, 0, work, &workers[i], 0, 0)));
    }
    for (int i = 0; i < THREADS; i++) {
        unsigned failed_line;
        CHECK(WaitForSingleObject(threads[i], JOIN_MS) == 0);
        CHECK(GetExitCodeThread(threads[i], &failed_line));
        if (failed_line) return failed_line;
        CHECK(workers[i].object.entries == ROUNDS * (DEPTH + 1));
    }
    return 0;
}

static void report(unsigned line) {
    char text[] = "tiny_consumer.c:0000: check failed\n";
    for (int i = 19; i >= 16; i--, line /= 10) text[i] = (char)('0' + line % 10);
    unsigned written;
    WriteFile(GetStdHandle(-11), text, sizeof text - 1, &written, 0);
}

void start(void) {
    unsigned line = run();
    if (line) report(line);
    ExitProcess(line != 0);
}
