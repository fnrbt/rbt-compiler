// Exit status is the failing line minus 40 (run.sh adds it back). Keep every
// CHECK between lines 41 and 165 so that a status is nonzero and cannot be
// confused with a shell or signal status.
#ifdef _WIN32
__declspec(dllimport) void *LoadLibraryA(const char *);
__declspec(dllimport) void *GetProcAddress(void *, const char *);
__declspec(dllimport) __attribute__((noreturn)) void ExitProcess(unsigned);
int _fltused = 1;
#define OPEN() LoadLibraryA("example.dll")
#define SYM(name) GetProcAddress(library, name)
#else
#include <dlfcn.h>
#include <pthread.h>
#include <stdio.h>
static void *open_library(void) {
    void *library = dlopen("./lib.so", RTLD_NOW | RTLD_LOCAL);
    if (!library) fprintf(stderr, "%s\n", dlerror());
    return library;
}
#define OPEN() open_library()
#define SYM(name) dlsym(library, name)
#endif

// Calling convention of exports without an explicit ABI; run.sh overrides it.
#ifndef DEFAULT_ABI
#define DEFAULT_ABI
#endif

#define CHECK(x) do { if (!(x)) return __LINE__ - 40; } while (0)
#define LOAD(type, var, name) type var = (type)SYM(name); CHECK(var)

#define PARAMS int i1, double d1, int i2, double d2, int i3, double d3, \
    int i4, double d4, int i5, double d5, int i6, double d6, \
    int i7, double d7, int i8, double d8, double d9, double d10
#define ARGS 11, 0.5, -12, 1.25, 13, -2.5, -14, 3.75, 15, 4.5, -16, -5.25, \
    17, 6.5, -18, 7.75, -8.5, 9.25

typedef int (DEFAULT_ABI *add_fn)(int, int);
typedef double (DEFAULT_ABI *mixed_fn)(PARAMS);
typedef double (__attribute__((sysv_abi)) *sysv_fn)(PARAMS);
typedef double (__attribute__((ms_abi)) *win64_fn)(PARAMS);
typedef float (DEFAULT_ABI *pick_f32_fn)(float, int, float, float, float);
typedef long long (DEFAULT_ABI *narrow_fn)(signed char, unsigned char, short,
                                           unsigned short, int, unsigned);
typedef signed char (DEFAULT_ABI *next_i8_fn)(signed char);
typedef unsigned short (DEFAULT_ABI *next_u16_fn)(unsigned short);
typedef int (DEFAULT_ABI *callback_fn)(int);
typedef callback_fn (DEFAULT_ABI *get_callback_fn)(void);
typedef int (DEFAULT_ABI *churn_fn)(int);

static double weigh(PARAMS) {
    return i1 * 1.0 + d1 * 2.0 + i2 * 3.0 + d2 * 4.0 + i3 * 5.0 + d3 * 6.0
        + i4 * 7.0 + d4 * 8.0 + i5 * 9.0 + d5 * 10.0 + i6 * 11.0 + d6 * 12.0
        + i7 * 13.0 + d7 * 14.0 + i8 * 15.0 + d8 * 16.0 + d9 * 17.0 + d10 * 18.0;
}

#ifndef _WIN32
// Static, so a worker left at the barrier by a failed CHECK stays valid.
static pthread_barrier_t barrier;
static churn_fn race_churn;

static void *race_worker(void *unused) {
    (void)unused;
    int rc = pthread_barrier_wait(&barrier);
    if (rc && rc != PTHREAD_BARRIER_SERIAL_THREAD) return &barrier;
    for (int call = 0; call < 32; call++) race_churn(128);
    return NULL;
}

// The first managed calls race to initialize the runtime, then allocate 64 MB.
static int race(void) {
    void *library = OPEN();
    CHECK(library);
    race_churn = (churn_fn)SYM("churn");
    CHECK(race_churn);
    pthread_t threads[4];
    CHECK(!pthread_barrier_init(&barrier, NULL, 4));
    for (int i = 0; i < 4; i++)
        CHECK(!pthread_create(&threads[i], NULL, race_worker, NULL));
    for (int i = 0; i < 4; i++) {
        void *failed;
        CHECK(!pthread_join(threads[i], &failed));
        CHECK(!failed);
    }
    CHECK(!pthread_barrier_destroy(&barrier));
    CHECK(race_churn(0) == 4 * 32 * 8256); // each call adds sum(1..128)
    CHECK(!dlclose(library));
    return 0;
}
#endif

static int run(void) {
    void *library = OPEN();
    CHECK(library);

    // On Linux this is a reload after race(), so state must start fresh.
    LOAD(churn_fn, churn, "churn");
    CHECK(churn(0) == 0);

    LOAD(add_fn, add, "add");
    CHECK(add(40, 2) == 42);
    CHECK(add(-50, 8) == -42);
    CHECK(!SYM("managedAdd"));

    LOAD(mixed_fn, mixed, "mixed");
    CHECK(mixed(ARGS) == weigh(ARGS));
    LOAD(sysv_fn, via_sysv, "via_sysv");
    CHECK(via_sysv(ARGS) == 1000.0 + weigh(ARGS));
    LOAD(win64_fn, via_win64, "via_win64");
    CHECK(via_win64(ARGS) == 2000.0 + weigh(ARGS));

    LOAD(pick_f32_fn, pick_f32, "pick_f32");
    CHECK(pick_f32(0.375f, 0, -1.25f, 2.5f, -3.0625f) == 0.375f);
    CHECK(pick_f32(0.375f, 1, -1.25f, 2.5f, -3.0625f) == -1.25f);
    CHECK(pick_f32(0.375f, 2, -1.25f, 2.5f, -3.0625f) == 2.5f);
    CHECK(pick_f32(0.375f, 3, -1.25f, 2.5f, -3.0625f) == -3.0625f);

    LOAD(narrow_fn, narrow, "narrow");
    CHECK(narrow(-128, 255, -32768, 65535, -2147483647 - 1, 4294967295u) ==
          -128LL + 255LL * 3 - 32768LL * 5 + 65535LL * 7
          - 2147483648LL * 11 + 4294967295LL * 13);
    LOAD(next_i8_fn, next_i8, "next_i8");
    CHECK(next_i8(-2) == -1);
    CHECK(next_i8(127) == -128);
    LOAD(next_u16_fn, next_u16, "next_u16");
    CHECK(next_u16(65534) == 65535);
    CHECK(next_u16(65535) == 0);

    CHECK(!SYM("callback"));
    LOAD(get_callback_fn, get_callback, "get_callback");
    callback_fn callback = get_callback();
    CHECK(callback);
    CHECK(callback(7) == 22);

    // 10 calls * 1024 arrays * 4 KB = 40 MB; each call adds sum(1..1024).
    for (int call = 1; call <= 10; call++)
        CHECK(churn(1024) == call * 524800);
    CHECK(callback(-7) == -20);
    return 0;
}

#ifdef _WIN32
void start(void) { ExitProcess((unsigned)run()); }
#else
int main(void) {
    int status = race();
    return status ? status : run();
}
#endif
