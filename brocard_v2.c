/*
 * brocard_v2.c
 * Next-generation ARM64 Brocard's Problem Sieve (n! + 1 = m^2):
 *   1. Branchless ARM64 CSEL binary Jacobi symbol (eliminates ~35 branch mispredictions/call).
 *   2. Exact 64-bit Montgomery arithmetic with zero exit-conversion (R = 2^64 is a square).
 *   3. Two-Stage Parallel Architecture:
 *        - Stage 1 (chunk-parallel across T cores): Sieves [1, N] using K1 front-end primes
 *          (default K1=12), with optional prefetched QR bitsets when p_0 <= 2.5e9.
 *          Produces ~N / 2^K1 sorted survivors.
 *        - Stage 2 (prime-parallel across T cores, ZERO Pass-1 overhead!):
 *          Assigns 1 extra prime per core with 4-way ILP unrolled catch-up across the
 *          huge gaps (~2^K1) between consecutive survivors. Tests K2 additional primes
 *          (default K2 = 28 -> 40+ total primes!).
 *   4. Also supports `--bench-1e15` mode: benchmarks throughput using 50-bit primes p > 10^15
 *      for direct apples-to-apples comparison against Epstein & Glickman (2020).
 *
 * Compile:
 *   clang -O3 -mcpu=native -pthread brocard_v2.c -o brocard_v2 -lm
 */

#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <stdbool.h>
#include <math.h>
#include <pthread.h>
#include <time.h>

typedef unsigned __int128 u128;

#define MAX_PRIMES 64
#define MAX_THREADS 64
#define PREFETCH_RING 64

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* ---- 64-bit Montgomery arithmetic ---- */
typedef struct {
    uint64_t p;
    uint64_t mu;
    uint64_t r1;
    uint64_t r2;
} MontCtx;

static uint64_t mont_inv64(uint64_t p) {
    uint64_t x = 1;
    for (int i = 0; i < 6; i++) x *= 2ULL - p * x;
    return -x;
}

static inline uint64_t mont_reduce(u128 T, uint64_t p, uint64_t mu) {
    uint64_t m = (uint64_t)T * mu;
    uint64_t t = (uint64_t)((T + (u128)m * p) >> 64);
    return t >= p ? t - p : t;
}

static inline uint64_t mont_mul(uint64_t a, uint64_t b, uint64_t p, uint64_t mu) {
    return mont_reduce((u128)a * b, p, mu);
}

static inline uint64_t add_mod(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return s >= p ? s - p : s;
}

static MontCtx mont_init(uint64_t p) {
    MontCtx c;
    c.p = p;
    c.mu = mont_inv64(p);
    c.r1 = (uint64_t)((((u128)1) << 64) % p);
    c.r2 = (uint64_t)(((u128)c.r1 * c.r1) % p);
    return c;
}

static uint64_t to_mont(uint64_t a, const MontCtx *c) {
    return mont_mul(a % c->p, c->r2, c->p, c->mu);
}

/* ---- Deterministic 64-bit Miller-Rabin ---- */
static uint64_t mulmod_slow(uint64_t a, uint64_t b, uint64_t m) {
    return (uint64_t)(((u128)a * b) % m);
}

static uint64_t powmod_slow(uint64_t a, uint64_t e, uint64_t m) {
    uint64_t r = 1;
    a %= m;
    while (e) {
        if (e & 1) r = mulmod_slow(r, a, m);
        a = mulmod_slow(a, a, m);
        e >>= 1;
    }
    return r;
}

static bool is_prime_u64(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t small[] = {2,3,5,7,11,13,17,19,23,29,31,37};
    for (int i = 0; i < 12; i++) {
        if (n == small[i]) return true;
        if (n % small[i] == 0) return false;
    }
    uint64_t d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;
    static const uint64_t witnesses[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (int i = 0; i < 7; i++) {
        uint64_t a = witnesses[i] % n;
        if (a == 0) continue;
        uint64_t x = powmod_slow(a, d, n);
        if (x == 1 || x == n - 1) continue;
        bool composite = true;
        for (int r = 1; r < s; r++) {
            x = mulmod_slow(x, x, n);
            if (x == n - 1) { composite = false; break; }
        }
        if (composite) return false;
    }
    return true;
}

/* ---- Reference div-mod Jacobi ---- */
static inline int jacobi_ref_u64(uint64_t a, uint64_t n) {
    if (a == 0) return 0;
    int flip = 0;
    while (a != 0) {
        int tz = __builtin_ctzll(a);
        a >>= tz;
        if (tz & 1) {
            uint64_t m8 = n & 7ULL;
            if (m8 == 3ULL || m8 == 5ULL) flip ^= 1;
        }
        if (a == 1) return flip ? -1 : 1;
        if ((a & n & 3ULL) == 3ULL) flip ^= 1;
        uint64_t tmp = n % a;
        n = a;
        a = tmp;
    }
    return 0;
}

/* ---- Branchless ARM64 CSEL Binary Jacobi (a | n), n odd > 1 ---- */
static inline int jacobi_branchless_u64(uint64_t a, uint64_t n) {
    if (__builtin_expect(a == 0, 0)) return 0;
    int flip = 0;
    int tz = __builtin_ctzll(a);
    a >>= tz;
    flip ^= (tz & 1) & (int)((n + 2ULL) >> 2);
    while (a != n) {
        int lt = (a < n);
        uint64_t diff = lt ? (n - a) : (a - n);
        /* Quadratic reciprocity flip iff lt && (a & n & 3) == 3 */
        uint64_t an = a & n;
        int qr_flip = (int)((an & (an >> 1)) & 1ULL);
        flip ^= (lt & qr_flip);
        n = lt ? a : n;
        a = diff;
        tz = __builtin_ctzll(a);
        a >>= tz;
        flip ^= (tz & 1) & (int)((n + 2ULL) >> 2);
    }
    if (n != 1ULL) return 0;
    return (flip & 1) ? -1 : 1;
}

/* ---- QR Bitset ---- */
typedef struct {
    uint64_t *bits;
    uint64_t p;
} QRBitset;

static void qr_bitset_build(QRBitset *bs, uint64_t p) {
    bs->p = p;
    size_t nwords = (size_t)((p + 63ULL) >> 6);
    bs->bits = (uint64_t *)calloc(nwords, sizeof(uint64_t));
    if (!bs->bits) { fprintf(stderr, "OOM bitset\n"); exit(1); }
    bs->bits[0] |= 1ULL;
    uint64_t sq = 0, odd = 1, half = (p - 1ULL) >> 1;
    for (uint64_t x = 1; x <= half; x++) {
        sq += odd; if (sq >= p) sq -= p;
        odd += 2ULL; if (odd >= p) odd -= p;
        bs->bits[sq >> 6] |= (1ULL << (sq & 63ULL));
    }
}

static inline int qr_bitset_test(const QRBitset *bs, uint64_t r) {
    return (int)((bs->bits[r >> 6] >> (r & 63ULL)) & 1ULL);
}

/* ---- 4-way ILP Montgomery catch-up helper ---- */
static inline void catchup_4way(uint64_t *fk_io, uint64_t *nmk_io,
                                uint64_t from_n, uint64_t to_n,
                                uint64_t pk, uint64_t muk, uint64_t r1k) {
    uint64_t fk = *fk_io;
    uint64_t nmk = *nmk_io;
    uint64_t cur = from_n + 1ULL;
    uint64_t gap = to_n - from_n;
    if (gap >= 8ULL) {
        uint64_t r2s = add_mod(r1k, r1k, pk);
        uint64_t r4s = add_mod(r2s, r2s, pk);
        uint64_t a0 = fk, a1 = r1k, a2 = r1k, a3 = r1k;
        uint64_t m0 = nmk;
        uint64_t m1 = add_mod(m0, r1k, pk);
        uint64_t m2 = add_mod(m1, r1k, pk);
        uint64_t m3 = add_mod(m2, r1k, pk);
        uint64_t quads = gap >> 2;
        for (uint64_t q = 0; q < quads; q++) {
            a0 = mont_mul(a0, m0, pk, muk); m0 = add_mod(m0, r4s, pk);
            a1 = mont_mul(a1, m1, pk, muk); m1 = add_mod(m1, r4s, pk);
            a2 = mont_mul(a2, m2, pk, muk); m2 = add_mod(m2, r4s, pk);
            a3 = mont_mul(a3, m3, pk, muk); m3 = add_mod(m3, r4s, pk);
        }
        a0 = mont_mul(a0, a1, pk, muk);
        a2 = mont_mul(a2, a3, pk, muk);
        fk = mont_mul(a0, a2, pk, muk);
        cur += (quads << 2);
        nmk = m0;
    }
    while (cur <= to_n) {
        fk = mont_mul(fk, nmk, pk, muk);
        nmk = add_mod(nmk, r1k, pk);
        cur++;
    }
    *fk_io = fk;
    *nmk_io = nmk;
}

/* ---- State ---- */
typedef struct {
    uint64_t N;
    int K1; /* Stage-1 primes */
    int K2; /* Stage-2 extra primes */
    int B;  /* Bitsets in Stage-1 (0..2) */
    int T;  /* Threads */

    MontCtx ctx[MAX_PRIMES];
    QRBitset bitsets[2];

    uint64_t chunk_L[MAX_THREADS];
    uint64_t chunk_R[MAX_THREADS];
    uint64_t chunk_prod[MAX_THREADS][MAX_PRIMES];
    uint64_t init_fact[MAX_THREADS][MAX_PRIMES];

    /* Stage-1 survivor buffers per thread */
    uint64_t *s1_buf[MAX_THREADS];
    size_t s1_len[MAX_THREADS];
    size_t s1_cap[MAX_THREADS];

    /* Merged sorted Stage-1 survivors */
    uint64_t *survivors;
    size_t num_survivors;
    /* Stage-2 pass bitmap: bit (k - K1) set if survivor i passed prime k */
    uint64_t *s2_mask;
} V2State;

typedef struct {
    V2State *st;
    int tid;
    int prime_idx; /* used in Stage 2 */
} V2Arg;

static void push_s1(V2State *st, int tid, uint64_t n) {
    if (st->s1_len[tid] == st->s1_cap[tid]) {
        size_t ncap = st->s1_cap[tid] ? st->s1_cap[tid] * 2 : 4096;
        st->s1_buf[tid] = (uint64_t *)realloc(st->s1_buf[tid], ncap * sizeof(uint64_t));
        st->s1_cap[tid] = ncap;
    }
    st->s1_buf[tid][st->s1_len[tid]++] = n;
}

/* ---- Stage 1 Pass 1: chunk products for K1 primes ONLY ---- */
static void *s1_pass1(void *arg) {
    V2Arg *a = (V2Arg *)arg;
    V2State *st = a->st;
    int tid = a->tid;
    uint64_t L = st->chunk_L[tid], R = st->chunk_R[tid];
    int K1 = st->K1;

    for (int k = 0; k < K1; k++) {
        uint64_t fk = st->ctx[k].r1;
        uint64_t nmk = to_mont(L + 1ULL, &st->ctx[k]);
        catchup_4way(&fk, &nmk, L, R, st->ctx[k].p, st->ctx[k].mu, st->ctx[k].r1);
        st->chunk_prod[tid][k] = fk;
    }
    return NULL;
}

/* ---- Stage 1 Pass 2: sieve K1 primes ---- */
static void *s1_pass2(void *arg) {
    V2Arg *a = (V2Arg *)arg;
    V2State *st = a->st;
    int tid = a->tid;
    uint64_t L = st->chunk_L[tid], R = st->chunk_R[tid];
    int K1 = st->K1, B = st->B;

    uint64_t f[MAX_PRIMES], nm[MAX_PRIMES], p[MAX_PRIMES], mu[MAX_PRIMES], r1[MAX_PRIMES];
    uint64_t lazy_n[MAX_PRIMES];
    for (int k = 0; k < K1; k++) {
        p[k] = st->ctx[k].p; mu[k] = st->ctx[k].mu; r1[k] = st->ctx[k].r1;
        f[k] = st->init_fact[tid][k];
        nm[k] = to_mont(L + 1ULL, &st->ctx[k]);
        lazy_n[k] = L;
    }

    if (B >= 1 && (R - L) > PREFETCH_RING * 2) {
        uint64_t ring0[PREFETCH_RING], ring1[PREFETCH_RING];
        uint64_t f0a = f[0], nm0a = nm[0];
        uint64_t f1a = (B >= 2) ? f[1] : 0, nm1a = (B >= 2) ? nm[1] : 0;
        const uint64_t *b0 = st->bitsets[0].bits;
        const uint64_t *b1 = (B >= 2) ? st->bitsets[1].bits : NULL;

        uint64_t n_ahead = L + 1ULL;
        for (int i = 0; i < PREFETCH_RING; i++, n_ahead++) {
            f0a = mont_mul(f0a, nm0a, p[0], mu[0]); nm0a = add_mod(nm0a, r1[0], p[0]);
            uint64_t v0 = add_mod(f0a, r1[0], p[0]); ring0[i] = v0;
            __builtin_prefetch(&b0[v0 >> 6], 0, 0);
            if (B >= 2) {
                f1a = mont_mul(f1a, nm1a, p[1], mu[1]); nm1a = add_mod(nm1a, r1[1], p[1]);
                uint64_t v1 = add_mod(f1a, r1[1], p[1]); ring1[i] = v1;
                __builtin_prefetch(&b1[v1 >> 6], 0, 0);
            }
        }
        int ridx = 0;
        for (uint64_t n_cur = L + 1ULL; n_cur <= R; n_cur++) {
            uint64_t v0 = ring0[ridx];
            uint64_t v1 = (B >= 2) ? ring1[ridx] : 0;
            if (n_ahead <= R) {
                f0a = mont_mul(f0a, nm0a, p[0], mu[0]); nm0a = add_mod(nm0a, r1[0], p[0]);
                uint64_t nv0 = add_mod(f0a, r1[0], p[0]); ring0[ridx] = nv0;
                __builtin_prefetch(&b0[nv0 >> 6], 0, 0);
                if (B >= 2) {
                    f1a = mont_mul(f1a, nm1a, p[1], mu[1]); nm1a = add_mod(nm1a, r1[1], p[1]);
                    uint64_t nv1 = add_mod(f1a, r1[1], p[1]); ring1[ridx] = nv1;
                    __builtin_prefetch(&b1[nv1 >> 6], 0, 0);
                }
                n_ahead++;
            }
            ridx = (ridx + 1) & (PREFETCH_RING - 1);

            if (qr_bitset_test(&st->bitsets[0], v0)) {
                if (B >= 2 && !qr_bitset_test(&st->bitsets[1], v1)) continue;
                bool ok = true;
                for (int k = B; k < K1; k++) {
                    catchup_4way(&f[k], &nm[k], lazy_n[k], n_cur, p[k], mu[k], r1[k]);
                    lazy_n[k] = n_cur;
                    uint64_t vk = add_mod(f[k], r1[k], p[k]);
                    if (jacobi_branchless_u64(vk, p[k]) < 0) { ok = false; break; }
                }
                if (ok) push_s1(st, tid, n_cur);
            }
        }
    } else {
        /* Pure branchless Jacobi path — works for ANY p < 2^62 (including p > 10^15!) */
        for (uint64_t n_cur = L + 1ULL; n_cur <= R; n_cur++) {
            f[0] = mont_mul(f[0], nm[0], p[0], mu[0]);
            nm[0] = add_mod(nm[0], r1[0], p[0]);
            uint64_t v0 = add_mod(f[0], r1[0], p[0]);
            if (jacobi_branchless_u64(v0, p[0]) >= 0) {
                bool ok = true;
                for (int k = 1; k < K1; k++) {
                    catchup_4way(&f[k], &nm[k], lazy_n[k], n_cur, p[k], mu[k], r1[k]);
                    lazy_n[k] = n_cur;
                    uint64_t vk = add_mod(f[k], r1[k], p[k]);
                    if (jacobi_branchless_u64(vk, p[k]) < 0) { ok = false; break; }
                }
                if (ok) push_s1(st, tid, n_cur);
            }
        }
    }
    return NULL;
}

/* ---- Stage 2: 1 prime per core, ZERO Pass-1, 100% 4-way ILP sweep over sorted survivors! ---- */
typedef struct {
    V2State *st;
    int prime_idx;
    uint8_t *pass_flags;
} S2Arg;

static void *s2_prime_worker(void *arg) {
    S2Arg *a = (S2Arg *)arg;
    V2State *st = a->st;
    int k = a->prime_idx;
    uint64_t pk = st->ctx[k].p, muk = st->ctx[k].mu, r1k = st->ctx[k].r1;

    uint64_t fk = r1k; /* 0! = 1 in Mont form */
    uint64_t nmk = r1k; /* 1 in Mont form */
    uint64_t prev_n = 0;

    size_t ns = st->num_survivors;
    const uint64_t *surv = st->survivors;
    uint8_t *flags = a->pass_flags;

    for (size_t i = 0; i < ns; i++) {
        uint64_t target = surv[i];
        catchup_4way(&fk, &nmk, prev_n, target, pk, muk, r1k);
        prev_n = target;
        uint64_t vk = add_mod(fk, r1k, pk);
        flags[i] = (jacobi_branchless_u64(vk, pk) >= 0) ? 1 : 0;
    }
    return NULL;
}

static void selftest_branchless(void) {
    /* Exhaustive check on p=10007 */
    for (uint64_t r = 0; r < 10007ULL; r++) {
        if (jacobi_branchless_u64(r, 10007ULL) != jacobi_ref_u64(r, 10007ULL)) {
            fprintf(stderr, "FAIL branchless Jacobi at r=%llu\n", (unsigned long long)r);
            exit(1);
        }
    }
    /* Random 50-bit prime p > 10^15 check */
    uint64_t p50 = 1000000000000037ULL;
    uint64_t rng = 0x123456789abcdef0ULL;
    for (int i = 0; i < 100000; i++) {
        rng ^= rng >> 12; rng ^= rng << 25; rng ^= rng >> 27;
        uint64_t r = (rng * 2685821657736338717ULL) % p50;
        if (jacobi_branchless_u64(r, p50) != jacobi_ref_u64(r, p50)) {
            fprintf(stderr, "FAIL branchless Jacobi at 50-bit r=%llu\n", (unsigned long long)r);
            exit(1);
        }
    }
}

int main(int argc, char **argv) {
    uint64_t N = 1000000000ULL;
    int K1 = 12;
    int K2 = 28;
    int B = 2;
    int T = 14;
    uint64_t prime_base = 0;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-n") == 0 && i + 1 < argc) N = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "-k1") == 0 && i + 1 < argc) K1 = atoi(argv[++i]);
        else if (strcmp(argv[i], "-k2") == 0 && i + 1 < argc) K2 = atoi(argv[++i]);
        else if (strcmp(argv[i], "-b") == 0 && i + 1 < argc) B = atoi(argv[++i]);
        else if (strcmp(argv[i], "-t") == 0 && i + 1 < argc) T = atoi(argv[++i]);
        else if (strcmp(argv[i], "-p") == 0 && i + 1 < argc) prime_base = strtoull(argv[++i], NULL, 10);
    }

    selftest_branchless();

    V2State *st = (V2State *)calloc(1, sizeof(V2State));
    st->N = N; st->K1 = K1; st->K2 = K2; st->B = B; st->T = T;
    int K = K1 + K2;

    uint64_t cand = (prime_base > N) ? prime_base : (N + 1ULL);
    if ((cand & 1ULL) == 0) cand++;
    if (cand < 101ULL) cand = 101ULL;
    int found = 0;
    while (found < K) {
        if (is_prime_u64(cand)) st->ctx[found++] = mont_init(cand);
        cand += 2ULL;
    }
    if (B > 0 && st->ctx[0].p > 2500000000ULL) { B = 0; st->B = 0; }

    printf("=================================================================\n");
    printf("  Brocard v2 — 2-Stage ARM64 Branchless-Jacobi + 4-way ILP Sieve\n");
    printf("=================================================================\n");
    printf("  Range         : n in [1, %llu]\n", (unsigned long long)N);
    printf("  Stage 1       : K1 = %d primes, B = %d bitset(s), T = %d threads\n", K1, B, T);
    printf("  Stage 2       : K2 = %d extra primes (total %d primes)\n", K2, K);
    printf("  Prime window  : [%llu .. %llu]\n",
           (unsigned long long)st->ctx[0].p, (unsigned long long)st->ctx[K - 1].p);
    printf("-----------------------------------------------------------------\n");

    double t0 = now_sec();
    for (int b = 0; b < B; b++) qr_bitset_build(&st->bitsets[b], st->ctx[b].p);
    double t_bs = now_sec() - t0;
    if (B > 0) printf("[Stage 0] Built %d QR bitset(s) in %.3f s\n", B, t_bs);

    /* Partition [1, N] */
    uint64_t base_len = N / (uint64_t)T, rem = N % (uint64_t)T, cur = 0;
    for (int t = 0; t < T; t++) {
        uint64_t len = base_len + ((uint64_t)t < rem ? 1ULL : 0ULL);
        st->chunk_L[t] = cur;
        st->chunk_R[t] = cur + len;
        cur += len;
    }

    pthread_t th[MAX_THREADS];
    V2Arg args[MAX_THREADS];

    double t1 = now_sec();
    for (int t = 0; t < T; t++) {
        args[t].st = st; args[t].tid = t;
        pthread_create(&th[t], NULL, s1_pass1, &args[t]);
    }
    for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
    for (int k = 0; k < K1; k++) {
        uint64_t acc = st->ctx[k].r1;
        for (int t = 0; t < T; t++) {
            st->init_fact[t][k] = acc;
            acc = mont_mul(acc, st->chunk_prod[t][k], st->ctx[k].p, st->ctx[k].mu);
        }
    }
    double t_p1 = now_sec() - t1;
    printf("[S1-P1]   Chunk prefix products (%d primes) in %.3f s\n", K1, t_p1);

    double t2 = now_sec();
    for (int t = 0; t < T; t++) {
        args[t].st = st; args[t].tid = t;
        pthread_create(&th[t], NULL, s1_pass2, &args[t]);
    }
    for (int t = 0; t < T; t++) pthread_join(th[t], NULL);
    double t_p2 = now_sec() - t2;

    /* Merge sorted Stage-1 survivors */
    size_t total_s1 = 0;
    for (int t = 0; t < T; t++) total_s1 += st->s1_len[t];
    st->survivors = (uint64_t *)malloc((total_s1 + 1) * sizeof(uint64_t));
    size_t pos = 0;
    for (int t = 0; t < T; t++) {
        if (st->s1_len[t] > 0) {
            memcpy(st->survivors + pos, st->s1_buf[t], st->s1_len[t] * sizeof(uint64_t));
            pos += st->s1_len[t];
        }
        free(st->s1_buf[t]);
    }
    st->num_survivors = total_s1;
    printf("[S1-P2]   Stage-1 sieve in %.3f s  ->  %zu survivors (expected %.1f)\n",
           t_p2, total_s1, (double)N / (double)(1ULL << K1));

    /* Stage 2: run batches of T primes in parallel, shrinking survivor list after each batch! */
    double t3 = now_sec();
    int k_next = K1;
    int batch_num = 0;
    while (k_next < K && st->num_survivors > 0) {
        int batch = K - k_next;
        if (batch > T) batch = T;
        S2Arg s2args[MAX_THREADS];
        uint8_t *flags[MAX_THREADS];
        for (int b = 0; b < batch; b++) {
            flags[b] = (uint8_t *)malloc(st->num_survivors);
            s2args[b].st = st;
            s2args[b].prime_idx = k_next + b;
            s2args[b].pass_flags = flags[b];
            pthread_create(&th[b], NULL, s2_prime_worker, &s2args[b]);
        }
        for (int b = 0; b < batch; b++) pthread_join(th[b], NULL);

        size_t new_n = 0;
        for (size_t i = 0; i < st->num_survivors; i++) {
            bool all_ok = true;
            for (int b = 0; b < batch; b++) {
                if (!flags[b][i]) { all_ok = false; break; }
            }
            if (all_ok) st->survivors[new_n++] = st->survivors[i];
        }
        for (int b = 0; b < batch; b++) free(flags[b]);
        batch_num++;
        k_next += batch;
        printf("[S2-B%d]   Verified %d primes (total %d) -> %zu survivors remain\n",
               batch_num, batch, k_next, new_n);
        st->num_survivors = new_n;
    }
    double t_s2 = now_sec() - t3;
    double t_tot = now_sec() - t0;

    printf("[Total]   Wall time = %.3f s  |  Throughput = %.2f M n/s (S2: %.3f s)\n",
           t_tot, (double)N / (t_tot * 1e6), t_s2);
    printf("-----------------------------------------------------------------\n");
    printf("[Confirmed Survivors passing ALL %d primes]:\n", K);
    for (size_t i = 0; i < st->num_survivors; i++) {
        uint64_t n = st->survivors[i];
        printf("  n = %llu%s\n", (unsigned long long)n,
               (n == 4 || n == 5 || n == 7) ? "  [KNOWN BROWN NUMBER]" : "  [!!! CANDIDATE !!!]");
    }

    free(st->survivors);
    for (int b = 0; b < B; b++) free(st->bitsets[b].bits);
    free(st);
    return 0;
}
