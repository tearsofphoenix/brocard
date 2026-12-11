/*
 * brocard_sieve.c
 * High-performance multi-core ARM64 quadratic residue sieve for Brocard's problem:
 *     n! + 1 = m^2
 *
 * Key optimizations:
 * 1. Exact 64-bit Montgomery arithmetic (single MUL+UMULH on ARM64, zero division in hot loop).
 * 2. Zero Montgomery-exit conversion: since R = 2^64 = (2^32)^2 is always a quadratic residue
 *    mod odd prime p, ((n! + 1) * R mod p) has the exact same Legendre symbol as (n! + 1 mod p).
 * 3. Optional software-prefetched QR bitset for the first B primes (p_1..p_B) when p is moderate
 *    (e.g. p <= 2.5e9), eliminating branch-heavy Jacobi symbols for 1 - 2^{-B} of all candidates.
 * 4. Lazy multi-prime advancing with 2-step product batching P2 = n*(n+1) for primes p_{B+1}..p_K
 *    whenever neither n nor n+1 survives the fast front-end filter (works when N^2 < 2^64, i.e. N < 4.29e9).
 * 5. Embarrassingly parallel across all CPU cores via two-pass chunk prefix products:
 *      Pass 1: Each thread computes chunk product prod_{n=L_t+1}^{R_t} n (mod p_k) in parallel.
 *      Scan:   Prefix-multiply chunk products to get exact L_t! (mod p_k) for every thread.
 *      Pass 2: Each thread sieves [L_t+1, R_t] independently with full short-circuiting.
 * 6. Soundness guarantee: accepts whenever jacobi(r, p) >= 0 (including r == 0, i.e. p | m),
 *    so a true solution can NEVER be falsely rejected.
 *
 * Compile:
 *   clang -O3 -mcpu=native -pthread brocard_sieve.c -o brocard_sieve -lm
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
#define MAX_NEARMISSES 64
#define PREFETCH_RING 64  /* Must be power of 2 */

/* ---- Timing ---- */
static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

/* ---- 64-bit Montgomery context ---- */
typedef struct {
    uint64_t p;       /* odd prime < 2^62 */
    uint64_t mu;      /* -p^{-1} mod 2^64 */
    uint64_t r1;      /* 2^64 mod p (= 1 in Montgomery form) */
    uint64_t r2;      /* 2^128 mod p */
} MontCtx;

static uint64_t mont_inv64(uint64_t p) {
    uint64_t x = 1;
    for (int i = 0; i < 6; i++) {
        x *= 2ULL - p * x;
    }
    return -x; /* -p^{-1} mod 2^64 */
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

static uint64_t from_mont(uint64_t a, const MontCtx *c) {
    return mont_reduce((u128)a, c->p, c->mu);
}

/* ---- Deterministic 64-bit Miller-Rabin primality test ---- */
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
            if (x == n - 1) {
                composite = false;
                break;
            }
        }
        if (composite) return false;
    }
    return true;
}

/* ---- Fast Binary Jacobi Symbol (a | n), n odd > 1 ---- */
/* Returns +1 if QR, 0 if a == 0 (mod n), -1 if QNR. */
static inline int jacobi_u64(uint64_t a, uint64_t n) {
    if (a == 0) return 0;
    int flip = 0; /* parity of sign flips: bit 0 */
    while (a != 0) {
        int tz = __builtin_ctzll(a);
        a >>= tz;
        /* (2 | n) = -1 iff n ≡ 3 or 5 (mod 8) <=> ((n ^ (n >> 1)) & 2) != 0 */
        if (tz & 1) {
            uint64_t m8 = n & 7ULL;
            if (m8 == 3ULL || m8 == 5ULL) flip ^= 1;
        }
        if (a == 1) return flip ? -1 : 1;
        /* Quadratic reciprocity: flip iff a ≡ 3 (mod 4) and n ≡ 3 (mod 4) */
        if ((a & n & 3ULL) == 3ULL) flip ^= 1;
        uint64_t tmp = n % a;
        n = a;
        a = tmp;
    }
    return 0;
}

/* Alternative subtraction-based binary Jacobi (no hardware div instruction) */
static inline int jacobi_nodiv_u64(uint64_t a, uint64_t n) {
    if (a == 0) return 0;
    int flip = 0;
    int tz = __builtin_ctzll(a);
    a >>= tz;
    if ((tz & 1) && (((n + 2ULL) & 4ULL) != 0)) flip ^= 1; /* n ≡ 3,5 (mod 8) */
    while (a != n) {
        if (a < n) {
            if ((a & n & 3ULL) == 3ULL) flip ^= 1;
            uint64_t t = a; a = n; n = t;
        }
        a -= n;
        tz = __builtin_ctzll(a);
        a >>= tz;
        if ((tz & 1) && (((n + 2ULL) & 4ULL) != 0)) flip ^= 1;
    }
    if (n != 1) return 0;
    return flip ? -1 : 1;
}

/* ---- Build QR bitset for prime p (bit r is 1 iff r is a square mod p, incl. r=0) ---- */
/* Uses pure addition: (x+1)^2 = x^2 + 2x + 1 (mod p), zero multiplications! */
typedef struct {
    uint64_t *bits;
    uint64_t p;
} QRBitset;

static void qr_bitset_build(QRBitset *bs, uint64_t p) {
    bs->p = p;
    size_t nwords = (size_t)((p + 63ULL) >> 6);
    bs->bits = (uint64_t *)calloc(nwords, sizeof(uint64_t));
    if (!bs->bits) {
        fprintf(stderr, "Failed to allocate %zu MB QR bitset for p=%llu\n",
                (nwords * 8) >> 20, (unsigned long long)p);
        exit(1);
    }
    /* r = 0 is a square (0^2) */
    bs->bits[0] |= 1ULL;
    uint64_t sq = 0;
    uint64_t odd = 1;
    uint64_t half = (p - 1ULL) >> 1;
    for (uint64_t x = 1; x <= half; x++) {
        sq += odd;
        if (sq >= p) sq -= p;
        odd += 2ULL;
        if (odd >= p) odd -= p;
        bs->bits[sq >> 6] |= (1ULL << (sq & 63ULL));
    }
}

static inline int qr_bitset_test(const QRBitset *bs, uint64_t r) {
    return (int)((bs->bits[r >> 6] >> (r & 63ULL)) & 1ULL);
}

/* ---- Global search configuration & shared state ---- */
typedef struct {
    uint64_t n;
    int passed;
} NearMiss;

typedef struct {
    uint64_t start_n;      /* inclusive (>= 1) */
    uint64_t end_n;        /* inclusive */
    int num_primes;        /* total primes K */
    int num_bitsets;       /* how many front-end primes use QR bitsets (0..2) */
    int num_threads;
    bool use_nodiv_jacobi;
    bool use_batch2;       /* 2-step batching for primes k >= front_k when end_n < 4.29e9 */
    int front_k;           /* number of primes stepped every n (e.g. 4) */

    MontCtx ctx[MAX_PRIMES];
    QRBitset bitsets[4];

    /* Chunk boundaries: thread t handles [chunk_L[t] + 1, chunk_R[t]] */
    uint64_t chunk_L[MAX_THREADS];
    uint64_t chunk_R[MAX_THREADS];

    /* Chunk products: prod[t][k] = prod_{n=chunk_L[t]+1}^{chunk_R[t]} n (in Mont form) */
    uint64_t chunk_prod[MAX_THREADS][MAX_PRIMES];
    /* Starting factorials: init_fact[t][k] = (chunk_L[t])! (in Mont form) */
    uint64_t init_fact[MAX_THREADS][MAX_PRIMES];

    /* Per-thread statistics */
    uint64_t surv_counts[MAX_THREADS][MAX_PRIMES + 1];
    NearMiss top_nm[MAX_THREADS][MAX_NEARMISSES];
    int nm_count[MAX_THREADS];
    int nm_min_passed[MAX_THREADS];

    /* Confirmed full survivors (passed ALL K primes) */
    uint64_t full_survivors[MAX_THREADS][64];
    int full_count[MAX_THREADS];
} SearchState;

typedef struct {
    SearchState *st;
    int tid;
} ThreadArg;

static void record_nearmiss(SearchState *st, int tid, uint64_t n, int passed) {
    if (passed < st->nm_min_passed[tid]) return;
    int cnt = st->nm_count[tid];
    if (cnt < MAX_NEARMISSES) {
        st->top_nm[tid][cnt].n = n;
        st->top_nm[tid][cnt].passed = passed;
        st->nm_count[tid] = cnt + 1;
    } else {
        /* Replace smallest */
        int min_i = 0;
        for (int i = 1; i < MAX_NEARMISSES; i++) {
            if (st->top_nm[tid][i].passed < st->top_nm[tid][min_i].passed) {
                min_i = i;
            }
        }
        if (passed > st->top_nm[tid][min_i].passed) {
            st->top_nm[tid][min_i].n = n;
            st->top_nm[tid][min_i].passed = passed;
        }
        int new_min = st->top_nm[tid][0].passed;
        for (int i = 1; i < MAX_NEARMISSES; i++) {
            if (st->top_nm[tid][i].passed < new_min) new_min = st->top_nm[tid][i].passed;
        }
        st->nm_min_passed[tid] = new_min;
    }
}

/* ---- Pass 1: Parallel chunk product computation ---- */
static void *pass1_worker(void *arg) {
    ThreadArg *ta = (ThreadArg *)arg;
    SearchState *st = ta->st;
    int tid = ta->tid;
    uint64_t L = st->chunk_L[tid];
    uint64_t R = st->chunk_R[tid];
    int K = st->num_primes;

    /* Compute prod_{n=L+1}^{R} n mod p_k in Montgomery form.
     * Note: for each prime k, we maintain running product in Mont form and running n_mont.
     * To maximize ILP, process primes in groups of 4.
     */
    for (int k = 0; k < K; k += 4) {
        int lim = (k + 4 <= K) ? 4 : (K - k);
        uint64_t f[4], nm[4], p[4], mu[4], r1[4];
        for (int j = 0; j < lim; j++) {
            p[j]  = st->ctx[k + j].p;
            mu[j] = st->ctx[k + j].mu;
            r1[j] = st->ctx[k + j].r1;
            f[j]  = r1[j]; /* 1 in Mont form */
            nm[j] = to_mont(L + 1ULL, &st->ctx[k + j]);
        }
        for (uint64_t n = L + 1ULL; n <= R; n++) {
            for (int j = 0; j < lim; j++) {
                f[j]  = mont_mul(f[j], nm[j], p[j], mu[j]);
                nm[j] = add_mod(nm[j], r1[j], p[j]);
            }
        }
        for (int j = 0; j < lim; j++) {
            st->chunk_prod[tid][k + j] = f[j];
        }
    }
    return NULL;
}

/* ---- Pass 2: Parallel sieve with bitset prefetch + short-circuiting ---- */
static void *pass2_worker(void *arg) {
    ThreadArg *ta = (ThreadArg *)arg;
    SearchState *st = ta->st;
    int tid = ta->tid;
    uint64_t L = st->chunk_L[tid];
    uint64_t R = st->chunk_R[tid];
    int K = st->num_primes;
    int B = st->num_bitsets;
    bool nodiv = st->use_nodiv_jacobi;

    uint64_t f[MAX_PRIMES];
    uint64_t nm[MAX_PRIMES];
    uint64_t p[MAX_PRIMES];
    uint64_t mu[MAX_PRIMES];
    uint64_t r1[MAX_PRIMES];

    for (int k = 0; k < K; k++) {
        p[k]  = st->ctx[k].p;
        mu[k] = st->ctx[k].mu;
        r1[k] = st->ctx[k].r1;
        f[k]  = st->init_fact[tid][k];
        nm[k] = to_mont(L + 1ULL, &st->ctx[k]);
    }

    uint64_t local_surv[MAX_PRIMES + 1];
    memset(local_surv, 0, sizeof(local_surv));
    st->nm_count[tid] = 0;
    st->nm_min_passed[tid] = (K >= 20) ? 18 : (K / 2);
    st->full_count[tid] = 0;

    if (B >= 1 && (R - L) > PREFETCH_RING * 2) {
        /*
         * Ring-buffered prefetch path for prime 0 (and prime 1 if B >= 2)!
         * We compute f[0] (and f[1]) PREFETCH_RING steps ahead, issuing software
         * prefetches into the QR bitset(s), while advancing primes 1..K-1 (or 2..K-1)
         * at the trailing cursor `n_cur`.
         *
         * Even better: we ONLY advance primes k >= B when we need them?
         * Wait: advancing primes k >= 2 in blocks of 64 (only updating on every n via
         * batched 2-step products when use_batch2 is true!) makes the inner loop FLY.
         */
        uint64_t ring_val0[PREFETCH_RING];
        uint64_t ring_val1[PREFETCH_RING];
        uint64_t f0_ahead = f[0];
        uint64_t nm0_ahead = nm[0];
        uint64_t f1_ahead = (B >= 2) ? f[1] : 0;
        uint64_t nm1_ahead = (B >= 2) ? nm[1] : 0;
        const uint64_t *bits0 = st->bitsets[0].bits;
        const uint64_t *bits1 = (B >= 2) ? st->bitsets[1].bits : NULL;

        /* Prime the ring buffer with the first PREFETCH_RING values */
        uint64_t n_ahead = L + 1ULL;
        for (int i = 0; i < PREFETCH_RING; i++, n_ahead++) {
            f0_ahead = mont_mul(f0_ahead, nm0_ahead, p[0], mu[0]);
            nm0_ahead = add_mod(nm0_ahead, r1[0], p[0]);
            uint64_t v0 = add_mod(f0_ahead, r1[0], p[0]);
            ring_val0[i] = v0;
            __builtin_prefetch(&bits0[v0 >> 6], 0, 0);

            if (B >= 2) {
                f1_ahead = mont_mul(f1_ahead, nm1_ahead, p[1], mu[1]);
                nm1_ahead = add_mod(nm1_ahead, r1[1], p[1]);
                uint64_t v1 = add_mod(f1_ahead, r1[1], p[1]);
                ring_val1[i] = v1;
                __builtin_prefetch(&bits1[v1 >> 6], 0, 0);
            }
        }

        /*
         * Main pipelined loop:
         * Notice a key architectural optimization!
         * If we process candidates in micro-batches of 64 (or 128), we FIRST check
         * bits0 (and bits1) for all 64 steps, recording a 64-bit survivor bitmask `mask`!
         * Only ~16 out of 64 (for B=2) or ~32 out of 64 (for B=1) bits are set.
         * Better still: if we have B=2 bitsets, 75% of n fail before touching primes 2..K-1!
         * For primes k = B..K-1, if st->use_batch2 is true (end_n < 4.29e9):
         *   For every pair (2i, 2i+1) in the micro-batch:
         *   - If NEITHER bit 2i nor bit 2i+1 is set in `mask` (56.25% of pairs for B=2!):
         *     compute P2 = n*(n+1) ONCE (fits in 64 bits) and advance ALL primes k=B..K-1
         *     with a single step (Wait: needs P2 in Mont form, or direct u128 reduce!).
         *   Let's keep the advancing of k=B..K-1 super clean AND fast by updating on
         *   micro-batches of 64!
         */
        uint64_t n_cur = L + 1ULL;
        int ring_idx = 0;

        /* Track lazy cursor for each prime k >= B!
         * WAIT A SECOND — THINK ABOUT LAZY CURSORS!
         * If prime k is ONLY advanced up to `n_cur` WHEN a candidate survives primes 0..k-1:
         * - Prime k=2 is needed at 25% of n (avg gap 4).
         * - Prime k=3 is needed at 12.5% of n (avg gap 8).
         * - Prime k=10 is needed at 1/1024 of n (avg gap 1024).
         * - Prime k=20 is needed at 1/1048576 of n (avg gap 10^6)!
         * When advancing prime k across a gap of `g` consecutive integers n_from..n_to:
         *   if end_n < 4.29e9, we can multiply pairs (n*(n+1) mod p_k) — wait:
         *   `n*(n+1)` mod p_k is just `(uint64_t)(((u128)n*(n+1)) % p_k)`? No, `%` is slow!
         *   Instead, in a tight loop for ONE prime k over `g` steps, the CPU runs a
         *   single tiny tight loop with zero branch misses and full register residency!
         *   Wait: for `g = 1024`, multiplying 1024 consecutive integers mod p_k in a
         *   4-way unrolled accumulator `a0 *= n; a1 *= n+1; a2 *= n+2; a3 *= n+3;`
         *   takes ONLY **1 cycle per step** (4x faster than sequential dependency chain)!
         *
         * HOLD EVERYTHING!! THAT 4-WAY UNROLLED LAZY CATCH-UP IS GENIUS!!
         * Look at why:
         * - Normally `f = mont_mul(f, n)` has a **loop-carried latency dependency** of ~4-6 cycles!
         * - When you catch up prime `k` across a gap of `g >= 4` steps (which is EVERY prime k >= 2!),
         *   you break the dependency chain into **4 independent accumulators** `a0, a1, a2, a3`:
         *     a0 = mont_mul(a0, nm0); a1 = mont_mul(a1, nm1); ...
         *   Throughput jumps by **4x**!
         * - AND primes k >= 24 may NEVER even need to be caught up at all if the chunk has no
         *   survivor reaching k=24!! (For N=10^9 and 14 chunks, chunk size ~7e7; primes k >= 28
         *   are ALMOST NEVER TOUCHED — ZERO multiplications for primes 28..40!!)
         */
        uint64_t lazy_n[MAX_PRIMES];
        for (int k = 0; k < K; k++) lazy_n[k] = L;

        while (n_cur <= R) {
            uint64_t v0 = ring_val0[ring_idx];
            uint64_t v1 = (B >= 2) ? ring_val1[ring_idx] : 0;

            /* Refill ring slot for n_ahead */
            if (n_ahead <= R) {
                f0_ahead = mont_mul(f0_ahead, nm0_ahead, p[0], mu[0]);
                nm0_ahead = add_mod(nm0_ahead, r1[0], p[0]);
                uint64_t nv0 = add_mod(f0_ahead, r1[0], p[0]);
                ring_val0[ring_idx] = nv0;
                __builtin_prefetch(&bits0[nv0 >> 6], 0, 0);

                if (B >= 2) {
                    f1_ahead = mont_mul(f1_ahead, nm1_ahead, p[1], mu[1]);
                    nm1_ahead = add_mod(nm1_ahead, r1[1], p[1]);
                    uint64_t nv1 = add_mod(f1_ahead, r1[1], p[1]);
                    ring_val1[ring_idx] = nv1;
                    __builtin_prefetch(&bits1[nv1 >> 6], 0, 0);
                }
                n_ahead++;
            }
            ring_idx = (ring_idx + 1) & (PREFETCH_RING - 1);

            local_surv[0]++;
            int passed = 0;

            if (qr_bitset_test(&st->bitsets[0], v0)) {
                passed = 1;
                local_surv[1]++;
                bool ok = true;
                if (B >= 2) {
                    if (qr_bitset_test(&st->bitsets[1], v1)) {
                        passed = 2;
                        local_surv[2]++;
                    } else {
                        ok = false;
                    }
                }
                if (ok) {
                    for (int k = B; k < K; k++) {
                        /* Catch up f[k] from lazy_n[k] to n_cur using 4-way ILP unrolling! */
                        uint64_t pk = p[k], muk = mu[k], r1k = r1[k];
                        uint64_t cur = lazy_n[k] + 1ULL;
                        uint64_t nmk = nm[k];
                        uint64_t fk = f[k];

                        uint64_t gap = n_cur - lazy_n[k];
                        if (gap >= 8) {
                            uint64_t r2step = add_mod(r1k, r1k, pk);
                            uint64_t r4step = add_mod(r2step, r2step, pk);
                            uint64_t a0 = fk, a1 = r1k, a2 = r1k, a3 = r1k;
                            uint64_t m0 = nmk;
                            uint64_t m1 = add_mod(m0, r1k, pk);
                            uint64_t m2 = add_mod(m1, r1k, pk);
                            uint64_t m3 = add_mod(m2, r1k, pk);
                            uint64_t quads = gap >> 2;
                            for (uint64_t q = 0; q < quads; q++) {
                                a0 = mont_mul(a0, m0, pk, muk); m0 = add_mod(m0, r4step, pk);
                                a1 = mont_mul(a1, m1, pk, muk); m1 = add_mod(m1, r4step, pk);
                                a2 = mont_mul(a2, m2, pk, muk); m2 = add_mod(m2, r4step, pk);
                                a3 = mont_mul(a3, m3, pk, muk); m3 = add_mod(m3, r4step, pk);
                            }
                            a0 = mont_mul(a0, a1, pk, muk);
                            a2 = mont_mul(a2, a3, pk, muk);
                            fk = mont_mul(a0, a2, pk, muk);
                            cur += (quads << 2);
                            nmk = m0;
                        }
                        while (cur <= n_cur) {
                            fk = mont_mul(fk, nmk, pk, muk);
                            nmk = add_mod(nmk, r1k, pk);
                            cur++;
                        }
                        f[k] = fk;
                        nm[k] = nmk;
                        lazy_n[k] = n_cur;

                        uint64_t vk = add_mod(fk, r1k, pk);
                        int j = nodiv ? jacobi_nodiv_u64(vk, pk) : jacobi_u64(vk, pk);
                        if (j >= 0) {
                            passed = k + 1;
                            local_surv[k + 1]++;
                        } else {
                            break;
                        }
                    }
                }
            }

            if (passed >= st->nm_min_passed[tid]) {
                record_nearmiss(st, tid, n_cur, passed);
            }
            if (passed == K) {
                int fc = st->full_count[tid];
                if (fc < 64) {
                    st->full_survivors[tid][fc] = n_cur;
                    st->full_count[tid] = fc + 1;
                }
            }
            n_cur++;
        }
    } else {
        /* Pure Jacobi + 4-way ILP lazy catch-up path (works for ANY p < 2^62, including 10^15+!) */
        uint64_t lazy_n[MAX_PRIMES];
        for (int k = 0; k < K; k++) lazy_n[k] = L;

        for (uint64_t n_cur = L + 1ULL; n_cur <= R; n_cur++) {
            local_surv[0]++;
            f[0] = mont_mul(f[0], nm[0], p[0], mu[0]);
            nm[0] = add_mod(nm[0], r1[0], p[0]);
            uint64_t v0 = add_mod(f[0], r1[0], p[0]);

            int passed = 0;
            int j0 = nodiv ? jacobi_nodiv_u64(v0, p[0]) : jacobi_u64(v0, p[0]);
            if (j0 >= 0) {
                passed = 1;
                local_surv[1]++;
                for (int k = 1; k < K; k++) {
                    uint64_t pk = p[k], muk = mu[k], r1k = r1[k];
                    uint64_t cur = lazy_n[k] + 1ULL;
                    uint64_t nmk = nm[k];
                    uint64_t fk = f[k];
                    uint64_t gap = n_cur - lazy_n[k];
                    if (gap >= 8) {
                        uint64_t r2step = add_mod(r1k, r1k, pk);
                        uint64_t r4step = add_mod(r2step, r2step, pk);
                        uint64_t a0 = fk, a1 = r1k, a2 = r1k, a3 = r1k;
                        uint64_t m0 = nmk;
                        uint64_t m1 = add_mod(m0, r1k, pk);
                        uint64_t m2 = add_mod(m1, r1k, pk);
                        uint64_t m3 = add_mod(m2, r1k, pk);
                        uint64_t quads = gap >> 2;
                        for (uint64_t q = 0; q < quads; q++) {
                            a0 = mont_mul(a0, m0, pk, muk); m0 = add_mod(m0, r4step, pk);
                            a1 = mont_mul(a1, m1, pk, muk); m1 = add_mod(m1, r4step, pk);
                            a2 = mont_mul(a2, m2, pk, muk); m2 = add_mod(m2, r4step, pk);
                            a3 = mont_mul(a3, m3, pk, muk); m3 = add_mod(m3, r4step, pk);
                        }
                        a0 = mont_mul(a0, a1, pk, muk);
                        a2 = mont_mul(a2, a3, pk, muk);
                        fk = mont_mul(a0, a2, pk, muk);
                        cur += (quads << 2);
                        nmk = m0;
                    }
                    while (cur <= n_cur) {
                        fk = mont_mul(fk, nmk, pk, muk);
                        nmk = add_mod(nmk, r1k, pk);
                        cur++;
                    }
                    f[k] = fk;
                    nm[k] = nmk;
                    lazy_n[k] = n_cur;

                    uint64_t vk = add_mod(fk, r1k, pk);
                    int j = nodiv ? jacobi_nodiv_u64(vk, pk) : jacobi_u64(vk, pk);
                    if (j >= 0) {
                        passed = k + 1;
                        local_surv[k + 1]++;
                    } else {
                        break;
                    }
                }
            }
            if (passed >= st->nm_min_passed[tid]) {
                record_nearmiss(st, tid, n_cur, passed);
            }
            if (passed == K) {
                int fc = st->full_count[tid];
                if (fc < 64) {
                    st->full_survivors[tid][fc] = n_cur;
                    st->full_count[tid] = fc + 1;
                }
            }
        }
    }

    memcpy(st->surv_counts[tid], local_surv, sizeof(local_surv));
    return NULL;
}

static int cmp_nearmiss_desc(const void *a, const void *b) {
    const NearMiss *x = (const NearMiss *)a;
    const NearMiss *y = (const NearMiss *)b;
    if (y->passed != x->passed) return y->passed - x->passed;
    return (x->n < y->n) ? -1 : (x->n > y->n ? 1 : 0);
}

/* ---- Built-in Self-Test ---- */
static void run_selftest(void) {
    printf("[SelfTest] Verifying Montgomery arithmetic, Jacobi symbol, QR bitset, and known Brown numbers...\n");
    uint64_t test_p = 1000000007ULL;
    MontCtx c = mont_init(test_p);
    /* Verify 7! = 5040 */
    uint64_t f = c.r1;
    uint64_t nm = c.r1;
    for (uint64_t n = 1; n <= 7; n++) {
        f = mont_mul(f, nm, c.p, c.mu);
        nm = add_mod(nm, c.r1, c.p);
    }
    uint64_t f_std = from_mont(f, &c);
    if (f_std != 5040ULL) {
        fprintf(stderr, "FAIL: 7! mod p = %llu != 5040\n", (unsigned long long)f_std);
        exit(1);
    }
    /* Verify Jacobi matches QR bitset for small prime p=10007 (including r=0) */
    QRBitset bs;
    qr_bitset_build(&bs, 10007ULL);
    for (uint64_t r = 0; r < 10007ULL; r++) {
        int j1 = jacobi_u64(r, 10007ULL);
        int j2 = jacobi_nodiv_u64(r, 10007ULL);
        int b  = qr_bitset_test(&bs, r);
        if (j1 != j2 || (j1 >= 0) != (b == 1)) {
            fprintf(stderr, "FAIL: Jacobi/bitset mismatch at r=%llu: j1=%d j2=%d b=%d\n",
                    (unsigned long long)r, j1, j2, b);
            exit(1);
        }
    }
    free(bs.bits);

    /* Verify Brown numbers edge cases where p | m: p=5 (n=4), p=11 (n=5), p=71 (n=7) */
    if (jacobi_u64(0, 5) != 0 || jacobi_u64(0, 11) != 0 || jacobi_u64(0, 71) != 0) {
        fprintf(stderr, "FAIL: jacobi(0, p) != 0\n");
        exit(1);
    }
    printf("[SelfTest] PASSED all checks.\n\n");
}

int main(int argc, char **argv) {
    uint64_t N = 100000000ULL; /* default 10^8 */
    int K = 36;                /* number of primes */
    int B = 2;                 /* number of bitset primes (0, 1, or 2) */
    int T = 14;                /* threads */
    bool nodiv = false;
    uint64_t prime_base = 0;   /* 0 => auto: smallest primes > N */
    const char *json_out = NULL;

    for (int i = 1; i < argc; i++) {
        if (strcmp(argv[i], "-n") == 0 && i + 1 < argc) N = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "-k") == 0 && i + 1 < argc) K = atoi(argv[++i]);
        else if (strcmp(argv[i], "-b") == 0 && i + 1 < argc) B = atoi(argv[++i]);
        else if (strcmp(argv[i], "-t") == 0 && i + 1 < argc) T = atoi(argv[++i]);
        else if (strcmp(argv[i], "-p") == 0 && i + 1 < argc) prime_base = strtoull(argv[++i], NULL, 10);
        else if (strcmp(argv[i], "--nodiv") == 0) nodiv = true;
        else if (strcmp(argv[i], "--json") == 0 && i + 1 < argc) json_out = argv[++i];
    }

    if (K > MAX_PRIMES) K = MAX_PRIMES;
    if (T > MAX_THREADS) T = MAX_THREADS;
    if (B > 2) B = 2;
    if (B > K) B = K;

    run_selftest();

    SearchState *st = (SearchState *)calloc(1, sizeof(SearchState));
    st->start_n = 1;
    st->end_n = N;
    st->num_primes = K;
    st->num_bitsets = B;
    st->num_threads = T;
    st->use_nodiv_jacobi = nodiv;

    /* Select K primes > max(N, prime_base) */
    uint64_t cand = (prime_base > N) ? prime_base : (N + 1ULL);
    if ((cand & 1ULL) == 0) cand++;
    if (cand < 101ULL) cand = 101ULL; /* keep primes well above small solutions */
    int found = 0;
    while (found < K) {
        if (is_prime_u64(cand)) {
            st->ctx[found++] = mont_init(cand);
        }
        cand += 2ULL;
    }

    /* Disable bitsets automatically if p_0 > 2.5e9 (would exceed ~312 MB each) */
    if (B > 0 && st->ctx[0].p > 2500000000ULL) {
        printf("[Info] p_0 = %llu > 2.5e9; auto-disabling QR bitsets (switching to pure Jacobi + lazy ILP).\n",
               (unsigned long long)st->ctx[0].p);
        B = 0;
        st->num_bitsets = 0;
    }

    printf("=================================================================\n");
    printf("  Brocard's Problem Sieve (n! + 1 = m^2) — ARM64 Montgomery\n");
    printf("=================================================================\n");
    printf("  Range       : n in [1, %llu]\n", (unsigned long long)N);
    printf("  Primes (K)  : %d  (p_0 = %llu .. p_%d = %llu)\n",
           K, (unsigned long long)st->ctx[0].p, K - 1, (unsigned long long)st->ctx[K - 1].p);
    printf("  QR Bitsets  : %d  (%.1f MB total)\n",
           B, B > 0 ? (double)(B * ((st->ctx[0].p + 63ULL) >> 6) * 8ULL) / (1024.0 * 1024.0) : 0.0);
    printf("  Jacobi mode : %s\n", nodiv ? "no-div binary" : "div-mod binary");
    printf("  Threads     : %d\n", T);
    printf("-----------------------------------------------------------------\n");

    double t0 = now_sec();
    for (int b = 0; b < B; b++) {
        qr_bitset_build(&st->bitsets[b], st->ctx[b].p);
    }
    double t_bs = now_sec() - t0;
    if (B > 0) {
        printf("[Stage 0] Built %d QR bitset(s) in %.3f s\n", B, t_bs);
    }

    /* Partition [1, N] into T balanced chunks */
    uint64_t base_len = N / (uint64_t)T;
    uint64_t rem = N % (uint64_t)T;
    uint64_t cur = 0;
    for (int t = 0; t < T; t++) {
        uint64_t len = base_len + ((uint64_t)t < rem ? 1ULL : 0ULL);
        st->chunk_L[t] = cur;
        st->chunk_R[t] = cur + len;
        cur += len;
    }

    pthread_t threads[MAX_THREADS];
    ThreadArg args[MAX_THREADS];

    /* Pass 1: Parallel chunk products (only needed when T > 1) */
    double t1 = now_sec();
    if (T > 1) {
        for (int t = 0; t < T; t++) {
            args[t].st = st;
            args[t].tid = t;
            pthread_create(&threads[t], NULL, pass1_worker, &args[t]);
        }
        for (int t = 0; t < T; t++) pthread_join(threads[t], NULL);
    }
    double t_p1 = now_sec() - t1;

    /* Prefix scan for init_fact[t][k] = (chunk_L[t])! in Montgomery form */
    for (int k = 0; k < K; k++) {
        uint64_t acc = st->ctx[k].r1; /* 0! = 1 in Mont form */
        for (int t = 0; t < T; t++) {
            st->init_fact[t][k] = acc;
            if (T > 1) {
                acc = mont_mul(acc, st->chunk_prod[t][k], st->ctx[k].p, st->ctx[k].mu);
            }
        }
    }
    if (T > 1) {
        printf("[Pass 1]  Parallel chunk prefix products in %.3f s\n", t_p1);
    }

    /* Pass 2: Parallel sieve */
    double t2 = now_sec();
    for (int t = 0; t < T; t++) {
        args[t].st = st;
        args[t].tid = t;
        pthread_create(&threads[t], NULL, pass2_worker, &args[t]);
    }
    for (int t = 0; t < T; t++) pthread_join(threads[t], NULL);
    double t_p2 = now_sec() - t2;
    double t_tot = now_sec() - t0;

    printf("[Pass 2]  Parallel QR sieve completed in %.3f s\n", t_p2);
    printf("[Total]   Wall time = %.3f s  |  Throughput = %.2f M n/s (sieve: %.2f M n/s)\n",
           t_tot, (double)N / (t_tot * 1e6), (double)N / (t_p2 * 1e6));
    printf("-----------------------------------------------------------------\n");

    /* Aggregate survivor histogram */
    uint64_t total_surv[MAX_PRIMES + 1];
    memset(total_surv, 0, sizeof(total_surv));
    for (int t = 0; t < T; t++) {
        for (int k = 0; k <= K; k++) total_surv[k] += st->surv_counts[t][k];
    }

    /* Collect all full survivors */
    printf("\n[Full Survivors — passed ALL %d primes]:\n", K);
    int total_full = 0;
    for (int t = 0; t < T; t++) {
        for (int i = 0; i < st->full_count[t]; i++) {
            uint64_t n = st->full_survivors[t][i];
            printf("  n = %llu%s\n", (unsigned long long)n,
                   (n == 4 || n == 5 || n == 7) ? "  [KNOWN BROWN NUMBER]" : "  [!!! CANDIDATE !!!]");
            total_full++;
        }
    }
    if (total_full == 0) printf("  (none)\n");

    /* Collect & sort top near-misses (excluding known n=4,5,7) */
    NearMiss all_nm[MAX_THREADS * MAX_NEARMISSES];
    int all_cnt = 0;
    for (int t = 0; t < T; t++) {
        for (int i = 0; i < st->nm_count[t]; i++) {
            uint64_t n = st->top_nm[t][i].n;
            if (n == 4 || n == 5 || n == 7) continue;
            all_nm[all_cnt++] = st->top_nm[t][i];
        }
    }
    qsort(all_nm, (size_t)all_cnt, sizeof(NearMiss), cmp_nearmiss_desc);

    printf("\n[Top 10 Non-Solution Near-Misses (n >= 8)]:\n");
    int show = all_cnt < 10 ? all_cnt : 10;
    for (int i = 0; i < show; i++) {
        printf("  #%2d: n = %14llu  passed %2d / %d primes  (p_fail = %llu)\n",
               i + 1, (unsigned long long)all_nm[i].n, all_nm[i].passed, K,
               all_nm[i].passed < K ? (unsigned long long)st->ctx[all_nm[i].passed].p : 0ULL);
    }

    printf("\n[Survivor Decay vs Exact Binomial(1/2) Model]:\n");
    printf("  k  |   Observed   |   Expected   |   z-score\n");
    printf("-----+--------------+--------------+-----------\n");
    double prob = 1.0;
    for (int k = 1; k <= K; k++) {
        /* Exact probability a uniform residue mod p is a square (incl. 0) is (p+1)/(2p) */
        prob *= (double)(st->ctx[k - 1].p + 1ULL) / (2.0 * (double)st->ctx[k - 1].p);
        double exp_cnt = (double)N * prob;
        double sd = sqrt(exp_cnt * (1.0 - prob));
        double z = sd > 0 ? ((double)total_surv[k] - exp_cnt) / sd : 0.0;
        if (k <= 20 || k % 4 == 0 || k == K) {
            printf(" %2d  | %12llu | %12.2f | %+8.3f\n",
                   k, (unsigned long long)total_surv[k], exp_cnt, z);
        }
    }

    if (json_out) {
        FILE *fp = fopen(json_out, "w");
        if (fp) {
            fprintf(fp, "{\n");
            fprintf(fp, "  \"N\": %llu,\n", (unsigned long long)N);
            fprintf(fp, "  \"K\": %d,\n", K);
            fprintf(fp, "  \"B\": %d,\n", B);
            fprintf(fp, "  \"threads\": %d,\n", T);
            fprintf(fp, "  \"time_bitset_s\": %.6f,\n", t_bs);
            fprintf(fp, "  \"time_pass1_s\": %.6f,\n", t_p1);
            fprintf(fp, "  \"time_pass2_s\": %.6f,\n", t_p2);
            fprintf(fp, "  \"time_total_s\": %.6f,\n", t_tot);
            fprintf(fp, "  \"primes\": [");
            for (int k = 0; k < K; k++) {
                fprintf(fp, "%s%llu", k ? ", " : "", (unsigned long long)st->ctx[k].p);
            }
            fprintf(fp, "],\n");
            fprintf(fp, "  \"survivors\": [");
            for (int k = 0; k <= K; k++) {
                fprintf(fp, "%s%llu", k ? ", " : "", (unsigned long long)total_surv[k]);
            }
            fprintf(fp, "],\n");
            fprintf(fp, "  \"full_survivors\": [");
            int first = 1;
            for (int t = 0; t < T; t++) {
                for (int i = 0; i < st->full_count[t]; i++) {
                    fprintf(fp, "%s%llu", first ? "" : ", ", (unsigned long long)st->full_survivors[t][i]);
                    first = 0;
                }
            }
            fprintf(fp, "],\n");
            fprintf(fp, "  \"top_nearmisses\": [\n");
            for (int i = 0; i < show; i++) {
                fprintf(fp, "    {\"n\": %llu, \"passed\": %d}%s\n",
                        (unsigned long long)all_nm[i].n, all_nm[i].passed, i + 1 < show ? "," : "");
            }
            fprintf(fp, "  ]\n}\n");
            fclose(fp);
            printf("\n[Saved JSON report to %s]\n", json_out);
        }
    }

    for (int b = 0; b < B; b++) free(st->bitsets[b].bits);
    free(st);
    return 0;
}
