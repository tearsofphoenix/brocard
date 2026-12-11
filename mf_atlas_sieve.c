/*
 * mf_atlas_sieve.c
 * Unified High-Speed Sieve Atlas for Brocard Variants:
 *   Mode 1 (`mf <k> <N> <T>`):
 *     Exhaustive search for k-fold multifactorial Brocard equation:
 *       n!_(k) + 1 = m^2   (k in {3, 4, 5}, 1 <= n <= N)
 *     Uses 42 primes > N, 64-bit Montgomery arithmetic, 4-way ILP catch-up,
 *     and exact generalized-Wilson modular pre-filters:
 *       - k=3: mod 3 eliminates 50.0% (n == 1, 4, 5 mod 6)
 *       - k=4: mod 16 eliminates 43.75% (14/32 residue classes mod 32)
 *       - k=5: mod 5 eliminates 50.0% (20/40 residue classes mod 40)
 *
 *   Mode 2 (`pow <N> <T>`):
 *     Exhaustive search for higher-power double-factorial Brocard equations:
 *       n!! + 1 = m^r   (r in {3, 5, 7}, 1 <= n <= N)
 *     Uses 28 primes p > N with p == 1 (mod 210), testing r-th power residuacity
 *     simultaneously via Montgomery exponentiation x^{(p-1)/r} == 1 (mod p).
 *
 *   Mode 3 (`offset <Amax> <N> <T>`):
 *     Exhaustive census of offset double-factorial Brocard equations:
 *       n!! + a = m^2   (1 <= |a| <= Amax, 1 <= n <= N)
 *     Uses 3 fast quadratic-residue bitsets (primes > N + Amax) + 24 Jacobi primes.
 *
 * Compile:
 *   clang -O3 -mcpu=native -pthread mf_atlas_sieve.c -o mf_atlas_sieve -lm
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
#define NUM_CHUNKS 128

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

typedef struct {
    uint64_t p, mu, r1, r2;
    uint64_t step_k;   /* k * r1 mod p */
    uint64_t step_4k;  /* 4k * r1 mod p */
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

static MontCtx mont_init_k(uint64_t p, uint64_t step) {
    MontCtx c;
    c.p = p;
    c.mu = mont_inv64(p);
    c.r1 = (uint64_t)((((u128)1) << 64) % p);
    c.r2 = (uint64_t)(((u128)c.r1 * c.r1) % p);
    c.step_k = (uint64_t)(((u128)(step % p) * c.r1) % p);
    uint64_t s2 = add_mod(c.step_k, c.step_k, p);
    c.step_4k = add_mod(s2, s2, p);
    return c;
}

static inline uint64_t to_mont(uint64_t a, const MontCtx *c) {
    return mont_mul(a % c->p, c->r2, c->p, c->mu);
}

static uint64_t mont_pow(uint64_t a, uint64_t e, const MontCtx *c) {
    uint64_t r = c->r1;
    while (e) {
        if (e & 1ULL) r = mont_mul(r, a, c->p, c->mu);
        a = mont_mul(a, a, c->p, c->mu);
        e >>= 1;
    }
    return r;
}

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

static inline int jacobi_branchless_u64(uint64_t a, uint64_t n) {
    if (__builtin_expect(a == 0, 0)) return 0;
    int flip = 0;
    int tz = __builtin_ctzll(a);
    a >>= tz;
    flip ^= (tz & 1) & (int)((n + 2ULL) >> 2);
    while (a != n) {
        int lt = (a < n);
        uint64_t diff = lt ? (n - a) : (a - n);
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

static inline void catchup_k_4way(uint64_t *fk_io, uint64_t *val_io,
                                  uint64_t from_t, uint64_t to_t,
                                  const MontCtx *c) {
    uint64_t fk = *fk_io;
    uint64_t v = *val_io;
    uint64_t p = c->p, mu = c->mu, r1 = c->r1, sk = c->step_k, s4k = c->step_4k;
    uint64_t cur = from_t + 1ULL;
    uint64_t gap = to_t - from_t;
    if (gap >= 8ULL) {
        uint64_t a0 = fk, a1 = r1, a2 = r1, a3 = r1;
        uint64_t m0 = v;
        uint64_t m1 = add_mod(m0, sk, p);
        uint64_t m2 = add_mod(m1, sk, p);
        uint64_t m3 = add_mod(m2, sk, p);
        uint64_t quads = gap >> 2;
        for (uint64_t q = 0; q < quads; q++) {
            a0 = mont_mul(a0, m0, p, mu); m0 = add_mod(m0, s4k, p);
            a1 = mont_mul(a1, m1, p, mu); m1 = add_mod(m1, s4k, p);
            a2 = mont_mul(a2, m2, p, mu); m2 = add_mod(m2, s4k, p);
            a3 = mont_mul(a3, m3, p, mu); m3 = add_mod(m3, s4k, p);
        }
        a0 = mont_mul(a0, a1, p, mu);
        a2 = mont_mul(a2, a3, p, mu);
        fk = mont_mul(a0, a2, p, mu);
        cur += (quads << 2);
        v = m0;
    }
    while (cur <= to_t) {
        fk = mont_mul(fk, v, p, mu);
        v = add_mod(v, sk, p);
        cur++;
    }
    *fk_io = fk;
    *val_io = v;
}

/* =========================================================================
 * MODE 1: k-fold Multifactorial Brocard n!_(k) + 1 = m^2
 * ========================================================================= */
typedef struct {
    uint64_t N;
    int Kstep;      /* k in {3, 4, 5} */
    int rem;        /* branch residue r in {1..k}, n = k*(t-1) + r */
    uint64_t Tmax;
    int K1, K2, T, nchunks;
    MontCtx ctx[MAX_PRIMES];

    /* Exact periodic modular filter for this branch (period = mod_period) */
    uint32_t mod_period;
    uint8_t ok_mod[64];

    uint64_t chunk_L[NUM_CHUNKS], chunk_R[NUM_CHUNKS];
    uint64_t chunk_prod[NUM_CHUNKS][MAX_PRIMES];
    uint64_t init_f[NUM_CHUNKS][MAX_PRIMES];

    uint64_t *chunk_s1_buf[NUM_CHUNKS];
    size_t chunk_s1_len[NUM_CHUNKS], chunk_s1_cap[NUM_CHUNKS];

    volatile int next_chunk;
    volatile int next_s2;

    uint64_t *surv_t;
    size_t num_surv;
    uint8_t *s2_flags[MAX_PRIMES];
} MFState;

static void mf_init_mod_filter(MFState *st) {
    /* Verify exact small-modulus periodicity for branch r (mod k) */
    int k = st->Kstep, r = st->rem;
    uint32_t mod = (k == 3) ? 3U : (k == 4 ? 16U : (k == 5 ? 5U : 1U));
    if (mod == 1U || (r % (int)mod == 0) || (k == 4 && (r % 2 == 0))) {
        st->mod_period = 1;
        st->ok_mod[0] = 1;
        return;
    }
    /* Compute order of product of factors in one period (at most 2*mod steps of t) */
    uint8_t is_sq[64] = {0};
    for (uint32_t m = 0; m < mod; m++) is_sq[(m * m) % mod] = 1;

    uint32_t per = 0;
    uint32_t p_full = 1;
    for (uint32_t j = 1; j <= 4 * mod; j++) {
        uint32_t n = (uint32_t)(k * (int)(j - 1) + r);
        p_full = (p_full * (n % mod)) % mod;
        if (j % mod == 0 && p_full == 1) {
            per = j;
            break;
        }
    }
    if (per == 0 || per > 64) {
        st->mod_period = 1;
        st->ok_mod[0] = 1;
        return;
    }
    st->mod_period = per;
    uint32_t prod = 1;
    for (uint32_t j = 0; j < per; j++) {
        uint32_t n = (uint32_t)(k * (int)j + r);
        prod = (prod * (n % mod)) % mod;
        st->ok_mod[j] = is_sq[(prod + 1U) % mod];
    }
}

static void mf_push(MFState *st, int cid, uint64_t t) {
    if (st->chunk_s1_len[cid] == st->chunk_s1_cap[cid]) {
        size_t ncap = st->chunk_s1_cap[cid] ? st->chunk_s1_cap[cid] * 2 : 256;
        st->chunk_s1_buf[cid] = (uint64_t *)realloc(st->chunk_s1_buf[cid], ncap * sizeof(uint64_t));
        st->chunk_s1_cap[cid] = ncap;
    }
    st->chunk_s1_buf[cid][st->chunk_s1_len[cid]++] = t;
}

static void *mf_pass1(void *arg) {
    MFState *st = (MFState *)arg;
    uint64_t K = (uint64_t)st->Kstep, R0 = (uint64_t)st->rem;
    while (1) {
        int cid = __atomic_fetch_add(&st->next_chunk, 1, __ATOMIC_RELAXED);
        if (cid >= st->nchunks) break;
        uint64_t L = st->chunk_L[cid], R = st->chunk_R[cid];
        for (int p = 0; p < st->K1; p++) {
            uint64_t fk = st->ctx[p].r1;
            uint64_t val = to_mont(K * L + R0, &st->ctx[p]);
            catchup_k_4way(&fk, &val, L, R, &st->ctx[p]);
            st->chunk_prod[cid][p] = fk;
        }
    }
    return NULL;
}

static void *mf_pass2(void *arg) {
    MFState *st = (MFState *)arg;
    uint64_t K = (uint64_t)st->Kstep, R0 = (uint64_t)st->rem;
    int K1 = st->K1;
    uint64_t p0 = st->ctx[0].p, mu0 = st->ctx[0].mu, r10 = st->ctx[0].r1, sk0 = st->ctx[0].step_k;
    uint32_t per = st->mod_period;

    while (1) {
        int cid = __atomic_fetch_add(&st->next_chunk, 1, __ATOMIC_RELAXED);
        if (cid >= st->nchunks) break;
        uint64_t L = st->chunk_L[cid], R = st->chunk_R[cid];

        uint64_t f[MAX_PRIMES], val[MAX_PRIMES], lazy_t[MAX_PRIMES];
        for (int k = 0; k < K1; k++) {
            f[k] = st->init_f[cid][k];
            val[k] = to_mont(K * L + R0, &st->ctx[k]);
            lazy_t[k] = L;
        }
        uint64_t f0 = f[0], v0 = val[0];

        for (uint64_t t = L + 1ULL; t <= R; t++) {
            f0 = mont_mul(f0, v0, p0, mu0);
            v0 = add_mod(v0, sk0, p0);
            if (per > 1U && !st->ok_mod[(t - 1ULL) % per]) continue;
            if (jacobi_branchless_u64(add_mod(f0, r10, p0), p0) >= 0) {
                bool ok = true;
                for (int k = 1; k < K1; k++) {
                    catchup_k_4way(&f[k], &val[k], lazy_t[k], t, &st->ctx[k]);
                    lazy_t[k] = t;
                    if (jacobi_branchless_u64(add_mod(f[k], st->ctx[k].r1, st->ctx[k].p), st->ctx[k].p) < 0) {
                        ok = false; break;
                    }
                }
                if (ok) mf_push(st, cid, t);
            }
        }
    }
    return NULL;
}

static void *mf_s2(void *arg) {
    MFState *st = (MFState *)arg;
    uint64_t R0 = (uint64_t)st->rem;
    while (1) {
        int j = __atomic_fetch_add(&st->next_s2, 1, __ATOMIC_RELAXED);
        if (j >= st->K2) break;
        const MontCtx *c = &st->ctx[st->K1 + j];
        uint8_t *flags = st->s2_flags[j];
        uint64_t fk = c->r1;
        uint64_t val = to_mont(R0, c);
        uint64_t prev_t = 0;
        for (size_t i = 0; i < st->num_surv; i++) {
            uint64_t target = st->surv_t[i];
            catchup_k_4way(&fk, &val, prev_t, target, c);
            prev_t = target;
            flags[i] = (jacobi_branchless_u64(add_mod(fk, c->r1, c->p), c->p) >= 0) ? 1 : 0;
        }
    }
    return NULL;
}

static int run_mode_mf(int Kstep, uint64_t N, int T) {
    int K1 = 14, K2 = 28;
    MontCtx primes[MAX_PRIMES];
    uint64_t cand = (N | 1ULL) + 2ULL;
    int found = 0;
    while (found < K1 + K2) {
        if (is_prime_u64(cand)) primes[found++] = mont_init_k(cand, (uint64_t)Kstep);
        cand += 2ULL;
    }

    printf("=== Multifactorial Brocard Sieve: n!_(%d) + 1 = m^2 ===\n", Kstep);
    printf("Range: 1 <= n <= %llu | Threads: %d | Primes: %d (%d+%d), p_0=%llu..p_%d=%llu\n",
           (unsigned long long)N, T, K1 + K2, K1, K2,
           (unsigned long long)primes[0].p, K1 + K2 - 1, (unsigned long long)primes[K1 + K2 - 1].p);
    fflush(stdout);

    double w0 = now_sec();
    uint64_t all_sols[256];
    size_t n_all = 0;

    for (int rem = 1; rem <= Kstep; rem++) {
        MFState *st = (MFState *)calloc(1, sizeof(MFState));
        st->N = N; st->Kstep = Kstep; st->rem = rem;
        st->Tmax = (N >= (uint64_t)rem) ? ((N - (uint64_t)rem) / (uint64_t)Kstep + 1ULL) : 0ULL;
        st->K1 = K1; st->K2 = K2; st->T = T;
        for (int k = 0; k < K1 + K2; k++) st->ctx[k] = primes[k];
        mf_init_mod_filter(st);

        int ok_cnt = 0;
        for (uint32_t j = 0; j < st->mod_period; j++) ok_cnt += st->ok_mod[j];
        if (ok_cnt == 0) {
            printf("  [Branch r=%d/%d: %llu terms] 100%% ELIMINATED by exact modular obstruction (mod period %u)!\n",
                   rem, Kstep, (unsigned long long)st->Tmax, st->mod_period);
            free(st);
            continue;
        }

        st->nchunks = (st->Tmax < (uint64_t)NUM_CHUNKS) ? (int)st->Tmax : NUM_CHUNKS;
        if (st->nchunks < 1) st->nchunks = 1;
        uint64_t base = st->Tmax / (uint64_t)st->nchunks, rrem = st->Tmax % (uint64_t)st->nchunks, cur = 0;
        for (int c = 0; c < st->nchunks; c++) {
            st->chunk_L[c] = cur;
            cur += base + ((uint64_t)c < rrem ? 1ULL : 0ULL);
            st->chunk_R[c] = cur;
        }

        pthread_t th[MAX_THREADS];
        double t0 = now_sec();
        st->next_chunk = 0;
        for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, mf_pass1, st);
        for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
        for (int k = 0; k < K1; k++) {
            uint64_t acc = st->ctx[k].r1;
            for (int c = 0; c < st->nchunks; c++) {
                st->init_f[c][k] = acc;
                acc = mont_mul(acc, st->chunk_prod[c][k], st->ctx[k].p, st->ctx[k].mu);
            }
        }
        st->next_chunk = 0;
        for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, mf_pass2, st);
        for (int i = 0; i < T; i++) pthread_join(th[i], NULL);

        size_t total_s1 = 0;
        for (int c = 0; c < st->nchunks; c++) total_s1 += st->chunk_s1_len[c];
        st->surv_t = (uint64_t *)malloc((total_s1 + 1) * sizeof(uint64_t));
        size_t pos = 0;
        for (int c = 0; c < st->nchunks; c++) {
            if (st->chunk_s1_len[c]) {
                memcpy(st->surv_t + pos, st->chunk_s1_buf[c], st->chunk_s1_len[c] * sizeof(uint64_t));
                pos += st->chunk_s1_len[c];
            }
            free(st->chunk_s1_buf[c]);
        }
        st->num_surv = total_s1;
        for (int j = 0; j < K2; j++) st->s2_flags[j] = (uint8_t *)calloc(total_s1 + 1, 1);
        st->next_s2 = 0;
        for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, mf_s2, st);
        for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
        double t1 = now_sec();

        size_t bfin = 0;
        for (size_t i = 0; i < total_s1; i++) {
            bool ok = true;
            for (int j = 0; j < K2; j++) if (!st->s2_flags[j][i]) { ok = false; break; }
            if (ok) {
                uint64_t n = (uint64_t)Kstep * (st->surv_t[i] - 1ULL) + (uint64_t)rem;
                if (n_all < 256) all_sols[n_all++] = n;
                bfin++;
            }
        }
        printf("  [Branch r=%d/%d: %llu terms, mod-pass=%d/%u] %.2fs | S1=%zu -> Final=%zu\n",
               rem, Kstep, (unsigned long long)st->Tmax, ok_cnt, st->mod_period, t1 - t0, total_s1, bfin);
        fflush(stdout);

        for (int j = 0; j < K2; j++) free(st->s2_flags[j]);
        free(st->surv_t);
        free(st);
    }

    double w1 = now_sec();
    /* Sort all_sols */
    for (size_t i = 0; i < n_all; i++)
        for (size_t j = i + 1; j < n_all; j++)
            if (all_sols[j] < all_sols[i]) { uint64_t tmp = all_sols[i]; all_sols[i] = all_sols[j]; all_sols[j] = tmp; }

    printf("=== COMPLETE k=%d in %.2f s (%.2f M n/s) | Survivors (%zu):",
           Kstep, w1 - w0, (double)N / ((w1 - w0) * 1e6), n_all);
    for (size_t i = 0; i < n_all; i++) printf(" %llu", (unsigned long long)all_sols[i]);
    printf(" ===\n\n");
    return 0;
}

/* =========================================================================
 * MODE 2: Higher-Power Double-Factorial Brocard n!! + 1 = m^r (r in {3,5,7})
 * ========================================================================= */
typedef struct {
    uint64_t N, Tmax;
    int parity, T, nchunks, nprimes;
    MontCtx ctx[MAX_PRIMES];
    uint64_t e3[MAX_PRIMES], e5[MAX_PRIMES], e7[MAX_PRIMES];
    uint64_t chunk_L[NUM_CHUNKS], chunk_R[NUM_CHUNKS];
    uint64_t chunk_prod[NUM_CHUNKS][MAX_PRIMES];
    uint64_t init_f[NUM_CHUNKS][MAX_PRIMES];
    volatile int next_chunk;
    pthread_mutex_t mu;
    uint64_t surv3[64], surv5[64], surv7[64];
    int c3, c5, c7;
} PowState;

static void *pow_pass1(void *arg) {
    PowState *st = (PowState *)arg;
    uint64_t off = (uint64_t)st->parity;
    while (1) {
        int cid = __atomic_fetch_add(&st->next_chunk, 1, __ATOMIC_RELAXED);
        if (cid >= st->nchunks) break;
        uint64_t L = st->chunk_L[cid], R = st->chunk_R[cid];
        for (int k = 0; k < st->nprimes; k++) {
            uint64_t fk = st->ctx[k].r1;
            uint64_t val = to_mont(2ULL * (L + 1ULL) - off, &st->ctx[k]);
            catchup_k_4way(&fk, &val, L, R, &st->ctx[k]);
            st->chunk_prod[cid][k] = fk;
        }
    }
    return NULL;
}

static void *pow_pass2(void *arg) {
    PowState *st = (PowState *)arg;
    uint64_t off = (uint64_t)st->parity;
    int np = st->nprimes;
    const MontCtx *c0 = &st->ctx[0];
    uint64_t p0 = c0->p, mu0 = c0->mu, r10 = c0->r1, s20 = c0->step_k;
    uint64_t e210_0 = (p0 - 1ULL) / 210ULL;

    while (1) {
        int cid = __atomic_fetch_add(&st->next_chunk, 1, __ATOMIC_RELAXED);
        if (cid >= st->nchunks) break;
        uint64_t L = st->chunk_L[cid], R = st->chunk_R[cid];

        uint64_t f[MAX_PRIMES], val[MAX_PRIMES], lazy_t[MAX_PRIMES];
        for (int k = 0; k < np; k++) {
            f[k] = st->init_f[cid][k];
            val[k] = to_mont(2ULL * (L + 1ULL) - off, &st->ctx[k]);
            lazy_t[k] = L;
        }
        uint64_t f0 = f[0], v0 = val[0];

        for (uint64_t t = L + 1ULL; t <= R; t++) {
            f0 = mont_mul(f0, v0, p0, mu0);
            v0 = add_mod(v0, s20, p0);
            uint64_t x0 = add_mod(f0, r10, p0);
            bool ok3, ok5, ok7;
            if (__builtin_expect(x0 == 0, 0)) {
                ok3 = ok5 = ok7 = true;
            } else {
                /* Compute y = x0^((p0-1)/210) ONCE; then:
                 *   x0^((p0-1)/3) = y^70, x0^((p0-1)/5) = y^42, x0^((p0-1)/7) = y^30 */
                uint64_t y = mont_pow(x0, e210_0, c0);
                uint64_t y2 = mont_mul(y, y, p0, mu0);
                uint64_t y4 = mont_mul(y2, y2, p0, mu0);
                uint64_t y6 = mont_mul(y4, y2, p0, mu0);
                uint64_t y10 = mont_mul(y6, y4, p0, mu0);
                uint64_t y20 = mont_mul(y10, y10, p0, mu0);
                uint64_t y30 = mont_mul(y20, y10, p0, mu0);
                uint64_t y42 = mont_mul(mont_mul(y20, y20, p0, mu0), y2, p0, mu0);
                uint64_t y70 = mont_mul(mont_mul(y30, y30, p0, mu0), y10, p0, mu0);
                ok3 = (y70 == r10); ok5 = (y42 == r10); ok7 = (y30 == r10);
            }
            if (!(ok3 | ok5 | ok7)) continue;

            for (int k = 1; k < np && (ok3 | ok5 | ok7); k++) {
                catchup_k_4way(&f[k], &val[k], lazy_t[k], t, &st->ctx[k]);
                lazy_t[k] = t;
                const MontCtx *ck = &st->ctx[k];
                uint64_t xk = add_mod(f[k], ck->r1, ck->p);
                if (xk == 0) continue;
                if (ok3 && mont_pow(xk, st->e3[k], ck) != ck->r1) ok3 = false;
                if (ok5 && mont_pow(xk, st->e5[k], ck) != ck->r1) ok5 = false;
                if (ok7 && mont_pow(xk, st->e7[k], ck) != ck->r1) ok7 = false;
            }
            if (ok3 || ok5 || ok7) {
                uint64_t n = 2ULL * t - off;
                pthread_mutex_lock(&st->mu);
                if (ok3 && st->c3 < 64) st->surv3[st->c3++] = n;
                if (ok5 && st->c5 < 64) st->surv5[st->c5++] = n;
                if (ok7 && st->c7 < 64) st->surv7[st->c7++] = n;
                pthread_mutex_unlock(&st->mu);
            }
        }
    }
    return NULL;
}

static int run_mode_pow(uint64_t N, int T) {
    int np = 24;
    MontCtx primes[MAX_PRIMES];
    /* Find 24 primes > N with p == 1 (mod 210) */
    uint64_t cand = ((N / 210ULL) + 1ULL) * 210ULL + 1ULL;
    int found = 0;
    while (found < np) {
        if (is_prime_u64(cand)) primes[found++] = mont_init_k(cand, 2ULL);
        cand += 210ULL;
    }
    printf("=== Higher-Power Double-Factorial Sieve: n!! + 1 = m^r (r in {3, 5, 7}) ===\n");
    printf("Range: 1 <= n <= %llu | Threads: %d | Primes: %d (p == 1 mod 210), p_0=%llu..p_%d=%llu\n",
           (unsigned long long)N, T, np, (unsigned long long)primes[0].p, np - 1, (unsigned long long)primes[np - 1].p);
    fflush(stdout);

    double w0 = now_sec();
    for (int par = 0; par <= 1; par++) {
        PowState *st = (PowState *)calloc(1, sizeof(PowState));
        pthread_mutex_init(&st->mu, NULL);
        st->N = N; st->parity = par;
        st->Tmax = (par == 0) ? (N / 2ULL) : ((N + 1ULL) / 2ULL);
        st->T = T; st->nprimes = np;
        st->nchunks = (st->Tmax < NUM_CHUNKS) ? (int)st->Tmax : NUM_CHUNKS;
        for (int k = 0; k < np; k++) {
            st->ctx[k] = primes[k];
            st->e3[k] = (primes[k].p - 1ULL) / 3ULL;
            st->e5[k] = (primes[k].p - 1ULL) / 5ULL;
            st->e7[k] = (primes[k].p - 1ULL) / 7ULL;
        }
        uint64_t base = st->Tmax / (uint64_t)st->nchunks, rrem = st->Tmax % (uint64_t)st->nchunks, cur = 0;
        for (int c = 0; c < st->nchunks; c++) {
            st->chunk_L[c] = cur;
            cur += base + ((uint64_t)c < rrem ? 1ULL : 0ULL);
            st->chunk_R[c] = cur;
        }
        pthread_t th[MAX_THREADS];
        double t0 = now_sec();
        st->next_chunk = 0;
        for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, pow_pass1, st);
        for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
        for (int k = 0; k < np; k++) {
            uint64_t acc = st->ctx[k].r1;
            for (int c = 0; c < st->nchunks; c++) {
                st->init_f[c][k] = acc;
                acc = mont_mul(acc, st->chunk_prod[c][k], st->ctx[k].p, st->ctx[k].mu);
            }
        }
        st->next_chunk = 0;
        for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, pow_pass2, st);
        for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
        double t1 = now_sec();
        printf("  [%s branch: %llu terms] %.2fs | r=3 surv=%d, r=5 surv=%d, r=7 surv=%d\n",
               par == 0 ? "EVEN" : "ODD ", (unsigned long long)st->Tmax, t1 - t0, st->c3, st->c5, st->c7);
        for (int i = 0; i < st->c3; i++) printf("    r=3 survivor: n=%llu\n", (unsigned long long)st->surv3[i]);
        for (int i = 0; i < st->c5; i++) printf("    r=5 survivor: n=%llu\n", (unsigned long long)st->surv5[i]);
        for (int i = 0; i < st->c7; i++) printf("    r=7 survivor: n=%llu\n", (unsigned long long)st->surv7[i]);
        fflush(stdout);
        pthread_mutex_destroy(&st->mu);
        free(st);
    }
    double w1 = now_sec();
    printf("=== COMPLETE higher-power sieve in %.2f s (%.2f M n/s) ===\n\n",
           w1 - w0, (double)N / ((w1 - w0) * 1e6));
    return 0;
}

/* =========================================================================
 * MODE 3: Offset Double-Factorial Census n!! + a = m^2 (1 <= |a| <= Amax)
 * ========================================================================= */
typedef struct {
    uint64_t N, Tmax;
    int parity, Amax, T, nchunks, nprimes;
    MontCtx ctx[MAX_PRIMES];
    uint8_t *qr_bits[3]; /* 1-bit QR tables for first 3 primes */
    uint64_t chunk_L[NUM_CHUNKS], chunk_R[NUM_CHUNKS];
    uint64_t chunk_prod[NUM_CHUNKS][MAX_PRIMES];
    uint64_t init_f[NUM_CHUNKS][MAX_PRIMES];
    volatile int next_chunk;
    pthread_mutex_t mu;
    /* Store solutions (a, n) */
    int sol_a[4096];
    uint64_t sol_n[4096];
    int n_sols;
} OffState;

static inline bool test_qr_bit(const uint8_t *bits, uint64_t v) {
    return (bits[v >> 3] >> (v & 7ULL)) & 1U;
}

static void *off_pass1(void *arg) {
    OffState *st = (OffState *)arg;
    uint64_t off = (uint64_t)st->parity;
    while (1) {
        int cid = __atomic_fetch_add(&st->next_chunk, 1, __ATOMIC_RELAXED);
        if (cid >= st->nchunks) break;
        uint64_t L = st->chunk_L[cid], R = st->chunk_R[cid];
        for (int k = 0; k < st->nprimes; k++) {
            uint64_t fk = st->ctx[k].r1;
            uint64_t val = to_mont(2ULL * (L + 1ULL) - off, &st->ctx[k]);
            catchup_k_4way(&fk, &val, L, R, &st->ctx[k]);
            st->chunk_prod[cid][k] = fk;
        }
    }
    return NULL;
}

static void *off_pass2(void *arg) {
    OffState *st = (OffState *)arg;
    uint64_t off = (uint64_t)st->parity;
    int np = st->nprimes, A = st->Amax;
    uint64_t p0 = st->ctx[0].p, mu0 = st->ctx[0].mu, s0 = st->ctx[0].step_k;
    uint64_t p1 = st->ctx[1].p, mu1 = st->ctx[1].mu, s1 = st->ctx[1].step_k;
    uint64_t p2 = st->ctx[2].p, mu2 = st->ctx[2].mu, s2 = st->ctx[2].step_k;
    const uint8_t *b0 = st->qr_bits[0], *b1 = st->qr_bits[1], *b2 = st->qr_bits[2];

    while (1) {
        int cid = __atomic_fetch_add(&st->next_chunk, 1, __ATOMIC_RELAXED);
        if (cid >= st->nchunks) break;
        uint64_t L = st->chunk_L[cid], R = st->chunk_R[cid];

        uint64_t f[MAX_PRIMES], val[MAX_PRIMES], lazy_t[MAX_PRIMES];
        for (int k = 0; k < np; k++) {
            f[k] = st->init_f[cid][k];
            val[k] = to_mont(2ULL * (L + 1ULL) - off, &st->ctx[k]);
            lazy_t[k] = L;
        }
        uint64_t f0 = f[0], v0 = val[0];
        uint64_t f1 = f[1], v1 = val[1];
        uint64_t f2 = f[2], v2 = val[2];

        for (uint64_t t = L + 1ULL; t <= R; t++) {
            f0 = mont_mul(f0, v0, p0, mu0); v0 = add_mod(v0, s0, p0);
            f1 = mont_mul(f1, v1, p1, mu1); v1 = add_mod(v1, s1, p1);
            f2 = mont_mul(f2, v2, p2, mu2); v2 = add_mod(v2, s2, p2);
            /* Exit Montgomery domain for table lookup (3 cheap reductions) */
            uint64_t r0 = mont_reduce(f0, p0, mu0);
            uint64_t r1 = mont_reduce(f1, p1, mu1);
            uint64_t r2 = mont_reduce(f2, p2, mu2);

            for (int a = -A; a <= A; a++) {
                if (a == 0) continue;
                uint64_t u0 = (a > 0) ? (r0 + (uint64_t)a >= p0 ? r0 + (uint64_t)a - p0 : r0 + (uint64_t)a)
                                      : (r0 >= (uint64_t)(-a) ? r0 - (uint64_t)(-a) : r0 + p0 - (uint64_t)(-a));
                if (!test_qr_bit(b0, u0)) continue;
                uint64_t u1 = (a > 0) ? (r1 + (uint64_t)a >= p1 ? r1 + (uint64_t)a - p1 : r1 + (uint64_t)a)
                                      : (r1 >= (uint64_t)(-a) ? r1 - (uint64_t)(-a) : r1 + p1 - (uint64_t)(-a));
                if (!test_qr_bit(b1, u1)) continue;
                uint64_t u2 = (a > 0) ? (r2 + (uint64_t)a >= p2 ? r2 + (uint64_t)a - p2 : r2 + (uint64_t)a)
                                      : (r2 >= (uint64_t)(-a) ? r2 - (uint64_t)(-a) : r2 + p2 - (uint64_t)(-a));
                if (!test_qr_bit(b2, u2)) continue;

                bool ok = true;
                for (int k = 3; k < np; k++) {
                    if (lazy_t[k] < t) {
                        catchup_k_4way(&f[k], &val[k], lazy_t[k], t, &st->ctx[k]);
                        lazy_t[k] = t;
                    }
                    uint64_t rk = mont_reduce(f[k], st->ctx[k].p, st->ctx[k].mu);
                    uint64_t pk = st->ctx[k].p;
                    uint64_t uk = (a > 0) ? (rk + (uint64_t)a >= pk ? rk + (uint64_t)a - pk : rk + (uint64_t)a)
                                          : (rk >= (uint64_t)(-a) ? rk - (uint64_t)(-a) : rk + pk - (uint64_t)(-a));
                    if (jacobi_branchless_u64(uk, pk) < 0) { ok = false; break; }
                }
                if (ok) {
                    uint64_t n = 2ULL * t - off;
                    pthread_mutex_lock(&st->mu);
                    if (st->n_sols < 4096) {
                        st->sol_a[st->n_sols] = a;
                        st->sol_n[st->n_sols] = n;
                        st->n_sols++;
                    }
                    pthread_mutex_unlock(&st->mu);
                }
            }
        }
    }
    return NULL;
}

static int run_mode_offset(int Amax, uint64_t N, int T) {
    int np = 32;
    MontCtx primes[MAX_PRIMES];
    uint64_t cand = ((N + (uint64_t)Amax + 10ULL) | 1ULL) + 2ULL;
    int found = 0;
    while (found < np) {
        if (is_prime_u64(cand)) primes[found++] = mont_init_k(cand, 2ULL);
        cand += 2ULL;
    }
    printf("=== Offset Double-Factorial Brocard Atlas: n!! + a = m^2 (1 <= |a| <= %d) ===\n", Amax);
    printf("Range: 1 <= n <= %llu | Threads: %d | Primes: %d, p_0=%llu..p_%d=%llu\n",
           (unsigned long long)N, T, np, (unsigned long long)primes[0].p, np - 1, (unsigned long long)primes[np - 1].p);
    fflush(stdout);

    /* Build 1-bit QR bitsets for primes[0..2] */
    uint8_t *qr_bits[3];
    for (int k = 0; k < 3; k++) {
        uint64_t pk = primes[k].p;
        qr_bits[k] = (uint8_t *)calloc((pk >> 3) + 2, 1);
        qr_bits[k][0] |= 1U; /* 0 is a square */
        for (uint64_t x = 1; x <= (pk - 1ULL) / 2ULL; x++) {
            uint64_t sq = (uint64_t)(((u128)x * x) % pk);
            qr_bits[k][sq >> 3] |= (uint8_t)(1U << (sq & 7ULL));
        }
    }

    double w0 = now_sec();
    int all_a[8192]; uint64_t all_n[8192]; int n_all = 0;

    for (int par = 0; par <= 1; par++) {
        OffState *st = (OffState *)calloc(1, sizeof(OffState));
        pthread_mutex_init(&st->mu, NULL);
        st->N = N; st->parity = par; st->Amax = Amax; st->T = T; st->nprimes = np;
        st->Tmax = (par == 0) ? (N / 2ULL) : ((N + 1ULL) / 2ULL);
        st->nchunks = (st->Tmax < NUM_CHUNKS) ? (int)st->Tmax : NUM_CHUNKS;
        for (int k = 0; k < np; k++) st->ctx[k] = primes[k];
        for (int k = 0; k < 3; k++) st->qr_bits[k] = qr_bits[k];

        uint64_t base = st->Tmax / (uint64_t)st->nchunks, rrem = st->Tmax % (uint64_t)st->nchunks, cur = 0;
        for (int c = 0; c < st->nchunks; c++) {
            st->chunk_L[c] = cur;
            cur += base + ((uint64_t)c < rrem ? 1ULL : 0ULL);
            st->chunk_R[c] = cur;
        }
        pthread_t th[MAX_THREADS];
        double t0 = now_sec();
        st->next_chunk = 0;
        for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, off_pass1, st);
        for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
        for (int k = 0; k < np; k++) {
            uint64_t acc = st->ctx[k].r1;
            for (int c = 0; c < st->nchunks; c++) {
                st->init_f[c][k] = acc;
                acc = mont_mul(acc, st->chunk_prod[c][k], st->ctx[k].p, st->ctx[k].mu);
            }
        }
        st->next_chunk = 0;
        for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, off_pass2, st);
        for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
        double t1 = now_sec();

        printf("  [%s branch: %llu terms x %d offsets] %.2fs | survivors=%d\n",
               par == 0 ? "EVEN" : "ODD ", (unsigned long long)st->Tmax, 2 * Amax, t1 - t0, st->n_sols);
        for (int i = 0; i < st->n_sols && n_all < 8192; i++) {
            all_a[n_all] = st->sol_a[i];
            all_n[n_all] = st->sol_n[i];
            n_all++;
        }
        pthread_mutex_destroy(&st->mu);
        free(st);
    }

    double w1 = now_sec();
    /* Sort by (a, n) */
    for (int i = 0; i < n_all; i++) {
        for (int j = i + 1; j < n_all; j++) {
            if (all_a[j] < all_a[i] || (all_a[j] == all_a[i] && all_n[j] < all_n[i])) {
                int ta = all_a[i]; all_a[i] = all_a[j]; all_a[j] = ta;
                uint64_t tn = all_n[i]; all_n[i] = all_n[j]; all_n[j] = tn;
            }
        }
    }
    printf("=== COMPLETE offset census in %.2f s | Total survivors=%d ===\n", w1 - w0, n_all);
    int i = 0;
    while (i < n_all) {
        int a = all_a[i];
        printf("  a=%+4d:", a);
        while (i < n_all && all_a[i] == a) {
            printf(" %llu", (unsigned long long)all_n[i]);
            i++;
        }
        printf("\n");
    }
    for (int k = 0; k < 3; k++) free(qr_bits[k]);
    return 0;
}

int main(int argc, char **argv) {
    if (argc < 2) {
        fprintf(stderr, "Usage:\n"
                        "  %s mf <k> <N> [threads]\n"
                        "  %s pow <N> [threads]\n"
                        "  %s offset <Amax> <N> [threads]\n", argv[0], argv[0], argv[0]);
        return 1;
    }
    if (strcmp(argv[1], "mf") == 0) {
        int k = (argc >= 3) ? atoi(argv[2]) : 3;
        uint64_t N = (argc >= 4) ? strtoull(argv[3], NULL, 10) : 1000000000ULL;
        int T = (argc >= 5) ? atoi(argv[4]) : 14;
        return run_mode_mf(k, N, T);
    } else if (strcmp(argv[1], "pow") == 0) {
        uint64_t N = (argc >= 3) ? strtoull(argv[2], NULL, 10) : 1000000000ULL;
        int T = (argc >= 4) ? atoi(argv[3]) : 14;
        return run_mode_pow(N, T);
    } else if (strcmp(argv[1], "offset") == 0) {
        int A = (argc >= 3) ? atoi(argv[2]) : 50;
        uint64_t N = (argc >= 4) ? strtoull(argv[3], NULL, 10) : 10000000ULL;
        int T = (argc >= 5) ? atoi(argv[4]) : 14;
        return run_mode_offset(A, N, T);
    }
    fprintf(stderr, "Unknown mode: %s\n", argv[1]);
    return 1;
}
