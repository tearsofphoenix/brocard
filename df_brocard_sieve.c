/*
 * df_brocard_sieve.c
 * High-performance ARM64 Quadratic-Residue Sieve for the Double-Factorial Brocard Equation:
 *     n!! + 1 = m^2
 *
 * Mathematical Soundness:
 *   - Even branch (n = 2t, 1 <= t <= N/2):
 *       (2t)!! = prod_{j=1}^t (2j).
 *       For any prime p > N, p does not divide (2t)!!, and (2t)!! + 1 = m^2 implies
 *       Jacobi((2t)!! + 1, p) in {0, +1}.
 *   - Odd branch (n = 2t - 1, 1 <= t <= (N+1)/2):
 *       (2t-1)!! = prod_{j=1}^t (2j - 1).
 *       For n >= 7 with n = 1 or 7 (mod 8), n!! = 1 (mod 8) => n!! + 1 = 2 (mod 8),
 *       which is never a square (eliminates 50% of odd n unconditionally).
 *       For remaining odd n, any prime p > N gives Jacobi(n!! + 1, p) in {0, +1}.
 *   - Uses 64-bit Montgomery arithmetic with zero exit-conversion (R = 2^64 is a square),
 *     branchless ARM64 CSEL binary Jacobi symbol, and 2-stage parallel sieving (K1 + K2 primes).
 *
 * Compile:
 *   clang -O3 -mcpu=native -pthread df_brocard_sieve.c -o df_brocard_sieve -lm
 *
 * Usage:
 *   ./df_brocard_sieve [N] [threads] [K1] [K2]
 *   Default: N=10000000000 (10^10), threads=14, K1=14, K2=28 (42 primes > N)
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
    uint64_t step2; /* 2 * r1 mod p */
    uint64_t step8; /* 8 * r1 mod p */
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
    c.step2 = add_mod(c.r1, c.r1, p);
    uint64_t s4 = add_mod(c.step2, c.step2, p);
    c.step8 = add_mod(s4, s4, p);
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

/* ---- Reference & Branchless ARM64 CSEL Binary Jacobi ---- */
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

/* ---- 4-way ILP catch-up for arithmetic progression step 2 (double factorial!) ----
 * Multiplies *fk_io by prod_{t = from_t + 1}^{to_t} (2*t - offset),
 * where *val_io starts at to_mont(2*(from_t + 1) - offset) and steps by step2 = 2*r1.
 */
static inline void catchup_df_4way(uint64_t *fk_io, uint64_t *val_io,
                                   uint64_t from_t, uint64_t to_t,
                                   const MontCtx *c) {
    uint64_t fk = *fk_io;
    uint64_t v = *val_io;
    uint64_t p = c->p, mu = c->mu, r1 = c->r1, s2 = c->step2, s8 = c->step8;
    uint64_t cur = from_t + 1ULL;
    uint64_t gap = to_t - from_t;
    if (gap >= 8ULL) {
        uint64_t a0 = fk, a1 = r1, a2 = r1, a3 = r1;
        uint64_t m0 = v;
        uint64_t m1 = add_mod(m0, s2, p);
        uint64_t m2 = add_mod(m1, s2, p);
        uint64_t m3 = add_mod(m2, s2, p);
        uint64_t quads = gap >> 2;
        for (uint64_t q = 0; q < quads; q++) {
            a0 = mont_mul(a0, m0, p, mu); m0 = add_mod(m0, s8, p);
            a1 = mont_mul(a1, m1, p, mu); m1 = add_mod(m1, s8, p);
            a2 = mont_mul(a2, m2, p, mu); m2 = add_mod(m2, s8, p);
            a3 = mont_mul(a3, m3, p, mu); m3 = add_mod(m3, s8, p);
        }
        a0 = mont_mul(a0, a1, p, mu);
        a2 = mont_mul(a2, a3, p, mu);
        fk = mont_mul(a0, a2, p, mu);
        cur += (quads << 2);
        v = m0;
    }
    while (cur <= to_t) {
        fk = mont_mul(fk, v, p, mu);
        v = add_mod(v, s2, p);
        cur++;
    }
    *fk_io = fk;
    *val_io = v;
}

typedef struct {
    uint64_t N;
    int parity; /* 0 = even (n = 2t, offset=0), 1 = odd (n = 2t - 1, offset=1) */
    uint64_t Tmax; /* max t */
    int K1, K2, T;
    MontCtx ctx[MAX_PRIMES];

    uint64_t chunk_L[MAX_THREADS];
    uint64_t chunk_R[MAX_THREADS];
    uint64_t chunk_prod[MAX_THREADS][MAX_PRIMES];
    uint64_t init_df[MAX_THREADS][MAX_PRIMES];

    uint64_t *s1_buf[MAX_THREADS];
    size_t s1_len[MAX_THREADS];
    size_t s1_cap[MAX_THREADS];

    uint64_t *survivors_t;
    size_t num_survivors;
} DFState;

typedef struct {
    DFState *st;
    int tid;
} DFArg;

static void push_t(DFState *st, int tid, uint64_t t) {
    if (st->s1_len[tid] == st->s1_cap[tid]) {
        size_t ncap = st->s1_cap[tid] ? st->s1_cap[tid] * 2 : 4096;
        st->s1_buf[tid] = (uint64_t *)realloc(st->s1_buf[tid], ncap * sizeof(uint64_t));
        st->s1_cap[tid] = ncap;
    }
    st->s1_buf[tid][st->s1_len[tid]++] = t;
}

static void *s1_pass1(void *arg) {
    DFArg *a = (DFArg *)arg;
    DFState *st = a->st;
    int tid = a->tid;
    uint64_t L = st->chunk_L[tid], R = st->chunk_R[tid];
    uint64_t offset = (uint64_t)st->parity;

    for (int k = 0; k < st->K1; k++) {
        uint64_t fk = st->ctx[k].r1;
        uint64_t val = to_mont(2ULL * (L + 1ULL) - offset, &st->ctx[k]);
        catchup_df_4way(&fk, &val, L, R, &st->ctx[k]);
        st->chunk_prod[tid][k] = fk;
    }
    return NULL;
}

static void *s1_pass2(void *arg) {
    DFArg *a = (DFArg *)arg;
    DFState *st = a->st;
    int tid = a->tid;
    uint64_t L = st->chunk_L[tid], R = st->chunk_R[tid];
    uint64_t offset = (uint64_t)st->parity;
    int K1 = st->K1;

    uint64_t f[MAX_PRIMES], val[MAX_PRIMES], lazy_t[MAX_PRIMES];
    for (int k = 0; k < K1; k++) {
        f[k] = st->init_df[tid][k];
        val[k] = to_mont(2ULL * (L + 1ULL) - offset, &st->ctx[k]);
        lazy_t[k] = L;
    }

    uint64_t p0 = st->ctx[0].p, mu0 = st->ctx[0].mu, r10 = st->ctx[0].r1, s20 = st->ctx[0].step2;
    uint64_t f0 = f[0], v0_cur = val[0];

    if (st->parity == 1) {
        /* Odd branch: skip Jacobi when t >= 4 and (t & 3) in {0, 1} since n!! + 1 == 2 (mod 8) */
        for (uint64_t t = L + 1ULL; t <= R; t++) {
            f0 = mont_mul(f0, v0_cur, p0, mu0);
            v0_cur = add_mod(v0_cur, s20, p0);
            if (t >= 4ULL && ((t & 3ULL) <= 1ULL)) continue;
            uint64_t sum0 = add_mod(f0, r10, p0);
            if (jacobi_branchless_u64(sum0, p0) >= 0) {
                bool ok = true;
                for (int k = 1; k < K1; k++) {
                    catchup_df_4way(&f[k], &val[k], lazy_t[k], t, &st->ctx[k]);
                    lazy_t[k] = t;
                    uint64_t sumk = add_mod(f[k], st->ctx[k].r1, st->ctx[k].p);
                    if (jacobi_branchless_u64(sumk, st->ctx[k].p) < 0) { ok = false; break; }
                }
                if (ok) push_t(st, tid, t);
            }
        }
    } else {
        /* Even branch: test every t */
        for (uint64_t t = L + 1ULL; t <= R; t++) {
            f0 = mont_mul(f0, v0_cur, p0, mu0);
            v0_cur = add_mod(v0_cur, s20, p0);
            uint64_t sum0 = add_mod(f0, r10, p0);
            if (jacobi_branchless_u64(sum0, p0) >= 0) {
                bool ok = true;
                for (int k = 1; k < K1; k++) {
                    catchup_df_4way(&f[k], &val[k], lazy_t[k], t, &st->ctx[k]);
                    lazy_t[k] = t;
                    uint64_t sumk = add_mod(f[k], st->ctx[k].r1, st->ctx[k].p);
                    if (jacobi_branchless_u64(sumk, st->ctx[k].p) < 0) { ok = false; break; }
                }
                if (ok) push_t(st, tid, t);
            }
        }
    }
    return NULL;
}

typedef struct {
    DFState *st;
    int prime_idx;
    uint8_t *flags;
} S2Arg;

static void *s2_worker(void *arg) {
    S2Arg *a = (S2Arg *)arg;
    DFState *st = a->st;
    int k = a->prime_idx;
    const MontCtx *c = &st->ctx[k];
    uint64_t offset = (uint64_t)st->parity;

    uint64_t fk = c->r1;
    uint64_t val = to_mont(2ULL - offset, c);
    uint64_t prev_t = 0;

    for (size_t i = 0; i < st->num_survivors; i++) {
        uint64_t target = st->survivors_t[i];
        catchup_df_4way(&fk, &val, prev_t, target, c);
        prev_t = target;
        uint64_t sumk = add_mod(fk, c->r1, c->p);
        a->flags[i] = (jacobi_branchless_u64(sumk, c->p) >= 0) ? 1 : 0;
    }
    return NULL;
}

static void selftest(void) {
    /* 1. Verify branchless Jacobi against reference on p=10007 */
    for (uint64_t r = 0; r < 10007ULL; r++) {
        if (jacobi_branchless_u64(r, 10007ULL) != jacobi_ref_u64(r, 10007ULL)) {
            fprintf(stderr, "SELFTEST FAIL: Jacobi mismatch at %llu\n", (unsigned long long)r);
            exit(1);
        }
    }
    /* 2. Verify catchup_df_4way against direct modular product for both parities */
    uint64_t p = 10000000019ULL;
    MontCtx c = mont_init(p);
    for (int par = 0; par <= 1; par++) {
        uint64_t fk = c.r1;
        uint64_t val = to_mont(2ULL - (uint64_t)par, &c);
        catchup_df_4way(&fk, &val, 0, 100, &c);
        uint64_t got = mont_reduce(fk, c.p, c.mu);
        uint64_t ref = 1;
        for (uint64_t t = 1; t <= 100; t++) {
            ref = (uint64_t)(((u128)ref * (2ULL * t - (uint64_t)par)) % p);
        }
        if (got != ref) {
            fprintf(stderr, "SELFTEST FAIL: df_4way par=%d got=%llu ref=%llu\n",
                    par, (unsigned long long)got, (unsigned long long)ref);
            exit(1);
        }
    }
    /* 3. Verify mod-8 odd-branch identity up to t=200 */
    uint64_t prod8 = 1;
    for (uint64_t t = 1; t <= 200; t++) {
        uint64_t n = 2ULL * t - 1ULL;
        prod8 = (prod8 * (n & 7ULL)) & 7ULL;
        if (t >= 4ULL && ((t & 3ULL) <= 1ULL)) {
            if (((prod8 + 1ULL) & 7ULL) != 2ULL) {
                fprintf(stderr, "SELFTEST FAIL: mod-8 rule failed at n=%llu\n", (unsigned long long)n);
                exit(1);
            }
        }
    }
}

static size_t run_branch(uint64_t N, int parity, int T, int K1, int K2,
                         const MontCtx *primes, uint64_t *final_out, size_t max_out) {
    DFState st;
    memset(&st, 0, sizeof(st));
    st.N = N;
    st.parity = parity;
    st.Tmax = (parity == 0) ? (N / 2ULL) : ((N + 1ULL) / 2ULL);
    st.K1 = K1;
    st.K2 = K2;
    st.T = T;
    for (int k = 0; k < K1 + K2; k++) st.ctx[k] = primes[k];

    uint64_t base = st.Tmax / (uint64_t)T;
    uint64_t rem = st.Tmax % (uint64_t)T;
    uint64_t cur = 0;
    for (int i = 0; i < T; i++) {
        st.chunk_L[i] = cur;
        cur += base + ((uint64_t)i < rem ? 1ULL : 0ULL);
        st.chunk_R[i] = cur;
    }

    pthread_t th[MAX_THREADS];
    DFArg args[MAX_THREADS];

    double t0 = now_sec();
    for (int i = 0; i < T; i++) {
        args[i].st = &st; args[i].tid = i;
        pthread_create(&th[i], NULL, s1_pass1, &args[i]);
    }
    for (int i = 0; i < T; i++) pthread_join(th[i], NULL);

    for (int k = 0; k < K1; k++) {
        uint64_t acc = st.ctx[k].r1;
        for (int i = 0; i < T; i++) {
            st.init_df[i][k] = acc;
            acc = mont_mul(acc, st.chunk_prod[i][k], st.ctx[k].p, st.ctx[k].mu);
        }
    }
    double t1 = now_sec();

    for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, s1_pass2, &args[i]);
    for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
    double t2 = now_sec();

    size_t total_s1 = 0;
    for (int i = 0; i < T; i++) total_s1 += st.s1_len[i];
    st.survivors_t = (uint64_t *)malloc((total_s1 + 1) * sizeof(uint64_t));
    size_t pos = 0;
    for (int i = 0; i < T; i++) {
        if (st.s1_len[i] > 0) {
            memcpy(st.survivors_t + pos, st.s1_buf[i], st.s1_len[i] * sizeof(uint64_t));
            pos += st.s1_len[i];
        }
        free(st.s1_buf[i]);
    }
    st.num_survivors = total_s1;

    uint8_t *flags[MAX_PRIMES];
    for (int j = 0; j < K2; j++) {
        flags[j] = (uint8_t *)calloc(total_s1 + 1, 1);
    }

    int next_j = 0;
    while (next_j < K2) {
        int batch = (K2 - next_j < T) ? (K2 - next_j) : T;
        S2Arg s2a[MAX_THREADS];
        for (int b = 0; b < batch; b++) {
            int j = next_j + b;
            s2a[b].st = &st;
            s2a[b].prime_idx = K1 + j;
            s2a[b].flags = flags[j];
            pthread_create(&th[b], NULL, s2_worker, &s2a[b]);
        }
        for (int b = 0; b < batch; b++) pthread_join(th[b], NULL);
        next_j += batch;
    }
    double t3 = now_sec();

    size_t n_final = 0;
    for (size_t i = 0; i < total_s1; i++) {
        bool ok = true;
        for (int j = 0; j < K2; j++) {
            if (!flags[j][i]) { ok = false; break; }
        }
        if (ok) {
            uint64_t n = 2ULL * st.survivors_t[i] - (uint64_t)parity;
            if (n_final < max_out) final_out[n_final] = n;
            n_final++;
        }
    }

    printf("  [%s branch: %llu terms] Pass1=%.2fs, Pass2=%.2fs, Stage2=%.2fs (total=%.2fs) | S1=%zu -> Final=%zu\n",
           parity == 0 ? "EVEN" : "ODD ",
           (unsigned long long)st.Tmax,
           t1 - t0, t2 - t1, t3 - t2, t3 - t0, total_s1, n_final);
    fflush(stdout);

    for (int j = 0; j < K2; j++) free(flags[j]);
    free(st.survivors_t);
    return n_final;
}

int main(int argc, char **argv) {
    uint64_t N = (argc >= 2) ? strtoull(argv[1], NULL, 10) : 10000000000ULL;
    int T  = (argc >= 3) ? atoi(argv[2]) : 14;
    int K1 = (argc >= 4) ? atoi(argv[3]) : 14;
    int K2 = (argc >= 5) ? atoi(argv[4]) : 28;
    if (T > MAX_THREADS) T = MAX_THREADS;
    if (K1 + K2 > MAX_PRIMES) { fprintf(stderr, "K1+K2 > %d\n", MAX_PRIMES); return 1; }

    selftest();

    /* Select K1 + K2 consecutive primes strictly greater than N */
    MontCtx primes[MAX_PRIMES];
    uint64_t cand = (N | 1ULL) + 2ULL;
    int found = 0;
    while (found < K1 + K2) {
        if (is_prime_u64(cand)) {
            primes[found++] = mont_init(cand);
        }
        cand += 2ULL;
    }

    printf("=== Double-Factorial Brocard Sieve: n!! + 1 = m^2 ===\n");
    printf("Range: 1 <= n <= %llu | Threads: %d | Primes: %d (%d + %d), p_0 = %llu .. p_%d = %llu\n",
           (unsigned long long)N, T, K1 + K2, K1, K2,
           (unsigned long long)primes[0].p, K1 + K2 - 1, (unsigned long long)primes[K1 + K2 - 1].p);
    fflush(stdout);

    double wall0 = now_sec();
    uint64_t even_surv[1024], odd_surv[1024];
    size_t n_even = run_branch(N, 0, T, K1, K2, primes, even_surv, 1024);
    size_t n_odd  = run_branch(N, 1, T, K1, K2, primes, odd_surv, 1024);
    double wall1 = now_sec();

    printf("=== COMPLETE in %.2f s (%.2f M n/s) ===\n", wall1 - wall0, (double)N / ((wall1 - wall0) * 1e6));
    printf("Total survivors across all %d primes > %llu: %zu\n", K1 + K2, (unsigned long long)N, n_even + n_odd);
    printf("Even survivors (%zu):", n_even);
    for (size_t i = 0; i < n_even && i < 1024; i++) printf(" %llu", (unsigned long long)even_surv[i]);
    printf("\nOdd  survivors (%zu):", n_odd);
    for (size_t i = 0; i < n_odd && i < 1024; i++) printf(" %llu", (unsigned long long)odd_surv[i]);
    printf("\n");
    return 0;
}
