/*
 * df_brocard_sieve_v2.c
 * Ultra-fast ARM64 Quadratic-Residue Sieve for the Double-Factorial Brocard Equation:
 *     n!! + 1 = m^2   (target: 1 <= n <= 10^11)
 *
 * Key Algorithmic & Number-Theoretic Accelerations:
 *   1. Exact 2-adic Wilson Periodicity Filter (Odd Branch):
 *        By Gauss's generalized Wilson theorem, prod_{1 <= x < 2^r, x odd} x == 1 (mod 2^r)
 *        for all r >= 3, hence (n + 2^r)!! == n!! (mod 2^r) for EVERY odd n >= 1.
 *        At r = 14 (mod 16384), 7,336 of 8,192 odd residue classes (89.55%) have
 *        n!! + 1 non-square mod 16384 and are eliminated unconditionally in 1 cycle
 *        (asymptotic 2-adic obstruction density = 43/48 = 89.583%).
 *   2. 8-Way ILP Low-Hamming-Weight Euler Criterion (Stage 1 Primes p_0, p_1):
 *        When N < 2^37 + 9, we use two special primes > 10^11:
 *          p_0 = 2^37 + 9  = 137438953481, (p_0 - 1)/2 = 2^36 + 4       (HW=2, 37 mont_muls)
 *          p_1 = 2^37 + 41 = 137438953513, (p_1 - 1)/2 = 2^36 + 16 + 4  (HW=3, 38 mont_muls)
 *   3. Heterogeneous P-core / E-core Dynamic Work-Stealing:
 *        256 fine-grained chunks dynamically claimed via atomic fetch-add in Pass 1 & Pass 2,
 *        plus dynamic prime claiming in Stage 2 so Apple Silicon P-cores never wait on E-cores.
 *   4. 4-Way ILP Montgomery Catch-up + Branchless CSEL Binary Jacobi for p_2 .. p_{K1+K2-1}.
 *
 * Compile:
 *   clang -O3 -mcpu=native -pthread df_brocard_sieve_v2.c -o df_brocard_sieve_v2 -lm
 *
 * Usage:
 *   ./df_brocard_sieve_v2 [N] [threads] [K1] [K2]
 *   Default: N=100000000000 (10^11), threads=14, K1=14, K2=28 (42 primes > N)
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
#define NUM_CHUNKS 256
#define TWOPOW_R 14
#define TWOPOW_MOD (1U << TWOPOW_R)      /* 16384 */
#define TWOPOW_HALF (1U << (TWOPOW_R-1)) /* 8192 */
#define TWOPOW_MASK (TWOPOW_MOD - 1U)
#define TWOPOW_HALF_MASK (TWOPOW_HALF - 1U)

#define SPECIAL_P0 137438953481ULL /* 2^37 + 9,  (p-1)/2 = 2^36 + 4 */
#define SPECIAL_P1 137438953513ULL /* 2^37 + 41, (p-1)/2 = 2^36 + 16 + 4 */

static uint8_t odd_ok_2adic[TWOPOW_HALF];

static double now_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

typedef struct {
    uint64_t p;
    uint64_t mu;
    uint64_t r1;
    uint64_t r2;
    uint64_t step2;
    uint64_t step8;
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

static void init_2adic_table(void) {
    uint8_t is_sq[TWOPOW_MOD];
    memset(is_sq, 0, sizeof(is_sq));
    for (uint32_t m = 0; m < TWOPOW_MOD; m++) {
        is_sq[(m * m) & TWOPOW_MASK] = 1;
    }
    uint32_t prod = 1;
    int good_cnt = 0;
    for (uint32_t idx = 0; idx < TWOPOW_HALF; idx++) {
        uint32_t n = 2U * idx + 1U;
        prod = (prod * n) & TWOPOW_MASK;
        uint8_t ok = is_sq[(prod + 1U) & TWOPOW_MASK];
        odd_ok_2adic[idx] = ok;
        good_cnt += ok;
    }
    if (prod != 1U || good_cnt != 856) {
        fprintf(stderr, "FATAL: 2-adic table check failed (prod=%u, good=%d)\n", prod, good_cnt);
        exit(1);
    }
}

static inline void euler8_p0(uint64_t x[8], uint64_t p, uint64_t mu) {
    uint64_t x4[8];
    for (int i = 0; i < 8; i++) x[i] = mont_mul(x[i], x[i], p, mu);
    for (int i = 0; i < 8; i++) { x[i] = mont_mul(x[i], x[i], p, mu); x4[i] = x[i]; }
    for (int s = 0; s < 34; s++) {
        for (int i = 0; i < 8; i++) x[i] = mont_mul(x[i], x[i], p, mu);
    }
    for (int i = 0; i < 8; i++) x[i] = mont_mul(x[i], x4[i], p, mu);
}

static inline void euler8_p1(uint64_t x[8], uint64_t p, uint64_t mu) {
    uint64_t x4[8], x20[8];
    for (int i = 0; i < 8; i++) x[i] = mont_mul(x[i], x[i], p, mu);
    for (int i = 0; i < 8; i++) { x[i] = mont_mul(x[i], x[i], p, mu); x4[i] = x[i]; }
    for (int i = 0; i < 8; i++) x[i] = mont_mul(x[i], x[i], p, mu);
    for (int i = 0; i < 8; i++) { x[i] = mont_mul(x[i], x[i], p, mu); x20[i] = mont_mul(x[i], x4[i], p, mu); }
    for (int s = 0; s < 32; s++) {
        for (int i = 0; i < 8; i++) x[i] = mont_mul(x[i], x[i], p, mu);
    }
    for (int i = 0; i < 8; i++) x[i] = mont_mul(x[i], x20[i], p, mu);
}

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
    int parity;
    uint64_t Tstart, Tend, Tmax;
    int K1, K2, T, nchunks;
    bool use_special_euler;
    bool need_end_state;
    MontCtx ctx[MAX_PRIMES];
    uint64_t init_state[MAX_PRIMES];
    uint64_t end_state[MAX_PRIMES];

    uint64_t chunk_L[NUM_CHUNKS];
    uint64_t chunk_R[NUM_CHUNKS];
    uint64_t chunk_prod[NUM_CHUNKS][MAX_PRIMES];
    uint64_t init_df[NUM_CHUNKS][MAX_PRIMES];

    uint64_t *chunk_s1_buf[NUM_CHUNKS];
    size_t chunk_s1_len[NUM_CHUNKS];
    size_t chunk_s1_cap[NUM_CHUNKS];

    volatile int next_chunk;
    volatile int next_s2_prime;

    uint64_t *survivors_t;
    size_t num_survivors;
    uint8_t *s2_flags[MAX_PRIMES];
} DFState;

static void push_chunk_t(DFState *st, int cid, uint64_t t) {
    if (st->chunk_s1_len[cid] == st->chunk_s1_cap[cid]) {
        size_t ncap = st->chunk_s1_cap[cid] ? st->chunk_s1_cap[cid] * 2 : 512;
        st->chunk_s1_buf[cid] = (uint64_t *)realloc(st->chunk_s1_buf[cid], ncap * sizeof(uint64_t));
        st->chunk_s1_cap[cid] = ncap;
    }
    st->chunk_s1_buf[cid][st->chunk_s1_len[cid]++] = t;
}

static inline void check_rest_primes(DFState *st, int cid, uint64_t t,
                                     int start_k, uint64_t *f, uint64_t *val, uint64_t *lazy_t) {
    int K1 = st->K1;
    for (int k = start_k; k < K1; k++) {
        catchup_df_4way(&f[k], &val[k], lazy_t[k], t, &st->ctx[k]);
        lazy_t[k] = t;
        uint64_t sumk = add_mod(f[k], st->ctx[k].r1, st->ctx[k].p);
        if (jacobi_branchless_u64(sumk, st->ctx[k].p) < 0) return;
    }
    push_chunk_t(st, cid, t);
}

static void *s1_pass1_worker(void *arg) {
    DFState *st = (DFState *)arg;
    uint64_t offset = (uint64_t)st->parity;
    while (1) {
        int cid = __atomic_fetch_add(&st->next_chunk, 1, __ATOMIC_RELAXED);
        if (cid >= st->nchunks) break;
        uint64_t L = st->chunk_L[cid], R = st->chunk_R[cid];
        for (int k = 0; k < st->K1; k++) {
            uint64_t fk = st->ctx[k].r1;
            uint64_t val = to_mont(2ULL * (L + 1ULL) - offset, &st->ctx[k]);
            catchup_df_4way(&fk, &val, L, R, &st->ctx[k]);
            st->chunk_prod[cid][k] = fk;
        }
    }
    return NULL;
}

static void *s1_pass2_worker(void *arg) {
    DFState *st = (DFState *)arg;
    uint64_t offset = (uint64_t)st->parity;
    int K1 = st->K1;
    uint64_t p0 = st->ctx[0].p, mu0 = st->ctx[0].mu, r10 = st->ctx[0].r1, s20 = st->ctx[0].step2;
    uint64_t p1 = st->ctx[1].p, mu1 = st->ctx[1].mu, r11 = st->ctx[1].r1;

    while (1) {
        int cid = __atomic_fetch_add(&st->next_chunk, 1, __ATOMIC_RELAXED);
        if (cid >= st->nchunks) break;
        uint64_t L = st->chunk_L[cid], R = st->chunk_R[cid];

        uint64_t f[MAX_PRIMES], val[MAX_PRIMES], lazy_t[MAX_PRIMES];
        for (int k = 0; k < K1; k++) {
            f[k] = st->init_df[cid][k];
            val[k] = to_mont(2ULL * (L + 1ULL) - offset, &st->ctx[k]);
            lazy_t[k] = L;
        }
        uint64_t f0 = f[0], v0 = val[0];
        uint64_t b0_x[8], b0_t[8], b1_x[8], b1_t[8];
        int b0_cnt = 0, b1_cnt = 0;

        if (st->parity == 1) {
            for (uint64_t t = L + 1ULL; t <= R; t++) {
                f0 = mont_mul(f0, v0, p0, mu0);
                v0 = add_mod(v0, s20, p0);
                if (!odd_ok_2adic[(t - 1ULL) & TWOPOW_HALF_MASK]) continue;
                if (st->use_special_euler) {
                    b0_x[b0_cnt] = add_mod(f0, r10, p0);
                    b0_t[b0_cnt] = t;
                    if (++b0_cnt == 8) {
                        euler8_p0(b0_x, p0, mu0);
                        for (int i = 0; i < 8; i++) {
                            if (b0_x[i] == r10 || b0_x[i] == 0) {
                                uint64_t ts = b0_t[i];
                                catchup_df_4way(&f[1], &val[1], lazy_t[1], ts, &st->ctx[1]);
                                lazy_t[1] = ts;
                                b1_x[b1_cnt] = add_mod(f[1], r11, p1);
                                b1_t[b1_cnt] = ts;
                                if (++b1_cnt == 8) {
                                    euler8_p1(b1_x, p1, mu1);
                                    for (int j = 0; j < 8; j++) {
                                        if (b1_x[j] == r11 || b1_x[j] == 0)
                                            check_rest_primes(st, cid, b1_t[j], 2, f, val, lazy_t);
                                    }
                                    b1_cnt = 0;
                                }
                            }
                        }
                        b0_cnt = 0;
                    }
                } else {
                    if (jacobi_branchless_u64(add_mod(f0, r10, p0), p0) >= 0)
                        check_rest_primes(st, cid, t, 1, f, val, lazy_t);
                }
            }
        } else {
            for (uint64_t t = L + 1ULL; t <= R; t++) {
                f0 = mont_mul(f0, v0, p0, mu0);
                v0 = add_mod(v0, s20, p0);
                if (st->use_special_euler) {
                    b0_x[b0_cnt] = add_mod(f0, r10, p0);
                    b0_t[b0_cnt] = t;
                    if (++b0_cnt == 8) {
                        euler8_p0(b0_x, p0, mu0);
                        for (int i = 0; i < 8; i++) {
                            if (b0_x[i] == r10 || b0_x[i] == 0) {
                                uint64_t ts = b0_t[i];
                                catchup_df_4way(&f[1], &val[1], lazy_t[1], ts, &st->ctx[1]);
                                lazy_t[1] = ts;
                                b1_x[b1_cnt] = add_mod(f[1], r11, p1);
                                b1_t[b1_cnt] = ts;
                                if (++b1_cnt == 8) {
                                    euler8_p1(b1_x, p1, mu1);
                                    for (int j = 0; j < 8; j++) {
                                        if (b1_x[j] == r11 || b1_x[j] == 0)
                                            check_rest_primes(st, cid, b1_t[j], 2, f, val, lazy_t);
                                    }
                                    b1_cnt = 0;
                                }
                            }
                        }
                        b0_cnt = 0;
                    }
                } else {
                    if (jacobi_branchless_u64(add_mod(f0, r10, p0), p0) >= 0)
                        check_rest_primes(st, cid, t, 1, f, val, lazy_t);
                }
            }
        }

        if (st->use_special_euler) {
            for (int i = 0; i < b0_cnt; i++) {
                if (jacobi_branchless_u64(b0_x[i], p0) >= 0) {
                    uint64_t ts = b0_t[i];
                    catchup_df_4way(&f[1], &val[1], lazy_t[1], ts, &st->ctx[1]);
                    lazy_t[1] = ts;
                    b1_x[b1_cnt] = add_mod(f[1], r11, p1);
                    b1_t[b1_cnt] = ts;
                    if (++b1_cnt == 8) {
                        euler8_p1(b1_x, p1, mu1);
                        for (int j = 0; j < 8; j++) {
                            if (b1_x[j] == r11 || b1_x[j] == 0)
                                check_rest_primes(st, cid, b1_t[j], 2, f, val, lazy_t);
                        }
                        b1_cnt = 0;
                    }
                }
            }
            for (int j = 0; j < b1_cnt; j++) {
                if (jacobi_branchless_u64(b1_x[j], p1) >= 0)
                    check_rest_primes(st, cid, b1_t[j], 2, f, val, lazy_t);
            }
        }
    }
    return NULL;
}

static void *s2_dynamic_worker(void *arg) {
    DFState *st = (DFState *)arg;
    uint64_t offset = (uint64_t)st->parity;
    while (1) {
        int j = __atomic_fetch_add(&st->next_s2_prime, 1, __ATOMIC_RELAXED);
        if (j >= st->K2) break;
        const MontCtx *c = &st->ctx[st->K1 + j];
        uint8_t *flags = st->s2_flags[j];

        uint64_t fk = st->init_state[st->K1 + j];
        uint64_t val = to_mont(2ULL * (st->Tstart + 1ULL) - offset, c);
        uint64_t prev_t = st->Tstart;

        for (size_t i = 0; i < st->num_survivors; i++) {
            uint64_t target = st->survivors_t[i];
            catchup_df_4way(&fk, &val, prev_t, target, c);
            prev_t = target;
            uint64_t sumk = add_mod(fk, c->r1, c->p);
            flags[i] = (jacobi_branchless_u64(sumk, c->p) >= 0) ? 1 : 0;
        }
        if (st->need_end_state && prev_t < st->Tend) {
            catchup_df_4way(&fk, &val, prev_t, st->Tend, c);
        }
        st->end_state[st->K1 + j] = fk;
    }
    return NULL;
}

static void selftest(void) {
    init_2adic_table();
    if (!is_prime_u64(SPECIAL_P0) || !is_prime_u64(SPECIAL_P1)) {
        fprintf(stderr, "SELFTEST FAIL: special primes not prime\n");
        exit(1);
    }
    MontCtx c0 = mont_init(SPECIAL_P0);
    MontCtx c1 = mont_init(SPECIAL_P1);
    uint64_t x0[8], orig0[8], x1[8], orig1[8];
    for (uint64_t base = 0; base < 2000; base += 8) {
        for (int i = 0; i < 8; i++) {
            uint64_t v = (base + (uint64_t)i) * 123456789ULL + 7ULL;
            x0[i] = orig0[i] = to_mont(v, &c0);
            x1[i] = orig1[i] = to_mont(v, &c1);
        }
        euler8_p0(x0, c0.p, c0.mu);
        euler8_p1(x1, c1.p, c1.mu);
        for (int i = 0; i < 8; i++) {
            int r0 = jacobi_ref_u64(orig0[i], c0.p);
            int e0 = (x0[i] == 0) ? 0 : (x0[i] == c0.r1 ? 1 : -1);
            int r1 = jacobi_ref_u64(orig1[i], c1.p);
            int e1 = (x1[i] == 0) ? 0 : (x1[i] == c1.r1 ? 1 : -1);
            if (r0 != e0 || r1 != e1) {
                fprintf(stderr, "SELFTEST FAIL: Euler8 mismatch\n");
                exit(1);
            }
        }
    }
    if (!odd_ok_2adic[1] || !odd_ok_2adic[2] || odd_ok_2adic[0]) {
        fprintf(stderr, "SELFTEST FAIL: 2-adic table wrong\n");
        exit(1);
    }
    for (uint64_t r = 0; r < 10007ULL; r++) {
        if (jacobi_branchless_u64(r, 10007ULL) != jacobi_ref_u64(r, 10007ULL)) {
            fprintf(stderr, "SELFTEST FAIL: Jacobi mismatch\n");
            exit(1);
        }
    }
}

static size_t run_branch(uint64_t N, int parity, int T, int K1, int K2,
                         bool use_special, const MontCtx *primes,
                         uint64_t t_start, uint64_t t_end,
                         const char *ckpt_in, const char *ckpt_out,
                         uint64_t *final_out, size_t max_out) {
    DFState *st = (DFState *)calloc(1, sizeof(DFState));
    st->N = N;
    st->parity = parity;
    uint64_t full_tmax = (parity == 0) ? (N / 2ULL) : ((N + 1ULL) / 2ULL);
    st->Tstart = t_start;
    st->Tend = (t_end == 0 || t_end > full_tmax) ? full_tmax : t_end;
    st->Tmax = st->Tend - st->Tstart;
    st->K1 = K1;
    st->K2 = K2;
    st->T = T;
    st->need_end_state = (ckpt_out != NULL && ckpt_out[0] != '\0' && strcmp(ckpt_out, "-") != 0);
    st->nchunks = (st->Tmax < (uint64_t)NUM_CHUNKS) ? (int)st->Tmax : NUM_CHUNKS;
    if (st->nchunks < 1) st->nchunks = 1;
    st->use_special_euler = use_special;
    for (int k = 0; k < K1 + K2; k++) {
        st->ctx[k] = primes[k];
        st->init_state[k] = primes[k].r1;
    }

    if (ckpt_in != NULL && ckpt_in[0] != '\0' && strcmp(ckpt_in, "-") != 0) {
        FILE *fp = fopen(ckpt_in, "r");
        if (!fp) { fprintf(stderr, "FATAL: cannot open ckpt_in %s\n", ckpt_in); exit(1); }
        uint64_t cN, cT; int cPar, cK1, cK2;
        if (fscanf(fp, "DFCKPT %llu %d %llu %d %d\n",
                   (unsigned long long *)&cN, &cPar, (unsigned long long *)&cT, &cK1, &cK2) != 5 ||
            cN != N || cPar != parity || cT != st->Tstart || cK1 != K1 || cK2 != K2) {
            fprintf(stderr, "FATAL: ckpt_in header mismatch\n");
            exit(1);
        }
        for (int k = 0; k < K1 + K2; k++) {
            uint64_t cp, val;
            if (fscanf(fp, "%llu %llu\n", (unsigned long long *)&cp, (unsigned long long *)&val) != 2 ||
                cp != primes[k].p) {
                fprintf(stderr, "FATAL: ckpt_in prime mismatch at %d\n", k);
                exit(1);
            }
            st->init_state[k] = val;
        }
        fclose(fp);
    } else if (st->Tstart > 0) {
        fprintf(stderr, "FATAL: Tstart > 0 requires valid ckpt_in\n");
        exit(1);
    }

    uint64_t base = st->Tmax / (uint64_t)st->nchunks;
    uint64_t rem = st->Tmax % (uint64_t)st->nchunks;
    uint64_t cur = st->Tstart;
    for (int i = 0; i < st->nchunks; i++) {
        st->chunk_L[i] = cur;
        cur += base + ((uint64_t)i < rem ? 1ULL : 0ULL);
        st->chunk_R[i] = cur;
    }

    pthread_t th[MAX_THREADS];

    double t0 = now_sec();
    st->next_chunk = 0;
    for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, s1_pass1_worker, st);
    for (int i = 0; i < T; i++) pthread_join(th[i], NULL);

    for (int k = 0; k < K1; k++) {
        uint64_t acc = st->init_state[k];
        for (int c = 0; c < st->nchunks; c++) {
            st->init_df[c][k] = acc;
            acc = mont_mul(acc, st->chunk_prod[c][k], st->ctx[k].p, st->ctx[k].mu);
        }
        st->end_state[k] = acc;
    }
    double t1 = now_sec();

    st->next_chunk = 0;
    for (int i = 0; i < T; i++) pthread_create(&th[i], NULL, s1_pass2_worker, st);
    for (int i = 0; i < T; i++) pthread_join(th[i], NULL);
    double t2 = now_sec();

    size_t total_s1 = 0;
    for (int c = 0; c < st->nchunks; c++) total_s1 += st->chunk_s1_len[c];
    st->survivors_t = (uint64_t *)malloc((total_s1 + 1) * sizeof(uint64_t));
    size_t pos = 0;
    for (int c = 0; c < st->nchunks; c++) {
        if (st->chunk_s1_len[c] > 0) {
            memcpy(st->survivors_t + pos, st->chunk_s1_buf[c], st->chunk_s1_len[c] * sizeof(uint64_t));
            pos += st->chunk_s1_len[c];
        }
        free(st->chunk_s1_buf[c]);
    }
    st->num_survivors = total_s1;

    for (int j = 0; j < K2; j++) {
        st->s2_flags[j] = (uint8_t *)calloc(total_s1 + 1, 1);
    }
    st->next_s2_prime = 0;
    int s2_threads = (K2 < T) ? K2 : T;
    for (int i = 0; i < s2_threads; i++) pthread_create(&th[i], NULL, s2_dynamic_worker, st);
    for (int i = 0; i < s2_threads; i++) pthread_join(th[i], NULL);
    double t3 = now_sec();

    if (st->need_end_state) {
        FILE *fp = fopen(ckpt_out, "w");
        if (!fp) { fprintf(stderr, "FATAL: cannot open ckpt_out %s\n", ckpt_out); exit(1); }
        fprintf(fp, "DFCKPT %llu %d %llu %d %d\n",
                (unsigned long long)N, parity, (unsigned long long)st->Tend, K1, K2);
        for (int k = 0; k < K1 + K2; k++) {
            fprintf(fp, "%llu %llu\n", (unsigned long long)primes[k].p, (unsigned long long)st->end_state[k]);
        }
        fclose(fp);
    }

    size_t n_final = 0;
    for (size_t i = 0; i < total_s1; i++) {
        bool ok = true;
        for (int j = 0; j < K2; j++) {
            if (!st->s2_flags[j][i]) { ok = false; break; }
        }
        if (ok) {
            uint64_t n = 2ULL * st->survivors_t[i] - (uint64_t)parity;
            if (n_final < max_out) final_out[n_final] = n;
            n_final++;
        }
    }

    printf("  [%s branch t=(%llu, %llu]: %llu terms] Pass1=%.2fs, Pass2=%.2fs, Stage2=%.2fs (total=%.2fs) | S1=%zu -> Final=%zu\n",
           parity == 0 ? "EVEN" : "ODD ",
           (unsigned long long)st->Tstart, (unsigned long long)st->Tend,
           (unsigned long long)st->Tmax,
           t1 - t0, t2 - t1, t3 - t2, t3 - t0, total_s1, n_final);
    fflush(stdout);

    for (int j = 0; j < K2; j++) free(st->s2_flags[j]);
    free(st->survivors_t);
    free(st);
    return n_final;
}

int main(int argc, char **argv) {
    uint64_t N = (argc >= 2) ? strtoull(argv[1], NULL, 10) : 100000000000ULL;
    int T  = (argc >= 3) ? atoi(argv[2]) : 14;
    int K1 = (argc >= 4) ? atoi(argv[3]) : 14;
    int K2 = (argc >= 5) ? atoi(argv[4]) : 28;
    const char *branch = (argc >= 6) ? argv[5] : "both";
    uint64_t t_start = (argc >= 7) ? strtoull(argv[6], NULL, 10) : 0ULL;
    uint64_t t_end   = (argc >= 8) ? strtoull(argv[7], NULL, 10) : 0ULL;
    const char *ckpt_in  = (argc >= 9)  ? argv[8] : NULL;
    const char *ckpt_out = (argc >= 10) ? argv[9] : NULL;

    if (T > MAX_THREADS) T = MAX_THREADS;
    if (K1 < 2 || K1 + K2 > MAX_PRIMES) { fprintf(stderr, "Invalid K1/K2\n"); return 1; }

    selftest();

    MontCtx primes[MAX_PRIMES];
    bool use_special = (N < SPECIAL_P0);
    int found = 0;
    uint64_t cand;
    if (use_special) {
        primes[found++] = mont_init(SPECIAL_P0);
        primes[found++] = mont_init(SPECIAL_P1);
        cand = SPECIAL_P1 + 2ULL;
    } else {
        cand = (N | 1ULL) + 2ULL;
    }
    while (found < K1 + K2) {
        if (is_prime_u64(cand)) {
            primes[found++] = mont_init(cand);
        }
        cand += 2ULL;
    }

    printf("=== Double-Factorial Brocard Sieve v2 (2-adic mod-16384 + 8-way Euler + Work-Stealing): n!! + 1 = m^2 ===\n");
    printf("Range: 1 <= n <= %llu | Branch: %s | Threads: %d | Primes: %d (%d + %d), p_0 = %llu .. p_%d = %llu\n",
           (unsigned long long)N, branch, T, K1 + K2, K1, K2,
           (unsigned long long)primes[0].p, K1 + K2 - 1, (unsigned long long)primes[K1 + K2 - 1].p);
    fflush(stdout);

    double wall0 = now_sec();
    uint64_t even_surv[1024], odd_surv[1024];
    size_t n_even = 0, n_odd = 0;
    uint64_t checked_n = 0;
    if (strcmp(branch, "both") == 0 || strcmp(branch, "even") == 0) {
        n_even = run_branch(N, 0, T, K1, K2, use_special, primes, t_start, t_end, ckpt_in, ckpt_out, even_surv, 1024);
        uint64_t e_end = (t_end == 0 || t_end > N / 2ULL) ? (N / 2ULL) : t_end;
        checked_n += (e_end - t_start);
    }
    if (strcmp(branch, "both") == 0 || strcmp(branch, "odd") == 0) {
        n_odd  = run_branch(N, 1, T, K1, K2, use_special, primes, t_start, t_end, ckpt_in, ckpt_out, odd_surv, 1024);
        uint64_t o_end = (t_end == 0 || t_end > (N + 1ULL) / 2ULL) ? ((N + 1ULL) / 2ULL) : t_end;
        checked_n += (o_end - t_start);
    }
    double wall1 = now_sec();

    printf("=== COMPLETE in %.2f s (%.2f M terms/s) ===\n", wall1 - wall0, (double)checked_n / ((wall1 - wall0) * 1e6));
    printf("Total survivors across all %d primes > %llu: %zu\n", K1 + K2, (unsigned long long)N, n_even + n_odd);
    if (strcmp(branch, "both") == 0 || strcmp(branch, "even") == 0) {
        printf("Even survivors (%zu):", n_even);
        for (size_t i = 0; i < n_even && i < 1024; i++) printf(" %llu", (unsigned long long)even_surv[i]);
        printf("\n");
    }
    if (strcmp(branch, "both") == 0 || strcmp(branch, "odd") == 0) {
        printf("Odd  survivors (%zu):", n_odd);
        for (size_t i = 0; i < n_odd && i < 1024; i++) printf(" %llu", (unsigned long long)odd_surv[i]);
        printf("\n");
    }
    return 0;
}

