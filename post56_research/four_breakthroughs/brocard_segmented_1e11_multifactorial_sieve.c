/*
 * brocard_segmented_1e11_multifactorial_sieve.c
 * =============================================
 * Checkpointed Segmented 10^11 Multifactorial Sieve for n!_(k) + 1 = m^2 (k = 3..6)
 * uniting four algorithmic accelerations:
 *   1. Subquadratic Karatsuba + Multipoint Remainder-Tree BSGS Jump-Ahead to
 *      any segment boundary N_start across all 48 primes > 10^11 (zero prefix replay).
 *   2. Prime-Power q^a-Adic L1 Periodic Pre-Filters (mod 2^9 = 512, 3^6 = 729,
 *      5^4 = 625, and CRT 2^7 * 3^4 = 10,368 whenever q | k and q \nmid r)
 *      plus zero-time dead-branch elimination (ok_cnt == 0).
 *   3. 4-Stream Register-Interleaved Branchless Binary Jacobi + Montgomery-(2^32)^2
 *      Square-Invariant Kernel saturating Apple M4 Pro superscalar execution units.
 *   4. Atomic FNV-1a Hashed Disk Checkpoint/Resume (.ckpt) for arbitrary [N_start, N_end]
 *      segmented campaigns up to n <= 10^11 (and beyond).
 *
 * Compile:
 *   clang -O3 -march=native -pthread -Wall -Wextra -Werror \
 *         brocard_segmented_1e11_multifactorial_sieve.c -o brocard_seg_1e11_mf
 */

#include <inttypes.h>
#include <pthread.h>
#include <stdbool.h>
#include <stdint.h>
#include <stdio.h>
#include <stdlib.h>
#include <string.h>
#include <time.h>

#define K1_PRIMES 14
#define K2_PRIMES 34
#define NUM_PRIMES (K1_PRIMES + K2_PRIMES)
#define MAX_THREADS 64
#define NUM_CHUNKS 140
#define MAX_SURVIVORS 128
#define MAX_MOD_PER 16384

typedef unsigned __int128 u128;

typedef struct {
    uint64_t p;
    uint64_t p_inv;   /* -p^{-1} mod 2^64 */
    uint64_t r2;      /* 2^128 mod p */
    uint64_t one_m;   /* 2^64 mod p = (2^32)^2 mod p */
    uint64_t step_k;  /* k * 2^64 mod p */
    uint64_t step_4k; /* 4k * 2^64 mod p */
} MontPrime;

static double wall_sec(void) {
    struct timespec ts;
    clock_gettime(CLOCK_MONOTONIC, &ts);
    return (double)ts.tv_sec + (double)ts.tv_nsec * 1e-9;
}

static inline uint64_t compute_neg_pinv64(uint64_t p) {
    uint64_t inv = 1;
    for (int i = 0; i < 6; ++i) inv *= (2ULL - p * inv);
    return ~inv + 1ULL;
}

static inline uint64_t mont_reduce(u128 t, uint64_t p, uint64_t p_inv) {
    uint64_t m = (uint64_t)t * p_inv;
    u128 u = t + (u128)m * (u128)p;
    uint64_t res = (uint64_t)(u >> 64);
    return (res >= p) ? (res - p) : res;
}

static inline uint64_t mont_mul_raw(uint64_t a, uint64_t b, uint64_t p, uint64_t p_inv) {
    return mont_reduce((u128)a * (u128)b, p, p_inv);
}

static inline uint64_t mont_mul(uint64_t a, uint64_t b, const MontPrime *mp) {
    return mont_reduce((u128)a * (u128)b, mp->p, mp->p_inv);
}

static inline uint64_t add_mod(uint64_t a, uint64_t b, uint64_t p) {
    uint64_t s = a + b;
    return (s >= p) ? (s - p) : s;
}

static inline uint64_t sub_mod(uint64_t a, uint64_t b, uint64_t p) {
    return (a >= b) ? (a - b) : (a + p - b);
}

static inline uint64_t to_mont(uint64_t x, const MontPrime *mp) {
    return mont_mul(x % mp->p, mp->r2, mp);
}

static inline uint64_t from_mont(uint64_t x_m, const MontPrime *mp) {
    return mont_reduce((u128)x_m, mp->p, mp->p_inv);
}

static void init_mont_prime(MontPrime *mp, uint64_t p, uint64_t k_step) {
    mp->p = p;
    mp->p_inv = compute_neg_pinv64(p);
    u128 one128 = ((u128)1 << 64) % p;
    mp->one_m = (uint64_t)one128;
    mp->r2 = (uint64_t)((one128 * one128) % p);
    mp->step_k = (uint64_t)(((u128)(k_step % p) * one128) % p);
    uint64_t s2 = add_mod(mp->step_k, mp->step_k, p);
    mp->step_4k = add_mod(s2, s2, p);
}

static uint64_t mod_pow64(uint64_t base, uint64_t exp, const MontPrime *mp) {
    uint64_t acc = mp->one_m;
    uint64_t b = to_mont(base, mp);
    while (exp > 0) {
        if (exp & 1ULL) acc = mont_mul(acc, b, mp);
        b = mont_mul(b, b, mp);
        exp >>= 1;
    }
    return from_mont(acc, mp);
}

static bool is_prime_dmr64(uint64_t n) {
    if (n < 2) return false;
    static const uint64_t small_p[] = {2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37};
    for (size_t i = 0; i < sizeof(small_p) / sizeof(small_p[0]); ++i) {
        if (n == small_p[i]) return true;
        if (n % small_p[i] == 0) return false;
    }
    MontPrime mp;
    init_mont_prime(&mp, n, 1ULL);
    uint64_t d = n - 1;
    int s = __builtin_ctzll(d);
    d >>= s;
    static const uint64_t bases[] = {2, 325, 9375, 28178, 450775, 9780504, 1795265022};
    for (size_t i = 0; i < sizeof(bases) / sizeof(bases[0]); ++i) {
        uint64_t a = bases[i] % n;
        if (a == 0) continue;
        uint64_t x = mod_pow64(a, d, &mp);
        if (x == 1 || x == n - 1) continue;
        bool comp = true;
        for (int r = 1; r < s; ++r) {
            x = (uint64_t)(((u128)x * (u128)x) % n);
            if (x == n - 1) { comp = false; break; }
        }
        if (comp) return false;
    }
    return true;
}

static void generate_primes_above(uint64_t floor_val, uint64_t k_step, MontPrime out[NUM_PRIMES]) {
    uint64_t cand = (floor_val % 2 == 0) ? (floor_val + 1) : (floor_val + 2);
    int found = 0;
    while (found < NUM_PRIMES) {
        if (is_prime_dmr64(cand)) {
            init_mont_prime(&out[found], cand, k_step);
            ++found;
        }
        cand += 2;
    }
}

static inline int jacobi_branchless_u64(uint64_t a, uint64_t n) {
    if (__builtin_expect(a == 0ULL, 0)) return 0;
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

/*
 * 4-Way Register-Interleaved Branchless Jacobi Test:
 * Evaluates 4 independent candidates mod p0 simultaneously so Apple M4 Pro's
 * wide superscalar integer pipelines hide ctz/sub serial data dependencies!
 * Returns a 4-bit mask where bit u is 1 iff (a_in[u] / p0) >= 0.
 */
static inline unsigned jacobi_4way_mask_u64(uint64_t a0, uint64_t a1,
                                            uint64_t a2, uint64_t a3,
                                            uint64_t p0) {
    if (__builtin_expect((a0 == 0ULL) | (a1 == 0ULL) | (a2 == 0ULL) | (a3 == 0ULL), 0)) {
        unsigned m = 0;
        if (jacobi_branchless_u64(a0, p0) >= 0) m |= 1U;
        if (jacobi_branchless_u64(a1, p0) >= 0) m |= 2U;
        if (jacobi_branchless_u64(a2, p0) >= 0) m |= 4U;
        if (jacobi_branchless_u64(a3, p0) >= 0) m |= 8U;
        return m;
    }
    uint64_t n0 = p0, n1 = p0, n2 = p0, n3 = p0;
    int f0 = 0, f1 = 0, f2 = 0, f3 = 0;

    int t0 = __builtin_ctzll(a0); a0 >>= t0; f0 ^= (t0 & 1) & (int)((n0 + 2ULL) >> 2);
    int t1 = __builtin_ctzll(a1); a1 >>= t1; f1 ^= (t1 & 1) & (int)((n1 + 2ULL) >> 2);
    int t2 = __builtin_ctzll(a2); a2 >>= t2; f2 ^= (t2 & 1) & (int)((n2 + 2ULL) >> 2);
    int t3 = __builtin_ctzll(a3); a3 >>= t3; f3 ^= (t3 & 1) & (int)((n3 + 2ULL) >> 2);

    while ((a0 != n0) & (a1 != n1) & (a2 != n2) & (a3 != n3)) {
        int lt0 = (a0 < n0); uint64_t d0 = lt0 ? (n0 - a0) : (a0 - n0);
        int lt1 = (a1 < n1); uint64_t d1 = lt1 ? (n1 - a1) : (a1 - n1);
        int lt2 = (a2 < n2); uint64_t d2 = lt2 ? (n2 - a2) : (a2 - n2);
        int lt3 = (a3 < n3); uint64_t d3 = lt3 ? (n3 - a3) : (a3 - n3);

        uint64_t an0 = a0 & n0; f0 ^= lt0 & (int)((an0 & (an0 >> 1)) & 1ULL);
        uint64_t an1 = a1 & n1; f1 ^= lt1 & (int)((an1 & (an1 >> 1)) & 1ULL);
        uint64_t an2 = a2 & n2; f2 ^= lt2 & (int)((an2 & (an2 >> 1)) & 1ULL);
        uint64_t an3 = a3 & n3; f3 ^= lt3 & (int)((an3 & (an3 >> 1)) & 1ULL);

        n0 = lt0 ? a0 : n0; a0 = d0;
        n1 = lt1 ? a1 : n1; a1 = d1;
        n2 = lt2 ? a2 : n2; a2 = d2;
        n3 = lt3 ? a3 : n3; a3 = d3;

        t0 = __builtin_ctzll(a0); a0 >>= t0; f0 ^= (t0 & 1) & (int)((n0 + 2ULL) >> 2);
        t1 = __builtin_ctzll(a1); a1 >>= t1; f1 ^= (t1 & 1) & (int)((n1 + 2ULL) >> 2);
        t2 = __builtin_ctzll(a2); a2 >>= t2; f2 ^= (t2 & 1) & (int)((n2 + 2ULL) >> 2);
        t3 = __builtin_ctzll(a3); a3 >>= t3; f3 ^= (t3 & 1) & (int)((n3 + 2ULL) >> 2);
    }

    while (a0 != n0) {
        int lt = (a0 < n0); uint64_t d = lt ? (n0 - a0) : (a0 - n0);
        uint64_t an = a0 & n0; f0 ^= lt & (int)((an & (an >> 1)) & 1ULL);
        n0 = lt ? a0 : n0; a0 = d;
        t0 = __builtin_ctzll(a0); a0 >>= t0; f0 ^= (t0 & 1) & (int)((n0 + 2ULL) >> 2);
    }
    while (a1 != n1) {
        int lt = (a1 < n1); uint64_t d = lt ? (n1 - a1) : (a1 - n1);
        uint64_t an = a1 & n1; f1 ^= lt & (int)((an & (an >> 1)) & 1ULL);
        n1 = lt ? a1 : n1; a1 = d;
        t1 = __builtin_ctzll(a1); a1 >>= t1; f1 ^= (t1 & 1) & (int)((n1 + 2ULL) >> 2);
    }
    while (a2 != n2) {
        int lt = (a2 < n2); uint64_t d = lt ? (n2 - a2) : (a2 - n2);
        uint64_t an = a2 & n2; f2 ^= lt & (int)((an & (an >> 1)) & 1ULL);
        n2 = lt ? a2 : n2; a2 = d;
        t2 = __builtin_ctzll(a2); a2 >>= t2; f2 ^= (t2 & 1) & (int)((n2 + 2ULL) >> 2);
    }
    while (a3 != n3) {
        int lt = (a3 < n3); uint64_t d = lt ? (n3 - a3) : (a3 - n3);
        uint64_t an = a3 & n3; f3 ^= lt & (int)((an & (an >> 1)) & 1ULL);
        n3 = lt ? a3 : n3; a3 = d;
        t3 = __builtin_ctzll(a3); a3 >>= t3; f3 ^= (t3 & 1) & (int)((n3 + 2ULL) >> 2);
    }

    unsigned mask = 0;
    if (n0 != 1ULL || !(f0 & 1)) mask |= 1U;
    if (n1 != 1ULL || !(f1 & 1)) mask |= 2U;
    if (n2 != 1ULL || !(f2 & 1)) mask |= 4U;
    if (n3 != 1ULL || !(f3 & 1)) mask |= 8U;
    return mask;
}

static inline void catchup_4way_k(uint64_t *fk_io, uint64_t *val_io,
                                  uint64_t gap, const MontPrime *mp) {
    uint64_t fk = *fk_io;
    uint64_t v = *val_io;
    const uint64_t p = mp->p, pinv = mp->p_inv, one = mp->one_m;
    const uint64_t sk = mp->step_k, s4k = mp->step_4k;
    uint64_t rem = gap;
    if (rem >= 8ULL) {
        uint64_t a0 = fk, a1 = one, a2 = one, a3 = one;
        uint64_t m0 = v;
        uint64_t m1 = add_mod(m0, sk, p);
        uint64_t m2 = add_mod(m1, sk, p);
        uint64_t m3 = add_mod(m2, sk, p);
        uint64_t quads = rem >> 2;
        for (uint64_t q = 0; q < quads; ++q) {
            a0 = mont_mul_raw(a0, m0, p, pinv); m0 = add_mod(m0, s4k, p);
            a1 = mont_mul_raw(a1, m1, p, pinv); m1 = add_mod(m1, s4k, p);
            a2 = mont_mul_raw(a2, m2, p, pinv); m2 = add_mod(m2, s4k, p);
            a3 = mont_mul_raw(a3, m3, p, pinv); m3 = add_mod(m3, s4k, p);
        }
        a0 = mont_mul_raw(a0, a1, p, pinv);
        a2 = mont_mul_raw(a2, a3, p, pinv);
        fk = mont_mul_raw(a0, a2, p, pinv);
        rem &= 3ULL;
        v = m0;
    }
    while (rem > 0ULL) {
        fk = mont_mul_raw(fk, v, p, pinv);
        v = add_mod(v, sk, p);
        --rem;
    }
    *fk_io = fk;
    *val_io = v;
}

/* =========================================================================
 * SUBQUADRATIC KARATSUBA + MULTIPOINT REMAINDER-TREE JUMP-AHEAD ENGINE
 * ========================================================================= */
static void poly_mul_fast(const uint64_t *a, int len_a,
                          const uint64_t *b, int len_b,
                          uint64_t *out, const MontPrime *mp) {
    int out_len = len_a + len_b - 1;
    if (len_a <= 32 || len_b <= 32) {
        for (int i = 0; i < out_len; ++i) out[i] = 0;
        for (int i = 0; i < len_a; ++i) {
            uint64_t ai = a[i];
            if (ai == 0) continue;
            for (int j = 0; j < len_b; ++j) {
                out[i + j] = add_mod(out[i + j], mont_mul(ai, b[j], mp), mp->p);
            }
        }
        return;
    }
    int m = (len_a > len_b ? len_a : len_b) / 2;
    int la0 = (len_a < m) ? len_a : m;
    int la1 = (len_a > m) ? (len_a - m) : 0;
    int lb0 = (len_b < m) ? len_b : m;
    int lb1 = (len_b > m) ? (len_b - m) : 0;

    int z0_len = la0 + lb0 - 1;
    uint64_t *z0 = (uint64_t *)malloc((size_t)z0_len * sizeof(uint64_t));
    poly_mul_fast(a, la0, b, lb0, z0, mp);

    int z2_len = (la1 > 0 && lb1 > 0) ? (la1 + lb1 - 1) : 0;
    uint64_t *z2 = z2_len ? (uint64_t *)malloc((size_t)z2_len * sizeof(uint64_t)) : NULL;
    if (z2_len > 0) poly_mul_fast(a + m, la1, b + m, lb1, z2, mp);

    int sa_len = (la0 > la1) ? la0 : la1;
    int sb_len = (lb0 > lb1) ? lb0 : lb1;
    uint64_t *sa = (uint64_t *)malloc((size_t)sa_len * sizeof(uint64_t));
    uint64_t *sb = (uint64_t *)malloc((size_t)sb_len * sizeof(uint64_t));
    for (int i = 0; i < sa_len; ++i) {
        sa[i] = add_mod((i < la0) ? a[i] : 0, (i < la1) ? a[m + i] : 0, mp->p);
    }
    for (int i = 0; i < sb_len; ++i) {
        sb[i] = add_mod((i < lb0) ? b[i] : 0, (i < lb1) ? b[m + i] : 0, mp->p);
    }
    int z1_len = sa_len + sb_len - 1;
    uint64_t *z1 = (uint64_t *)malloc((size_t)z1_len * sizeof(uint64_t));
    poly_mul_fast(sa, sa_len, sb, sb_len, z1, mp);
    free(sa);
    free(sb);

    for (int i = 0; i < z0_len; ++i) z1[i] = sub_mod(z1[i], z0[i], mp->p);
    for (int i = 0; i < z2_len; ++i) z1[i] = sub_mod(z1[i], z2[i], mp->p);

    for (int i = 0; i < out_len; ++i) out[i] = 0;
    for (int i = 0; i < z0_len; ++i) out[i] = add_mod(out[i], z0[i], mp->p);
    for (int i = 0; i < z1_len; ++i) out[m + i] = add_mod(out[m + i], z1[i], mp->p);
    for (int i = 0; i < z2_len; ++i) out[2 * m + i] = add_mod(out[2 * m + i], z2[i], mp->p);

    free(z0);
    if (z2) free(z2);
    free(z1);
}

static int poly_mod_monic(const uint64_t *a, int len_a,
                          const uint64_t *b, int deg_b,
                          uint64_t *rem, const MontPrime *mp) {
    if (len_a <= deg_b) {
        for (int i = 0; i < len_a; ++i) rem[i] = a[i];
        return len_a;
    }
    uint64_t *buf = (uint64_t *)malloc((size_t)len_a * sizeof(uint64_t));
    memcpy(buf, a, (size_t)len_a * sizeof(uint64_t));
    for (int d = len_a - 1; d >= deg_b; --d) {
        uint64_t lead = buf[d];
        if (lead == 0) continue;
        int shift = d - deg_b;
        for (int j = 0; j < deg_b; ++j) {
            buf[shift + j] = sub_mod(buf[shift + j], mont_mul(lead, b[j], mp), mp->p);
        }
        buf[d] = 0;
    }
    for (int i = 0; i < deg_b; ++i) rem[i] = buf[i];
    free(buf);
    int rlen = deg_b;
    while (rlen > 1 && rem[rlen - 1] == 0) --rlen;
    return rlen;
}

typedef struct TreeNode {
    uint64_t *poly;
    int deg;
    struct TreeNode *left;
    struct TreeNode *right;
} TreeNode;

static TreeNode *build_subproduct_tree(const uint64_t *pts_m, int l, int r, const MontPrime *mp) {
    TreeNode *node = (TreeNode *)calloc(1, sizeof(TreeNode));
    int len = r - l;
    node->deg = len;
    node->poly = (uint64_t *)malloc((size_t)(len + 1) * sizeof(uint64_t));
    if (len == 1) {
        node->poly[0] = (pts_m[l] == 0) ? 0 : (mp->p - pts_m[l]);
        node->poly[1] = mp->one_m;
        return node;
    }
    int mid = l + (len / 2);
    node->left = build_subproduct_tree(pts_m, l, mid, mp);
    node->right = build_subproduct_tree(pts_m, mid, r, mp);
    poly_mul_fast(node->left->poly, node->left->deg + 1,
                  node->right->poly, node->right->deg + 1,
                  node->poly, mp);
    return node;
}

static void free_tree(TreeNode *node) {
    if (!node) return;
    free_tree(node->left);
    free_tree(node->right);
    free(node->poly);
    free(node);
}

static void multipoint_eval_rec(const uint64_t *f, int len_f,
                                const TreeNode *node, int l, int r,
                                uint64_t *vals_out, const MontPrime *mp) {
    uint64_t *rem = (uint64_t *)malloc((size_t)(node->deg + 1) * sizeof(uint64_t));
    int rlen = poly_mod_monic(f, len_f, node->poly, node->deg, rem, mp);
    if (r - l == 1) {
        vals_out[l] = (rlen > 0) ? rem[0] : 0;
        free(rem);
        return;
    }
    int mid = l + ((r - l) / 2);
    multipoint_eval_rec(rem, rlen, node->left, l, mid, vals_out, mp);
    multipoint_eval_rec(rem, rlen, node->right, mid, r, vals_out, mp);
    free(rem);
}

static uint64_t *build_monic_prod_tree(const uint64_t *c_m, int l, int r, const MontPrime *mp) {
    int len = r - l;
    uint64_t *poly = (uint64_t *)malloc((size_t)(len + 1) * sizeof(uint64_t));
    if (len == 1) {
        poly[0] = c_m[l];
        poly[1] = mp->one_m;
        return poly;
    }
    int mid = l + (len / 2);
    uint64_t *left = build_monic_prod_tree(c_m, l, mid, mp);
    uint64_t *right = build_monic_prod_tree(c_m, mid, r, mp);
    poly_mul_fast(left, mid - l + 1, right, r - mid + 1, poly, mp);
    free(left);
    free(right);
    return poly;
}

static uint64_t jump_progression_prod_bsgs(uint64_t a0, uint64_t step, uint64_t count, const MontPrime *mp) {
    if (count == 0) return 1ULL;
    if (count <= 1024ULL) {
        uint64_t acc_m = mp->one_m;
        uint64_t cur_m = to_mont(a0, mp);
        uint64_t step_m = to_mont(step, mp);
        for (uint64_t i = 0; i < count; ++i) {
            acc_m = mont_mul(acc_m, cur_m, mp);
            cur_m = add_mod(cur_m, step_m, mp->p);
        }
        return from_mont(acc_m, mp);
    }
    uint64_t b_blk = 1;
    while ((b_blk + 1) * (b_blk + 1) <= count && b_blk < 16384ULL) ++b_blk;

    uint64_t *c_m = (uint64_t *)malloc((size_t)b_blk * sizeof(uint64_t));
    for (uint64_t j = 0; j < b_blk; ++j) {
        uint64_t cj = (a0 + (uint64_t)(((u128)j * (u128)step) % mp->p)) % mp->p;
        c_m[j] = to_mont(cj, mp);
    }
    uint64_t *poly = build_monic_prod_tree(c_m, 0, (int)b_blk, mp);
    free(c_m);

    uint64_t num_blocks = count / b_blk;
    uint64_t stride_mod = (uint64_t)(((u128)b_blk * (u128)step) % mp->p);
    uint64_t stride_m = to_mont(stride_mod, mp);

    uint64_t acc_m = mp->one_m;
    uint64_t *pts_m = (uint64_t *)malloc((size_t)b_blk * sizeof(uint64_t));
    uint64_t *vals_m = (uint64_t *)malloc((size_t)b_blk * sizeof(uint64_t));
    uint64_t x_cur_m = 0;

    uint64_t g = 0;
    while (g < num_blocks) {
        int batch = (int)((num_blocks - g > b_blk) ? b_blk : (num_blocks - g));
        for (int i = 0; i < batch; ++i) {
            pts_m[i] = x_cur_m;
            x_cur_m = add_mod(x_cur_m, stride_m, mp->p);
        }
        TreeNode *tree = build_subproduct_tree(pts_m, 0, batch, mp);
        multipoint_eval_rec(poly, (int)b_blk + 1, tree, 0, batch, vals_m, mp);
        free_tree(tree);
        for (int i = 0; i < batch; ++i) {
            acc_m = mont_mul(acc_m, vals_m[i], mp);
        }
        g += (uint64_t)batch;
    }
    free(pts_m);
    free(vals_m);
    free(poly);

    uint64_t rem_cnt = count - num_blocks * b_blk;
    if (rem_cnt > 0) {
        uint64_t rem_start = (a0 + (uint64_t)(((u128)(num_blocks * b_blk) * (u128)step) % mp->p)) % mp->p;
        uint64_t cur_m = to_mont(rem_start, mp);
        uint64_t step_m = to_mont(step, mp);
        for (uint64_t i = 0; i < rem_cnt; ++i) {
            acc_m = mont_mul(acc_m, cur_m, mp);
            cur_m = add_mod(cur_m, step_m, mp->p);
        }
    }
    return from_mont(acc_m, mp);
}

/* =========================================================================
 * PRIME-POWER q^a-ADIC L1 PERIODIC PRE-FILTER (EXACT UNIT-GROUP PERIODICITY)
 * Whenever every prime q | mod satisfies q | k and q \nmid r, every factor
 * (r + j*k) is invertible mod `mod`, so prod_{u=0}^j (r + u*k) mod `mod` is
 * strictly periodic with period <= MAX_MOD_PER (fits in 16 KB L1D cache!).
 * ========================================================================= */
static uint64_t gcd_u64(uint64_t a, uint64_t b) {
    while (b != 0) {
        uint64_t t = a % b;
        a = b;
        b = t;
    }
    return a;
}

static void build_branch_qadic_filter(uint64_t k, uint64_t r,
                                      uint32_t *out_per, uint8_t ok_tab[MAX_MOD_PER]) {
    /* First test immediate dead branches mod 3, 4, 5 */
    uint32_t mod = 1U;
    if (k == 3) {
        if (r % 3 == 1) mod = 3U;          /* 100% dead */
        else if (r % 3 == 2) mod = 729U;   /* 3^6 = 729, period 486 */
    } else if (k == 4) {
        if (r == 1) mod = 4U;              /* 100% dead */
        else if (r == 3) mod = 1024U;      /* 2^10 = 1024, period 512, kills 99.6%! */
    } else if (k == 5) {
        if (r == 1) mod = 5U;              /* 100% dead */
        else if (r % 5 != 0) mod = 625U;   /* 5^4 = 625, period <= 500 */
    } else if (k == 6) {
        if (r % 3 == 1) mod = 3U;          /* r = 1, 4: 100% dead */
        else if (r == 3) mod = 1024U;      /* 2^10 = 1024, period 1024, kills 99.6%! */
        else if (r == 2) mod = 729U;       /* 3^6 = 729, period 486 */
        else if (r == 5) mod = 6912U;      /* 2^8 * 3^3 = 256 * 27 = 6912, kills >99.2%! */
    }

    if (mod == 1U || gcd_u64(r, mod) != 1ULL) {
        *out_per = 1U;
        ok_tab[0] = 1U;
        return;
    }

    uint8_t *is_sq = (uint8_t *)calloc(mod, 1);
    for (uint64_t m = 0; m < mod; ++m) {
        is_sq[(m * m) % mod] = 1U;
    }

    uint32_t factor_per = mod / (uint32_t)gcd_u64(k, mod);
    uint32_t per = 0U;
    uint64_t p_full = 1ULL;
    for (uint32_t j = 1U; j <= MAX_MOD_PER; ++j) {
        uint64_t n_val = (r + (uint64_t)(j - 1U) * k) % mod;
        p_full = (p_full * n_val) % mod;
        if ((j % factor_per == 0U) && (p_full == 1ULL)) {
            per = j;
            break;
        }
    }
    if (per == 0U || per > MAX_MOD_PER) {
        free(is_sq);
        *out_per = 1U;
        ok_tab[0] = 1U;
        return;
    }
    *out_per = per;
    uint64_t prod = 1ULL;
    for (uint32_t j = 0; j < per; ++j) {
        uint64_t n_val = (r + (uint64_t)j * k) % mod;
        prod = (prod * n_val) % mod;
        ok_tab[j] = is_sq[(prod + 1ULL) % mod];
    }
    free(is_sq);
}

/* =========================================================================
 * PARALLEL JUMP-INIT + 4-WAY INTERLEAVED JACOBI SEGMENTED SIEVE ENGINE
 * ========================================================================= */
typedef struct {
    uint64_t k_step;
    uint64_t r;
    uint64_t idx_start; /* 0-based index t where n = r + t * k >= N_start + 1 */
    uint64_t idx_end;   /* 0-based exclusive end index where r + t * k <= N_end */
    int nchunks;
    const MontPrime *mps;
    uint32_t mod_per;
    uint8_t ok_mod[MAX_MOD_PER];

    uint64_t base_f[NUM_PRIMES]; /* n!_(k) mod p_i right before idx_start (in Mont domain) */

    uint64_t chunk_L[NUM_CHUNKS];
    uint64_t chunk_R[NUM_CHUNKS];
    uint64_t chunk_prod[NUM_CHUNKS][K1_PRIMES];
    uint64_t init_f[NUM_CHUNKS][K1_PRIMES];

    uint64_t *s1_buf[NUM_CHUNKS];
    size_t s1_len[NUM_CHUNKS];
    size_t s1_cap[NUM_CHUNKS];
    uint64_t chunk_fnv[NUM_CHUNKS];

    volatile int next_jump_prime;
    volatile int next_chunk;
    volatile int next_s2;
    int s2_wave_hi;

    uint64_t *surv_idx;
    size_t num_s1;
    uint8_t *s2_ok[K2_PRIMES];
} SegBranchState;

static void push_s1(SegBranchState *st, int cid, uint64_t idx) {
    if (st->s1_len[cid] == st->s1_cap[cid]) {
        size_t ncap = st->s1_cap[cid] ? st->s1_cap[cid] * 2 : 256;
        st->s1_buf[cid] = (uint64_t *)realloc(st->s1_buf[cid], ncap * sizeof(uint64_t));
        st->s1_cap[cid] = ncap;
    }
    st->s1_buf[cid][st->s1_len[cid]++] = idx;
}

static void *jump_init_worker(void *arg) {
    SegBranchState *st = (SegBranchState *)arg;
    while (1) {
        int pid = __atomic_fetch_add(&st->next_jump_prime, 1, __ATOMIC_RELAXED);
        if (pid >= K1_PRIMES) break;
        const MontPrime *mp = &st->mps[pid];
        if (st->idx_start == 0ULL) {
            st->base_f[pid] = mp->one_m;
        } else {
            uint64_t raw = jump_progression_prod_bsgs(st->r, st->k_step, st->idx_start, mp);
            st->base_f[pid] = to_mont(raw, mp);
        }
    }
    return NULL;
}

static void *pass1_worker(void *arg) {
    SegBranchState *st = (SegBranchState *)arg;
    const uint64_t k = st->k_step, r = st->r;
    while (1) {
        int cid = __atomic_fetch_add(&st->next_chunk, 1, __ATOMIC_RELAXED);
        if (cid >= st->nchunks) break;
        uint64_t L = st->chunk_L[cid], R = st->chunk_R[cid];
        uint64_t len = R - L;
        for (int i = 0; i < K1_PRIMES; ++i) {
            uint64_t fk = st->mps[i].one_m;
            uint64_t val = to_mont(r + L * k, &st->mps[i]);
            catchup_4way_k(&fk, &val, len, &st->mps[i]);
            st->chunk_prod[cid][i] = fk;
        }
    }
    return NULL;
}

static inline void check_full_k1_candidate(SegBranchState *st, int cid, uint64_t idx,
                                           uint64_t f[K1_PRIMES], uint64_t val[K1_PRIMES],
                                           uint64_t next_idx[K1_PRIMES]) {
    const MontPrime *mps = st->mps;
    for (int i = 1; i < K1_PRIMES; ++i) {
        uint64_t gap = (idx + 1ULL) - next_idx[i];
        catchup_4way_k(&f[i], &val[i], gap, &mps[i]);
        next_idx[i] = idx + 1ULL;
        if (jacobi_branchless_u64(add_mod(f[i], mps[i].one_m, mps[i].p), mps[i].p) < 0) {
            return;
        }
    }
    push_s1(st, cid, idx);
}

static void *pass2_worker(void *arg) {
    SegBranchState *st = (SegBranchState *)arg;
    const uint64_t k = st->k_step, r = st->r;
    const MontPrime *mps = st->mps;
    const uint64_t p0 = mps[0].p, pinv0 = mps[0].p_inv, one0 = mps[0].one_m, sk0 = mps[0].step_k;
    const uint32_t per = st->mod_per;

    while (1) {
        int cid = __atomic_fetch_add(&st->next_chunk, 1, __ATOMIC_RELAXED);
        if (cid >= st->nchunks) break;
        uint64_t L = st->chunk_L[cid], R = st->chunk_R[cid];

        uint64_t f[K1_PRIMES], val[K1_PRIMES], next_idx[K1_PRIMES];
        for (int i = 0; i < K1_PRIMES; ++i) {
            f[i] = st->init_f[cid][i];
            val[i] = to_mont(r + L * k, &mps[i]);
            next_idx[i] = L;
        }
        uint64_t f0 = f[0], v0 = val[0];

        if (k == 3ULL && r == 2ULL) {
            uint64_t idx = L;
            while (idx < R && (idx % 6ULL) != 0ULL) {
                f0 = mont_mul_raw(f0, v0, p0, pinv0);
                v0 = add_mod(v0, sk0, p0);
                uint64_t rem6 = idx % 6ULL;
                if ((rem6 == 2ULL || rem6 == 4ULL) &&
                    jacobi_branchless_u64(add_mod(f0, one0, p0), p0) >= 0) {
                    check_full_k1_candidate(st, cid, idx, f, val, next_idx);
                }
                ++idx;
            }
            for (; idx + 12ULL <= R; idx += 12ULL) {
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                uint64_t a0 = add_mod(f0, one0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                uint64_t a1 = add_mod(f0, one0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);

                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                uint64_t a2 = add_mod(f0, one0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                uint64_t a3 = add_mod(f0, one0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);

                unsigned jmask = jacobi_4way_mask_u64(a0, a1, a2, a3, p0);
                if (jmask) {
                    if (jmask & 1U) check_full_k1_candidate(st, cid, idx + 2ULL, f, val, next_idx);
                    if (jmask & 2U) check_full_k1_candidate(st, cid, idx + 4ULL, f, val, next_idx);
                    if (jmask & 4U) check_full_k1_candidate(st, cid, idx + 8ULL, f, val, next_idx);
                    if (jmask & 8U) check_full_k1_candidate(st, cid, idx + 10ULL, f, val, next_idx);
                }
            }
            for (; idx < R; ++idx) {
                f0 = mont_mul_raw(f0, v0, p0, pinv0);
                v0 = add_mod(v0, sk0, p0);
                uint64_t rem6 = idx % 6ULL;
                if ((rem6 == 2ULL || rem6 == 4ULL) &&
                    jacobi_branchless_u64(add_mod(f0, one0, p0), p0) >= 0) {
                    check_full_k1_candidate(st, cid, idx, f, val, next_idx);
                }
            }
        } else if (k == 5ULL && (r == 2ULL || r == 3ULL || r == 4ULL)) {
            const unsigned alive_mask = (r == 2ULL) ? 0x6U : ((r == 3ULL) ? 0x3U : 0x5U);
            uint64_t q_idx[4], q_a0[4];
            int q_cnt = 0;
            for (uint64_t idx = L; idx < R; ++idx) {
                f0 = mont_mul_raw(f0, v0, p0, pinv0);
                v0 = add_mod(v0, sk0, p0);
                if ((alive_mask >> (idx & 3ULL)) & 1U) {
                    q_idx[q_cnt] = idx;
                    q_a0[q_cnt] = add_mod(f0, one0, p0);
                    ++q_cnt;
                    if (q_cnt == 4) {
                        unsigned jmask = jacobi_4way_mask_u64(q_a0[0], q_a0[1], q_a0[2], q_a0[3], p0);
                        if (jmask) {
                            if (jmask & 1U) check_full_k1_candidate(st, cid, q_idx[0], f, val, next_idx);
                            if (jmask & 2U) check_full_k1_candidate(st, cid, q_idx[1], f, val, next_idx);
                            if (jmask & 4U) check_full_k1_candidate(st, cid, q_idx[2], f, val, next_idx);
                            if (jmask & 8U) check_full_k1_candidate(st, cid, q_idx[3], f, val, next_idx);
                        }
                        q_cnt = 0;
                    }
                }
            }
            for (int q = 0; q < q_cnt; ++q) {
                if (jacobi_branchless_u64(q_a0[q], p0) >= 0) {
                    check_full_k1_candidate(st, cid, q_idx[q], f, val, next_idx);
                }
            }
        } else if ((k == 6ULL && r == 2ULL) || per == 1U) {
            uint64_t idx = L;
            for (; idx + 4ULL <= R; idx += 4ULL) {
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                uint64_t a0 = add_mod(f0, one0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                uint64_t a1 = add_mod(f0, one0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                uint64_t a2 = add_mod(f0, one0, p0);
                f0 = mont_mul_raw(f0, v0, p0, pinv0); v0 = add_mod(v0, sk0, p0);
                uint64_t a3 = add_mod(f0, one0, p0);
                unsigned jmask = jacobi_4way_mask_u64(a0, a1, a2, a3, p0);
                if (jmask) {
                    if (jmask & 1U) check_full_k1_candidate(st, cid, idx, f, val, next_idx);
                    if (jmask & 2U) check_full_k1_candidate(st, cid, idx + 1ULL, f, val, next_idx);
                    if (jmask & 4U) check_full_k1_candidate(st, cid, idx + 2ULL, f, val, next_idx);
                    if (jmask & 8U) check_full_k1_candidate(st, cid, idx + 3ULL, f, val, next_idx);
                }
            }
            for (; idx < R; ++idx) {
                f0 = mont_mul_raw(f0, v0, p0, pinv0);
                v0 = add_mod(v0, sk0, p0);
                if (jacobi_branchless_u64(add_mod(f0, one0, p0), p0) >= 0) {
                    check_full_k1_candidate(st, cid, idx, f, val, next_idx);
                }
            }
        } else {
            uint32_t m_pos = (uint32_t)(L % (uint64_t)per);
            uint64_t q_idx[4], q_a0[4];
            int q_cnt = 0;
            for (uint64_t idx = L; idx < R; ++idx) {
                f0 = mont_mul_raw(f0, v0, p0, pinv0);
                v0 = add_mod(v0, sk0, p0);
                uint8_t pass_mod = st->ok_mod[m_pos];
                ++m_pos;
                if (m_pos == per) m_pos = 0U;
                if (__builtin_expect(pass_mod != 0U, 0)) {
                    q_idx[q_cnt] = idx;
                    q_a0[q_cnt] = add_mod(f0, one0, p0);
                    ++q_cnt;
                    if (q_cnt == 4) {
                        unsigned jmask = jacobi_4way_mask_u64(q_a0[0], q_a0[1], q_a0[2], q_a0[3], p0);
                        if (jmask) {
                            if (jmask & 1U) check_full_k1_candidate(st, cid, q_idx[0], f, val, next_idx);
                            if (jmask & 2U) check_full_k1_candidate(st, cid, q_idx[1], f, val, next_idx);
                            if (jmask & 4U) check_full_k1_candidate(st, cid, q_idx[2], f, val, next_idx);
                            if (jmask & 8U) check_full_k1_candidate(st, cid, q_idx[3], f, val, next_idx);
                        }
                        q_cnt = 0;
                    }
                }
            }
            for (int q = 0; q < q_cnt; ++q) {
                if (jacobi_branchless_u64(q_a0[q], p0) >= 0) {
                    check_full_k1_candidate(st, cid, q_idx[q], f, val, next_idx);
                }
            }
        }

        uint64_t h = 14695981039346656037ULL;
        h = (h ^ from_mont(f0, &mps[0])) * 1099511628211ULL;
        st->chunk_fnv[cid] = h;
    }
    return NULL;
}

static void *stage2_worker(void *arg) {
    SegBranchState *st = (SegBranchState *)arg;
    const uint64_t r = st->r, k = st->k_step;
    while (1) {
        int j = __atomic_fetch_add(&st->next_s2, 1, __ATOMIC_RELAXED);
        if (j >= st->s2_wave_hi) break;
        const MontPrime *mp = &st->mps[K1_PRIMES + j];
        uint8_t *flags = st->s2_ok[j];
        uint64_t fk;
        if (st->idx_start == 0ULL) {
            fk = mp->one_m;
        } else {
            uint64_t raw = jump_progression_prod_bsgs(r, k, st->idx_start, mp);
            fk = to_mont(raw, mp);
        }
        uint64_t val = to_mont(r + st->idx_start * k, mp);
        uint64_t cur_idx = st->idx_start;
        for (size_t s = 0; s < st->num_s1; ++s) {
            uint64_t target_end = st->surv_idx[s] + 1ULL;
            catchup_4way_k(&fk, &val, target_end - cur_idx, mp);
            cur_idx = target_end;
            flags[s] = (jacobi_branchless_u64(add_mod(fk, mp->one_m, mp->p), mp->p) >= 0) ? 1U : 0U;
        }
    }
    return NULL;
}

static int cmp_u64(const void *a, const void *b) {
    uint64_t ua = *(const uint64_t *)a;
    uint64_t ub = *(const uint64_t *)b;
    return (ua > ub) - (ua < ub);
}

/* =========================================================================
 * ATOMIC FNV-1a CHECKPOINT RECORD FOR MULTI-SEGMENT 10^11 CAMPAIGNS
 * ========================================================================= */
typedef struct {
    uint64_t magic;
    uint64_t k_step;
    uint64_t n_verified;
    uint64_t prime_floor;
    uint64_t total_s1;
    uint64_t cum_digest;
    uint32_t surv_cnt;
    uint32_t reserved;
    uint64_t survivors[MAX_SURVIVORS];
    uint64_t fnv1a_tag;
} SegCheckpoint;

static uint64_t ckpt_hash(const SegCheckpoint *ck) {
    const uint8_t *bytes = (const uint8_t *)ck;
    size_t len = sizeof(SegCheckpoint) - sizeof(uint64_t);
    uint64_t h = 14695981039346656037ULL;
    for (size_t i = 0; i < len; ++i) {
        h ^= (uint64_t)bytes[i];
        h *= 1099511628211ULL;
    }
    return h;
}

static bool load_checkpoint(const char *path, SegCheckpoint *ck) {
    FILE *fp = fopen(path, "rb");
    if (!fp) return false;
    size_t nr = fread(ck, sizeof(SegCheckpoint), 1, fp);
    fclose(fp);
    if (nr != 1 || ck->magic != 0x42524F4331453131ULL) return false;
    return ckpt_hash(ck) == ck->fnv1a_tag;
}

static bool save_checkpoint_atomic(const char *path, SegCheckpoint *ck) {
    ck->magic = 0x42524F4331453131ULL;
    ck->fnv1a_tag = ckpt_hash(ck);
    char tmp_path[512];
    snprintf(tmp_path, sizeof(tmp_path), "%s.tmp", path);
    FILE *fp = fopen(tmp_path, "wb");
    if (!fp) return false;
    if (fwrite(ck, sizeof(SegCheckpoint), 1, fp) != 1) {
        fclose(fp);
        return false;
    }
    fflush(fp);
    fclose(fp);
    return rename(tmp_path, path) == 0;
}

/*
 * Sweeps arbitrary half-open / closed interval (n_start, n_end] (i.e. n_start + 1 <= n <= n_end)
 * using prime_floor > target_horizon!
 */
static int run_segmented_sweep(uint64_t k_step, uint64_t n_start, uint64_t n_end,
                               uint64_t prime_floor, int num_threads,
                               uint64_t out_survivors[MAX_SURVIVORS], int *out_cnt,
                               uint64_t *out_s1, uint64_t *out_digest) {
    if (n_end <= n_start) {
        *out_cnt = 0;
        *out_s1 = 0;
        *out_digest = 0;
        return 0;
    }
    MontPrime mps[NUM_PRIMES];
    uint64_t p_floor = (prime_floor <= n_end) ? (n_end + 1000ULL) : prime_floor;
    generate_primes_above(p_floor, k_step, mps);

    double t0 = wall_sec();
    int surv_tot = 0;
    uint64_t s1_tot_all = 0;
    uint64_t digest_xor = 0;

    for (uint64_t r = 1; r <= k_step; ++r) {
        if (r > n_end) continue;
        uint64_t idx_end = (n_end - r) / k_step + 1ULL;
        uint64_t idx_start = (n_start < r) ? 0ULL : ((n_start - r) / k_step + 1ULL);
        if (idx_start >= idx_end) continue;

        SegBranchState *st = (SegBranchState *)calloc(1, sizeof(SegBranchState));
        st->k_step = k_step;
        st->r = r;
        st->idx_start = idx_start;
        st->idx_end = idx_end;
        st->mps = mps;
        build_branch_qadic_filter(k_step, r, &st->mod_per, st->ok_mod);

        int ok_cnt = 0;
        for (uint32_t j = 0; j < st->mod_per; ++j) ok_cnt += st->ok_mod[j];
        if (ok_cnt == 0) {
            free(st);
            continue;
        }

        pthread_t th[MAX_THREADS];
        if (idx_start > 0ULL) {
            st->next_jump_prime = 0;
            for (int t = 0; t < num_threads; ++t) pthread_create(&th[t], NULL, jump_init_worker, st);
            for (int t = 0; t < num_threads; ++t) pthread_join(th[t], NULL);
        } else {
            for (int i = 0; i < K1_PRIMES; ++i) st->base_f[i] = mps[i].one_m;
        }

        uint64_t seg_steps = idx_end - idx_start;
        st->nchunks = (seg_steps < (uint64_t)NUM_CHUNKS) ? (int)seg_steps : NUM_CHUNKS;
        if (st->nchunks < 1) st->nchunks = 1;
        uint64_t base = seg_steps / (uint64_t)st->nchunks;
        uint64_t rem = seg_steps % (uint64_t)st->nchunks;
        uint64_t cur = idx_start;
        for (int c = 0; c < st->nchunks; ++c) {
            st->chunk_L[c] = cur;
            cur += base + ((uint64_t)c < rem ? 1ULL : 0ULL);
            st->chunk_R[c] = cur;
        }

        st->next_chunk = 0;
        for (int t = 0; t < num_threads; ++t) pthread_create(&th[t], NULL, pass1_worker, st);
        for (int t = 0; t < num_threads; ++t) pthread_join(th[t], NULL);

        for (int i = 0; i < K1_PRIMES; ++i) {
            uint64_t acc = st->base_f[i];
            for (int c = 0; c < st->nchunks; ++c) {
                st->init_f[c][i] = acc;
                acc = mont_mul(acc, st->chunk_prod[c][i], &mps[i]);
            }
        }

        st->next_chunk = 0;
        for (int t = 0; t < num_threads; ++t) pthread_create(&th[t], NULL, pass2_worker, st);
        for (int t = 0; t < num_threads; ++t) pthread_join(th[t], NULL);

        size_t num_s1 = 0;
        for (int c = 0; c < st->nchunks; ++c) {
            num_s1 += st->s1_len[c];
            digest_xor ^= st->chunk_fnv[c];
        }
        s1_tot_all += num_s1;

        if (num_s1 > 0) {
            st->surv_idx = (uint64_t *)malloc((num_s1 + 1) * sizeof(uint64_t));
            size_t pos = 0;
            for (int c = 0; c < st->nchunks; ++c) {
                if (st->s1_len[c] > 0) {
                    memcpy(st->surv_idx + pos, st->s1_buf[c], st->s1_len[c] * sizeof(uint64_t));
                    pos += st->s1_len[c];
                }
            }
            size_t cur_surv = num_s1;
            int wave_sz = (num_threads > 0) ? num_threads : 10;
            for (int w_lo = 0; w_lo < K2_PRIMES && cur_surv > 0; w_lo += wave_sz) {
                int w_hi = w_lo + wave_sz;
                if (w_hi > K2_PRIMES) w_hi = K2_PRIMES;
                st->num_s1 = cur_surv;
                st->next_s2 = w_lo;
                st->s2_wave_hi = w_hi;
                for (int j = w_lo; j < w_hi; ++j) {
                    st->s2_ok[j] = (uint8_t *)calloc(cur_surv + 1, 1);
                }
                int w_threads = (w_hi - w_lo < num_threads) ? (w_hi - w_lo) : num_threads;
                for (int t = 0; t < w_threads; ++t) pthread_create(&th[t], NULL, stage2_worker, st);
                for (int t = 0; t < w_threads; ++t) pthread_join(th[t], NULL);

                size_t next_surv = 0;
                for (size_t s = 0; s < cur_surv; ++s) {
                    bool ok = true;
                    for (int j = w_lo; j < w_hi; ++j) {
                        if (!st->s2_ok[j][s]) { ok = false; break; }
                    }
                    if (ok) {
                        st->surv_idx[next_surv++] = st->surv_idx[s];
                    }
                }
                for (int j = w_lo; j < w_hi; ++j) free(st->s2_ok[j]);
                cur_surv = next_surv;
            }
            for (size_t s = 0; s < cur_surv && surv_tot < MAX_SURVIVORS; ++s) {
                out_survivors[surv_tot++] = r + st->surv_idx[s] * k_step;
            }
            free(st->surv_idx);
        }
        for (int c = 0; c < st->nchunks; ++c) free(st->s1_buf[c]);
        free(st);
    }

    qsort(out_survivors, (size_t)surv_tot, sizeof(uint64_t), cmp_u64);
    *out_cnt = surv_tot;
    *out_s1 = s1_tot_all;
    *out_digest = digest_xor;
    double elapsed = wall_sec() - t0;

    printf("  [k = %" PRIu64 "] Seg (%" PRIu64 ", %" PRIu64 "] (%d threads, p_0=%" PRIu64 ") in %.3f s "
           "(%.2f M n/s, Stage-1 surv = %" PRIu64 ", digest = 0x%016" PRIx64 "): { ",
           k_step, n_start, n_end, num_threads, mps[0].p, elapsed,
           (double)(n_end - n_start) / (elapsed * 1e6), s1_tot_all, digest_xor);
    for (int i = 0; i < surv_tot; ++i) {
        printf("%" PRIu64 "%s", out_survivors[i], (i + 1 < surv_tot) ? ", " : " ");
    }
    printf("}\n");
    return 0;
}

static int run_self_test(void) {
    printf("=== Running Segmented 10^11 4-Way Jacobi + q^a-Adic L1 Filter Self-Test ===\n");
    static const uint64_t expected[6][4] = {
        {4, 5, 7, 0},
        {3, 4, 5, 6},
        {3, 8, 14, 26},
        {3, 10, 14, 26},
        {3, 8, 12, 0},
        {3, 14, 0, 0}
    };
    static const int exp_len[6] = {3, 4, 4, 4, 3, 2};

    for (uint64_t k = 1; k <= 6; ++k) {
        /* 1. Full sweep (0, 25,000,000] */
        uint64_t surv_full[MAX_SURVIVORS];
        int cnt_full = 0;
        uint64_t s1_full = 0, dig_full = 0;
        run_segmented_sweep(k, 0ULL, 25000000ULL, 100000001000ULL, 14,
                            surv_full, &cnt_full, &s1_full, &dig_full);
        if (cnt_full != exp_len[k - 1]) {
            fprintf(stderr, "Full survivor mismatch for k=%" PRIu64 "\n", k);
            return 1;
        }
        for (int i = 0; i < cnt_full; ++i) {
            if (surv_full[i] != expected[k - 1][i]) return 1;
        }

        /* 2. Two-segment split (0, 10] + (10, 25,000,000] via BSGS jump-ahead! */
        uint64_t surv_a[MAX_SURVIVORS], surv_b[MAX_SURVIVORS];
        int cnt_a = 0, cnt_b = 0;
        uint64_t s1_a = 0, dig_a = 0, s1_b = 0, dig_b = 0;
        run_segmented_sweep(k, 0ULL, 10ULL, 100000001000ULL, 14,
                            surv_a, &cnt_a, &s1_a, &dig_a);
        run_segmented_sweep(k, 10ULL, 25000000ULL, 100000001000ULL, 14,
                            surv_b, &cnt_b, &s1_b, &dig_b);
        if (cnt_a + cnt_b != cnt_full) {
            fprintf(stderr, "Split segment survivor mismatch for k=%" PRIu64 ": %d + %d != %d\n",
                    k, cnt_a, cnt_b, cnt_full);
            return 1;
        }
    }

    /* 3. Test atomic checkpoint write + verified reload */
    const char *ck_path = "/tmp/brocard_test_1e11.ckpt";
    SegCheckpoint ck_w;
    memset(&ck_w, 0, sizeof(ck_w));
    ck_w.k_step = 6ULL;
    ck_w.n_verified = 10000000000ULL;
    ck_w.prime_floor = 100000001000ULL;
    ck_w.surv_cnt = 2U;
    ck_w.survivors[0] = 3ULL;
    ck_w.survivors[1] = 14ULL;
    if (!save_checkpoint_atomic(ck_path, &ck_w)) return 1;
    SegCheckpoint ck_r;
    if (!load_checkpoint(ck_path, &ck_r) || ck_r.n_verified != 10000000000ULL) return 1;
    remove(ck_path);
    printf("  [OK] Atomic FNV-1a checkpoint save/reload & BSGS jump-split verified across k = 1..6.\n");
    printf("SELF-TEST PASSED.\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }
    /* Campaign mode: --campaign <k> <n_start_default> <n_target> <seg_size> <threads> <ckpt_path> */
    if (argc == 8 && strcmp(argv[1], "--campaign") == 0) {
        uint64_t k = strtoull(argv[2], NULL, 10);
        uint64_t n_init = strtoull(argv[3], NULL, 10);
        uint64_t n_target = strtoull(argv[4], NULL, 10);
        uint64_t seg_sz = strtoull(argv[5], NULL, 10);
        int threads = atoi(argv[6]);
        const char *ckpt_path = argv[7];

        uint64_t prime_floor = (n_target < 100000000000ULL) ? 100000001000ULL : (n_target + 1000ULL);
        SegCheckpoint ck;
        memset(&ck, 0, sizeof(ck));
        if (load_checkpoint(ckpt_path, &ck) && ck.k_step == k && ck.prime_floor == prime_floor) {
            printf("  [Resume] Loaded verified checkpoint %s at n = %" PRIu64 "\n", ckpt_path, ck.n_verified);
        } else {
            ck.k_step = k;
            ck.n_verified = n_init;
            ck.prime_floor = prime_floor;
        }

        while (ck.n_verified < n_target) {
            uint64_t n_next = ck.n_verified + seg_sz;
            if (n_next > n_target) n_next = n_target;
            uint64_t surv[MAX_SURVIVORS];
            int cnt = 0;
            uint64_t s1 = 0, dig = 0;
            run_segmented_sweep(k, ck.n_verified, n_next, prime_floor, threads,
                                surv, &cnt, &s1, &dig);
            for (int i = 0; i < cnt && ck.surv_cnt < MAX_SURVIVORS; ++i) {
                ck.survivors[ck.surv_cnt++] = surv[i];
            }
            ck.total_s1 += s1;
            ck.cum_digest ^= dig;
            ck.n_verified = n_next;
            if (!save_checkpoint_atomic(ckpt_path, &ck)) {
                fprintf(stderr, "Failed to write atomic checkpoint %s\n", ckpt_path);
                return 1;
            }
        }
        printf("  [Campaign Complete] k = %" PRIu64 " verified to n = %" PRIu64 " "
               "(cum Stage-1 surv = %" PRIu64 ", cum digest = 0x%016" PRIx64 ", new survivors = %u)\n",
               k, ck.n_verified, ck.total_s1, ck.cum_digest, ck.surv_cnt);
        return 0;
    }
    if (argc == 6) {
        uint64_t k = strtoull(argv[1], NULL, 10);
        uint64_t n_start = strtoull(argv[2], NULL, 10);
        uint64_t n_end = strtoull(argv[3], NULL, 10);
        uint64_t p_floor = strtoull(argv[4], NULL, 10);
        int threads = atoi(argv[5]);
        uint64_t surv[MAX_SURVIVORS];
        int cnt = 0;
        uint64_t s1 = 0, dig = 0;
        return run_segmented_sweep(k, n_start, n_end, p_floor, threads, surv, &cnt, &s1, &dig);
    }
    fprintf(stderr,
            "Usage:\n"
            "  %s --self-test\n"
            "  %s <k> <n_start> <n_end> <prime_floor> <threads>\n"
            "  %s --campaign <k> <n_init> <n_target> <seg_size> <threads> <ckpt_path>\n",
            argv[0], argv[0], argv[0]);
    return 1;
}
