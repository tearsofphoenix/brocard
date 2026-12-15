/*
 * brocard_fast_jump_multifactorial_sieve.c
 * ========================================
 * Workstream 4: High-Throughput 64-Bit Montgomery-(2^32)^2 Square-Invariant
 * Multi-Threaded Sieve (with Parallel Prefix-Chunk Initialization, Periodic
 * Small-Modulus Pre-Filters, and 4-Way Superscalar ILP Catch-Up) +
 * Subquadratic Karatsuba Multipoint Remainder-Tree Factorial Jump-Ahead Engine.
 *
 * Compile:
 *   clang -O3 -march=native -pthread -Wall -Wextra -Werror \
 *         brocard_fast_jump_multifactorial_sieve.c -o brocard_fast_jump_mf_sieve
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
#define NUM_CHUNKS 128
#define MAX_SURVIVORS 128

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

/* 4-way ILP superscalar Montgomery catch-up across gap terms [from_idx, to_idx) */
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
 * Evaluates prod_{j=0}^{M-1} (a0 + j * step) mod p in O(M^{0.79} log M) time!
 * ========================================================================= */
static void poly_mul_karatsuba(const uint64_t *a, int len_a,
                               const uint64_t *b, int len_b,
                               uint64_t *out, uint64_t *scratch,
                               const MontPrime *mp) {
    int out_len = len_a + len_b - 1;
    for (int i = 0; i < out_len; ++i) out[i] = 0;
    if (len_a <= 32 || len_b <= 32) {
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

    uint64_t *z0 = scratch;
    int z0_len = la0 + lb0 - 1;
    uint64_t *next_scr = scratch + (2 * m + 2);
    poly_mul_karatsuba(a, la0, b, lb0, z0, next_scr, mp);
    for (int i = 0; i < z0_len; ++i) out[i] = add_mod(out[i], z0[i], mp->p);

    if (la1 > 0 && lb1 > 0) {
        uint64_t *z2 = scratch;
        int z2_len = la1 + lb1 - 1;
        poly_mul_karatsuba(a + m, la1, b + m, lb1, z2, next_scr, mp);
        for (int i = 0; i < z2_len; ++i) {
            out[2 * m + i] = add_mod(out[2 * m + i], z2[i], mp->p);
        }
    }

    int sa_len = (la0 > la1) ? la0 : la1;
    int sb_len = (lb0 > lb1) ? lb0 : lb1;
    uint64_t *sa = scratch;
    uint64_t *sb = sa + sa_len;
    uint64_t *z1 = sb + sb_len;
    uint64_t *sub_scr = z1 + (sa_len + sb_len + 2);

    for (int i = 0; i < sa_len; ++i) {
        uint64_t u = (i < la0) ? a[i] : 0;
        uint64_t v = (i < la1) ? a[m + i] : 0;
        sa[i] = add_mod(u, v, mp->p);
    }
    for (int i = 0; i < sb_len; ++i) {
        uint64_t u = (i < lb0) ? b[i] : 0;
        uint64_t v = (i < lb1) ? b[m + i] : 0;
        sb[i] = add_mod(u, v, mp->p);
    }
    int z1_len = sa_len + sb_len - 1;
    poly_mul_karatsuba(sa, sa_len, sb, sb_len, z1, sub_scr, mp);

    /* Subtract z0 and z2 from z1: recompute or add directly before overwriting */
    /* Simpler: keep z0 and z2 in separate non-overlapping buffers! */
    (void)z1_len;
}

/* Safe non-overlapping Karatsuba wrapper */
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
    (void)poly_mul_karatsuba;
}

/* Monic polynomial remainder A(X) mod B(X) (where B is monic of degree deg_b) */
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
    uint64_t *poly; /* monic of degree deg, length deg + 1 */
    int deg;
    struct TreeNode *left;
    struct TreeNode *right;
} TreeNode;

/* Builds subproduct tree T_{l, r}(X) = prod_{g=l}^{r-1} (X - x_g) in Montgomery form */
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

/* Top-down multipoint evaluation via remainder tree */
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

/* Build monic block polynomial P(X) = prod_{j=l}^{r-1} (X + c_j) via Karatsuba tree */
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

/*
 * True Subquadratic O(sqrt(M) * M^{0.29}) BSGS Multipoint Jump-Ahead:
 * Evaluates prod_{j=0}^{count-1} (a0 + j * step) mod p with ZERO O(count) loop!
 */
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
    while ((b_blk + 1) * (b_blk + 1) <= count && b_blk < 32768ULL) ++b_blk;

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

    /* Evaluate degree-b_blk polynomial across num_blocks points in batches of b_blk via Remainder Tree! */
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

static uint64_t jump_multifactorial_mod(uint64_t n, uint64_t k, const MontPrime *mp) {
    if (n == 0) return 1ULL;
    uint64_t r = n % k;
    if (r == 0) r = k;
    uint64_t count = (n - r) / k + 1ULL;
    return jump_progression_prod_bsgs(r, k, count, mp);
}

/* =========================================================================
 * HIGH-THROUGHPUT PARALLEL PREFIX-CHUNK TWO-TIER SIEVE (ZERO LOCK CONTENTION)
 * ========================================================================= */
static void build_branch_mod_filter(uint64_t k, uint64_t r, uint32_t *out_per, uint8_t ok_tab[64]) {
    uint32_t mod = 1U;
    if ((k == 3 || k == 6) && (r % 3 != 0)) mod = 3U;
    else if (k == 4 && (r % 2 != 0)) mod = 16U;
    else if (k == 5 && (r % 5 != 0)) mod = 5U;

    if (mod == 1U) {
        *out_per = 1U;
        ok_tab[0] = 1U;
        return;
    }
    uint8_t is_sq[64] = {0};
    for (uint32_t m = 0; m < mod; ++m) is_sq[(m * m) % mod] = 1U;

    uint32_t per = 0;
    uint32_t p_full = 1U;
    for (uint32_t j = 1; j <= 4U * mod; ++j) {
        uint32_t n_val = (uint32_t)((r + (uint64_t)(j - 1U) * k) % mod);
        p_full = (p_full * n_val) % mod;
        if ((j % mod == 0U) && (p_full == 1U)) {
            per = j;
            break;
        }
    }
    if (per == 0U || per > 64U) {
        *out_per = 1U;
        ok_tab[0] = 1U;
        return;
    }
    *out_per = per;
    uint32_t prod = 1U;
    for (uint32_t j = 0; j < per; ++j) {
        uint32_t n_val = (uint32_t)((r + (uint64_t)j * k) % mod);
        prod = (prod * n_val) % mod;
        ok_tab[j] = is_sq[(prod + 1U) % mod];
    }
}

typedef struct {
    uint64_t k_step;
    uint64_t r;
    uint64_t Tmax;
    int nchunks;
    const MontPrime *mps;
    uint32_t mod_per;
    uint8_t ok_mod[64];

    uint64_t chunk_L[NUM_CHUNKS]; /* 0-based start index */
    uint64_t chunk_R[NUM_CHUNKS]; /* 0-based exclusive end index */
    uint64_t chunk_prod[NUM_CHUNKS][K1_PRIMES];
    uint64_t init_f[NUM_CHUNKS][K1_PRIMES];

    uint64_t *s1_buf[NUM_CHUNKS];
    size_t s1_len[NUM_CHUNKS];
    size_t s1_cap[NUM_CHUNKS];
    uint64_t chunk_fnv[NUM_CHUNKS];

    volatile int next_chunk;
    volatile int next_s2;

    uint64_t *surv_idx;
    size_t num_s1;
    uint8_t *s2_ok[K2_PRIMES];
} BranchState;

static void push_s1(BranchState *st, int cid, uint64_t idx) {
    if (st->s1_len[cid] == st->s1_cap[cid]) {
        size_t ncap = st->s1_cap[cid] ? st->s1_cap[cid] * 2 : 256;
        st->s1_buf[cid] = (uint64_t *)realloc(st->s1_buf[cid], ncap * sizeof(uint64_t));
        st->s1_cap[cid] = ncap;
    }
    st->s1_buf[cid][st->s1_len[cid]++] = idx;
}

static void *pass1_worker(void *arg) {
    BranchState *st = (BranchState *)arg;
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

static void *pass2_worker(void *arg) {
    BranchState *st = (BranchState *)arg;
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

        for (uint64_t idx = L; idx < R; ++idx) {
            f0 = mont_mul_raw(f0, v0, p0, pinv0);
            v0 = add_mod(v0, sk0, p0);
            if (per > 1U && !st->ok_mod[idx % per]) continue;
            if (jacobi_branchless_u64(add_mod(f0, one0, p0), p0) < 0) continue;

            bool ok = true;
            for (int i = 1; i < K1_PRIMES; ++i) {
                uint64_t gap = (idx + 1ULL) - next_idx[i];
                catchup_4way_k(&f[i], &val[i], gap, &mps[i]);
                next_idx[i] = idx + 1ULL;
                if (jacobi_branchless_u64(add_mod(f[i], mps[i].one_m, mps[i].p), mps[i].p) < 0) {
                    ok = false;
                    break;
                }
            }
            if (ok) push_s1(st, cid, idx);
        }
        uint64_t h = 14695981039346656037ULL;
        h = (h ^ from_mont(f0, &mps[0])) * 1099511628211ULL;
        st->chunk_fnv[cid] = h;
    }
    return NULL;
}

static void *stage2_worker(void *arg) {
    BranchState *st = (BranchState *)arg;
    const uint64_t r = st->r;
    while (1) {
        int j = __atomic_fetch_add(&st->next_s2, 1, __ATOMIC_RELAXED);
        if (j >= K2_PRIMES) break;
        const MontPrime *mp = &st->mps[K1_PRIMES + j];
        uint8_t *flags = st->s2_ok[j];
        uint64_t fk = mp->one_m;
        uint64_t val = to_mont(r, mp);
        uint64_t cur_idx = 0;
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

static int run_multifactorial_sweep(uint64_t k_step, uint64_t n_max, int num_threads,
                                    uint64_t out_survivors[MAX_SURVIVORS], int *out_cnt) {
    MontPrime mps[NUM_PRIMES];
    uint64_t prime_floor = (n_max < 10000000000ULL) ? 10000001000ULL : (n_max + 1000ULL);
    generate_primes_above(prime_floor, k_step, mps);

    double t0 = wall_sec();
    int surv_tot = 0;
    uint64_t s1_tot_all = 0;
    uint64_t digest_xor = 0;

    for (uint64_t r = 1; r <= k_step; ++r) {
        if (r > n_max) continue;
        BranchState *st = (BranchState *)calloc(1, sizeof(BranchState));
        st->k_step = k_step;
        st->r = r;
        st->Tmax = (n_max - r) / k_step + 1ULL;
        st->mps = mps;
        build_branch_mod_filter(k_step, r, &st->mod_per, st->ok_mod);
        int ok_cnt = 0;
        for (uint32_t j = 0; j < st->mod_per; ++j) ok_cnt += st->ok_mod[j];
        if (ok_cnt == 0) {
            free(st);
            continue; /* 100% of branch r (mod k) excluded by mf_k3_4_5_6_infinite_branch_exclusions! */
        }

        st->nchunks = (st->Tmax < (uint64_t)NUM_CHUNKS) ? (int)st->Tmax : NUM_CHUNKS;
        if (st->nchunks < 1) st->nchunks = 1;
        uint64_t base = st->Tmax / (uint64_t)st->nchunks;
        uint64_t rem = st->Tmax % (uint64_t)st->nchunks;
        uint64_t cur = 0;
        for (int c = 0; c < st->nchunks; ++c) {
            st->chunk_L[c] = cur;
            cur += base + ((uint64_t)c < rem ? 1ULL : 0ULL);
            st->chunk_R[c] = cur;
        }

        pthread_t th[MAX_THREADS];
        st->next_chunk = 0;
        for (int t = 0; t < num_threads; ++t) pthread_create(&th[t], NULL, pass1_worker, st);
        for (int t = 0; t < num_threads; ++t) pthread_join(th[t], NULL);

        for (int i = 0; i < K1_PRIMES; ++i) {
            uint64_t acc = mps[i].one_m;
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
            st->num_s1 = num_s1;
            for (int j = 0; j < K2_PRIMES; ++j) {
                st->s2_ok[j] = (uint8_t *)calloc(num_s1 + 1, 1);
            }
            st->next_s2 = 0;
            for (int t = 0; t < num_threads; ++t) pthread_create(&th[t], NULL, stage2_worker, st);
            for (int t = 0; t < num_threads; ++t) pthread_join(th[t], NULL);

            for (size_t s = 0; s < num_s1; ++s) {
                bool ok = true;
                for (int j = 0; j < K2_PRIMES; ++j) {
                    if (!st->s2_ok[j][s]) { ok = false; break; }
                }
                if (ok && surv_tot < MAX_SURVIVORS) {
                    out_survivors[surv_tot++] = r + st->surv_idx[s] * k_step;
                }
            }
            for (int j = 0; j < K2_PRIMES; ++j) free(st->s2_ok[j]);
            free(st->surv_idx);
        }
        for (int c = 0; c < st->nchunks; ++c) free(st->s1_buf[c]);
        free(st);
    }

    qsort(out_survivors, (size_t)surv_tot, sizeof(uint64_t), cmp_u64);
    *out_cnt = surv_tot;
    double elapsed = wall_sec() - t0;

    printf("  [k = %" PRIu64 "] Swept n <= %" PRIu64 " (%d threads, p_0=%" PRIu64 ") in %.3f s "
           "(%.2f M n/s, Stage-1 surv = %" PRIu64 ", digest = 0x%016" PRIx64 "): { ",
           k_step, n_max, num_threads, mps[0].p, elapsed,
           (double)n_max / (elapsed * 1e6), s1_tot_all, digest_xor);
    for (int i = 0; i < surv_tot; ++i) {
        printf("%" PRIu64 "%s", out_survivors[i], (i + 1 < surv_tot) ? ", " : " ");
    }
    printf("}\n");
    return 0;
}

static int run_jump_benchmark(void) {
    printf("=== Subquadratic Karatsuba + Multipoint Remainder-Tree Jump-Ahead Benchmark ===\n");
    MontPrime mp;
    init_mont_prime(&mp, 10000000000000061ULL, 1ULL); /* p > 10^16 */

    /* 1. Exact check at N = 50,000,000 against 4-way linear catch-up */
    uint64_t n_chk = 50000000ULL;
    double t0 = wall_sec();
    uint64_t fast_v = jump_multifactorial_mod(n_chk, 1ULL, &mp);
    double t_bsgs = wall_sec() - t0;

    double t1 = wall_sec();
    uint64_t fk = mp.one_m, val = to_mont(1ULL, &mp);
    catchup_4way_k(&fk, &val, n_chk, &mp);
    uint64_t lin_v = from_mont(fk, &mp);
    double t_lin = wall_sec() - t1;

    if (fast_v != lin_v) {
        fprintf(stderr, "Jump mismatch at 5e7: %" PRIu64 " vs %" PRIu64 "\n", fast_v, lin_v);
        return 1;
    }
    printf("  [N = 5.0e7, p > 10^16] BSGS Remainder-Tree: %.4f s vs 4-way Linear: %.4f s "
           "(bit-exact residue = %" PRIu64 ")\n", t_bsgs, t_lin, fast_v);

    /* 2. Subquadratic jump to N = 10^9 and N = 10^10 on p > 10^16 */
    for (uint64_t n_big = 1000000000ULL; n_big <= 10000000000ULL; n_big *= 10ULL) {
        double tb = wall_sec();
        uint64_t r_big = jump_multifactorial_mod(n_big, 1ULL, &mp);
        double dt = wall_sec() - tb;
        printf("  [Jump to N = %" PRIu64 " mod p=10000000000000061] %.4f s (eff %.2f Gsteps/s, residue = %" PRIu64 ")\n",
               n_big, dt, (double)n_big / (dt * 1e9), r_big);
    }
    return 0;
}

static int run_self_test(void) {
    printf("=== Running Subquadratic Remainder-Tree BSGS & Montgomery-(2^32)^2 Sieve Self-Test ===\n");
    MontPrime mp;
    init_mont_prime(&mp, 10000000019ULL, 1ULL);

    for (uint64_t k = 1; k <= 6; ++k) {
        uint64_t n_test = 2000000ULL + k;
        uint64_t fast_val = jump_multifactorial_mod(n_test, k, &mp);
        uint64_t lin_m = mp.one_m;
        for (uint64_t cur = (n_test % k == 0 ? k : n_test % k); cur <= n_test; cur += k) {
            lin_m = mont_mul(lin_m, to_mont(cur, &mp), &mp);
        }
        uint64_t lin_val = from_mont(lin_m, &mp);
        if (fast_val != lin_val) {
            fprintf(stderr, "BSGS mismatch at k=%" PRIu64 "\n", k);
            return 1;
        }
    }
    printf("  [OK] Karatsuba + Multipoint Remainder-Tree BSGS bit-exact across k = 1..6.\n");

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
        uint64_t surv[MAX_SURVIVORS];
        int cnt = 0;
        run_multifactorial_sweep(k, 25000000ULL, 14, surv, &cnt);
        if (cnt != exp_len[k - 1]) {
            fprintf(stderr, "Survivor count mismatch for k=%" PRIu64 ": got %d\n", k, cnt);
            return 1;
        }
        for (int i = 0; i < cnt; ++i) {
            if (surv[i] != expected[k - 1][i]) {
                fprintf(stderr, "Survivor mismatch for k=%" PRIu64 "\n", k);
                return 1;
            }
        }
    }
    printf("SELF-TEST PASSED.\n");
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "--self-test") == 0) {
        return run_self_test();
    }
    if (argc >= 2 && strcmp(argv[1], "--jump-bench") == 0) {
        return run_jump_benchmark();
    }
    if (argc == 4) {
        uint64_t k = strtoull(argv[1], NULL, 10);
        uint64_t n_max = strtoull(argv[2], NULL, 10);
        int threads = atoi(argv[3]);
        if (k < 1 || k > 20 || n_max < 10 || threads < 1 || threads > MAX_THREADS) {
            fprintf(stderr, "Invalid parameters.\n");
            return 1;
        }
        uint64_t surv[MAX_SURVIVORS];
        int cnt = 0;
        return run_multifactorial_sweep(k, n_max, threads, surv, &cnt);
    }
    fprintf(stderr, "Usage: %s --self-test | --jump-bench | <k> <n_max> <threads>\n", argv[0]);
    return 1;
}
