#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

typedef __int128 i128;
typedef unsigned __int128 u128;

typedef struct {
    i128 val;
    uint32_t mask;
} SumEntry;

static SumEntry *build_sorted_sums(const i128 *w, int count, i128 init_val, uint32_t init_mask, int bit_offset) {
    size_t cap = (size_t)1 << count;
    SumEntry *cur = (SumEntry *)malloc(cap * sizeof(SumEntry));
    SumEntry *nxt = (SumEntry *)malloc(cap * sizeof(SumEntry));
    if (!cur || !nxt) {
        fprintf(stderr, "Allocation failed\n");
        exit(1);
    }
    cur[0].val = init_val;
    cur[0].mask = init_mask;
    size_t len = 1;

    for (int i = 0; i < count; i++) {
        i128 wi = w[i];
        uint32_t bit = (uint32_t)1 << (bit_offset + i);
        size_t p = 0, q = 0, out = 0;
        while (p < len && q < len) {
            i128 sub_v = cur[p].val - wi;
            i128 add_v = cur[q].val + wi;
            if (sub_v <= add_v) {
                nxt[out].val = sub_v;
                nxt[out].mask = cur[p].mask;
                p++;
            } else {
                nxt[out].val = add_v;
                nxt[out].mask = cur[q].mask | bit;
                q++;
            }
            out++;
        }
        while (p < len) {
            nxt[out].val = cur[p].val - wi;
            nxt[out].mask = cur[p].mask;
            p++;
            out++;
        }
        while (q < len) {
            nxt[out].val = cur[q].val + wi;
            nxt[out].mask = cur[q].mask | bit;
            q++;
            out++;
        }
        SumEntry *tmp = cur;
        cur = nxt;
        nxt = tmp;
        len <<= 1;
    }
    free(nxt);
    return cur;
}

static int run_archimedean_mitm(void) {
    int n, K;
    while (scanf("%d %d", &n, &K) == 2) {
        i128 w[64];
        for (int i = 0; i < K; i++) {
            unsigned long long hi, lo;
            if (scanf("%llu %llu", &hi, &lo) != 2) {
                fprintf(stderr, "Bad weight input\n");
                return 1;
            }
            u128 uw = (((u128)hi) << 64) | ((u128)lo);
            w[i] = (i128)uw;
        }
        int rem = K - 1;
        int m1 = rem / 2;
        int m2 = rem - m1;

        SumEntry *A = build_sorted_sums(w, m1, (i128)0, 0U, 0);
        SumEntry *B = build_sorted_sums(w + m1, m2, w[K - 1], 0U, 0);

        size_t lenA = (size_t)1 << m1;
        size_t lenB = (size_t)1 << m2;
        uint32_t flipA = (m1 == 0) ? 0U : (((uint32_t)1 << m1) - 1U);

        /* Pass 1: find exact global minimum in fixed-point */
        i128 best_diff = -1;
        size_t ia = 0;
        for (size_t ib = 0; ib < lenB; ib++) {
            i128 bv = B[ib].val;
            while (ia < lenA && A[ia].val < bv) {
                ia++;
            }
            if (ia < lenA) {
                i128 d = A[ia].val - bv;
                if (best_diff < 0 || d < best_diff) best_diff = d;
            }
            if (ia > 0) {
                i128 d = bv - A[ia - 1].val;
                if (best_diff < 0 || d < best_diff) best_diff = d;
            }
        }

        /* Pass 2: collect all candidates within best_diff + 2048 ULPs */
        i128 thresh = best_diff + (i128)2048;
        uint64_t cand_masks[64];
        int n_cands = 0;
        ia = 0;
        for (size_t ib = 0; ib < lenB; ib++) {
            i128 bv = B[ib].val;
            while (ia < lenA && A[ia].val < bv) {
                ia++;
            }
            for (size_t k = ia; k < lenA; k++) {
                i128 d = A[k].val - bv;
                if (d > thresh) break;
                if (n_cands < 64) {
                    uint64_t fmask = ((uint64_t)1 << (K - 1))
                                   | ((uint64_t)B[ib].mask << m1)
                                   | (uint64_t)(A[k].mask ^ flipA);
                    cand_masks[n_cands++] = fmask;
                }
            }
            if (ia > 0) {
                for (size_t step = 1; step <= ia; step++) {
                    size_t k = ia - step;
                    i128 d = bv - A[k].val;
                    if (d > thresh) break;
                    if (n_cands < 64) {
                        uint64_t fmask = ((uint64_t)1 << (K - 1))
                                       | ((uint64_t)B[ib].mask << m1)
                                       | (uint64_t)(A[k].mask ^ flipA);
                        cand_masks[n_cands++] = fmask;
                    }
                }
            }
        }

        printf("%d %d %d", n, K, n_cands);
        for (int c = 0; c < n_cands; c++) {
            printf(" %llu", (unsigned long long)cand_masks[c]);
        }
        printf("\n");
        fflush(stdout);

        free(A);
        free(B);
    }
    return 0;
}

typedef struct {
    u128 key;
    u128 val;
    uint32_t mask;
} ModEntry;

static int cmp_mod_entry(const void *pa, const void *pb) {
    const ModEntry *a = (const ModEntry *)pa;
    const ModEntry *b = (const ModEntry *)pb;
    if (a->key < b->key) return -1;
    if (a->key > b->key) return 1;
    if (a->mask < b->mask) return -1;
    if (a->mask > b->mask) return 1;
    return 0;
}

static u128 mod_inv_2k(u128 a, u128 mod_mask) {
    u128 x = 1;
    for (int i = 0; i < 7; i++) {
        x = (x * ((u128)2 - a * x)) & mod_mask;
    }
    return x & mod_mask;
}

static u128 mod_pow_2k(u128 base, int exp, u128 mod_mask) {
    u128 res = 1 & mod_mask;
    u128 b = base & mod_mask;
    while (exp > 0) {
        if (exp & 1) res = (res * b) & mod_mask;
        b = (b * b) & mod_mask;
        exp >>= 1;
    }
    return res;
}

static u128 canon_2k(u128 x, int k, u128 mod_mask) {
    u128 v = x & mod_mask;
    u128 neg = ((((u128)1) << k) - v) & mod_mask;
    return v < neg ? v : neg;
}

static int is_prime_int(int x) {
    if (x < 2) return 0;
    if (x % 2 == 0) return x == 2;
    for (int d = 3; d * d <= x; d += 2) {
        if (x % d == 0) return 0;
    }
    return 1;
}

static int vp_fact(int n, int p) {
    int s = 0;
    while (n > 0) {
        n /= p;
        s += n;
    }
    return s;
}

static int run_2adic_mitm(int n_min, int n_max) {
    for (int n = n_min; n <= n_max; n++) {
        int v2 = vp_fact(n, 2);
        int k = v2 - 2;
        int primes[64];
        int M = 0;
        for (int p = 3; p <= n; p += 2) {
            if (is_prime_int(p)) {
                primes[M++] = p;
            }
        }
        if (k == 1) {
            unsigned long long tot = ((1ULL << M) - 1ULL);
            printf("%d %d %d %llu 0", n, M, k, tot);
            int shown = 0;
            for (unsigned long long m = 1; m <= tot && shown < 8; m++, shown++) {
                printf(" +:%llu", m);
            }
            printf("\n");
            continue;
        }
        u128 mod_mask = ((((u128)1) << k) - (u128)1);
        u128 g[64];
        for (int i = 0; i < M; i++) {
            int e = vp_fact(n, primes[i]);
            g[i] = mod_pow_2k((u128)primes[i], e, mod_mask);
        }

        int m1 = M / 2;
        int m2 = M - m1;
        size_t lenL = (size_t)1 << m1;
        size_t lenR = (size_t)1 << m2;

        ModEntry *L = (ModEntry *)malloc(lenL * sizeof(ModEntry));
        ModEntry *R = (ModEntry *)malloc(lenR * sizeof(ModEntry));
        if (!L || !R) {
            fprintf(stderr, "Alloc failed in 2adic\n");
            return 1;
        }

        for (size_t mask = 0; mask < lenL; mask++) {
            u128 prod = 1;
            for (int i = 0; i < m1; i++) {
                if ((mask >> i) & 1U) prod = (prod * g[i]) & mod_mask;
            }
            u128 inv = mod_inv_2k(prod, mod_mask);
            if (((prod * inv) & mod_mask) != (u128)1) {
                fprintf(stderr, "Inverse check failed at n=%d\n", n);
                return 1;
            }
            L[mask].val = inv;
            L[mask].key = canon_2k(inv, k, mod_mask);
            L[mask].mask = (uint32_t)mask;
        }

        for (size_t mask = 0; mask < lenR; mask++) {
            u128 prod = 1;
            for (int j = 0; j < m2; j++) {
                if ((mask >> j) & 1U) prod = (prod * g[m1 + j]) & mod_mask;
            }
            R[mask].val = prod;
            R[mask].key = canon_2k(prod, k, mod_mask);
            R[mask].mask = (uint32_t)mask;
        }

        qsort(L, lenL, sizeof(ModEntry), cmp_mod_entry);
        qsort(R, lenR, sizeof(ModEntry), cmp_mod_entry);

        unsigned long long count_plus = 0;
        unsigned long long count_minus = 0;
        uint64_t sample_masks[16];
        char sample_signs[16];
        int n_samples = 0;

        size_t i = 0, j = 0;
        while (i < lenL && j < lenR) {
            if (L[i].key < R[j].key) {
                i++;
            } else if (L[i].key > R[j].key) {
                j++;
            } else {
                u128 key = L[i].key;
                size_t i_end = i + 1;
                while (i_end < lenL && L[i_end].key == key) i_end++;
                size_t j_end = j + 1;
                while (j_end < lenR && R[j_end].key == key) j_end++;

                for (size_t ii = i; ii < i_end; ii++) {
                    for (size_t jj = j; jj < j_end; jj++) {
                        uint64_t fmask = (((uint64_t)R[jj].mask) << m1) | (uint64_t)L[ii].mask;
                        if (fmask == 0ULL) continue;
                        u128 neg_inv = ((((u128)1) << k) - L[ii].val) & mod_mask;
                        if (R[jj].val == L[ii].val) {
                            count_plus++;
                            if (n_samples < 16) {
                                sample_masks[n_samples] = fmask;
                                sample_signs[n_samples] = '+';
                                n_samples++;
                            }
                        } else if (R[jj].val == neg_inv) {
                            count_minus++;
                            if (n_samples < 16) {
                                sample_masks[n_samples] = fmask;
                                sample_signs[n_samples] = '-';
                                n_samples++;
                            }
                        }
                    }
                }
                i = i_end;
                j = j_end;
            }
        }

        printf("%d %d %d %llu %llu", n, M, k, count_plus, count_minus);
        for (int s = 0; s < n_samples; s++) {
            printf(" %c:%llu", sample_signs[s], (unsigned long long)sample_masks[s]);
        }
        printf("\n");

        free(L);
        free(R);
    }
    return 0;
}

int main(int argc, char **argv) {
    if (argc >= 2 && strcmp(argv[1], "arch") == 0) {
        return run_archimedean_mitm();
    } else if (argc >= 2 && strcmp(argv[1], "2adic") == 0) {
        int n_min = 4, n_max = 130;
        if (argc >= 4) {
            n_min = atoi(argv[2]);
            n_max = atoi(argv[3]);
        }
        return run_2adic_mitm(n_min, n_max);
    } else {
        fprintf(stderr, "Usage: %s [arch | 2adic [n_min n_max]]\n", argv[0]);
        return 1;
    }
}
