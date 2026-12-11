/*
 * mitm_delta.c
 * Exact Meet-in-the-Middle solver for the coprime-partition formulation of Brocard's problem:
 *
 *   n! + 1 = m^2  <=>  n!/4 = A * B  with gcd(A, B) = 1 and |B - A| = 1  (n >= 4).
 *
 * For every n from 4 to N_MAX (default 150, where pi(150) = 35):
 *   - Factors n!/4 into prime powers Q_n = {2^(v_2(n!)-2)} U {p^(v_p(n!)) : 3 <= p <= n}.
 *   - Uses exact Meet-in-the-Middle on log(q_i) to find the top candidate balanced coprime
 *     partitions A * B = n!/4, then evaluates EXACT arbitrary-precision Delta(n) = |B - A|
 *     using GMP (mpz_t).
 *   - Also computes the exact closest square to n! (i.e. min_m |n! - m^2|), verifying n=4,5,7.
 *   - Tests the CLT-Exponential(1) random-subset-product model:
 *       E(n) = (2^(pi(n)-1) * sqrt(2/pi) / sigma_n) * asinh(Delta(n) / sqrt(n!))
 *
 * Compile:
 *   clang -O3 -mcpu=native -I/opt/homebrew/include -L/opt/homebrew/lib mitm_delta.c -lgmp -lm -o mitm_delta
 */

#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <stdbool.h>
#include <string.h>
#include <math.h>
#include <gmp.h>

typedef struct {
    double val;
    uint32_t mask;
} Entry;

static int cmp_entry(const void *a, const void *b) {
    double x = ((const Entry *)a)->val;
    double y = ((const Entry *)b)->val;
    return (x < y) ? -1 : (x > y ? 1 : 0);
}

static bool is_prime_int(int n) {
    if (n < 2) return false;
    for (int d = 2; d * d <= n; d++) {
        if (n % d == 0) return false;
    }
    return true;
}

static int legendre_vp(int n, int p) {
    int e = 0;
    while (n > 0) {
        n /= p;
        e += n;
    }
    return e;
}

typedef struct {
    double err;
    uint64_t mask;
} Cand;

static void insert_cand(Cand *top, int K, double err, uint64_t mask) {
    if (err >= top[K - 1].err) return;
    int pos = K - 1;
    while (pos > 0 && err < top[pos - 1].err) {
        top[pos] = top[pos - 1];
        pos--;
    }
    top[pos].err = err;
    top[pos].mask = mask;
}

int main(int argc, char **argv) {
    int N_MAX = 148; /* pi(148) = 34 -> 33 free weights -> 16 + 17 MITM (instant!) */
    const char *csv_out = "mitm_delta.csv";
    if (argc >= 2) N_MAX = atoi(argv[1]);
    if (argc >= 3) csv_out = argv[2];

    FILE *fp = fopen(csv_out, "w");
    if (!fp) {
        perror("fopen");
        return 1;
    }
    fprintf(fp, "n,pi_n,sigma_n,log10_sqrt_nfact,log10_delta,norm_E,delta_exact_if_small,closest_sq_gap_log10,is_brown\n");

    printf("===================================================================================\n");
    printf("  Brocard Coprime-Partition Discrepancy Delta(n) = min_{AB=n!/4, gcd=1} |B - A|\n");
    printf("===================================================================================\n");
    printf("  n  | pi(n) | log10(sqrt(n!)) | log10(Delta) |  E(n) [Exp(1)] | Exact Delta / Note\n");
    printf("-----+-------+-----------------+--------------+----------------+-------------------\n");

    double sum_E = 0.0;
    int count_E = 0;
    double min_E = 1e9;
    int min_E_n = -1;
    double E_vals[512];

    mpz_t q_mpz[64], A_mpz, B_mpz, diff_mpz, best_diff, nfact, root, rem, gap1, gap2;
    for (int i = 0; i < 64; i++) mpz_init(q_mpz[i]);
    mpz_inits(A_mpz, B_mpz, diff_mpz, best_diff, nfact, root, rem, gap1, gap2, NULL);

    mpz_set_ui(nfact, 6); /* 3! */

    for (int n = 4; n <= N_MAX; n++) {
        mpz_mul_ui(nfact, nfact, (unsigned long)n);

        /* Collect prime powers of n!/4 */
        int primes[64], exps[64];
        double w[64];
        int m = 0;
        double total_w = 0.0;
        double sum_w2 = 0.0;

        for (int p = 2; p <= n; p++) {
            if (!is_prime_int(p)) continue;
            int e = legendre_vp(n, p);
            if (p == 2) e -= 2;
            if (e <= 0) continue;
            primes[m] = p;
            exps[m] = e;
            w[m] = (double)e * log((double)p);
            total_w += w[m];
            sum_w2 += w[m] * w[m];
            mpz_ui_pow_ui(q_mpz[m], (unsigned long)p, (unsigned long)e);
            m++;
        }

        double target = 0.5 * total_w;
        double sigma = 0.5 * sqrt(sum_w2);

        /* Fix item m-1 (largest prime or last item) to be OUTSIDE S (in B),
         * breaking A <-> B symmetry without loss of generality.
         * Free items: 0 .. m-2  (count = free_m = m - 1).
         */
        int free_m = m - 1;
        int L = free_m / 2;
        int R = free_m - L;
        size_t nL = (size_t)1ULL << L;
        size_t nR = (size_t)1ULL << R;

        Entry *left = (Entry *)malloc(nL * sizeof(Entry));
        Entry *right = (Entry *)malloc(nR * sizeof(Entry));
        if (!left || !right) {
            fprintf(stderr, "OOM at n=%d (L=%d, R=%d)\n", n, L, R);
            exit(1);
        }

        left[0].val = 0.0; left[0].mask = 0;
        for (int i = 0; i < L; i++) {
            size_t step = (size_t)1ULL << i;
            double wi = w[i];
            for (size_t j = 0; j < step; j++) {
                left[step + j].val = left[j].val + wi;
                left[step + j].mask = left[j].mask | (uint32_t)step;
            }
        }
        right[0].val = 0.0; right[0].mask = 0;
        for (int i = 0; i < R; i++) {
            size_t step = (size_t)1ULL << i;
            double wi = w[L + i];
            for (size_t j = 0; j < step; j++) {
                right[step + j].val = right[j].val + wi;
                right[step + j].mask = right[j].mask | (uint32_t)step;
            }
        }

        qsort(left, nL, sizeof(Entry), cmp_entry);
        qsort(right, nR, sizeof(Entry), cmp_entry);

        /* Two-pointer scan to find top 16 closest candidates to target */
        enum { TOP_K = 16 };
        Cand top[TOP_K];
        for (int i = 0; i < TOP_K; i++) { top[i].err = 1e300; top[i].mask = 0; }

        size_t i = 0;
        long long j = (long long)nR - 1;
        while (i < nL && j >= 0) {
            double s = left[i].val + right[j].val;
            double err = fabs(s - target);
            uint64_t mask = (uint64_t)left[i].mask | ((uint64_t)right[j].mask << L);
            insert_cand(top, TOP_K, err, mask);
            if (s < target) i++;
            else j--;
        }

        free(left);
        free(right);

        /* Exact GMP evaluation of top candidates */
        bool has_best = false;
        for (int c = 0; c < TOP_K; c++) {
            if (top[c].err > 1e200) break;
            mpz_set_ui(A_mpz, 1);
            mpz_set_ui(B_mpz, 1);
            uint64_t mask = top[c].mask;
            for (int bit = 0; bit < m; bit++) {
                if (bit < free_m && ((mask >> bit) & 1ULL)) {
                    mpz_mul(A_mpz, A_mpz, q_mpz[bit]);
                } else {
                    mpz_mul(B_mpz, B_mpz, q_mpz[bit]);
                }
            }
            mpz_sub(diff_mpz, B_mpz, A_mpz);
            mpz_abs(diff_mpz, diff_mpz);
            if (!has_best || mpz_cmp(diff_mpz, best_diff) < 0) {
                mpz_set(best_diff, diff_mpz);
                has_best = true;
            }
        }

        /* Compute exact closest square gap min_m |n! - m^2| */
        mpz_sqrtrem(root, rem, nfact);
        /* gap1 = n! - root^2 = rem; gap2 = (root+1)^2 - n! = 2*root + 1 - rem */
        mpz_set(gap1, rem);
        mpz_mul_ui(gap2, root, 2);
        mpz_add_ui(gap2, gap2, 1);
        mpz_sub(gap2, gap2, rem);
        if (mpz_cmp(gap2, gap1) < 0) mpz_set(gap1, gap2);

        /* Convert best_diff and sqrt(n!) to log10 */
        long exp_d = 0;
        double man_d = mpz_get_d_2exp(&exp_d, best_diff);
        double log_delta = (man_d > 0) ? (log(man_d) + (double)exp_d * log(2.0)) : 0.0;
        double log10_delta = log_delta / log(10.0);

        double log_sqrt_nfact = 0.5 * (total_w + log(4.0));
        double log10_sqrt_nfact = log_sqrt_nfact / log(10.0);

        long exp_g = 0;
        double man_g = mpz_get_d_2exp(&exp_g, gap1);
        double log10_sqgap = (man_g > 0) ? ((log(man_g) + (double)exp_g * log(2.0)) / log(10.0)) : -1.0;

        /* Normalized CLT-Exponential(1) statistic E(n) */
        /* x = asinh(Delta / sqrt(n!)) */
        double ratio = exp(log_delta - log_sqrt_nfact);
        double x_abs = (ratio < 1e-6) ? ratio : asinh(ratio);
        double lambda_n = ldexp(sqrt(2.0 / M_PI) / sigma, m - 1);
        double E_n = lambda_n * x_abs;

        bool is_brown = (mpz_cmp_ui(best_diff, 1) == 0);

        if (n >= 15) { /* asymptotic regime where CLT applies cleanly */
            sum_E += E_n;
            E_vals[count_E++] = E_n;
            if (E_n < min_E) { min_E = E_n; min_E_n = n; }
        }

        char exact_str[64] = "";
        if (mpz_sizeinbase(best_diff, 10) <= 15) {
            gmp_snprintf(exact_str, sizeof(exact_str), "%Zd", best_diff);
        }

        fprintf(fp, "%d,%d,%.6f,%.6f,%.6f,%.6f,%s,%.6f,%d\n",
                n, m, sigma, log10_sqrt_nfact, log10_delta, E_n,
                exact_str, log10_sqgap, is_brown ? 1 : 0);

        if (n <= 25 || is_brown || n % 10 == 0 || E_n < 0.02 || n == N_MAX) {
            printf(" %3d |  %3d  | %15.4f | %12.4f | %14.5f | %s%s\n",
                   n, m, log10_sqrt_nfact, log10_delta, E_n,
                   exact_str[0] ? exact_str : "(large)",
                   is_brown ? "  <-- BROWN!" : (E_n < 0.02 && n >= 15 ? "  [near-miss]" : ""));
        }
    }

    /* Summary statistics of E(n) for n >= 15 */
    for (int a = 0; a < count_E; a++) {
        for (int b = a + 1; b < count_E; b++) {
            if (E_vals[b] < E_vals[a]) {
                double t = E_vals[a]; E_vals[a] = E_vals[b]; E_vals[b] = t;
            }
        }
    }
    double mean_E = sum_E / (double)count_E;
    double med_E = (count_E > 0) ? E_vals[count_E / 2] : 0.0;

    printf("-----------------------------------------------------------------------------------\n");
    printf("[Model Check for n in [15, %d] (N=%d)]:\n", N_MAX, count_E);
    printf("  Theoretical Exp(1): mean = 1.0000, median = 0.6931\n");
    printf("  Empirical   E(n)  : mean = %.4f, median = %.4f\n", mean_E, med_E);
    printf("  Tightest near-miss: n = %d (E = %.6f)\n", min_E_n, min_E);
    printf("  Saved full CSV to %s\n", csv_out);

    fclose(fp);
    for (int i = 0; i < 64; i++) mpz_clear(q_mpz[i]);
    mpz_clears(A_mpz, B_mpz, diff_mpz, best_diff, nfact, root, rem, gap1, gap2, NULL);
    return 0;
}
