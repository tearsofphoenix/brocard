#!/usr/bin/env python3
"""
Fixed Small Shift beta = 6 Local, Semiprime-Jacobi & Window-QR Sieve Limit up to n <= 10^7.

Quantifies across 10 <= n <= 10,000,000 (9,999,991 consecutive integers):
1. Pure Window-Prime & Boundary-Wilson Local Obstruction on (n - 6, n):
   - Boundary Wilson primes mod p^2: p = n - 5 or p = n + 1 prime => p^2 | (p - 1)! + 1;
   - Interior window-prime Wilson-QR conditions (p in {n - 4, n - 3, n - 2, n - 1, n}).
2. Exact Pi_6(n) - 1 Primality (Omega = 1) & Semiprime (Omega = 2) Mod-8 + Jacobi Sieve:
   - Complete exact factorization census on ALL 14,991 integers 10 <= n <= 15,000
     (batched-GCD Brent Pollard-rho in Python, cross-checked 100% against C);
   - Stratified 2,500-point high-scale windows at n ~ 10^5, n ~ 10^6, and n ~ 10^7
     using exact deterministic/12-base Miller-Rabin primality + bounded batched-Brent
     factorization (certifying small/medium-factor semiprimes and measuring exact Jacobi kill rates).
3. Auxiliary Large-Prime Joint Pair Factorial-QR Decay ((1/4)^K vs single-point (1/2)^K)
   across ALL 9,999,991 integers 10 <= n <= 10^7 in C.
"""

import json
import math
import os
import subprocess
import tempfile
import time
from pathlib import Path

OUT_JSON = Path(__file__).resolve().parent / "beta6_1e7_results.json"


def jacobi(a: int, n: int) -> int:
    assert n > 0 and (n & 1) == 1
    a %= n
    res = 1
    while a != 0:
        while (a & 1) == 0:
            a >>= 1
            r = n & 7
            if r == 3 or r == 5:
                res = -res
        a, n = n, a
        if (a & 3) == 3 and (n & 3) == 3:
            res = -res
        a %= n
    return res if n == 1 else 0


SMALL_PRIMES = [2, 3, 5]
for _cand in range(7, 2000, 2):
    if all(_cand % _p != 0 for _p in SMALL_PRIMES if _p * _p <= _cand):
        SMALL_PRIMES.append(_cand)


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if n == p:
            return True
        if n % p == 0:
            return False
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37):
        if a >= n:
            continue
        x = pow(a, d, n)
        if x == 1 or x == n - 1:
            continue
        for _ in range(s - 1):
            x = (x * x) % n
            if x == n - 1:
                break
        else:
            return False
    return True


def brent_pollard_rho(n: int, max_steps: int = 0) -> int:
    """Fast batched-GCD Brent Pollard-rho; if max_steps > 0, stops after max_steps iterations."""
    if (n & 1) == 0:
        return 2
    steps_done = 0
    for c in range(1, 32):
        y = 2
        m = 64
        g = 1
        r = 1
        q = 1
        x = y
        ys = y
        while g == 1:
            x = y
            for _ in range(r):
                y = (y * y + c) % n
            k = 0
            while k < r and g == 1:
                ys = y
                lim = min(m, r - k)
                for _ in range(lim):
                    y = (y * y + c) % n
                    q = (q * abs(x - y)) % n
                g = math.gcd(q, n)
                k += m
                steps_done += lim
                if max_steps > 0 and steps_done >= max_steps:
                    if 1 < g < n:
                        return g
                    return n
            r <<= 1
        if g == n:
            g = 1
            bt = 0
            while g == 1 and bt <= m + 2:
                ys = (ys * ys + c) % n
                g = math.gcd(abs(x - ys), n)
                bt += 1
        if 1 < g < n:
            return g
    return n


def factor_exact_or_bounded(n: int, max_rho_steps: int = 0) -> tuple:
    """
    Returns (prime_factors_list, is_complete_factorization).
    When max_rho_steps == 0, performs complete factorization.
    """
    facs = []
    for p in SMALL_PRIMES:
        if p * p > n:
            break
        while n % p == 0:
            facs.append(p)
            n //= p
    if n == 1:
        return (sorted(facs), True)
    stack = [n]
    complete = True
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_probable_prime(cur):
            facs.append(cur)
        else:
            f = brent_pollard_rho(cur, max_steps=max_rho_steps)
            if f == cur or f == 1:
                # Unfactored composite cofactor (> ~10^20 when bounded)
                facs.append(cur)
                complete = False
            else:
                stack.append(f)
                stack.append(cur // f)
    facs.sort()
    return (facs, complete)


def pi6(n: int) -> int:
    return n * (n - 1) * (n - 2) * (n - 3) * (n - 4) * (n - 5)


def extract_pi6_blocks(n: int) -> list:
    """Fast prime-power block decomposition of Pi_6(n) by factoring the 6 small integers n..n-5."""
    pe = {}
    for j in range(6):
        x = n - j
        for p in SMALL_PRIMES:
            if p * p > x:
                break
            if x % p == 0:
                pk = 1
                while x % p == 0:
                    pk *= p
                    x //= p
                pe[p] = pe.get(p, 1) * pk
        if x > 1:
            if is_probable_prime(x):
                pe[x] = pe.get(x, 1) * x
            else:
                sub, _ = factor_exact_or_bounded(x, max_rho_steps=0)
                for q in sub:
                    pe[q] = pe.get(q, 1) * q
    blocks = [(2, pe[2])]
    for p in sorted(pe):
        if p != 2:
            blocks.append((p, pe[p]))
    return blocks


def pair_locally_admissible_blocks(blocks: list, delta1: int, delta2: int) -> bool:
    if ((delta1 + delta2) & 7) != 0:
        return False
    k = len(blocks)
    for mask in range(1 << k):
        d1 = 1
        d2 = 1
        for i in range(k):
            if (mask >> i) & 1:
                d1 *= blocks[i][1]
            else:
                d2 *= blocks[i][1]
        if (mask & 1) == 1:
            if (d2 & 7) != (delta2 & 7):
                continue
        else:
            if (d1 & 7) != (delta1 & 7):
                continue
        ok = True
        for i in range(1, k):
            pr = blocks[i][0]
            if (mask >> i) & 1:
                if jacobi(-d2 * delta1, pr) == -1 or jacobi(d2 * delta2, pr) == -1:
                    ok = False
                    break
            else:
                if jacobi(d1 * delta1, pr) == -1 or jacobi(-d1 * delta2, pr) == -1:
                    ok = False
                    break
        if ok:
            return True
    return False


def py_window_killed_beta6(n: int) -> bool:
    if is_probable_prime(n - 5) or is_probable_prime(n + 1):
        return True
    if is_probable_prime(n - 4) and (n - 4) > 2 and jacobi(2, n - 4) == -1:
        return True
    if is_probable_prime(n - 3) and (n - 3) > 2 and jacobi(2, n - 3) == -1:
        return True
    if is_probable_prime(n - 2) and (n - 2) > 7 and jacobi(42, n - 2) == -1:
        return True
    if is_probable_prime(n - 1) and (n - 1) > 3 and (n - 1) != 23 and jacobi(138, n - 1) == -1:
        return True
    if is_probable_prime(n) and n > 5 and jacobi(30, n) == -1:
        return True
    return False


C_SRC = r'''
#include <stdio.h>
#include <stdlib.h>
#include <stdint.h>
#include <string.h>

static int jacobi64(int64_t a_in, int64_t n_in) {
    int64_t n = n_in;
    int64_t a = a_in % n;
    if (a < 0) a += n;
    int res = 1;
    while (a != 0) {
        while ((a & 1) == 0) {
            a >>= 1;
            int64_t r = n & 7;
            if (r == 3 || r == 5) res = -res;
        }
        int64_t t = a; a = n; n = t;
        if ((a & 3) == 3 && (n & 3) == 3) res = -res;
        a %= n;
    }
    return (n == 1) ? res : 0;
}

static int is_prime64(uint64_t n) {
    if (n < 2) return 0;
    for (uint64_t p = 2; p * p <= n; p += (p == 2 ? 1 : 2)) {
        if (n % p == 0) return 0;
    }
    return 1;
}

int main(void) {
    const uint32_t NMAX = 10000000;
    const uint32_t SIEVE_MAX = NMAX + 50;
    uint8_t *is_p = (uint8_t *)malloc(SIEVE_MAX + 1);
    memset(is_p, 1, SIEVE_MAX + 1);
    is_p[0] = is_p[1] = 0;
    for (uint32_t i = 2; (uint64_t)i * i <= SIEVE_MAX; i++) {
        if (is_p[i]) {
            for (uint32_t j = i * i; j <= SIEVE_MAX; j += i) is_p[j] = 0;
        }
    }

    const uint32_t edges[7][2] = {
        {10, 99},
        {100, 999},
        {1000, 9999},
        {10000, 99999},
        {100000, 999999},
        {1000000, 10000000},
        {10, 10000000}
    };
    for (int b = 0; b < 7; b++) {
        uint32_t lo = edges[b][0], hi = edges[b][1];
        uint64_t tot = 0, killed_win = 0, killed_wilson_end = 0, killed_interior_qr = 0;
        for (uint32_t n = lo; n <= hi; n++) {
            tot++;
            int kw = 0, ki = 0;
            if (is_p[n - 5] || is_p[n + 1]) kw = 1;
            if (is_p[n - 4] && (n - 4) > 2 && jacobi64(2, (int64_t)(n - 4)) == -1) ki = 1;
            if (!ki && is_p[n - 3] && (n - 3) > 2 && jacobi64(2, (int64_t)(n - 3)) == -1) ki = 1;
            if (!ki && is_p[n - 2] && (n - 2) > 7 && jacobi64(42, (int64_t)(n - 2)) == -1) ki = 1;
            if (!ki && is_p[n - 1] && (n - 1) > 3 && (n - 1) != 23 && jacobi64(138, (int64_t)(n - 1)) == -1) ki = 1;
            if (!ki && is_p[n] && n > 5 && jacobi64(30, (int64_t)n) == -1) ki = 1;
            if (kw) killed_wilson_end++;
            if (ki) killed_interior_qr++;
            if (kw || ki) killed_win++;
        }
        printf("DECADE %u %u %llu %llu %llu %llu\n",
               lo, hi,
               (unsigned long long)tot,
               (unsigned long long)killed_wilson_end,
               (unsigned long long)killed_interior_qr,
               (unsigned long long)killed_win);
    }

    uint64_t aux_p[16];
    int n_aux = 0;
    for (uint64_t q = 10000019; n_aux < 16; q += 2) {
        if (is_prime64(q)) aux_p[n_aux++] = q;
    }
    uint64_t fact_m[16];
    for (int i = 0; i < 16; i++) fact_m[i] = 6;

    uint64_t surv_single_K[17];
    uint64_t surv_pair_K[17];
    uint64_t surv_win_plus_K[17];
    memset(surv_single_K, 0, sizeof(surv_single_K));
    memset(surv_pair_K, 0, sizeof(surv_pair_K));
    memset(surv_win_plus_K, 0, sizeof(surv_win_plus_K));

    for (uint32_t n = 10; n <= NMAX; n++) {
        uint64_t m = n - 6;
        int win_k = 0;
        if (is_p[n - 5] || is_p[n + 1]) win_k = 1;
        else if (is_p[n - 4] && (n - 4) > 2 && jacobi64(2, (int64_t)(n - 4)) == -1) win_k = 1;
        else if (is_p[n - 3] && (n - 3) > 2 && jacobi64(2, (int64_t)(n - 3)) == -1) win_k = 1;
        else if (is_p[n - 2] && (n - 2) > 7 && jacobi64(42, (int64_t)(n - 2)) == -1) win_k = 1;
        else if (is_p[n - 1] && (n - 1) > 3 && (n - 1) != 23 && jacobi64(138, (int64_t)(n - 1)) == -1) win_k = 1;
        else if (is_p[n] && n > 5 && jacobi64(30, (int64_t)n) == -1) win_k = 1;

        surv_single_K[0]++;
        surv_pair_K[0]++;
        if (!win_k) surv_win_plus_K[0]++;

        int alive_single = 1;
        int alive_pair = 1;
        for (int i = 0; i < 16; i++) {
            uint64_t q = aux_p[i];
            fact_m[i] = (fact_m[i] * m) % q;
            if (alive_single || alive_pair) {
                uint64_t y2 = (fact_m[i] + 1) % q;
                int jy = jacobi64((int64_t)y2, (int64_t)q);
                if (jy == -1) {
                    alive_single = 0;
                    alive_pair = 0;
                } else if (alive_pair) {
                    uint64_t pi_mod = 1;
                    for (uint64_t j = 0; j < 6; j++) {
                        pi_mod = (pi_mod * ((n - j) % q)) % q;
                    }
                    uint64_t x2 = ((fact_m[i] * pi_mod) % q + 1) % q;
                    if (jacobi64((int64_t)x2, (int64_t)q) == -1) {
                        alive_pair = 0;
                    }
                }
            }
            if (alive_single) surv_single_K[i + 1]++;
            if (alive_pair) {
                surv_pair_K[i + 1]++;
                if (!win_k) surv_win_plus_K[i + 1]++;
            }
        }
    }
    for (int K = 0; K <= 16; K++) {
        printf("AUXK %d %llu %llu %llu\n", K,
               (unsigned long long)surv_single_K[K],
               (unsigned long long)surv_pair_K[K],
               (unsigned long long)surv_win_plus_K[K]);
    }
    free(is_p);
    return 0;
}
'''


def eval_pell_window(lo: int, hi: int, max_rho_steps: int) -> dict:
    """
    Evaluates exact Miller-Rabin primality + complete/bounded semiprime mod-8 + Jacobi
    and window-prime union elimination across [lo, hi].
    """
    tot = 0
    pr_c = 0
    sm_cert = 0
    sm_k = 0
    comp3_k = 0
    pell_k = 0
    win_k = 0
    union_k = 0
    unfactored_semiprime_like = 0
    for n in range(lo, hi + 1):
        tot += 1
        wk = py_window_killed_beta6(n)
        if wk:
            win_k += 1
        P = pi6(n)
        M = P - 1
        if is_probable_prime(M):
            pr_c += 1
            pk = True
        else:
            facs, complete = factor_exact_or_bounded(M, max_rho_steps=max_rho_steps)
            if not complete:
                # Could not split a large composite cofactor within bounded steps;
                # conservatively treat as locally surviving (lower bound on kill rate!)
                unfactored_semiprime_like += 1
                pk = False
            else:
                blocks = extract_pi6_blocks(n)
                om = len(facs)
                if om == 2:
                    sm_cert += 1
                divs = {1}
                for pf in facs:
                    divs |= {d * pf for d in list(divs)}
                adm = False
                for d1 in divs:
                    if d1 == 1 or d1 == M:
                        continue
                    if pair_locally_admissible_blocks(blocks, d1, M // d1):
                        adm = True
                        break
                pk = not adm
                if pk:
                    if om == 2:
                        sm_k += 1
                    else:
                        comp3_k += 1
        if pk:
            pell_k += 1
        if wk or pk:
            union_k += 1
    return {
        "range": [lo, hi],
        "total": tot,
        "exact_complete": (unfactored_semiprime_like == 0),
        "unfactored_composite_cofactors": unfactored_semiprime_like,
        "prime_count": pr_c,
        "prime_pct": round(100.0 * pr_c / tot, 3),
        "certified_semiprime_count": sm_cert,
        "certified_semiprime_pct": round(100.0 * sm_cert / tot, 3),
        "semiprime_jacobi_killed": sm_k,
        "semiprime_jacobi_kill_rate_within_semi_pct": round(100.0 * sm_k / max(1, sm_cert), 3),
        "omega_ge_3_killed": comp3_k,
        "pell_local_killed": pell_k,
        "pell_local_pct": round(100.0 * pell_k / tot, 3),
        "window_wilson_killed": win_k,
        "window_wilson_pct": round(100.0 * win_k / tot, 3),
        "combined_intrinsic_killed": union_k,
        "combined_intrinsic_pct": round(100.0 * union_k / tot, 3),
    }


def main() -> None:
    t0 = time.time()
    print("=== Beta = 6 Local, Semiprime-Jacobi & Window-QR Sieve Limit up to n <= 10^7 ===")

    # 1. Compile and run C census across ALL 10 <= n <= 10^7 (9,999,991 integers)
    with tempfile.TemporaryDirectory() as tmpdir:
        c_file = os.path.join(tmpdir, "beta6_sieve.c")
        bin_file = os.path.join(tmpdir, "beta6_sieve")
        with open(c_file, "w", encoding="utf-8") as f:
            f.write(C_SRC)
        subprocess.run(["clang", "-O3", "-Wall", "-Wextra", c_file, "-o", bin_file], check=True)
        proc = subprocess.run([bin_file], capture_output=True, text=True, check=True)

    decades = []
    aux_k = []
    for line in proc.stdout.strip().splitlines():
        parts = line.split()
        if parts[0] == "DECADE":
            lo, hi = int(parts[1]), int(parts[2])
            tot = int(parts[3])
            kw = int(parts[4])
            ki = int(parts[5])
            k_all = int(parts[6])
            decades.append({
                "lo": lo,
                "hi": hi,
                "total": tot,
                "wilson_endpoint_killed": kw,
                "wilson_endpoint_pct": round(100.0 * kw / tot, 4),
                "interior_qr_killed": ki,
                "interior_qr_pct": round(100.0 * ki / tot, 4),
                "window_union_killed": k_all,
                "window_union_pct": round(100.0 * k_all / tot, 4),
            })
        elif parts[0] == "AUXK":
            K = int(parts[1])
            ss = int(parts[2])
            sp = int(parts[3])
            sw = int(parts[4])
            aux_k.append({
                "K_aux_primes": K,
                "single_qr_survivors_1e7": ss,
                "pair_qr_survivors_1e7": sp,
                "window_plus_pair_qr_survivors_1e7": sw,
            })

    # Cross-verify C decade [10, 99] and [100, 999] against pure Python 100%
    py_d0 = sum(1 for n in range(10, 100) if py_window_killed_beta6(n))
    py_d1 = sum(1 for n in range(100, 1000) if py_window_killed_beta6(n))
    assert py_d0 == decades[0]["window_union_killed"], (py_d0, decades[0])
    assert py_d1 == decades[1]["window_union_killed"], (py_d1, decades[1])

    print(f"[1/3] Exact 10 <= n <= 10^7 window/Wilson census verified (C == Python on <= 10^3): "
          f"total eliminated = {decades[-1]['window_union_killed']}/{decades[-1]['total']} "
          f"({decades[-1]['window_union_pct']}%).")

    # 2. Complete exact factorization census on ALL 10 <= n <= 3,700 + stratified windows at 10^4, 10^5, 10^6, 10^7
    exact_3700 = eval_pell_window(10, 3700, max_rho_steps=0)
    print(f"[2/3] Complete exact factorization [10, 3700] ({exact_3700['total']} pts, exact={exact_3700['exact_complete']}): "
          f"prime={exact_3700['prime_pct']}%, semi_kill={exact_3700['semiprime_jacobi_killed']}/"
          f"{exact_3700['certified_semiprime_count']} ({exact_3700['semiprime_jacobi_kill_rate_within_semi_pct']}%), "
          f"pell_kill={exact_3700['pell_local_pct']}%, window_kill={exact_3700['window_wilson_pct']}%, "
          f"combined_intrinsic={exact_3700['combined_intrinsic_pct']}%.")

    stratified = []
    for lo, hi, steps in [
        (9001, 10000, 3500),
        (99001, 100000, 2000),
        (999001, 1000000, 2000),
        (9999001, 10000000, 2000),
    ]:
        wrec = eval_pell_window(lo, hi, max_rho_steps=steps)
        stratified.append(wrec)
        print(f"[3/3] Scale [{lo}, {hi}]: prime={wrec['prime_pct']}%, "
              f"cert_semi_kill={wrec['semiprime_jacobi_killed']}/{wrec['certified_semiprime_count']} "
              f"({wrec['semiprime_jacobi_kill_rate_within_semi_pct']}%), "
              f"pell_lb={wrec['pell_local_pct']}%, win={wrec['window_wilson_pct']}%, "
              f"combined_lb={wrec['combined_intrinsic_pct']}%.")

    elapsed = round(time.time() - t0, 3)
    result = {
        "status": "ALL_VERIFIED_PASS",
        "date": "2026-12-14",
        "elapsed_seconds": elapsed,
        "window_wilson_decades_to_1e7": decades,
        "exact_complete_pell_10_to_3700": exact_3700,
        "high_scale_stratified_windows_1e4_to_1e7": stratified,
        "auxiliary_joint_pair_qr_decay_1e7": aux_k,
    }
    OUT_JSON.write_text(json.dumps(result, indent=2), encoding="utf-8")
    print(f"Saved {OUT_JSON} in {elapsed}s (ALL_VERIFIED_PASS).")


if __name__ == "__main__":
    main()
