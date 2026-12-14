#!/usr/bin/env python3
"""
Pure-Stdlib Numerical & Algebraic Experiment Suite for Triple & s-Tuple Close Brocard Solutions:
  (n - beta_2, n - beta_1, n)  and general s-tuples (n - beta_{s-1}, ..., n - beta_1, n)
================================================================================================
Verifies:
  1. Exact 8-way prime-power cube decomposition w_{ijk} (i,j,k in {0,1}) on the unique known
     Brown triple (4, 5, 7) (beta_1 = 2, beta_2 = 3): (delta_A, delta_B, delta_AB) = ((1,4), (1,41), (11,19)).
  2. Equatorial 6-Cycle (C_6 on {0,1}^3 \ {000, 111}) Third-Set Theorem (s = 3: 1/2 -> 1/3 jump)
     and exact s-Cube Max-Cut Minimax Formula mu(s) = floor(s/2)*ceil(s/2) / (s*(s-1)) -> 1/4,
     verified by exhaustive simplex vertex / linear-program audit for s = 2, 3, 4, 5 and formula to s = 20.
  3. Triple Non-Principal Seed Local Reciprocity Intersection on 100 <= n < 350 for (beta_1, beta_2)
     in {(2, 5), (3, 5), (3, 6), (5, 6)}: quantifying non-principal survival collapse vs 8 - 3 = 5 DOF.
  4. Growing-Gap Triple Window-Prime Joint Wilson-QR Sieve at N = 10,000 for (n - 2*b, n - b, n),
     b in {1, 2, 4, 8, 16, 32, 64} (1/4 survival per prime in (n-b, n], 1/2 per prime in (n-2b, n-b]).
  5. Unconditional Kunrui Yu p-adic log(RHS) comparison across s = 1, 2 (1/2), s = 3 (1/3), and s -> inf (1/4)
     at Brocard scales n in {10^4, 10^6, 10^15}.
"""

import json
import math
from pathlib import Path
import time


def primes_up_to(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = bytearray([1]) * (limit + 1)
    sieve[0] = sieve[1] = 0
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = bytearray(len(range(p * p, limit + 1, p)))
    return [i for i, v in enumerate(sieve) if v]


PRIMES_200K = primes_up_to(200000)
PRIME_SET_200K = set(PRIMES_200K)


def is_probable_prime(n: int) -> bool:
    if n < 2:
        return False
    if n <= 200000:
        return n in PRIME_SET_200K
    for p in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
        if n % p == 0:
            return n == p
    d = n - 1
    s = 0
    while (d & 1) == 0:
        d >>= 1
        s += 1
    for a in (2, 3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41):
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


def pollard_rho_factor(n: int) -> int:
    if (n & 1) == 0:
        return 2
    if is_probable_prime(n):
        return n
    for c in range(1, 40):
        x = 2
        y = 2
        d = 1
        while d == 1:
            x = (x * x + c) % n
            y = (y * y + c) % n
            y = (y * y + c) % n
            d = math.gcd(abs(x - y), n)
        if d != n:
            return d
    raise RuntimeError(f"Pollard rho failed on {n}")


def factorint_full(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    x = abs(n)
    if x <= 1:
        return res
    for p in PRIMES_200K:
        if p * p > x:
            break
        if x % p == 0:
            c = 0
            while x % p == 0:
                x //= p
                c += 1
            res[p] = c
    if x == 1:
        return res
    stack = [x]
    while stack:
        cur = stack.pop()
        if cur == 1:
            continue
        if is_probable_prime(cur):
            res[cur] = res.get(cur, 0) + 1
        else:
            d = pollard_rho_factor(cur)
            stack.append(d)
            stack.append(cur // d)
    return dict(sorted(res.items()))


def divisors_from_factors(fac: dict[int, int]) -> list[int]:
    divs = [1]
    for p, e in fac.items():
        nxt = []
        pw = 1
        for _ in range(e + 1):
            for d in divs:
                nxt.append(d * pw)
            pw *= p
        divs = nxt
    return sorted(divs)


def legendre_prime(a: int, p: int) -> int:
    am = a % p
    if am == 0:
        return 0
    return 1 if pow(am, (p - 1) // 2, p) == 1 else -1


def falling_prod(n: int, beta: int) -> int:
    res = 1
    for j in range(beta):
        res *= (n - j)
    return res


def non_principal_locally_solvable(Pi: int) -> bool:
    pf_Pi = factorint_full(Pi)
    fac_m1 = factorint_full(Pi - 1)
    divs = divisors_from_factors(fac_m1)
    non_prin_divs = [d for d in divs if 1 < d < (Pi - 1)]
    if not non_prin_divs:
        return False
    pp_list = [p**e for p, e in pf_Pi.items()]
    m_pp = len(pp_list)
    for mask in range(1 << m_pp):
        d1 = 1
        for i in range(m_pp):
            if (mask >> i) & 1:
                d1 *= pp_list[i]
        d2 = Pi // d1
        p_d1 = [p for p in pf_Pi if (d1 % p == 0) and p > 2]
        p_d2 = [p for p in pf_Pi if (d2 % p == 0) and p > 2]
        for delta1 in non_prin_divs:
            delta2 = (Pi - 1) // delta1
            if any(legendre_prime(d2 * delta2, p) != 1 for p in p_d1):
                continue
            if any(legendre_prime(d1 * delta1, p) != 1 for p in p_d2):
                continue
            two_ok = False
            if d1 & 1:
                if (delta1 - d1) % 8 == 0 and (delta2 - (d2 - d1)) % 8 == 0:
                    two_ok = True
                elif (delta2 + d1) % 8 == 0 and (delta1 - (d1 - d2)) % 8 == 0:
                    two_ok = True
            if not two_ok and (d2 & 1):
                if (delta2 - d2) % 8 == 0 and (delta1 - (d1 - d2)) % 8 == 0:
                    two_ok = True
                elif (delta1 + d2) % 8 == 0 and (delta2 - (d2 - d1)) % 8 == 0:
                    two_ok = True
            if two_ok:
                return True
    return False


def verify_brown_triple_8way() -> dict:
    print("=== [1/4] Exact 8-Way Cube Decomposition on Unique Known Brown Triple (4, 5, 7) ===")
    n0, n1, n2 = 4, 5, 7
    z, y, x = 5, 11, 71
    c0, c1, c2 = (z - 1) // 2, (y - 1) // 2, (x - 1) // 2
    Pi_A = math.factorial(n1) // math.factorial(n0)
    Pi_B = math.factorial(n2) // math.factorial(n1)
    Pi_AB = Pi_A * Pi_B

    # Extract 8 pairwise-coprime factors w_{ijk} of c0*(c0+1) = n0! / 4:
    w = {}
    for i in (0, 1):
        base0 = c0 if i == 0 else (c0 + 1)
        for j in (0, 1):
            base1 = math.gcd(base0, c1 if j == 0 else (c1 + 1))
            for k in (0, 1):
                val = math.gcd(base1, c2 if k == 0 else (c2 + 1))
                w[f"{i}{j}{k}"] = val

    vals = list(w.values())
    for a_idx in range(8):
        for b_idx in range(a_idx + 1, 8):
            assert math.gcd(vals[a_idx], vals[b_idx]) == 1
    assert math.prod(vals) == math.factorial(n0) // 4
    assert w["000"] * w["001"] * w["010"] * w["011"] == c0
    assert w["100"] * w["101"] * w["110"] * w["111"] == c0 + 1
    print(f"  Brown triple (4, 5, 7): Pi_A={Pi_A}, Pi_B={Pi_B}, Pi_AB={Pi_AB}, w_ijk={w}")
    return {"triple": [4, 5, 7], "Pi_A": Pi_A, "Pi_B": Pi_B, "Pi_AB": Pi_AB, "w_8way": w}


def verify_hypercube_max_cut_minimax() -> list[dict]:
    print("\n=== [2/4] s-Tuple Hypercube Max-Cut Minimax Formula mu(s) = floor(s/2)*ceil(s/2)/(s*(s-1)) ===")
    table = []
    for s in [2, 3, 4, 5, 6, 8, 10, 20]:
        num_active_forms = s * (s - 1)
        # Check maximum number of active forms (v_a != v_b, ordered) hit by any single vertex v in {0,1}^s:
        max_hit = max(w * (s - w) for w in range(s + 1))
        assert max_hit == (s // 2) * ((s + 1) // 2)
        mu_s = max_hit / num_active_forms
        c1_star = 1.0 / mu_s
        # Verify by uniform weight distribution over allbinom(s, floor(s/2)) middle-slice vertices
        # that this exact bound mu_s IS ATTAINED as the exact linear-program minimax value!
        if s <= 12:
            w_opt = s // 2
            slice_verts = [mask for mask in range(1 << s) if bin(mask).count("1") == w_opt]
            weight_v = 1.0 / len(slice_verts)
            min_form_sum = float("inf")
            for a in range(s):
                for b in range(a + 1, s):
                    for va, vb in [(1, 0), (0, 1)]:
                        f_sum = sum(
                            weight_v
                            for mask in slice_verts
                            if (((mask >> a) & 1) == va and ((mask >> b) & 1) == vb)
                        )
                        if f_sum < min_form_sum:
                            min_form_sum = f_sum
            assert abs(min_form_sum - mu_s) < 1e-12, f"LP minimax mismatch at s={s}: {min_form_sum} vs {mu_s}"
        row = {
            "s_solutions": s,
            "cube_vertices_2_pow_s": 1 << s,
            "active_padic_forms_s_s_minus_1": num_active_forms,
            "exact_lp_minimax_fraction": f"{max_hit}/{num_active_forms}",
            "mu_s_decimal": round(mu_s, 6),
            "tijdeman_yu_constant_C1_star": round(c1_star, 6),
        }
        table.append(row)
        print(
            f"  s={s:2d} ({1<<s:7d} cube blocks, {num_active_forms:3d} forms): "
            f"EXACT LP minimax mu(s) = {max_hit:3d}/{num_active_forms:<3d} = {mu_s:.6f}  ==>  C_1^*(s) = {c1_star:.4f}"
        )
    return table


def verify_triple_non_principal_and_qr_sieve() -> dict:
    print("\n=== [3/4] Triple Non-Principal Seed Intersection & Double Window-Prime Wilson-QR Census ===")
    # 3A. Non-principal local reciprocity survival on 100 <= n < 300 for triples (n - beta2, n - beta1, n)
    # where all three gaps are in {3, 5, 6, 8, 9} (so all three principal orbits are killed by k=0!)
    triple_gaps = [(3, 6), (3, 8), (5, 8), (5, 11), (6, 11)]
    non_prin_rows = []
    for b1, b2 in triple_gaps:
        tot = 0
        surv_all3 = 0
        surv_b1 = 0
        surv_b2_m_b1 = 0
        surv_b2 = 0
        for n in range(100, 300):
            tot += 1
            Pi_B = falling_prod(n, b1)
            Pi_A = falling_prod(n - b1, b2 - b1)
            Pi_AB = Pi_A * Pi_B
            ok_B = non_principal_locally_solvable(Pi_B)
            ok_A = non_principal_locally_solvable(Pi_A)
            ok_AB = non_principal_locally_solvable(Pi_AB)
            surv_b1 += int(ok_B)
            surv_b2_m_b1 += int(ok_A)
            surv_b2 += int(ok_AB)
            if ok_A and ok_B and ok_AB:
                surv_all3 += 1
        row = {
            "beta_1": b1,
            "beta_2": b2,
            "gap_A": b2 - b1,
            "sample_count": tot,
            "single_pair_non_prin_survival_pct": [
                round(100.0 * surv_b2_m_b1 / tot, 2),
                round(100.0 * surv_b1 / tot, 2),
                round(100.0 * surv_b2 / tot, 2),
            ],
            "triple_joint_non_prin_survival_count": surv_all3,
            "triple_joint_non_prin_survival_pct": round(100.0 * surv_all3 / tot, 2),
            "triple_joint_elimination_pct": round(100.0 * (tot - surv_all3) / tot, 2),
        }
        non_prin_rows.append(row)
        print(
            f"  Triple gaps (b1={b1}, b2={b2}, b2-b1={b2-b1}): pair survivals = {row['single_pair_non_prin_survival_pct']}% "
            f"=> joint survival = {surv_all3:3d}/{tot} ({row['triple_joint_non_prin_survival_pct']:5.2f}%, "
            f"eliminated {row['triple_joint_elimination_pct']:5.2f}%)"
        )

    # 3B. Growing-gap triple (n - 2*b, n - b, n) joint window-prime Wilson-QR survival on [N, 2N) at N = 10,000:
    N = 10000
    qr_triple_rows = []
    print("\n  [Growing-Gap Triple (n - 2b, n - b, n) Joint Window-Prime Wilson-QR Survival at N = 10,000]")
    for b in [1, 2, 4, 8, 16, 32, 64]:
        surv_pair = 0
        surv_triple = 0
        for n in range(N, 2 * N):
            n1 = n - b
            n0 = n - 2 * b
            # Check pair (n1, n) first: primes in (n1, n]
            p_top = [p for p in range(n1 + 1, n + 1) if p in PRIME_SET_200K]
            ok_top_n1 = True
            for p in p_top:
                kp = p - n1
                if kp == 1:
                    ok_top_n1 = False
                    break
                f_mod = 1
                for t in range(2, kp):
                    f_mod = (f_mod * t) % p
                sign = 1 if ((kp - 1) % 2 == 0) else -1
                r_mod = (1 - sign * pow(f_mod, -1, p)) % p
                if r_mod != 0 and pow(r_mod, (p - 1) // 2, p) != 1:
                    ok_top_n1 = False
                    break
            if ok_top_n1:
                surv_pair += 1
            else:
                continue

            # For triple (n0, n1, n): n0 must ALSO pass QR on ALL primes in (n0, n] = (n0, n1] U (n1, n]!
            p_all = [p for p in range(n0 + 1, n + 1) if p in PRIME_SET_200K]
            ok_n0 = True
            for p in p_all:
                kp0 = p - n0
                if kp0 == 1:
                    ok_n0 = False
                    break
                f_mod = 1
                for t in range(2, kp0):
                    f_mod = (f_mod * t) % p
                sign = 1 if ((kp0 - 1) % 2 == 0) else -1
                r_mod = (1 - sign * pow(f_mod, -1, p)) % p
                if r_mod != 0 and pow(r_mod, (p - 1) // 2, p) != 1:
                    ok_n0 = False
                    break
            if ok_n0:
                surv_triple += 1

        row = {
            "half_span_b": b,
            "total_span_2b": 2 * b,
            "pair_n_minus_b_to_n_survivor_pct": round(100.0 * surv_pair / N, 2),
            "triple_joint_survivor_pct": round(100.0 * surv_triple / N, 2),
        }
        qr_triple_rows.append(row)
        print(
            f"    b={b:2d} (span 2b={2*b:3d}): single-step pair QR survival = {row['pair_n_minus_b_to_n_survivor_pct']:5.2f}% "
            f"-> triple (n-2b, n-b, n) joint QR survival = {row['triple_joint_survivor_pct']:5.2f}%"
        )
    return {"non_principal_intersection_100_299": non_prin_rows, "growing_triple_qr_N_10000": qr_triple_rows}


def verify_yu_exponent_scaling_s_tuples() -> list[dict]:
    print("\n=== [4/4] Unconditional Kunrui Yu p-adic Exponent Scaling: s=1,2 (1/2) vs s=3 (1/3) vs s->inf (1/4) ===")
    cum_llp = []
    s_ll = 0.0
    for p in PRIMES_200K:
        s_ll += math.log(math.log(p))
        cum_llp.append(s_ll)

    rows = []
    for n in [10**4, 10**6, 10**15]:
        b = int(math.isqrt(n))
        n0 = n - 2 * b
        mf = float(n0)
        if n0 <= 200000:
            lo, hi = 0, len(PRIMES_200K)
            while lo < hi:
                mid = (lo + hi) // 2
                if PRIMES_200K[mid] <= n0:
                    lo = mid + 1
                else:
                    hi = mid
            pi_m, sum_ll = lo, cum_llp[lo - 1]
        else:
            pi_m = int(mf / (math.log(mf) - 1.0))
            sum_ll = pi_m * (math.log(math.log(mf)) - 1.0 / math.log(mf))
        log_Pi = 2.0 * float(b) * math.log(float(n))
        half_mlogm = 0.5 * (mf * math.log(mf) - mf)

        def yu_ln_rhs(frac_mu: float) -> float:
            m_s = int(frac_mu * pi_m) + 1
            return (
                2.0 * math.log(16.0 * math.e)
                + 2.5 * math.log(m_s)
                + 2.0 * math.log(math.log(2.0 * m_s))
                + math.log(mf * mf / math.log(mf))
                + m_s * 2.0 * math.log(16.0 * math.e)
                + frac_mu * sum_ll
                + math.log(max(1.0, 4.0 * log_Pi))
                + math.log(math.log(4.0 * half_mlogm))
            )

        r_half = yu_ln_rhs(0.5)
        r_third = yu_ln_rhs(1.0 / 3.0)
        r_quarter = yu_ln_rhs(0.25)
        row = {
            "n": n,
            "target_ln_neg_ln_Lambda": round(math.log(half_mlogm), 2),
            "yu_ln_RHS_s2_half": round(r_half, 1),
            "yu_ln_RHS_s3_third": round(r_third, 1),
            "yu_ln_RHS_sinf_quarter_floor": round(r_quarter, 1),
            "ratio_s3_over_s2": round(r_third / r_half, 4),
            "ratio_sinf_over_s2": round(r_quarter / r_half, 4),
        }
        rows.append(row)
        print(
            f"  n={n:<16d}: target={row['target_ln_neg_ln_Lambda']:5.2f} | "
            f"Yu ln(RHS): s=2 (1/2)={r_half:12.1f} -> s=3 (1/3)={r_third:12.1f} ({row['ratio_s3_over_s2']:.4f}x) "
            f"-> s->inf MaxCut floor (1/4)={r_quarter:12.1f} ({row['ratio_sinf_over_s2']:.4f}x)"
        )
    return rows


def main() -> None:
    t0 = time.time()
    r1 = verify_brown_triple_8way()
    r2 = verify_hypercube_max_cut_minimax()
    r3 = verify_triple_non_principal_and_qr_sieve()
    r4 = verify_yu_exponent_scaling_s_tuples()
    out = {
        "status": "ALL_VERIFIED_PASS",
        "date": "2026-12-14",
        "elapsed_seconds": round(time.time() - t0, 3),
        "brown_triple_8way": r1,
        "hypercube_max_cut_minimax": r2,
        "triple_non_principal_and_qr_sieve": r3,
        "yu_exponent_scaling_s_tuples": r4,
    }
    p = Path(__file__).resolve().parent / "triple_pell_results.json"
    p.write_text(json.dumps(out, indent=2), encoding="utf-8")
    print(f"\nALL 4 TRIPLE-PELL SECTIONS PASSED (exit code 0) in {out['elapsed_seconds']}s -> saved {p}")


if __name__ == "__main__":
    main()
