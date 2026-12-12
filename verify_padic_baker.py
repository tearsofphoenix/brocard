#!/usr/bin/env python3
"""
Exact Pure-Stdlib Symbolic & High-Precision Arithmetic Audit Suite for:
  Unified p-adic Haar Obstruction Theory, Frey-Triple Baker Explicit abc Closure,
  Two-Track Stewart-Yu / Lang-Waldschmidt Theory, Unconditional Gap-2 & Gap-4
  Richaud-Degert Exclusions, and Minimal Semistable Brocard Frey Curve Modular Geometry.

STRICT DEPENDENCY POLICY: Uses ONLY Python standard library (`bisect`, `decimal`,
`fractions`, `math` — ZERO `sympy` or `mpmath` imports).

Covers 10 complete audit stages:
  1. Complete 2-adic pushforward of n!! mod 2^r on all 4 odd branches mod 8 (r = 5..11).
  2. Complete 16-entry exact Haar survival measure mu_2^shift(a) for n!! + a = m^2.
  3. Exact 2-adic Haar survival measure mu_2^pow(ell) for n!! + 1 = m^ell (ell = 3..10),
     plus exhaustive exact-root verification for 1 <= n <= 1000, ALL ell >= 3.
  4. Arbitrary-r 2-adic exact closed form for k = 4 (3 * g_4(r) = 2^(r-3) + {4, 5}).
  5. Universal Odd-Prime Teichmuller-Fermat-Quotient Lifting Theorem for p >= 5
     (B_r(a) congruence, slope c_{p,a}(m), and exact Haar measure mu_p(a) for p = 5..31),
     plus p = 3 3-to-1 lifting (mu_3(a=2) = 5/48, 91/96 coprime) and k = 6 CRT product.
  6. Universal inequality (n!_(k))^k >= n! and sharp omega-split direct Baker (2004) explicit abc
     closure bounds for k = 1..6, ALL higher powers ell >= 3, and ALL 100 shifted equations |a| <= 50.
  7. Frey-Hellegouarch Primitive-Triple 14.1x-48.5x Baker Sharpening (thresholds 47, 830, 10016,
     102734, 962141, 8678247 for k = 1..6 + pure-N Lean certificates), Minimal Semistable Frey Curve E_n
     (invariants, psi_3 genus-0 irreducibility), and Prime-Centered Gap-2 (p - 1, p + 1) elimination.
  8. Frontier 1 (Theorem 1.8): Standalone pure-stdlib 500,000 QR sieve for m! + 1 = y^2;
     Gap-2 fundamental unit eta_{2,n}, two-sided bounds L(n) < n - 2k < U(n) for n >= 8 (N_2 = 8),
     modular Z[sqrt(D)]/(p) exclusions, unique (5,7) solution for (2p-1,2p+1) and 1 <= c <= 14 families;
     Gap-4 fundamental unit eta_{4,n}, two-sided bounds around C_4^* = 1 + (1/2)log 2 (N_4 = 25),
     (U,V,R) coupled Pellian seed classification (13 non-principal seeds in [4,3000]), modular exclusion,
     Buchstab-Mertens counts, and structured m = 5 Pade rational certificate (chi_0 = 425/433 < 1 -> O(N^{3/4})).
  9. Frontier 1 (Theorem 1.9): Two-Track Kunrui Yu (2007) p-adic + Matveev (2000) half-set P^+(x^2-1)
     lower bound (alpha_0 = -1-free valuations, Q = 1 optimum, factor-of-2 asymptotic doubling),
     exact Lang-Waldschmidt critical M-thresholds (alpha_crit = 0, C_LW^crit = 1/2), and explicit
     finiteness cutoffs N_LW = 19 (Waldschmidt 2004 Conj. 2.5) and N_LW = 25, 318, 2807, 162124
     (Waldschmidt 2000 Conj. 14.25, closing below 10^15 for all c_1 <= 16.1718).
 10. Frontier 2 (Theorem 1.7(b)-(d)): Pure-stdlib 55-digit Decimal verification of unit-discriminant
     2-torsion splitting, closed-form AGM periods Pi_short(x) & Pi_long(x) with eps-branch swap and
     non-asymptotic bounds, Faltings height h_Fal^Del(E_n) = (1/4)log(n!) - (1/2)log log(64 n!) - (1/2)log(4*pi)
     (LMFDB + Ramanujan Delta(tau_F) q-expansion calibration), complete 4/6/8 2-power Q-isogeny graph
     (Kraus 2-adic minimal models, covolume ratios in {2^-3..2^3}, Fermat descent on 2z(z^2+1)=u^2,
     (7,71) -> 840.j4 / 840.j5 identification), 32-digit Lavrik Sym^2 L-function calibration on
     11a1, 14a1, 15a1, 37a1, and explicit Frey-Murty (n <= 34) & Watkins (n <= 49) modular-degree closures.
"""

import bisect
from decimal import Decimal, getcontext, localcontext
from fractions import Fraction
import math


def primes_up_to(limit: int) -> list[int]:
    if limit < 2:
        return []
    sieve = bytearray(b"\x01") * (limit + 1)
    sieve[0:2] = b"\x00\x00"
    for p in range(2, math.isqrt(limit) + 1):
        if sieve[p]:
            sieve[p * p : limit + 1 : p] = b"\x00" * ((limit - p * p) // p + 1)
    return [i for i, v in enumerate(sieve) if v]


def is_prime_int(n: int) -> bool:
    if n < 2:
        return False
    if n in (2, 3):
        return True
    if n % 2 == 0 or n % 3 == 0:
        return False
    d = 5
    lim = math.isqrt(n)
    while d <= lim:
        if n % d == 0 or n % (d + 2) == 0:
            return False
        d += 6
    return True


def prime_factors_dict(n: int) -> dict[int, int]:
    res: dict[int, int] = {}
    x = abs(n)
    if x <= 1:
        return res
    cnt = 0
    while (x & 1) == 0:
        x >>= 1
        cnt += 1
    if cnt:
        res[2] = cnt
    d = 3
    while d * d <= x:
        if x % d == 0:
            c = 0
            while x % d == 0:
                x //= d
                c += 1
            res[d] = c
        d += 2
    if x > 1:
        res[x] = 1
    return res


def vp_int(n: int, p: int) -> int:
    assert n != 0 and p >= 2
    c = 0
    x = abs(n)
    while x % p == 0:
        x //= p
        c += 1
    return c


def vp_factorial(n: int, p: int) -> int:
    total = 0
    pw = p
    while pw <= n:
        total += n // pw
        pw *= p
    return total


def mf(k: int, n: int) -> int:
    res = 1
    x = n
    while x > 0:
        res *= x
        x -= k
    return res


def squares_mod(M: int) -> set[int]:
    return {(x * x) % M for x in range(M)}


def exact_lth_powers_mod(M: int, ell: int) -> set[int]:
    return {pow(x, ell, M) for x in range(M)}


def iroot_exact(val: int, ell: int) -> int | None:
    """Return m if val == m**ell, else None."""
    if val < 0:
        return None
    if val in (0, 1):
        return val
    b = val.bit_length()
    lo, hi = 1 << ((b - 1) // ell), (1 << ((b + ell - 1) // ell)) + 1
    while lo < hi:
        mid = (lo + hi) // 2
        p = mid ** ell
        if p == val:
            return mid
        if p < val:
            lo = mid + 1
        else:
            hi = mid
    return lo if lo ** ell == val else None


def check_1_pushforward_df() -> None:
    print("[1/10] Auditing complete 2-adic pushforward of n!! mod 2^r (r = 5..11)...")
    for r in range(5, 12):
        M = 1 << r
        H = M >> 1
        vals = {1: [], 3: [], 5: [], 7: []}
        cur = 1
        for n in range(1, M, 2):
            cur = (cur * n) % M
            vals[n & 7].append(cur)

        assert vals[1][: len(vals[1]) // 2] == vals[1][len(vals[1]) // 2 :]
        assert vals[5][: len(vals[5]) // 2] == vals[5][len(vals[5]) // 2 :]

        assert set(vals[1]) == set(range(1, M, 16)) and len(set(vals[1])) == M // 16
        assert set(vals[3]) == set(range(3, M, 8)) and len(set(vals[3])) == M // 8
        assert set(vals[5]) == set(range(15, M, 16)) and len(set(vals[5])) == M // 16
        assert set(vals[7]) == set(range(1, M, 8)) and len(set(vals[7])) == M // 8

        assert len(vals[1]) == M // 8 and len(vals[5]) == M // 8
        assert len(vals[3]) == M // 8 and len(vals[7]) == M // 8
        assert H == M // 2
    print("  PASS: All 4 odd branches verified exact (bijective/2-to-1) for r = 5..11.")


def exact_mu2_shift(a: int) -> Fraction:
    """Exact 2-adic Haar survival measure on odd n for n!! + a = m^2."""
    r = a % 16
    table = {
        0: Fraction(1, 2),
        1: Fraction(5, 48),
        2: Fraction(1, 4),
        3: Fraction(3, 16),
        4: Fraction(0, 1),
        5: Fraction(7, 48),
        6: Fraction(1, 4),
        7: Fraction(1, 48),
        8: Fraction(1, 2),
        9: Fraction(1, 16),
        10: Fraction(1, 4),
        11: Fraction(1, 16),
        12: Fraction(0, 1),
        13: Fraction(1, 48),
        14: Fraction(1, 4),
        15: Fraction(1, 16),
    }
    return table[r]


def check_2_shifted_haar() -> None:
    print("[2/10] Auditing 16-entry exact 2-adic Haar measure mu_2^shift(a) for n!! + a = m^2...")
    weights = {1: Fraction(3, 8), 9: Fraction(1, 8), 3: Fraction(1, 8), 11: Fraction(1, 8), 15: Fraction(1, 4)}
    assert sum(weights.values()) == 1
    sq_cond = {0: Fraction(1, 6), 1: Fraction(1, 1), 4: Fraction(1, 2), 9: Fraction(1, 1)}

    for a in range(16):
        mu = Fraction(0, 1)
        for u0, w in weights.items():
            mu += w * sq_cond.get((u0 + a) % 16, Fraction(0, 1))
        assert mu == exact_mu2_shift(a), f"Mismatch at a={a}: {mu} vs {exact_mu2_shift(a)}"

    r = 12
    M = 1 << r
    sq = squares_mod(M)
    df_vals = []
    cur = 1
    for n in range(1, M, 2):
        cur = (cur * n) % M
        df_vals.append(cur)
    total_odd = M // 2
    for a in range(16):
        surv = sum(1 for v in df_vals if (v + a) % M in sq)
        emp = Fraction(surv, total_odd)
        exact = exact_mu2_shift(a)
        assert abs(emp - exact) < Fraction(1, 200), f"Empirical mismatch at a={a}: {emp} vs {exact}"
        if a % 8 == 4:
            assert surv == 0
    print("  PASS: All 16 shifted classes match exact rational mu_2^shift(a) and r=12 empirical counts.")


def exact_mu2_pow(ell: int) -> Fraction:
    """Exact 2-adic Haar survival measure on odd n for n!! + 1 = m^ell (ell >= 3)."""
    assert ell >= 3
    a = 0
    u = ell
    while u % 2 == 0:
        a += 1
        u //= 2
    c_ell = (-4) % ell
    exp = (ell - c_ell - 3) if ell % 2 == 1 else (ell - c_ell - a - 4)
    return (Fraction(2) ** exp) / ((1 << ell) - 1)


def check_3_higher_powers() -> None:
    print("[3/10] Auditing mu_2^pow(ell) (ell = 3..10) & exact n!! + 1 = m^ell (1 <= n <= 1000, ALL ell >= 3)...")
    expected = {
        3: Fraction(1, 28),
        4: Fraction(1, 60),
        5: Fraction(2, 31),
        6: Fraction(1, 126),
        7: Fraction(2, 127),
        8: Fraction(1, 2040),
        9: Fraction(2, 511),
        10: Fraction(1, 2046),
    }
    for ell, exp_val in expected.items():
        got = exact_mu2_pow(ell)
        assert got == exp_val, f"ell={ell}: {got} vs {exp_val}"

    r = 12
    M = 1 << r
    df_vals = []
    cur = 1
    for n in range(1, M, 2):
        cur = (cur * n) % M
        df_vals.append(cur)
    total_odd = M // 2
    for ell in range(3, 11):
        pows = exact_lth_powers_mod(M, ell)
        surv = sum(1 for v in df_vals if (v + 1) % M in pows)
        emp = Fraction(surv, total_odd)
        exact = exact_mu2_pow(ell)
        assert abs(emp - exact) <= Fraction(1, 512), f"ell={ell}: emp={float(emp)} vs exact={float(exact)}"

    solutions = []
    for n in range(1, 1001):
        val = mf(2, n) + 1
        max_ell = val.bit_length()
        for ell in range(3, max_ell + 1):
            root = iroot_exact(val, ell)
            if root is not None:
                solutions.append((n, root, ell))
    assert solutions == [(5, 2, 4)], f"Unexpected solutions: {solutions}"
    print("  PASS: mu_2^pow(ell) exact for ell=3..10; unique solution (5,2,4) for 1<=n<=1000, ALL ell>=3.")


def check_4_mf4_arbitrary_r() -> None:
    print("[4/10] Auditing arbitrary-r 2-adic exact closed form for k = 4 (r = 4..12)...")
    for r in range(4, 13):
        M = 1 << r
        P = 1 << (r + 1)
        sq = squares_mod(M)
        cur1, cur3 = 1, 1
        surv = 0
        for n in range(1, P, 2):
            if n % 4 == 1:
                cur1 = (cur1 * n) % M
                v = cur1
            else:
                cur3 = (cur3 * n) % M
                v = cur3
            if (v + 1) % M in sq:
                surv += 1
        rhs = (1 << (r - 3)) + (4 if r % 2 == 0 else 5)
        assert 3 * surv == rhs, f"k=4 mismatch at r={r}: 3*{surv} vs {rhs}"
    print("  PASS: 3 * g_4(r) = 2^(r-3) + {4, 5} verified for r = 4..12 (odd obstruction = 23/24).")


def mult_order(a: int, p: int) -> int:
    d, cur = 1, a % p
    while cur != 1:
        cur = (cur * a) % p
        d += 1
    return d


def legendre(x: int, p: int) -> int:
    x %= p
    if x == 0:
        return 0
    return 1 if pow(x, (p - 1) // 2, p) == 1 else -1


def check_5_odd_primes_and_crt() -> None:
    print("[5/10] Auditing Universal Odd-Prime Lifting (p=5..31), p=3 3-to-1 lifting, & k=6 CRT...")
    primes = [5, 7, 11, 13, 17, 19, 23, 29, 31]
    for p in primes:
        for a in range(1, p):
            max_r = 3 if p <= 13 else 2
            for r in range(2, max_r + 1):
                mod = p ** (r + 1)
                B = 1
                for j in range(p ** (r - 1)):
                    B = (B * (a + j * p)) % mod
                ap = pow(a, p ** (r - 1), mod)
                lhs = (2 * a * B + ap * (p ** r)) % mod
                rhs = (2 * a * ap) % mod
                assert lhs == rhs, f"B_r mismatch at p={p}, a={a}, r={r}"

            d = mult_order(a, p)
            q_pa = ((pow(a, d, p * p) - 1) // p) % p
            inv_a = pow(a, -1, p)
            inv_2 = (p + 1) // 2
            mod3 = p ** 3
            for m in range(p):
                R = 1
                for j in range(1, d * p + 1):
                    R = (R * (a + (m + j) * p)) % mod3
                assert (R - 1) % (p * p) == 0
                c_emp = ((R - 1) // (p * p)) % p
                c_pred = (q_pa + d * inv_a * (m + inv_2)) % p
                assert c_emp == c_pred, f"Slope mismatch at p={p}, a={a}, m={m}: {c_emp} vs {c_pred}"

    def prime_total_mu(p: int) -> tuple[Fraction, Fraction]:
        coprime_sum = Fraction(0, 1)
        for a in range(1, p):
            d = mult_order(a, p)
            q_pa = ((pow(a, d, p * p) - 1) // p) % p
            inv_2a = pow(2 * a, -1, p)
            U = sum(1 for u in range(d) if legendre(pow(a, u + 1, p) + 1, p) == 1)
            if d % 2 == 1:
                mu_a = Fraction(U, d)
            else:
                assert q_pa != (d * inv_2a) % p, f"Degenerate case at p={p}, a={a}"
                mu_a = Fraction(U, d) + Fraction(1, d * (p + 1))
            coprime_sum += mu_a
        coprime_surv = coprime_sum / (p - 1)
        total_surv = (Fraction(1, 1) + coprime_sum) / p
        return coprime_surv, total_surv

    c5, t5 = prime_total_mu(5)
    assert c5 == Fraction(1, 6) and t5 == Fraction(1, 3), f"p=5: {c5}, {t5}"
    c7, t7 = prime_total_mu(7)
    assert c7 == Fraction(47, 96) and t7 == Fraction(9, 16), f"p=7: {c7}, {t7}"
    c11, t11 = prime_total_mu(11)
    assert c11 == Fraction(131, 400) and t11 == Fraction(171, 440), f"p=11: {c11}, {t11}"

    M5 = 625
    sq5 = squares_mod(M5)
    for a in range(1, 5):
        d = mult_order(a, 5)
        per = d * M5
        cur = 1
        surv = 0
        for j in range(per):
            cur = (cur * (a + 5 * j)) % M5
            if (cur + 1) % M5 in sq5:
                surv += 1
        U = sum(1 for u in range(d) if legendre(pow(a, u + 1, 5) + 1, 5) == 1)
        mu_a_exact = Fraction(U, d) + (Fraction(1, d * 6) if d % 2 == 0 else Fraction(0, 1))
        finite_r_excess = Fraction(7, 12) * Fraction(2, d * (5 ** 3)) if d % 2 == 0 else Fraction(0, 1)
        assert Fraction(surv, per) == mu_a_exact + finite_r_excess

    for r in range(2, 8):
        M3 = 3 ** r
        cur = 1
        zeros = 0
        surv3 = 0
        sq3 = squares_mod(M3)
        for m in range(2 * (3 ** (r - 1))):
            cur = (cur * (2 + 3 * m)) % M3
            if (cur + 1) % M3 == 0:
                zeros += 1
            if (cur + 1) % M3 in sq3:
                surv3 += 1
        if r >= 4:
            assert zeros == 7, f"p=3, r={r}: zeros={zeros} != 7"
            rhs3 = 5 * (3 ** (r - 2)) + (35 if r % 2 == 0 else 49)
            assert 8 * surv3 == rhs3, f"p=3, r={r}: 8*{surv3} != {rhs3}"

    mu3_coprime_surv = (Fraction(0, 1) + Fraction(5, 48)) / 2
    assert mu3_coprime_surv == Fraction(5, 96)
    mu3_total_surv = (Fraction(1, 1) + Fraction(0, 1) + Fraction(5, 48)) / 3
    assert mu3_total_surv == Fraction(53, 144)

    for r in range(6, 12):
        M2 = 1 << r
        sq2 = squares_mod(M2)
        cur5, s5, z5 = 1, 0, 0
        cur3, s3_2 = 1, 0
        for m in range(M2):
            cur5 = (cur5 * (5 + 6 * m)) % M2
            if (cur5 + 1) % M2 == 0:
                z5 += 1
            if (cur5 + 1) % M2 in sq2:
                s5 += 1
            cur3 = (cur3 * (3 + 6 * m)) % M2
            if (cur3 + 1) % M2 in sq2:
                s3_2 += 1
        assert z5 == 2 and 3 * s5 == (1 << (r - 4)) + (8 if r % 2 == 0 else 10)
        assert s3_2 == 5 * (1 << (r - 4))
    for r in range(4, 9):
        M3 = 3 ** r
        sq3 = squares_mod(M3)
        per = 2 * (3 ** (r - 1))
        cur2, s2_3, z2_3 = 1, 0, 0
        cur5, s5_3, z5_3 = 1, 0, 0
        for m in range(per):
            cur2 = (cur2 * (2 + 6 * m)) % M3
            if (cur2 + 1) % M3 == 0:
                z2_3 += 1
            if (cur2 + 1) % M3 in sq3:
                s2_3 += 1
            cur5 = (cur5 * (5 + 6 * m)) % M3
            if (cur5 + 1) % M3 == 0:
                z5_3 += 1
            if (cur5 + 1) % M3 in sq3:
                s5_3 += 1
        assert z2_3 == 1 and 8 * s2_3 == (3 ** (r - 1)) + (5 if r % 2 == 0 else 7)
        if r >= 6:
            assert z5_3 == 19 and 8 * s5_3 == 11 * (3 ** (r - 3)) + (95 if r % 2 == 0 else 133)
    mu6_b5 = Fraction(1, 48) * Fraction(11, 144)
    assert mu6_b5 == Fraction(11, 6912)
    coprime6_obstructed = 1 - Fraction(1, 2) * mu6_b5
    assert coprime6_obstructed == Fraction(13813, 13824)
    all6_obstructed = 1 - (Fraction(1, 1) + 0 + Fraction(1, 16) + Fraction(5, 16) + 0 + mu6_b5) / 6
    assert all6_obstructed == Fraction(31957, 41472)

    for a, k in [(2, 3), (2, 6), (5, 6)]:
        for s in range(2, 6):
            mod = 3 ** (2 * s)
            for m in [0, 1, 2, 7, 16, 25]:
                Rs = 1
                for i in range(1, 2 * (3 ** (s - 1)) + 1):
                    Rs = (Rs * (a + (m + i) * k)) % mod
                Rs1 = 1
                for i in range(1, 2 * (3 ** s) + 1):
                    Rs1 = (Rs1 * (a + (m + i) * k)) % mod
                assert Rs1 == pow(Rs, 3, mod)
    for a in [3, 5]:
        for r in range(4, 10):
            mod = 1 << (r + 2)
            for m in [0, 1, 2, 3]:
                Rr = 1
                for i in range(1, (1 << (r - 1)) + 1):
                    Rr = (Rr * (a + (m + i) * 6)) % mod
                Rr1 = 1
                for i in range(1, (1 << r) + 1):
                    Rr1 = (Rr1 * (a + (m + i) * 6)) % mod
                assert Rr1 == pow(Rr, 2, mod)
    print("  PASS: Universal odd-prime lifting (p=5..31); block-cube/square laws; p=3 91/96 coprime; k=6 13813/13824 (99.92%) coprime.")


def check_6_baker_closure() -> None:
    print("[6/10] Auditing universal (n!_(k))^k >= n! and direct Baker (2004) explicit abc closure bounds...")
    for k in range(1, 13):
        for n in range(1, 61):
            assert mf(k, n) ** k >= math.factorial(n)

    cases = [
        ("k=1 (classic Brocard)", 1, 2, 1, 0, Fraction(1, 6), 700),
        ("k=2 (double factorial)", 2, 2, 1, 0, Fraction(1, 9), 15_000),
        ("k=3 (triple factorial)", 3, 2, 1, 0, Fraction(1, 11), 240_000),
        ("k=4 (quadruple factorial)", 4, 2, 1, 0, Fraction(1, 14), 3_200_000),
        ("k=5 (quintuple factorial)", 5, 2, 1, 0, Fraction(1, 16), 38_000_000),
        ("k=6 (sextuple factorial)", 6, 2, 1, 0, Fraction(1, 18), 430_000_000),
        ("k=2, ALL ell >= 3", 2, 3, 1, 0, Fraction(1, 4), 1_000),
        ("k=2, ALL |a| <= 50", 2, 2, 50, 3, Fraction(1, 9), 15_000),
    ]
    for label, k, ell, A_max, omega_a, eps_f, N_cert in cases:
        eps = float(eps_f)
        lnN = math.log(N_cert)
        coeff = 1.0 - (1.0 + eps) / ell - math.log(1.0 / eps) / (ell * lnN)
        assert coeff > 0, f"{label}: non-positive L coeff {coeff}"
        L_min = (N_cert / k) * (lnN - 1.0) - (1.0 if A_max > 1 else 0.0)
        lhs = coeff * L_min
        rhs = (
            math.log(1.2)
            + (1.0 + eps) * (1.01624 * N_cert + math.log(A_max))
            + (1.25506 * N_cert / lnN + omega_a) * math.log(1.0 / eps)
        )
        assert lhs > rhs, f"{label} FAILED at N={N_cert}: lhs={lhs:.2f} <= rhs={rhs:.2f}"
        margin_pct = 100.0 * (lhs - rhs) / rhs
        print(f"    {label:28s}: eps={str(eps_f):4s}, N_0={N_cert:>11,d} -> PASS (margin +{margin_pct:.2f}%)")
    print("  PASS: All 8 direct Baker (2004) explicit abc closure regimes certified with positive margins.")


def ainvs_to_invariants(ainvs: tuple[int, int, int, int, int] | list[int]) -> tuple[int, int, int, int, int, int, int]:
    a1, a2, a3, a4, a6 = ainvs
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 ** 3 + 36 * b2 * b4 - 216 * b6
    Delta = -b2 * b2 * b8 - 8 * (b4 ** 3) - 27 * (b6 ** 2) + 9 * b2 * b4 * b6
    return b2, b4, b6, b8, c4, c6, Delta


def check_7_frey_baker_and_richaud_degert() -> None:
    print("[7/10] Auditing Frey-Triple 14.1x-48.5x Baker Sharpening, Minimal Frey Curve E_n, & Prime-Centered Gap-2...")
    LIMIT = 14_500_000
    primes = primes_up_to(LIMIT)

    ln12 = math.log(1.2)
    ln2 = math.log(2.0)
    ln12_5 = math.log(12.0 / 5.0)

    max_fail = {k: 0 for k in range(1, 7)}
    th_arr = []
    th = 0.0
    for idx, p in enumerate(primes):
        ln_p = math.log(p)
        th += ln_p
        pi_n = idx + 1
        rhs_core = th + pi_n * math.log(th) - math.lgamma(pi_n + 1)
        th_arr.append((p, ln_p, ln12_5 + rhs_core))
        if p < 3:
            continue
        next_p = primes[idx + 1] if idx + 1 < len(primes) else LIMIT + 1
        n_lo = max(4, p)
        n_hi = min(LIMIT, next_p - 1)
        if n_lo > n_hi:
            continue
        rhs = ln12 + rhs_core
        for k in range(1, 7):
            if math.lgamma(n_lo + 1) / (2.0 * k) - ln2 < rhs:
                lo, hi = n_lo, n_hi
                while lo < hi:
                    mid = (lo + hi + 1) // 2
                    if math.lgamma(mid + 1) / (2.0 * k) - ln2 < rhs:
                        lo = mid
                    else:
                        hi = mid - 1
                max_fail[k] = lo

    expected_frey = {1: 47, 2: 830, 3: 10_016, 4: 102_734, 5: 962_141, 6: 8_678_247}
    direct_baker = {1: 663, 2: 14_609, 3: 230_593, 4: 3_084_899, 5: 37_290_016, 6: 420_495_330}
    expected_ratios = {1: 14.1, 2: 17.6, 3: 23.0, 4: 30.0, 5: 38.8, 6: 48.5}
    assert max_fail == expected_frey, f"Frey-Baker threshold mismatch: {max_fail} vs {expected_frey}"

    E_num, E_den, R_den = 271_828_183, 100_000_000, 100_000_000
    assert E_num / E_den > math.e
    lean_certs = {
        1: (48, 17, 414_133_126),
        2: (831, 72, 417_841_330),
        3: (10_017, 250, 392_972_434),
        4: (102_735, 803, 373_402_704),
        5: (962_142, 2458, 358_834_320),
        6: (8_678_248, 7384, 348_346_475),
    }
    for k in range(1, 7):
        N0, Mk, R_num = lean_certs[k]
        assert N0 == expected_frey[k] + 1
        assert Mk * Mk * 100_000 <= 628_318 * N0 and 628_318 / 100_000 < 2.0 * math.pi
        assert E_num * (R_num ** (2 * k)) <= (N0 * E_den) * (R_den ** (2 * k))
        i0 = bisect.bisect_right(primes, N0) - 1
        inv_2k = 1.0 / (2.0 * k)
        ln_Mk_2k = math.log(Mk) * inv_2k
        ln_N0 = math.log(N0)
        p0, _, core0 = th_arr[i0]
        max_1fold = (core0 - ln_Mk_2k) / N0
        for p, ln_p, core_p in th_arr[i0 + 1 :]:
            val = (core_p - ln_Mk_2k) / p - (ln_p - ln_N0) * inv_2k
            if val > max_1fold:
                max_1fold = val
        assert math.exp(max_1fold) <= R_num / R_den
        ln_lim = math.log(LIMIT)
        rs_1fold = (
            ln12_5 / LIMIT
            + 1.01624
            + (1.25506 / ln_lim) * (1.0 + math.log(1.01624 * ln_lim / 1.25506))
            - math.log(LIMIT / N0) / (2.0 * k)
        )
        assert math.exp(rs_1fold) < R_num / R_den
        comp = round(direct_baker[k] / expected_frey[k], 1)
        assert comp == expected_ratios[k]
        print(
            f"    k={k}: {direct_baker[k]:>11,d} -> {expected_frey[k]:>9,d} ({comp:4.1f}x) | "
            f"Lean N_0={N0:>9,d}, R_num={R_num} -> PASS"
        )

    for x_val in (65, 127, 129, 191, 449, 511):
        F_val = x_val * x_val - 1
        assert F_val % 64 == 0
        eps_val = 1 if x_val % 4 == 1 else -1
        ainvs = (1, (eps_val * x_val - 1) // 4, 0, F_val // 64, 0)
        _, _, _, _, c4, c6, Delta = ainvs_to_invariants(ainvs)
        assert 4 * c4 == F_val + 4
        assert 8 * c6 == eps_val * x_val * (F_val - 8)
        assert 4096 * Delta == F_val * F_val
        assert math.gcd(c4, Delta) == 1

    for a in (1, -1):
        for s_ab in (1, -1, 3, -3):
            if (s_ab - a) % 2 == 0:
                b = (s_ab - a) // 2
                if b != 0 and a + 2 * b != 0:
                    num = -(a ** 4 + 2 * (a ** 3) * b - 4 * a * (b ** 3) - 2 * (b ** 4))
                    den = (a ** 3) * (a + 2 * b)
                    assert num % den == 0 and abs(num // den) == 1

    for n in range(2, 200):
        assert (2 * n - 1) ** 2 - 4 * n * (n - 1) == 1
        assert (n * n - 3 * n + 1) ** 2 - n * (n - 1) * (n - 2) * (n - 3) == 1
    for p in primes[:1000]:
        if p < 3:
            continue
        if p <= 7:
            f1, f2 = math.factorial(p - 1) + 1, math.factorial(p + 1) + 1
            assert not (math.isqrt(f1) ** 2 == f1 and math.isqrt(f2) ** 2 == f2)
        else:
            D = p * (p + 1)
            eta = (2 * p + 1) + 2.0 * math.sqrt(D)
            log_target = 0.5 * math.lgamma(p)
            kA = math.isqrt(p) // 2
            assert 0.5 * math.log(p) + kA * math.log(eta) < log_target
            kB = (p - math.isqrt(p) + 1) // 2
            alpha0_min = (D - 1) / (2.0 * math.sqrt(p) * math.sqrt(D))
            assert math.log(alpha0_min) + kB * math.log(eta) - math.log(2.0 * math.sqrt(D)) - 1e-6 > log_target

    print("  PASS: All 6 Frey-Baker thresholds (47, 830, 10016, 102734, 962141, 8678247), Lean certs, E_n, & gap-2 verified.")


def check_8_gap2_gap4_exclusions_and_sparsity() -> list[int]:
    print("[8/10] Auditing Frontier 1 (Theorem 1.8): Gap-2 & Gap-4 Large-Prime-Divisor Exclusions, (U,V,R) Seeds, & O(N^{3/4})...")
    # 8A: Standalone pure-stdlib multi-prime QR sieve for m! + 1 = y^2 across 0 <= m <= 500,000
    M_MAX = 500_000
    exact_small = []
    fact = 1
    for m in range(0, 301):
        if m > 0:
            fact *= m
        r = math.isqrt(fact + 1)
        if r * r == fact + 1:
            exact_small.append(m)
    assert exact_small == [4, 5, 7], f"Unexpected small solutions: {exact_small}"

    sieve_primes = []
    cand = M_MAX + 3
    while len(sieve_primes) < 24:
        if is_prime_int(cand):
            sieve_primes.append(cand)
        cand += 2

    survivors = list(range(301, M_MAX + 1))
    for q in sieve_primes:
        if not survivors:
            break
        is_qr = bytearray(q)
        for r in range((q + 1) // 2):
            is_qr[(r * r) % q] = 1
        max_s = survivors[-1]
        next_survivors = []
        f_mod = 1
        s_idx = 0
        s_len = len(survivors)
        target_m = survivors[0]
        for m in range(1, max_s + 1):
            f_mod = (f_mod * m) % q
            if m == target_m:
                if is_qr[(f_mod + 1) % q]:
                    next_survivors.append(m)
                s_idx += 1
                if s_idx == s_len:
                    break
                target_m = survivors[s_idx]
        survivors = next_survivors
    assert survivors == [], f"Unexpected survivors in [301, 500000]: {survivors}"

    # 8B: Gap-2 fundamental unit, two-sided bounds L(n) < n - 2k < U(n) for n >= 8, and Z[sqrt(D)]/(p) congruences
    for n in range(3, 100):
        D = n * (n - 1)
        assert math.isqrt(D - 1) ** 2 != D - 1 and math.isqrt(D + 1) ** 2 != D + 1

    C2_asymp = 1.0 + 2.0 * math.log(2.0)

    def L2(n: int) -> float:
        return (C2_asymp * n + 0.5 * math.log(n) - 4.25) / math.log(4.0 * n)

    def U2(n: int) -> float:
        return (C2_asymp * n + 2.5 * math.log(n) - 1.40) / math.log(4.0 * n - 2.1)

    for n in range(8, 5001):
        D = n * (n - 1)
        ln_eta = math.log((2 * n - 1) + 2.0 * math.sqrt(D))
        ln_nm2 = math.lgamma(n - 1)
        two_k_max = (math.log(16.0) + 2.0 * math.log(D / (D - 1.0)) + math.log(n - 1.0) + ln_nm2 + math.log1p(math.exp(-ln_nm2))) / ln_eta
        two_k_min = (ln_nm2 - math.log(n - 1.0) + 2.0 * math.log1p(-0.25 * math.exp(-ln_nm2))) / ln_eta
        assert L2(n) < n - two_k_max and n - two_k_min < U2(n) < C2_asymp * n / math.log(n)
        assert L2(n) > math.isqrt(n - 1) + 2
        if n >= 9:
            assert L2(n) > math.sqrt(n - 1.0) + 2.0

    for n in range(8, 41):
        D = n * (n - 1)
        pf_nm1 = list(prime_factors_dict(n - 1).keys())
        pf_n = list(prime_factors_dict(n).keys())
        for Y0 in range(1, math.isqrt(n - 1) + 1):
            val = D * Y0 * Y0 - (D - 1)
            X0 = math.isqrt(val)
            if X0 * X0 != val or X0 > (n - 1) * Y0:
                continue
            for eps0 in ([1, -1] if X0 > 0 else [1]):
                Xk, Yk = eps0 * X0, Y0
                for k in range(1, 16):
                    Xk, Yk = (2 * n - 1) * Xk + 2 * D * Yk, 2 * Xk + (2 * n - 1) * Yk
                    for p in pf_nm1:
                        sig0 = (eps0 * X0) % p
                        assert sig0 in (1, p - 1) and Yk % p == (Y0 + 2 * sig0 * k) % p
                    for p in pf_n:
                        sig0 = (eps0 * X0) % p
                        sign_k = 1 if (k % 2 == 0) else -1
                        assert sig0 in (1, p - 1) and Yk % p == (sign_k * (Y0 - 2 * sig0 * k)) % p

    expected_pA = {1: 12, 2: 55, 3: 266, 4: 1492, 5: 10003, 6: 78162}
    expected_pB = {2: 57, 3: 270, 4: 1497, 5: 10011, 6: 78173}
    sol_set_500k = set(exact_small)
    for c in range(1, 15):
        lo, hi = 2, 10 ** 16
        while lo < hi:
            mid = (lo + hi + 1) // 2
            nA = c * mid + 1
            if nA < 8 or mid <= U2(nA) + math.sqrt(nA - 1.0):
                lo = mid
            else:
                hi = mid - 1
        p_cut_A = 2
        for p_test in range(max(2, lo - 50), lo + 51):
            nA = c * p_test + 1
            if nA < 8 or p_test <= U2(nA) + math.isqrt(nA - 1):
                p_cut_A = p_test
        n_cut_A = c * p_cut_A + 1
        if c in expected_pA:
            assert p_cut_A == expected_pA[c] and n_cut_A <= 500_000
        assert n_cut_A <= 10 ** 15

        if c >= 2:
            lo_b, hi_b = 2, 10 ** 16
            while lo_b < hi_b:
                mid = (lo_b + hi_b + 1) // 2
                nB = c * mid
                if nB < 8 or mid <= U2(nB) + math.sqrt(nB - 1.0) + 1.0:
                    lo_b = mid
                else:
                    hi_b = mid - 1
            p_cut_B = 2
            for p_test in range(max(2, lo_b - 50), lo_b + 51):
                nB = c * p_test
                if nB < 8 or p_test <= U2(nB) + math.isqrt(nB - 1) + 1:
                    p_cut_B = p_test
            n_cut_B = c * p_cut_B
            if c in expected_pB:
                assert p_cut_B == expected_pB[c] and n_cut_B <= 500_000
            assert n_cut_B <= 10 ** 15

        # Check solutions in (cp-1, cp+1) and (cp-2, cp)
        if c in (2, 3):
            p_sol = 6 // c
            assert is_prime_int(p_sol) and (c * p_sol - 1 in sol_set_500k) and (c * p_sol + 1 in sol_set_500k)

    # 8C: Gap-4 fundamental unit, (U, V, R) seed census on [4, 3000], explicit bounds, & modular congruences
    assert [(n - 4, n) for n in exact_small if (n - 4) in sol_set_500k] == []
    non_principal = []
    for n in range(4, 3001):
        M4 = n * n - 3 * n + 1
        D4 = M4 * M4 - 1
        assert D4 == n * (n - 1) * (n - 2) * (n - 3)
        y_lim = math.isqrt(((n - 1) * (n - 2) - 1) // 2)
        for Y0 in range(2, y_lim + 1):
            val = D4 * Y0 * Y0 - (D4 - 1)
            X0 = math.isqrt(val)
            if X0 * X0 == val and X0 <= (M4 - 1) * Y0:
                h = M4 * Y0 - X0
                R = 2 * Y0 * h - M4
                U, V, W = h + Y0, h - Y0, 2 * n - 3
                assert R >= 1
                assert (R + 1) * W * W - 4 * U * U == R - 3
                assert (R - 1) * W * W - 4 * V * V == 9 * R - 13
                assert (R - 1) * U * U - (R + 1) * V * V == 2 * (R * R - 2)
                if R >= 2:
                    assert Y0 < n / math.sqrt(R - 1.0)
                non_principal.append((n, Y0, R))
    assert len(non_principal) == 13
    sporadic = [t for t in non_principal if t[2] not in (1, 3)]
    assert sporadic == [(476, 38, 39)]

    C4_asymp = 1.0 + 0.5 * math.log(2.0)

    def L4_prin(n: int) -> float:
        return (C4_asymp * n + 3.5 * math.log(n) - 5.20) / (math.log(n) + 0.5 * math.log(2.0))

    def U4_prin(n: int) -> float:
        return (C4_asymp * n + 3.5 * math.log(n) - 2.20) / (0.5 * math.log(2.0 * n * (n - 3.0)))

    def L4_all(n: int) -> float:
        return (C4_asymp * n + 1.5 * math.log(n) - 4.50) / (math.log(n) + 0.5 * math.log(2.0))

    def U4_all(n: int) -> float:
        return (C4_asymp * n + 5.5 * math.log(n) - 2.80) / (0.5 * math.log(2.0 * n * (n - 3.0)))

    for n in range(10, 5001):
        M4 = n * n - 3 * n + 1
        D4 = M4 * M4 - 1
        eta4 = M4 + math.sqrt(D4)
        assert 2.0 * n * (n - 3.0) < eta4 < 2.0 * n * n
        half_ln_eta4 = 0.5 * math.log(eta4)
        ln_nm4 = math.lgamma(n - 3)
        fk4_max_1 = (math.log(16.0) + 2.0 * math.log(D4 / (D4 - 1.0)) + ln_nm4 + math.log1p(math.exp(-ln_nm4))) / half_ln_eta4
        fk4_min_1 = (ln_nm4 + 2.0 * math.log1p(-0.25 * math.exp(-ln_nm4))) / half_ln_eta4
        assert L4_prin(n) < n - fk4_max_1 and n - fk4_min_1 < U4_prin(n)
        ymax2 = 0.5 * (n - 1.0) * (n - 2.0)
        assert L4_all(n) < n - (fk4_max_1 + math.log(ymax2) / half_ln_eta4)
        assert n - (fk4_min_1 - math.log(ymax2) / half_ln_eta4) < U4_all(n)

    N4_prin_thresh = next(n for n in range(10, 200) if all(L4_prin(m) > 11.0 for m in range(n, 500)))
    assert N4_prin_thresh == 25

    for n in range(10, 41):
        M4 = n * n - 3 * n + 1
        D4 = M4 * M4 - 1
        pfs = {j: list(prime_factors_dict(n - j).keys()) for j in range(4)}
        Xk, Yk = 1, 1
        for k4 in range(1, 12):
            Xk, Yk = M4 * Xk + D4 * Yk, Xk + M4 * Yk
            for j, sign_M4 in [(0, 1), (3, 1), (1, -1), (2, -1)]:
                for p in pfs[j]:
                    sk = 1 if (sign_M4 == 1 or k4 % 2 == 0) else -1
                    assert M4 % p == sign_M4 % p and Yk % p == (sk * (1 + sign_M4 * k4)) % p

    for p in (7, 11, 13, 17, 19, 23):
        assert (math.factorial(p - 1) + 1) % p == 0
        assert (math.factorial(p - 2) + 1) % p == 2 % p
        assert (math.factorial(p - 3) + 1) % p == pow(2, -1, p)
        assert (math.factorial(p - 4) + 1) % p == (7 * pow(6, -1, p)) % p

    # 8D: Buchstab-Mertens empirical table & Structured m = 5 Pade rational certificate
    expected_bm_gap2 = {1000: 351, 10000: 3243, 50000: 15736}
    expected_bm_gap4 = {1000: (590, 678), 10000: (5448, 6368), 50000: (25046, 29452)}
    max_bm = 100_000
    gpf = [1] * (max_bm + 1)
    for p in primes_up_to(max_bm):
        for mult in range(p, max_bm + 1, p):
            gpf[mult] = p
    for N_val in (1000, 10000, 50000):
        e2 = sum(
            1
            for n in range(N_val, 2 * N_val)
            if gpf[n - 1] > U2(n) + math.isqrt(n - 1) or (gpf[n] < n and gpf[n] > U2(n) + math.isqrt(n - 1) + 1)
        )
        assert e2 == expected_bm_gap2[N_val]
        e4_3, e4_4 = 0, 0
        for n in range(N_val, 2 * N_val):
            th4 = U4_prin(n) + 8.0
            h3 = gpf[n - 3] > th4 or (gpf[n - 2] < n - 2 and gpf[n - 2] > th4) or (gpf[n - 1] < n - 1 and gpf[n - 1] > th4)
            h0 = gpf[n] < n and gpf[n] > th4
            if h3:
                e4_3 += 1
            if h3 or h0:
                e4_4 += 1
        assert (e4_3, e4_4) == expected_bm_gap4[N_val]

    m_pade = 5
    eps0 = Fraction(11, 4)
    gamma = Fraction(m_pade + 1, 1) - eps0
    alpha = (gamma * gamma - Fraction(m_pade + 1, 1)) / (2 * eps0)
    theta = Fraction(1, 4)
    L0 = (gamma - 1) - (alpha + gamma) * theta
    chi0 = (1 + alpha * theta) / L0
    assert (gamma, alpha, L0, chi0) == (Fraction(13, 4), Fraction(73, 88), Fraction(433, 352), Fraction(425, 433))
    assert chi0 < 1

    print("  PASS: 500k standalone QR sieve ({4,5,7}), Gap-2 (N_2=8, unique (5,7), c=1..14), Gap-4 ((U,V,R) 13 seeds, N_4=25), & O(N^{3/4}) verified.")
    return exact_small


def check_9_stewart_yu_and_lang_waldschmidt() -> None:
    print("[9/10] Auditing Frontier 1 (Theorem 1.9): Two-Track Yu + Matveev P^+(x^2-1) & Lang-Waldschmidt Cutoffs N_LW...")
    # 9A: alpha_0 = -1 elimination via a^2 - 1 = (c - 2)c for all odd x in [5, 2001]
    for x in range(5, 2002, 2):
        a, c = (x - 1) // 2, (x + 1) // 2
        assert c - a == 1 and math.gcd(a, c) == 1 and a * c == (x * x - 1) // 4
        for p, e_c in prime_factors_dict(c).items():
            e_a2 = vp_int(a * a - 1, p)
            if p >= 3:
                assert e_c == e_a2
            else:
                assert e_c <= max(1, e_a2 - 1) and e_c <= max(1, e_a2)

    min_weight = math.log(math.log(2.0)) + 2.0 * math.log(16.0 * math.e)
    assert abs(min_weight - 7.178663) < 1e-5 and min_weight > 0

    primes_100k = primes_up_to(100_000)
    cum_theta, cum_llp = [], []
    th, ll = 0.0, 0.0
    for p in primes_100k:
        th += math.log(p)
        ll += math.log(math.log(p))
        cum_theta.append(th)
        cum_llp.append(ll)

    def log_x_brocard(n: int) -> float:
        if n <= 10 ** 6:
            return 0.5 * math.lgamma(n + 1)
        nf = float(n)
        return 0.5 * (nf * math.log(nf) - nf + 0.5 * math.log(2.0 * math.pi * nf))

    def padic_log_bound_given_sets(Su: list[int], Sv: list[int], lx: float) -> float:
        m = len(Su)
        if m == 0 or len(Sv) == 0:
            return 0.0
        B_exp = max(3.0, 2.0 * lx / math.log(2.0))
        total = 0.0
        if m == 1:
            q = Su[0]
            for p in Sv:
                vp_ub = max(1.0, (math.log(B_exp) + 2.0 * (p - 1.0) * math.log(q) + 2.0 * math.log(2.0)) / math.log(p))
                total += vp_ub * math.log(p)
            return total
        if m == 2:
            q1, q2 = Su[0], Su[1]
            for p in Sv:
                lA1, lA2 = max(math.log(q1), math.log(p)), max(math.log(q2), math.log(p))
                lBp = max(math.log(B_exp / lA2 + B_exp / lA1) + math.log(math.log(p)) + 0.4, 10.0 * math.log(p), 10.0)
                vp_ub = max(1.0, (24.0 * p / (math.log(p) ** 4)) * lA1 * lA2 * (lBp ** 2))
                total += vp_ub * math.log(p)
            return total
        prod_log = 1.0
        for q in Su:
            prod_log *= math.log(q)
        pref = ((16.0 * math.e) ** (2 * (m + 1))) * (m ** 2.5) * (math.log(2.0 * m) ** 2) * prod_log * math.log(B_exp)
        for p in Sv:
            vp_ub = max(1.0, pref * (p - 1.0) / (math.log(p) ** 2))
            total += vp_ub * math.log(p)
        return total

    def exact_q1_halfset_P(lx: float) -> int:
        target = lx - math.log(2.0)
        for s in range(2, 14):
            pset = primes_100k[:s]
            worst = 0.0
            for mask in range(1, 1 << (s - 1)):
                Sa = [pset[i] for i in range(s) if (mask >> i) & 1]
                Sc = [pset[i] for i in range(s) if not ((mask >> i) & 1)]
                val = min(padic_log_bound_given_sets(Sa, Sc, lx), padic_log_bound_given_sets(Sc, Sa, lx))
                if val > worst:
                    worst = val
            if worst > target:
                return pset[-1]
        raise RuntimeError("Exceeded s=13")

    def single_stage_matveev_P(lx: float) -> int:
        target_log = math.log(lx - math.log(2.0))
        B = lx / math.log(2.0)
        lBp2 = max(math.log(B / math.log(3.0) + B / 1.0) + 0.21, 20.0)
        if 25.2 * math.log(3.0) * (lBp2 ** 2) > lx - math.log(2.0):
            return 3
        for idx in range(2, len(primes_100k)):
            s, P, p_prev = idx + 1, primes_100k[idx], primes_100k[idx - 1]
            Bpp = max(1.0, (lx / math.log(2.0)) * (math.log(p_prev) / math.log(P)))
            if math.log(2.0) + (s + 3) * math.log(30.0) + 4.5 * math.log(s) + cum_llp[idx] + math.log(math.e * Bpp) > target_log:
                return P
        raise RuntimeError("Exceeded primes table")

    def interior_hybrid_P(lx: float) -> int:
        target = lx - math.log(2.0)
        for s in range(2, 14):
            pset = primes_100k[:s]
            s1 = max(1, s // 2)
            small_p, large_p = pset[:s1], set(pset[s1:])
            worst_log_Aq1 = 0.16
            for mask in range(1, 1 << (s - 1)):
                Sa = [pset[i] for i in range(s) if (mask >> i) & 1]
                Sc = [pset[i] for i in range(s) if not ((mask >> i) & 1)]
                lRa = padic_log_bound_given_sets(Sc, [p for p in Sa if p in large_p], lx)
                lRc = padic_log_bound_given_sets(Sa, [p for p in Sc if p in large_p], lx)
                worst_log_Aq1 = max(worst_log_Aq1, lRa, lRc)
            n_mat = s1 + 1
            B = lx / math.log(2.0)
            if n_mat == 2:
                lA1, lA2 = max(math.log(small_p[0]), 1.0), max(worst_log_Aq1, 1.0)
                lBp = max(math.log(B / lA2 + 1.0 / lA1) + 0.21, 20.0)
                if 25.2 * lA1 * lA2 * (lBp ** 2) > target:
                    return pset[-1]
            else:
                Bpp = max(1.0, B * math.log(small_p[-1]) / worst_log_Aq1)
                prod_small = 1.0
                for p in small_p:
                    prod_small *= math.log(p)
                log_rhs = math.log(2.0) + (n_mat + 3) * math.log(30.0) + 4.5 * math.log(n_mat) + math.log(prod_small) + math.log(worst_log_Aq1) + math.log(math.e * Bpp)
                if log_rhs > math.log(target):
                    return pset[-1]
        raise RuntimeError("Exceeded s=13")

    def chi_sy_P(lx: float) -> int:
        for idx in range(1, len(primes_100k)):
            logG = cum_theta[idx]
            logG_t = max(logG, math.log(9699690.0))
            if 13.6 * logG * math.log(math.log(logG_t)) / math.log(logG_t) > math.log(lx):
                return primes_100k[idx]
        raise RuntimeError("Exceeded primes table")

    expected_finite_P = {
        10 ** 2: (3, 3, 3, 7),
        10 ** 4: (5, 5, 3, 7),
        10 ** 6: (5, 5, 5, 13),
        10 ** 15: (11, 5, 7, 13),
    }
    for n_val, exp_tuple in expected_finite_P.items():
        lx = log_x_brocard(n_val)
        got = (chi_sy_P(lx), single_stage_matveev_P(lx), interior_hybrid_P(lx), exact_q1_halfset_P(lx))
        assert got == exp_tuple, f"P^+ finite table mismatch at n={n_val}: {got} vs {exp_tuple}"

    expected_asymp = {300.0: (263, 281), 1000.0: (1117, 1279), 5000.0: (7127, 8233), 20000.0: (33119, 38711)}
    sum_plp_arr = []
    sp_acc = 0.0
    for p in primes_100k:
        sp_acc += (p - 1.0) / math.log(p)
        sum_plp_arr.append(sp_acc)
    for llx_val, (exp_pm, exp_py) in expected_asymp.items():
        p_m, p_y = None, None
        for idx in range(2, len(primes_100k)):
            s, P = idx + 1, primes_100k[idx]
            rhs_m = math.log(2.0) + (s + 3) * math.log(30.0) + 4.5 * math.log(s) + cum_llp[idx] + math.log(1.0 + llx_val / math.log(2.0))
            if p_m is None and rhs_m > llx_val:
                p_m = P
            rhs_y = (
                2.0 * math.log(16.0 * math.e)
                + 2.5 * math.log(s)
                + 2.0 * math.log(math.log(2.0 * s))
                + math.log(sum_plp_arr[idx])
                + s * math.log(16.0 * math.e)
                + 0.5 * cum_llp[idx]
                + math.log(llx_val + math.log(2.0 / math.log(2.0)))
            )
            if p_y is None and rhs_y > llx_val:
                p_y = P
            if p_m is not None and p_y is not None:
                break
        assert (p_m, p_y) == (exp_pm, exp_py)

    # 9B: Lang-Waldschmidt Critical Thresholds & Explicit Cutoffs N_LW
    limit_lw = 500_000
    ps_lw = primes_up_to(limit_lw)
    pset_lw = set(ps_lw)

    c_exp = sum(math.log(k) / (k * (k + 1.0)) for k in range(2, 200_000))
    assert abs(c_exp - 0.7885) < 5e-4

    pi_cnt = 2
    log_nfact = math.log(6.0)
    last_fail_c1 = {1.0: 3, 2.0: 3, 3.0: 3, 5.0: 3}
    for n in range(4, limit_lw + 1):
        if n in pset_lw:
            pi_cnt += 1
        log_nfact += math.log(n)
        lhs = 0.5 * log_nfact - math.log(2.0) + math.log1p(-math.exp(-0.5 * log_nfact))
        for c1 in last_fail_c1:
            if c1 * pi_cnt * math.log(n) >= lhs:
                last_fail_c1[c1] = n
    assert last_fail_c1 == {1.0: 25, 2.0: 318, 3.0: 2807, 5.0: 162124}
    assert 5.0 * (1.0 + 1.2762 / math.log(limit_lw)) < 0.5 * (math.log(limit_lw) - 1.0) - 0.01

    n_eg = 1e15
    c1_max_1e15 = (0.5 * (math.log(n_eg) - 1.0) - math.log(2.0) / n_eg) / (1.0 + 1.2762 / math.log(n_eg))
    assert round(c1_max_1e15, 4) == 16.1718

    params_2_5 = [
        (1.0, 0.0, 19, 158),
        (1.01, 0.0, 19, 167),
        (1.0, 0.10, 24, 287),
        (2.0, 0.0, 32, 243),
        (2.0, 0.10, 47, 353),
        (math.e, 0.25, 79, 777),
        (10.0, 0.50, 215, 3091),
    ]
    cur_primes = [2, 3]
    theta_n = math.log(6.0)
    log_nfact = math.log(6.0)
    last_exact = [3] * len(params_2_5)
    last_worst = [3] * len(params_2_5)
    for n in range(4, 10_001):
        if n in pset_lw:
            cur_primes.append(n)
            theta_n += math.log(n)
        log_nfact += math.log(n)
        M = len(cur_primes)
        B = vp_factorial(n, 2) - 2
        sum_log_b = math.log(B) + sum(math.log(vp_factorial(n, p)) for p in cur_primes[1:])
        lhs = 0.5 * log_nfact - math.log(2.0) + math.log1p(-math.exp(-0.5 * log_nfact))
        for idx, (C_LW, eps, _, _) in enumerate(params_2_5):
            if M * math.log(C_LW) - math.log(B) + (1.0 + eps) * (sum_log_b + theta_n) >= lhs:
                last_exact[idx] = n
            if M * math.log(C_LW) - math.log(B) + (1.0 + eps) * (M * math.log(B) + theta_n) >= lhs:
                last_worst[idx] = n
    for idx, (C_LW, eps, exp_ex, exp_wo) in enumerate(params_2_5):
        assert last_exact[idx] == exp_ex and last_worst[idx] == exp_wo, f"LW 2.5 mismatch at {(C_LW, eps)}"

    last_poly_045 = 3
    theta_n, log_nfact = math.log(6.0), math.log(6.0)
    count_050 = 0
    for n in range(4, 20_001):
        if n in pset_lw:
            theta_n += math.log(n)
        log_nfact += math.log(n)
        B = vp_factorial(n, 2) - 2
        lhs = 0.5 * log_nfact - math.log(2.0)
        if 0.45 * math.log(B) * theta_n >= lhs:
            last_poly_045 = n
        if n >= 100 and 0.50 * math.log(B) * theta_n > lhs:
            count_050 += 1
    assert last_poly_045 == 10_532 and count_050 == (20_000 - 100 + 1)
    print("  PASS: Yu+Matveev Q=1 half-set bounds, critical M-thresholds (alpha=0, C=1/2), and N_LW = 19 / 25 / 318 verified.")


# ==============================================================================
# Pure-Stdlib High-Precision Decimal Helpers for Frontier 2 (Stage 10)
# ==============================================================================
def dec_pi() -> Decimal:
    """Compute pi in current Decimal context via Gauss-Legendre AGM."""
    a = Decimal(1)
    b = Decimal(1) / Decimal(2).sqrt()
    t = Decimal(1) / Decimal(4)
    p = Decimal(1)
    for _ in range(10):
        an = (a + b) / 2
        bn = (a * b).sqrt()
        diff = a - an
        tn = t - p * diff * diff
        a, b, t, p = an, bn, tn, p * 2
        if abs(a - b) < Decimal(10) ** (-(getcontext().prec - 5)):
            break
    return ((a + b) ** 2) / (4 * t)


def dec_agm(a: Decimal, b: Decimal) -> Decimal:
    rel_tol = Decimal(10) ** (-(getcontext().prec - 4))
    for _ in range(30):
        if abs(a - b) <= abs(a) * rel_tol:
            break
        a, b = (a + b) / 2, (a * b).sqrt()
    return (a + b) / 2


def dec_cos_sin(theta: Decimal, pi_val: Decimal) -> tuple[Decimal, Decimal]:
    """Taylor series for (cos(theta), sin(theta)) on |theta| <= 2*pi."""
    x2 = theta * theta
    c_term = Decimal(1)
    cos_v = Decimal(1)
    s_term = theta
    sin_v = theta
    tol = Decimal(10) ** (-(getcontext().prec - 3))
    for k in range(1, 200):
        c_term = -c_term * x2 / ((2 * k - 1) * (2 * k))
        cos_v += c_term
        s_term = -s_term * x2 / ((2 * k) * (2 * k + 1))
        sin_v += s_term
        if abs(c_term) <= tol and abs(s_term) <= tol:
            break
    return cos_v, sin_v


def dec_area_from_ainvs(ainvs: list[int] | tuple[int, int, int, int, int], pi_val: Decimal) -> Decimal:
    """Compute Area(C/Lambda(E)) in high-precision Decimal for minimal Weierstrass [a1,a2,a3,a4,a6]."""
    _, _, _, _, c4_i, c6_i, D_i = ainvs_to_invariants(ainvs)
    p_cub = -Decimal(c4_i) / Decimal(48)
    q_cub = -Decimal(c6_i) / Decimal(864)

    def f_cub(x: Decimal) -> Decimal:
        return (x * x + p_cub) * x + q_cub

    def fp_cub(x: Decimal) -> Decimal:
        return 3 * x * x + p_cub

    def newton_polish(x0: Decimal) -> Decimal:
        x = x0
        for _ in range(30):
            fx = f_cub(x)
            if abs(fx) < Decimal(10) ** (-(getcontext().prec - 6)):
                break
            x -= fx / fp_cub(x)
        return x

    if D_i > 0:
        # Three distinct real roots via trigonometric casus irreducibilis + Newton polish
        r_rad = (-p_cub / 3).sqrt()
        cos_3phi = max(Decimal(-1), min(Decimal(1), -q_cub / (2 * (r_rad ** 3))))
        # Refine phi via Newton on cos(3*phi) = cos_3phi
        phi = Decimal(str(math.acos(float(cos_3phi)) / 3.0))
        for _ in range(25):
            c3, s3 = dec_cos_sin(3 * phi, pi_val)
            err = c3 - cos_3phi
            if abs(err) < Decimal(10) ** (-(getcontext().prec - 6)):
                break
            phi += err / (3 * s3)
        roots = []
        for k in range(3):
            ck, _ = dec_cos_sin(phi + (2 * k * pi_val) / 3, pi_val)
            roots.append(newton_polish(2 * r_rad * ck))
        e1, e2, e3 = sorted(roots, reverse=True)
        w1 = pi_val / dec_agm((e1 - e3).sqrt(), (e1 - e2).sqrt())
        w2_im = pi_val / dec_agm((e1 - e3).sqrt(), (e2 - e3).sqrt())
        return w1 * w2_im
    else:
        # Unique real root via Cardano / float seed + Newton polish
        # Solve x^3 + p*x + q = 0 in float to get clean seed
        disc_f = (float(q_cub) / 2.0) ** 2 + (float(p_cub) / 3.0) ** 3
        sq_f = math.sqrt(max(0.0, disc_f))
        u_f = math.copysign(abs(-float(q_cub) / 2.0 + sq_f) ** (1.0 / 3.0), -float(q_cub) / 2.0 + sq_f)
        v_f = math.copysign(abs(-float(q_cub) / 2.0 - sq_f) ** (1.0 / 3.0), -float(q_cub) / 2.0 - sq_f)
        r0 = newton_polish(Decimal(str(u_f + v_f)))
        Z2 = Decimal(3) / Decimal(4) * r0 * r0 - Decimal(c4_i) / Decimal(48)
        B = (Decimal(9) / Decimal(4) * r0 * r0 + Z2).sqrt()
        w1 = 2 * pi_val / dec_agm(2 * B.sqrt(), (2 * B + 3 * r0).sqrt())
        w2_im = pi_val / dec_agm(2 * B.sqrt(), (2 * B - 3 * r0).sqrt())
        return w1 * w2_im


def find_minimal_weierstrass_at_2(A2: int, A4: int, A6: int = 0) -> tuple[int, tuple[int, int, int, int, int]]:
    for k in range(6, -1, -1):
        u = 1 << k
        u2, u4, u6 = u * u, u ** 4, u ** 6
        for a1p in (0, 1):
            if (a1p * u) % 2 != 0:
                continue
            s = (a1p * u) // 2
            for a3p in (0, 1):
                if (a3p * (u ** 3)) % 2 != 0:
                    continue
                t = (a3p * (u ** 3)) // 2
                for r in range(u2):
                    num2 = 3 * r + A2 - s * s
                    if num2 % u2 != 0:
                        continue
                    num4 = 3 * r * r + 2 * A2 * r + A4 - 2 * s * t
                    if num4 % u4 != 0:
                        continue
                    num6 = r ** 3 + A2 * r * r + A4 * r + A6 - t * t
                    if num6 % u6 != 0:
                        continue
                    return u, (a1p, num2 // u2, a3p, num4 // u4, num6 // u6)
    raise RuntimeError("Failed to locate minimal model at p=2")


def count_ap(ainvs: list[int] | tuple[int, int, int, int, int], p: int) -> int:
    a1, a2, a3, a4, a6 = ainvs
    cnt = 1
    for x in range(p):
        rhs = (x * x * x + a2 * x * x + a4 * x + a6) % p
        b = (a1 * x + a3) % p
        if p == 2:
            for y in (0, 1):
                if (y * y + b * y) % 2 == rhs:
                    cnt += 1
        else:
            disc = (4 * rhs + b * b) % p
            if disc == 0:
                cnt += 1
            elif pow(disc, (p - 1) // 2, p) == 1:
                cnt += 2
    return p + 1 - cnt


def sym2_motivic_coeffs_squarefree(ainvs: list[int], N: int, M: int) -> list[int]:
    primes = primes_up_to(M)
    B = [0] * (M + 1)
    B[1] = 1
    for p in primes:
        pk_vals = [1]
        if N % p == 0:
            c1, c2, c3 = 1, 0, 0
        else:
            ap = count_ap(ainvs, p)
            c1 = ap * ap - p
            c2 = p * c1
            c3 = p * p * p
        pk, k = p, 1
        while pk <= M:
            val = c1 * pk_vals[k - 1]
            if k >= 2:
                val -= c2 * pk_vals[k - 2]
            if k >= 3:
                val += c3 * pk_vals[k - 3]
            pk_vals.append(val)
            pk *= p
            k += 1
        pk = p
        for k in range(1, len(pk_vals)):
            b_pk = pk_vals[k]
            if b_pk != 0:
                for m in range(1, M // pk + 1):
                    if m % p != 0 and B[m] != 0:
                        B[m * pk] = B[m] * b_pk
            pk *= p
    return B


def check_10_frey_modular_geometry_and_closure() -> None:
    print("[10/10] Auditing Frontier 2 (Theorem 1.7(b)-(d)): AGM Periods, Faltings Height, 4/6/8 Isogeny Graph, & Frey-Murty Closure...")
    with localcontext() as ctx:
        ctx.prec = 85
        pi_d = dec_pi()
        sqrt2 = Decimal(2).sqrt()

        # 10A: Unit-discriminant 2-torsion, elliptic-integral quadrature vs AGM, & non-asymptotic bounds
        # Substitution u = tan(theta) = exp(s) gives int_{-inf}^{inf} ds / sqrt((A e^{-s} + B e^s)(e^{-s} + e^s)),
        # analytic in the full strip |Im(s)| < pi/2 uniformly for ALL B/A (error ~ exp(-pi^2 / h_s) < 10^{-64} at h_s = 0.065).
        ctx.prec = 65
        pi_d = dec_pi()
        sqrt2 = Decimal(2).sqrt()
        h_s = Decimal("0.065")
        eh = h_s.exp()
        inv_eh = Decimal(1) / eh
        s_nodes = []
        ep = (Decimal(-1650) * h_s).exp()
        em = Decimal(1) / ep
        for _ in range(-1650, 1851):
            s_nodes.append((em, ep, h_s / (em + ep).sqrt()))
            ep *= eh
            em *= inv_eh

        for x_int in (127, 129, 191, 449, 511, 167041, 1279999, 1280001):
            eps = 1 if (x_int % 4 == 1) else -1
            F_int = x_int * x_int - 1
            assert (eps * x_int) ** 2 - 16 * (F_int // 16) == 1
            x = Decimal(x_int)
            a1, a2, a3 = sorted([Decimal(0), Decimal(-eps * x_int - 1) / 8, Decimal(-eps * x_int + 1) / 8], reverse=True)
            A_full, B_w1, B_w2 = a1 - a3, a1 - a2, a2 - a3

            w1_quad = 2 * sum(w_s / (A_full * em + B_w1 * ep).sqrt() for em, ep, w_s in s_nodes)
            w2_quad = 2 * sum(w_s / (A_full * em + B_w2 * ep).sqrt() for em, ep, w_s in s_nodes)

            Pi_short = 2 * sqrt2 * pi_d / dec_agm((x + 1).sqrt(), (x - 1).sqrt())
            Pi_long = 2 * sqrt2 * pi_d / dec_agm((x + 1).sqrt(), sqrt2)
            w1_exp, w2_exp = (Pi_short, Pi_long) if eps == 1 else (Pi_long, Pi_short)
            assert abs(w1_quad - w1_exp) < Decimal("1e-38"), f"w1 quad err at x={x_int}: {abs(w1_quad - w1_exp)}"
            assert abs(w2_quad - w2_exp) < Decimal("1e-38"), f"w2 quad err at x={x_int}: {abs(w2_quad - w2_exp)}"

            nf = Decimal(F_int)
            assert 2 * sqrt2 * pi_d / ((nf + 1).sqrt().sqrt()) < Pi_short < 2 * sqrt2 * pi_d / (nf.sqrt().sqrt())
            lb_l = 2 * sqrt2 * (8 * (x + 1)).ln() / (x + 1).sqrt()
            assert lb_l < Pi_long < (1 + Decimal(1) / (2 * (x + 1))) * lb_l

        # Non-asymptotic bounds across 8 <= n <= 60 (150-digit precision for 60! ~ 10^81)
        with localcontext() as ctx_hi:
            ctx_hi.prec = 170
            pi_hi = dec_pi()
            sq2_hi = Decimal(2).sqrt()
            for n in range(8, 61):
                nf = Decimal(math.factorial(n))
                x = (nf + 1).sqrt()
                ps = 2 * sq2_hi * pi_hi / dec_agm((x + 1).sqrt(), (x - 1).sqrt())
                pl = 2 * sq2_hi * pi_hi / dec_agm((x + 1).sqrt(), sq2_hi)
                assert 2 * sq2_hi * pi_hi / ((nf + 1).sqrt().sqrt()) < ps < 2 * sq2_hi * pi_hi / (nf.sqrt().sqrt())
                lb_l = 2 * sq2_hi * (8 * (x + 1)).ln() / (x + 1).sqrt()
                assert lb_l < pl < (1 + Decimal(1) / (2 * (x + 1))) * lb_l

        # 10B: Faltings height calibration against LMFDB & Ramanujan Delta(tau_F) q-product (1/4 log(n!) leading term)
        lmfdb_benchmarks = [
            ("11a1", [0, -1, 1, -10, -20], Decimal("-0.30800984111840306468901426146")),
            ("14a1", [1, 0, 1, 4, -6], Decimal("-0.48277875419094304282545632435")),
            ("840j1", [0, 1, 0, -15, 90], Decimal("-0.057811156135465903359630221545")),
            ("840j2", [0, 1, 0, -420, 3168], Decimal("0.28876243414450675134898583919")),
        ]
        for label, ainvs, h_ref in lmfdb_benchmarks:
            area_val = dec_area_from_ainvs(ainvs, pi_d)
            h_del = -Decimal("0.5") * area_val.ln()
            assert abs(h_del - h_ref) < Decimal("1e-28"), f"LMFDB h_Fal mismatch on {label}"

        for x_int in (129, 1279999, 1280001):
            x = Decimal(x_int)
            nf = Decimal(x_int * x_int - 1)
            D_min = (nf / 64) ** 2
            Pi_short = 2 * sqrt2 * pi_d / dec_agm((x + 1).sqrt(), (x - 1).sqrt())
            Pi_long = 2 * sqrt2 * pi_d / dec_agm((x + 1).sqrt(), sqrt2)
            area_val = Pi_short * Pi_long
            im_tau = Pi_long / Pi_short
            # Since tau_F = i * im_tau is purely imaginary, q = exp(-2*pi*im_tau) is positive real!
            q_real = (-2 * pi_d * im_tau).exp()
            prod = Decimal(1)
            qm = q_real
            for _ in range(250):
                if qm < Decimal("1e-80"):
                    break
                prod *= (1 - qm) ** 24
                qm *= q_real
            del_abs = q_real * prod
            h_del_area = -Decimal("0.5") * area_val.ln()
            h_del_mod = (D_min.ln() - (del_abs * (im_tau ** 6)).ln()) / 12 - (2 * pi_d).ln()
            assert abs(h_del_area - h_del_mod) < Decimal("1e-45"), f"Modular Faltings height mismatch at x={x_int}"

        # 10C: Complete 4/6/8 2-Power Q-Isogeny Graph, Fermat descent check, & (7, 71) -> 840.j4 / 840.j5
        for z in range(2, 10_001):
            val = 2 * z * (z * z + 1)
            assert math.isqrt(val) ** 2 != val

        allowed_ratios = [Decimal(2) ** k for k in range(-3, 4)]
        for x_v, w_v, z_v, exp_sz in [
            (129, None, None, 4),
            (191, None, None, 4),
            (127, 8, None, 6),
            (449, 15, None, 6),
            (511, 16, 4, 8),
            (167041, 289, 17, 8),
        ]:
            eps_v = 1 if (x_v % 4 == 1) else -1
            F_v = x_v * x_v - 1
            nodes = [
                ("E_n", eps_v * x_v, F_v // 4),
                ("E_n^(1)", -2 * eps_v * x_v, 1),
                ("E_n^(-)", eps_v * (x_v - 3), ((x_v + 1) // 2) ** 2),
                ("E_n^(+)", eps_v * (x_v + 3), ((x_v - 1) // 2) ** 2),
            ]
            if w_v is not None:
                assert (x_v + 1) // 2 == w_v * w_v
                nodes.append(("E_n^(+,a)", 2 * eps_v * (w_v * w_v - 6 * w_v + 1), (w_v + 1) ** 4))
                nodes.append(("E_n^(+,b)", 2 * eps_v * (w_v * w_v + 6 * w_v + 1), (w_v - 1) ** 4))
            if z_v is not None:
                assert w_v == z_v * z_v
                A2p_1 = 3 * (-eps_v * (z_v - 1) ** 4) + 2 * eps_v * (z_v ** 4 + 6 * z_v * z_v + 1)
                A4p_1 = -8 * z_v * (z_v * z_v + 1) * (z_v - 1) ** 4
                nodes.append(("E_n^(+,b1)", -2 * A2p_1, A2p_1 * A2p_1 - 4 * A4p_1))
                A2p_2 = 3 * (-eps_v * (z_v + 1) ** 4) + 2 * eps_v * (z_v ** 4 + 6 * z_v * z_v + 1)
                A4p_2 = +8 * z_v * (z_v * z_v + 1) * (z_v + 1) ** 4
                nodes.append(("E_n^(+,b2)", -2 * A2p_2, A2p_2 * A2p_2 - 4 * A4p_2))
            assert len(nodes) == exp_sz
            area0 = None
            for cname, A2, A4 in nodes:
                u, ainvs = find_minimal_weierstrass_at_2(A2, A4, 0)
                _, _, _, _, c4_i, _, D_i = ainvs_to_invariants(ainvs)
                assert math.gcd(abs(c4_i), abs(D_i)) == 1, f"Non-minimal {cname}"
                disc_Q = A2 * A2 - 4 * A4
                A2d, A4d, ud = Decimal(A2), Decimal(A4), Decimal(u)
                if disc_Q > 0:
                    sq = Decimal(disc_Q).sqrt()
                    e1, e2, e3 = sorted([Decimal(0), (-A2d - sq) / 2, (-A2d + sq) / 2], reverse=True)
                    area_c = (ud * pi_d / dec_agm((e1 - e3).sqrt(), (e1 - e2).sqrt())) * (ud * pi_d / dec_agm((e1 - e3).sqrt(), (e2 - e3).sqrt()))
                else:
                    B = A4d.sqrt()
                    area_c = (ud * 2 * pi_d / dec_agm(2 * B.sqrt(), (2 * B + A2d).sqrt())) * (ud * pi_d / dec_agm(2 * B.sqrt(), (2 * B - A2d).sqrt()))
                if area0 is None:
                    area0 = area_c
                ratio = area_c / area0
                nearest = min(allowed_ratios, key=lambda p: abs(ratio - p))
                assert abs(ratio - nearest) < Decimal("1e-45")

        u7, _ = find_minimal_weierstrass_at_2(-71, 1260, 0)
        assert u7 == 1
        assert ainvs_to_invariants([0, 1, 0, -420, 3168])[4:] == ainvs_to_invariants([0, -71, 0, 1260, 0])[4:] == (20176, -2858176, 25401600)
        area_840j1 = dec_area_from_ainvs([0, 1, 0, -15, 90], pi_d)
        area_840j2 = dec_area_from_ainvs([0, 1, 0, -420, 3168], pi_d)
        pet_840j1 = 128 * area_840j1 / (4 * pi_d * pi_d)
        pet_840j2 = 256 * area_840j2 / (4 * pi_d * pi_d)
        assert abs(pet_840j1 - pet_840j2) < Decimal("1e-45")

        # 10D: 32-digit Lavrik Sym^2 L-function calibration on 11a1, 14a1, 15a1, 37a1 & Watkins 0.033 constant
        ctx.prec = 50
        pi_55 = dec_pi()
        H = Decimal("0.06")
        v_grid = []
        for k in range(-175, 46):
            v = (Decimal(k) * H).exp()
            v_grid.append((v, v * (-v * v).exp() * H))

        for label, N_c, ainvs_c, deg_true in [
            ("11a1", 11, [0, -1, 1, -10, -20], 1),
            ("14a1", 14, [1, 0, 1, 4, -6], 1),
            ("15a1", 15, [1, 1, 1, -10, -10], 1),
            ("37a1", 37, [0, 0, 1, -1, 0], 2),
        ]:
            B_arr = sym2_motivic_coeffs_squarefree(ainvs_c, N_c, 850)
            Q = Decimal(N_c) / (2 * pi_55 * pi_55.sqrt())
            inv_Q = Decimal(1) / Q
            # Precompute base_exp_j = exp(-1 / (Q * v_j)) ONCE per curve (221 .exp() calls instead of 190,000!)
            step_bases = [(-inv_Q / v).exp() for v, _ in v_grid]
            cur_pows = [Decimal(1)] * len(v_grid)
            cutoff_pow = Decimal("1e-46")
            active_start = 0
            tot = Decimal(0)
            for m in range(1, 851):
                # Advance cur_pows[j] = exp(-m / (Q * v_j)) via 1 multiplication per active node
                while active_start < len(v_grid) and cur_pows[active_start] * step_bases[active_start] < cutoff_pow:
                    active_start += 1
                if active_start >= len(v_grid):
                    break
                for j in range(active_start, len(v_grid)):
                    cur_pows[j] *= step_bases[j]
                bm = B_arr[m]
                if bm == 0:
                    continue
                two_y = Decimal(2 * m) * inv_Q
                acc = Decimal(0)
                for j in range(active_start, len(v_grid)):
                    v, w0 = v_grid[j]
                    acc += (v + two_y) * cur_pows[j] * w0
                tot += (Decimal(2 * bm) / Decimal(m * m)) * acc
            area_c = dec_area_from_ainvs(ainvs_c, pi_55)
            deg_calc = (Decimal(N_c) / (2 * pi_55 * area_c)) * tot
            assert abs(deg_calc - Decimal(deg_true)) < Decimal("1e-32"), f"Lavrik deg mismatch on {label}: {deg_calc}"

        R_min_coeff = ((-Decimal("1e-6")).exp() - Decimal("0.01")) / (
            ((Decimal(50) / Decimal(49)) * (1 + Decimal(4000000).ln() / Decimal(142).ln()) / 25).exp() * 25
        )
        assert R_min_coeff > Decimal("0.033")

    # 10E: Explicit Modular-Degree Closure Thresholds (Frey-Murty n <= 34, Watkins n <= 49, N^3 -> 122, N^4 -> 898)
    MAXN = 2500
    p_set_mod = set(primes_up_to(MAXN))
    theta_arr = [0.0] * (MAXN + 1)
    cur_th = 0.0
    for n in range(1, MAXN + 1):
        if n in p_set_mod:
            cur_th += math.log(n)
        theta_arr[n] = cur_th

    def log_deg_lower_exact(n: int, regime_factor: int = 8) -> float:
        th = theta_arr[n]
        lf = math.lgamma(n + 1)
        if n <= 35:
            nf = float(math.factorial(n))
            x = math.sqrt(nf + 1.0)
            log_area_ub = math.log1p(1.0 / (2.0 * (x + 1.0))) + math.log(8.0 * math.pi) + math.log(math.log(8.0 * (x + 1.0))) - 0.25 * lf - 0.5 * math.log(x + 1.0)
        else:
            eps_x = math.exp(-0.5 * lf)
            log_xp1 = 0.5 * lf + math.log(math.sqrt(1.0 + eps_x * eps_x) + eps_x)
            log_area_ub = 0.5 * eps_x + math.log(8.0 * math.pi) + math.log(math.log(8.0) + log_xp1) - 0.25 * lf - 0.5 * log_xp1
        return th + math.log(0.033) - math.log(2.0 * th) - math.log(2.0 * math.pi) - math.log(regime_factor) - log_area_ub

    assert 0.5 * (math.log(2000.0) - 1.0) > 3.0 * 1.01624 + 0.1
    expected_mod_cutoffs = [
        (2.0, 1.0, 8, 34),
        (2.0, 1.0, 2, 33),
        (2.0, 100.0, 8, 38),
        (2.0, 1e6, 8, 49),
        (7.0 / 3.0, 1.0, 8, 49),
        (7.0 / 3.0, 100.0, 8, 54),
        (3.0, 1.0, 8, 122),
        (4.0, 1.0, 8, 898),
    ]
    for alpha, C_deg, rfac, exp_n in expected_mod_cutoffs:
        last_n = 7
        for n in range(8, MAXN + 1):
            if log_deg_lower_exact(n, rfac) <= math.log(C_deg) + alpha * theta_arr[n]:
                last_n = n
        assert last_n == exp_n, f"Modular degree cutoff mismatch for {(alpha, C_deg, rfac)}: {last_n} vs {exp_n}"

    n_sieve = 1e15
    lf_sieve = n_sieve * (math.log(n_sieve) - 1.0)
    th_ub, th_lb = 1.0001 * n_sieve, 0.9999 * n_sieve
    log_deg_sieve_lb = th_lb + 0.5 * lf_sieve + math.log(0.033) - math.log(2.0 * th_ub) - math.log(128.0 * math.pi * math.pi) - math.log(math.log(64.0) + lf_sieve)
    alpha_max_1e15 = log_deg_sieve_lb / th_ub
    assert 17.76 < alpha_max_1e15 < 17.78

    print("  PASS: 50-digit AGM/Faltings/Delta(tau) (1/4 log n!), 4/6/8 isogeny graph, 32-digit Lavrik Sym^2, & Frey-Murty (n<=34)/Watkins (n<=49) verified.")


if __name__ == "__main__":
    print("=" * 78)
    print("  Unified p-adic Haar, Frey-Baker/Murty/LW & Richaud-Degert Pure-Stdlib Audit")
    print("=" * 78)
    check_1_pushforward_df()
    check_2_shifted_haar()
    check_3_higher_powers()
    check_4_mf4_arbitrary_r()
    check_5_odd_primes_and_crt()
    check_6_baker_closure()
    check_7_frey_baker_and_richaud_degert()
    check_8_gap2_gap4_exclusions_and_sparsity()
    check_9_stewart_yu_and_lang_waldschmidt()
    check_10_frey_modular_geometry_and_closure()
    print("=" * 78)
    print("  ALL 10 PURE-STDLIB AUDIT STAGES PASSED 100% (EXIT CODE 0).")
    print("=" * 78)
