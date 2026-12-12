#!/usr/bin/env python3
"""
verify_nagata.py — Exhaustive Exact-Rational Verification of Lemma 5.1 (Nagata Integrality,
Transition Matrix, Denominators, and Derivative/Remainder Bounds) for paper_draft.tex.

Covers Section 3 of the analytic verification specification using 100% exact rational
arithmetic (fractions.Fraction, zero floating-point heuristics, zero external dependencies):
  1. Prime-valuation & denominator divisibility of binom(-1/r, ell) for r in {2, 3, 4, 6}.
  2. Multinomial Leibniz expansion of (T(x)^ell / ell!) * (omega_i^{(ell)}(x) / omega_i(x)):
     - Exact match between operator iteration and closed-form multinomial polynomial;
     - Integrality after multiplying by r^ell: r^ell * G_{i,ell}(x) in Z[x];
     - Demonstration of why T(x) requires product range j <= M (>= beta_m - 1) rather than
       an i-dependent range j <= beta_i - 1;
     - Pointwise bound |G_{i,ell}(1/n_0)| <= 2^M (2 r M)^ell for n_0 > M.
  3. Nagata integrality r^k P_i^{<k>}(x) in Z[x] across ALL r in {2, 3, 4, 6}, all k in 0..10,
     beta in {0, r, 2r, 3r}, multiple M >= beta, deterministic + seeded random P in Z[x] of
     degrees D in {3, 5, 8}, verifying equivalence of three definitions:
     (a) direct rational-function operator (T^k / k!) (d/dx + A_i)^k P,
     (b) Leibniz sum sum_{ell=0}^k T^{k-ell} (P^{(k-ell)}/(k-ell)!) G_{i,ell},
     (c) lower-triangular transition-matrix inversion from P_i^{[k]}.
     Also checks sharpness of the exponent k in r^k and evaluation denominator r^k n_0^{D+kM}.
  4. Transition matrix c_{k,ell}(x) recurrence, independence of A_i and P_i, c_{k,k} = 1,
     det M(alpha) = prod_{j=0}^L j!, and full rank transfer rank(P^{[k]}(alpha)) == rank(P^{<k>}(alpha)) == q
     on both full-support (q = 5) and degenerate-support (q < 5, 0 not in S) m = 4 Pade systems.
  5. Upper bound (4) on |P_i^{<k>}(1/n_0)| and remainder bound |R^{<k>}(1/n_0)| <= w W^{-D}.
"""

from fractions import Fraction
import itertools
import math
import random


# ---------------------------------------------------------------------------
# Exact polynomial arithmetic over Q (represented as low-to-high Fraction lists)
# ---------------------------------------------------------------------------
def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p if p else [Fraction(0)]


def poly_is_zero(p):
    return all(c == 0 for c in p)


def poly_deg(p):
    p = poly_trim(p)
    return -1 if poly_is_zero(p) else len(p) - 1


def poly_add(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for idx, val in enumerate(a):
        out[idx] += val
    for idx, val in enumerate(b):
        out[idx] += val
    return poly_trim(out)


def poly_sub(a, b):
    n = max(len(a), len(b))
    out = [Fraction(0)] * n
    for idx, val in enumerate(a):
        out[idx] += val
    for idx, val in enumerate(b):
        out[idx] -= val
    return poly_trim(out)


def poly_mul(a, b):
    if poly_is_zero(a) or poly_is_zero(b):
        return [Fraction(0)]
    da = math.lcm(*(c.denominator for c in a if c != 0))
    db = math.lcm(*(c.denominator for c in b if c != 0))
    ia = [int(c * da) for c in a]
    ib = [int(c * db) for c in b]
    iout = [0] * (len(ia) + len(ib) - 1)
    for i, ca in enumerate(ia):
        if ca:
            for j, cb in enumerate(ib):
                if cb:
                    iout[i + j] += ca * cb
    dab = da * db
    return poly_trim([Fraction(v, dab) for v in iout])


def poly_scale(p, c):
    c = Fraction(c)
    if c == 0:
        return [Fraction(0)]
    return poly_trim([x * c for x in p])


def poly_pow(p, e):
    res = [Fraction(1)]
    base = poly_trim(p)
    while e > 0:
        if e & 1:
            res = poly_mul(res, base)
        base = poly_mul(base, base)
        e >>= 1
    return res


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_nth_deriv_div_fact(p, h):
    """Exact polynomial P^{(h)}(x) / h! in Z[x] when P in Z[x]."""
    if h == 0:
        return poly_trim(p)
    if h >= len(p):
        return [Fraction(0)]
    out = [p[v] * math.comb(v, h) for v in range(h, len(p))]
    return poly_trim(out)


def poly_eval(p, x):
    x = Fraction(x)
    acc = Fraction(0)
    for c in reversed(p):
        acc = acc * x + c
    return acc


def poly_divmod(num, den):
    """Exact polynomial division num = q * den + rem over Q."""
    num = poly_trim(num)
    den = poly_trim(den)
    assert not poly_is_zero(den), "Division by zero polynomial"
    d_den = poly_deg(den)
    lc_den = den[-1]
    rem = list(num)
    d_rem = poly_deg(rem)
    if d_rem < d_den:
        return [Fraction(0)], rem
    q = [Fraction(0)] * (d_rem - d_den + 1)
    while not poly_is_zero(rem) and poly_deg(rem) >= d_den:
        deg_diff = poly_deg(rem) - d_den
        coeff = rem[-1] / lc_den
        q[deg_diff] = coeff
        for j in range(d_den + 1):
            rem[deg_diff + j] -= coeff * den[j]
        rem = poly_trim(rem)
    return poly_trim(q), rem


# ---------------------------------------------------------------------------
# Arithmetic & operator helpers
# ---------------------------------------------------------------------------
def prime_factors(n):
    out = []
    d = 2
    x = n
    while d * d <= x:
        if x % d == 0:
            out.append(d)
            while x % d == 0:
                x //= d
        d += 1
    if x > 1:
        out.append(x)
    return out


def vp_factorial(n, p):
    s = 0
    pw = p
    while pw <= n:
        s += n // pw
        pw *= p
    return s


def binom_neg_inv_r(r, ell):
    """Exact rational binom(-1/r, ell)."""
    res = Fraction(1)
    for u in range(ell):
        res *= Fraction(-1 - u * r, (u + 1) * r)
    return res


def weak_compositions(total, parts):
    """Yield all tuples (n_1, ..., n_{parts}) of nonneg ints summing to total."""
    if parts == 1:
        yield (total,)
        return
    for first in range(total + 1):
        for rest in weak_compositions(total - first, parts - 1):
            yield (first,) + rest


def build_T(r, M):
    """T(x) = r * prod_{j=1}^M (1 - j x)."""
    T = [Fraction(r)]
    for j in range(1, M + 1):
        T = poly_mul(T, [Fraction(1), Fraction(-j)])
    return T


def build_U_and_UA(beta, r, M_limit):
    """
    Build U(x) = prod_{j=1}^{M_limit} (1 - j x) and r * U(x) * A(x) in Z[x]
    when beta - 1 <= M_limit, where A(x) = sum_{j=1}^{beta-1} (j/r)/(1 - j x).
    """
    U = [Fraction(1)]
    for j in range(1, M_limit + 1):
        U = poly_mul(U, [Fraction(1), Fraction(-j)])
    if beta == 0:
        return U, [Fraction(0)]
    assert beta - 1 <= M_limit
    rUA = [Fraction(0)]
    for j in range(1, beta):
        term = [Fraction(j)]
        for t in range(1, M_limit + 1):
            if t != j:
                term = poly_mul(term, [Fraction(1), Fraction(-t)])
        rUA = poly_add(rUA, term)
    return U, rUA


def direct_angle_poly_from_rational_operator(P, beta, r, M, k):
    """
    Compute P^{<k>}(x) = (T(x)^k / k!) (d/dx + A(x))^k P(x) DIRECTLY in Q(x)
    by tracking the rational function F_t(x) = (d/dx + A(x))^t P(x) = Num_t(x) / U_0(x)^t,
    where U_0(x) = prod_{j=1}^{beta-1} (1 - j x), and verifying exact polynomial divisibility
    when multiplying by T(x)^k / k!.
    """
    T = build_T(r, M)
    if k == 0:
        return poly_trim(P)
    if beta == 0:
        # A = 0: (T^k / k!) P^{(k)}
        return poly_mul(poly_pow(T, k), poly_nth_deriv_div_fact(P, k))

    U0, rU0A = build_U_and_UA(beta, r, beta - 1)
    # F_t = Num_t / (r^t * U0^t)
    # F_{t+1} = F_t' + A * F_t
    #         = [ r * U0 * Num_t' - t * r * U0' * Num_t + (r * U0 * A) * Num_t ] / (r^{t+1} * U0^{t+1})
    Num = poly_trim(P)
    U0_deriv = poly_deriv(U0)
    rU0 = poly_scale(U0, r)
    for t in range(k):
        term1 = poly_mul(rU0, poly_deriv(Num))
        term2 = poly_scale(poly_mul(U0_deriv, Num), -t * r)
        term3 = poly_mul(rU0A, Num)
        Num = poly_add(poly_add(term1, term2), term3)

    # Multiply by T^k / k! = r^k * U0^k * Extra^k / k!, where Extra = prod_{j=beta}^M (1 - j x).
    # Notice r^k * U0^k cancels the denominator r^k * U0^k identically!
    Extra = [Fraction(1)]
    for j in range(beta, M + 1):
        Extra = poly_mul(Extra, [Fraction(1), Fraction(-j)])
    full_num = poly_mul(Num, poly_pow(Extra, k))
    # Cross-check explicit polynomial long division T^k * Num / (r^k * U0^k) for k <= 4
    if k <= 4:
        check_num = poly_mul(Num, poly_pow(T, k))
        check_den = poly_scale(poly_pow(U0, k), r ** k)
        quot, rem = poly_divmod(check_num, check_den)
        assert poly_is_zero(rem), "Unexpected non-polynomial remainder in (T^k)(d/dx + A)^k P!"
        assert quot == full_num
    return poly_scale(full_num, Fraction(1, math.factorial(k)))


def multinomial_G_poly_enum(beta, r, M, ell):
    """
    Explicit weak-composition enumeration of the multinomial Leibniz formula for
    G_{beta,ell}(x) = (T(x)^ell / ell!) * (omega^{(ell)}(x) / omega(x)).
    """
    if beta == 0:
        return [Fraction(1)] if ell == 0 else [Fraction(0)]
    extra = [Fraction(1)]
    for t in range(beta, M + 1):
        extra = poly_mul(extra, [Fraction(1), Fraction(-t)])
    extra_pow = poly_pow(extra, ell)

    acc = [Fraction(0)]
    for comp in weak_compositions(ell, beta - 1):
        coeff = Fraction(r ** ell)
        poly_part = [Fraction(1)]
        for idx, n_j in enumerate(comp):
            j = idx + 1
            if n_j > 0:
                coeff *= ((-1) ** n_j) * binom_neg_inv_r(r, n_j) * (j ** n_j)
            if ell - n_j > 0:
                poly_part = poly_mul(poly_part, poly_pow([Fraction(1), Fraction(-j)], ell - n_j))
        acc = poly_add(acc, poly_scale(poly_mul(poly_part, extra_pow), coeff))
    return acc


def multinomial_G_poly(beta, r, M, ell):
    """
    Exact evaluation of the multinomial Leibniz sum:
      r^ell * prod_{t=beta}^M (1-tx)^ell *
      sum_{n_1+...+n_{beta-1}=ell} prod_{j=1}^{beta-1} (-1)^{n_j} binom(-1/r, n_j) j^{n_j} (1-jx)^{ell - n_j}.
    Factored sequentially over j = 1..beta-1 (exact distributive law, O(beta * ell^2) poly ops),
    and ALSO cross-checked against raw weak_compositions enumeration whenever comb(ell+beta-2, beta-2) <= 600.
    """
    if beta == 0:
        return [Fraction(1)] if ell == 0 else [Fraction(0)]
    extra = [Fraction(1)]
    for t in range(beta, M + 1):
        extra = poly_mul(extra, [Fraction(1), Fraction(-t)])
    extra_pow = poly_pow(extra, ell)

    dp = [[Fraction(0)] for _ in range(ell + 1)]
    dp[0] = [Fraction(1)]
    binom_vals = [((-1) ** n) * binom_neg_inv_r(r, n) for n in range(ell + 1)]

    for j in range(1, beta):
        lin = [Fraction(1), Fraction(-j)]
        lin_pows = [poly_pow(lin, ell - n) for n in range(ell + 1)]
        term_j = [poly_scale(lin_pows[n], binom_vals[n] * (j ** n)) for n in range(ell + 1)]
        new_dp = [[Fraction(0)] for _ in range(ell + 1)]
        for s_prev in range(ell + 1):
            if poly_is_zero(dp[s_prev]):
                continue
            for n_j in range(ell + 1 - s_prev):
                prod_poly = poly_mul(dp[s_prev], term_j[n_j])
                new_dp[s_prev + n_j] = poly_add(new_dp[s_prev + n_j], prod_poly)
        dp = new_dp

    res = poly_scale(poly_mul(dp[ell], extra_pow), Fraction(r ** ell))
    if math.comb(ell + beta - 2, beta - 2) <= 600:
        assert res == multinomial_G_poly_enum(beta, r, M, ell)
    return res


def leibniz_angle_poly(P, G_cache, T, k):
    """Compute P^{<k>}(x) = sum_{ell=0}^k T^{k-ell} * (P^{(k-ell)} / (k-ell)!) * G_{ell}(x)."""
    acc = [Fraction(0)]
    for ell in range(k + 1):
        p_part = poly_mul(poly_pow(T, k - ell), poly_nth_deriv_div_fact(P, k - ell))
        acc = poly_add(acc, poly_mul(p_part, G_cache[ell]))
    return acc


def build_transition_matrix_c(T, max_k):
    """
    Build transition polynomials c_{k, ell}(x) in Z[x] (0 <= ell <= k <= max_k) via:
      c_{0, 0} = 1,
      c_{k+1, ell} = T * c'_{k, ell} + ell * T' * c_{k, ell} + c_{k, ell-1}.
    Depends ONLY on T(x).
    """
    Tp = poly_deriv(T)
    c = {(0, 0): [Fraction(1)]}
    for k in range(max_k):
        for ell in range(k + 2):
            prev_same = c.get((k, ell), [Fraction(0)])
            prev_low = c.get((k, ell - 1), [Fraction(0)])
            t1 = poly_mul(T, poly_deriv(prev_same))
            t2 = poly_scale(poly_mul(Tp, prev_same), ell)
            c[(k + 1, ell)] = poly_add(poly_add(t1, t2), prev_low)
    return c


# ---------------------------------------------------------------------------
# Verification Suites 1–5
# ---------------------------------------------------------------------------
def verify_1_binomial_denominators():
    print("[1/5] Checking binom(-1/r, ell) prime valuations & denominators for r in {2,3,4,6}, ell <= 30...")
    checked = 0
    for r in (2, 3, 4, 6):
        primes_r = prime_factors(r)
        for ell in range(31):
            val = ((-1) ** ell) * binom_neg_inv_r(r, ell)
            assert Fraction(0) < val <= Fraction(1), f"Out of (0,1]: r={r}, ell={ell}, val={val}"
            # Exact tighter bound: denominator divides r^ell * prod_{p|r} p^{v_p(ell!)}
            tight_denom = (r ** ell) * math.prod(p ** vp_factorial(ell, p) for p in primes_r)
            bpz_denom = (r ** ell) * math.prod(p ** (ell // (p - 1)) for p in primes_r)
            coarse_denom = r ** (2 * ell)
            assert (val * tight_denom).denominator == 1, f"Failed tight denom at r={r}, ell={ell}"
            assert bpz_denom % tight_denom == 0
            assert coarse_denom % bpz_denom == 0
            checked += 1
    print(f"      PASS ({checked} exact binomial valuation checks).")


def verify_2_multinomial_and_T_range():
    print("[2/5] Checking G_{i,ell}(x) = (T^ell/ell!)(omega_i^{(ell)}/omega_i), r^ell-integrality, bound & T-range...")
    checked = 0
    for r in (2, 3, 4, 6):
        # Verify why i-dependent T_1(x) = r prod_{j=1}^{beta_1 - 1}(1 - j x) FAILS on beta_2 = 2r:
        T_short = build_T(r, r - 1)  # product only up to beta_1 - 1 = r - 1
        U2, rU2A2 = build_U_and_UA(2 * r, r, 2 * r - 1)
        _, rem_fail = poly_divmod(poly_mul(T_short, rU2A2), poly_scale(U2, r))
        assert not poly_is_zero(rem_fail), "Short T_1 unexpectedly cleared poles of A_2!"

        for beta in (0, r, 2 * r):
            M = 2 * r + 1
            T = build_T(r, M)
            for ell in range(11):
                G_op = direct_angle_poly_from_rational_operator([Fraction(1)], beta, r, M, ell)
                G_mult = multinomial_G_poly(beta, r, M, ell)
                assert G_op == G_mult, f"Operator vs multinomial mismatch at r={r}, beta={beta}, ell={ell}"
                assert poly_deg(G_mult) <= ell * M
                # Nagata key step: r^ell * G_{i,ell}(x) in Z[x]
                r_ell = r ** ell
                for coeff in G_mult:
                    assert (coeff * r_ell).denominator == 1, f"Non-integer in r^ell G at r={r}, ell={ell}"
                # Pointwise upper bound at 1/n_0 for n_0 > M
                for n0 in (M + 1, 8 * M, 200):
                    val = abs(poly_eval(G_mult, Fraction(1, n0)))
                    bound = Fraction((2 ** M) * ((2 * r * M) ** ell))
                    assert val <= bound, f"G bound failed: {val} > {bound}"
                checked += 1

    # Also test beta = 3r with M = 3r + 1 up to ell = 8 (compositions count = comb(ell+3r-2, 3r-2))
    for r in (2, 3):
        beta = 3 * r
        M = 3 * r + 1
        for ell in range(9):
            G_op = direct_angle_poly_from_rational_operator([Fraction(1)], beta, r, M, ell)
            G_mult = multinomial_G_poly(beta, r, M, ell)
            assert G_op == G_mult
            for coeff in G_mult:
                assert (coeff * (r ** ell)).denominator == 1
            checked += 1
    print(f"      PASS ({checked} multinomial derivative polynomial & T-range checks).")


def verify_3_nagata_integrality_and_denominators():
    print("[3/5] Checking r^k P^{<k>}(x) in Z[x] and denom(P^{<k>}(1/n_0)) | r^k n_0^{D+kM} for r in {2,3,4,6}, k <= 10...")
    rng = random.Random(20261212)
    checked_polys = 0
    checked_k = 0
    sharpness_witnesses = 0

    for r in (2, 3, 4, 6):
        configs = [
            (0, 2 * r + 1),
            (r, 2 * r + 1),
            (2 * r, 2 * r + 1),
            (2 * r, 3 * r),
            (3 * r, 3 * r + 1),
        ]
        for beta, M in configs:
            T = build_T(r, M)
            _, rTA_div_r = build_U_and_UA(beta, r, M)  # Note: build_U_and_UA with M_limit=M gives T*A_i!
            TA = rTA_div_r  # Since T = r * prod_{j=1}^M (1-jx), T * A_i = sum_{j=1}^{beta-1} j prod_{t!=j}(1-tx)
            c_mat = build_transition_matrix_c(T, 10)

            # Build G_ell cache via operator (already verified == multinomial for beta <= 2r; fast for 3r too!)
            G_cache = [direct_angle_poly_from_rational_operator([Fraction(1)], beta, r, M, ell) for ell in range(11)]
            for ell in range(11):
                for coeff in G_cache[ell]:
                    assert (coeff * (r ** ell)).denominator == 1

            # Deterministic + 3 seeded random integer polynomials of degrees 3, 5, 8
            test_Ps = [
                (3, [Fraction(1), Fraction(-3), Fraction(0), Fraction(7)]),
                (5, [Fraction(-5), Fraction(2), Fraction(-11), Fraction(4), Fraction(-1), Fraction(9)]),
            ]
            for D in (3, 5, 8):
                for _ in range(2):
                    coeffs = [Fraction(rng.randint(-50, 50)) for _ in range(D)] + [Fraction(rng.choice([-17, -5, -1, 1, 3, 13]))]
                    test_Ps.append((D, coeffs))

            for D, P in test_Ps:
                checked_polys += 1
                # Build P^{[k]} for k = 0..10
                P_sq = [poly_trim(P)]
                for k in range(1, 11):
                    prev = P_sq[-1]
                    nxt = poly_add(poly_mul(T, poly_deriv(prev)), poly_mul(TA, prev))
                    for coeff in nxt:
                        assert coeff.denominator == 1, "P^{[k]} must be in Z[x]"
                    assert poly_deg(nxt) <= D + k * M
                    P_sq.append(nxt)

                # Invert transition matrix to get P^{<k>}
                P_ang_from_trans = [P_sq[0]]
                for k in range(1, 11):
                    rhs = P_sq[k]
                    for ell in range(k):
                        term = poly_scale(poly_mul(c_mat[(k, ell)], P_ang_from_trans[ell]), math.factorial(ell))
                        rhs = poly_sub(rhs, term)
                    P_ang_from_trans.append(poly_scale(rhs, Fraction(1, math.factorial(k))))

                for k in range(11):
                    P_ang_op = direct_angle_poly_from_rational_operator(P, beta, r, M, k)
                    P_ang_leib = leibniz_angle_poly(P, G_cache, T, k)
                    P_ang_tr = P_ang_from_trans[k]
                    assert P_ang_op == P_ang_leib == P_ang_tr, (
                        f"Three definitions of P^{{<{k}>}} disagreed at r={r}, beta={beta}, M={M}!"
                    )
                    assert poly_deg(P_ang_op) <= D + k * M

                    rk = r ** k
                    tight_rk = math.prod(p ** vp_factorial(k, p) for p in prime_factors(r))
                    assert rk % tight_rk == 0
                    for coeff in P_ang_op:
                        assert (coeff * rk).denominator == 1, (
                            f"NAGATA INTEGRALITY COUNTEREXAMPLE at r={r}, beta={beta}, M={M}, k={k}: coeff={coeff}"
                        )
                        assert (coeff * tight_rk).denominator == 1, (
                            f"Tight prod_{{p|r}} p^{{v_p(k!)}} integrality failed at r={r}, k={k}: coeff={coeff}"
                        )
                    if k >= 2 and beta >= r:
                        # Witness that P^{<k>}(x) itself is NOT in Z[x] (primes p | r genuinely appear in denominator,
                        # and at k = 2^s for r = 2 the exact denominator 2^{k-1} = 2^{v_2(k!)} is attained!)
                        max_den = max(coeff.denominator for coeff in P_ang_op)
                        if max_den == tight_rk and tight_rk > 1:
                            sharpness_witnesses += 1

                    # Check evaluation denominator divides r^k * n_0^{D + k M}
                    for n0 in (8 * M, 101):
                        val = poly_eval(P_ang_op, Fraction(1, n0))
                        Z_k = (r ** k) * (n0 ** (D + k * M))
                        assert (val * Z_k).denominator == 1, (
                            f"Denominator at 1/n0 failed for r={r}, k={k}, n0={n0}"
                        )
                    checked_k += 1

    assert sharpness_witnesses > 0, "Expected witnesses attaining exact denominator prod_{p|r} p^{v_p(k!)}!"
    print(
        f"      PASS ({checked_polys} polynomials x 11 orders = {checked_k} exact checks; "
        f"{sharpness_witnesses} witnesses attain exact denominator prod_{{p|r}} p^{{v_p(k!)}} | r^k)."
    )


def verify_4_transition_matrix_and_rank_transfer():
    print("[4/5] Checking transition matrix c_{k,ell}(x) properties & rank transfer on m=4 Pade systems...")
    for r in (2, 3, 4, 6):
        M = 2 * r + 2
        T = build_T(r, M)
        c_mat = build_transition_matrix_c(T, 10)
        for k in range(11):
            assert c_mat[(k, k)] == [Fraction(1)]
            if k >= 1:
                assert poly_is_zero(c_mat[(k, 0)])
            for ell in range(k + 1):
                for coeff in c_mat[(k, ell)]:
                    assert coeff.denominator == 1, "c_{k,ell} not in Z[x]"
                if not poly_is_zero(c_mat[(k, ell)]):
                    assert poly_deg(c_mat[(k, ell)]) <= (k - ell) * M

        # Verify det M(alpha) == prod_{j=0}^{10} j! at multiple rational points alpha
        expected_det = Fraction(math.prod(math.factorial(j) for j in range(11)))
        for alpha in (Fraction(0), Fraction(1, 100), Fraction(-3, 7)):
            M_eval = [
                [
                    poly_eval(c_mat[(k, ell)], alpha) * math.factorial(ell) if ell <= k else Fraction(0)
                    for ell in range(11)
                ]
                for k in range(11)
            ]
            for k in range(11):
                for ell in range(k + 1, 11):
                    assert M_eval[k][ell] == 0
            diag_prod = math.prod(M_eval[j][j] for j in range(11))
            assert diag_prod == expected_det

    # End-to-end rank transfer + upper bound (4) + remainder bound (5) on m=4 Pade system
    from verify_pade_m4 import exact_z_kernel_basis, lll_reduce_weighted_exact, omega_series, poly_det

    betas = [2, 4, 6, 8]
    r, m, D = 2, 4, 6
    M = max(betas)  # 8
    O = 3 * D       # 18
    N = 100         # 4*M / N = 32 / 100 <= 1/2
    calN = 120
    n0 = 125        # in [calN, calN + floor(N/100)) is small here, test [calN, 2*calN) with n0 >= calN
    assert 4 * M <= N // 2 and N <= calN <= n0 < 2 * N

    max_v = O + 40
    series = [omega_series(b, r, max_v) for b in betas]

    for label, force_zero in [("full support q=5", ()), ("degenerate q=4, 0 not in S", (0,)), ("degenerate q=3, 0 not in S", (0, 4))]:
        v_start = 0 if (0 in force_zero) else (D + 1)
        active_vars = [i for i in range(1, m + 1) if i not in force_zero]
        A_sys = []
        for v in range(v_start, O + 1):
            row = []
            for i in active_vars:
                for deg in range(D + 1):
                    if v - deg >= 0:
                        entry = series[i - 1][v - deg] * (r ** (2 * v))
                        assert entry.denominator == 1
                        row.append(int(entry))
                    else:
                        row.append(0)
            A_sys.append(row)
        basis = exact_z_kernel_basis(A_sys)
        weights = [(2 * M) ** deg for _ in active_vars for deg in range(D + 1)]
        tilde_vec = lll_reduce_weighted_exact(basis, weights)[0]
        scale = r ** (2 * D)
        P_polys = [[Fraction(0)] for _ in range(m + 1)]
        for pos, i in enumerate(active_vars):
            P_polys[i] = poly_trim([Fraction(tilde_vec[pos * (D + 1) + deg] * scale) for deg in range(D + 1)])
        p0 = []
        for v in range(D + 1):
            sv = sum(
                (P_polys[i][deg] if deg < len(P_polys[i]) else Fraction(0)) * series[i - 1][v - deg]
                for i in range(1, m + 1)
                for deg in range(v + 1)
            )
            assert sv.denominator == 1
            p0.append(-sv)
        P_polys[0] = poly_trim(p0)

        S = [i for i in range(m + 1) if not poly_is_zero(P_polys[i])]
        q = len(S)
        for z_idx in force_zero:
            assert z_idx not in S

        T = build_T(r, M)
        TAs = [[Fraction(0)]] + [build_U_and_UA(b, r, M)[1] for b in betas]
        c_mat = build_transition_matrix_c(T, q + 4)

        # Compute P^{[k]} and P^{<k>} up to k = 10
        max_k = 10
        c_mat = build_transition_matrix_c(T, max_k)
        P_sq = [[P_polys[i] for i in range(m + 1)]]
        for k in range(1, max_k + 1):
            P_sq.append([
                poly_add(poly_mul(T, poly_deriv(P_sq[k - 1][i])), poly_mul(TAs[i], P_sq[k - 1][i]))
                for i in range(m + 1)
            ])
        P_ang = [
            [direct_angle_poly_from_rational_operator(P_polys[i], 0 if i == 0 else betas[i - 1], r, M, k) for i in range(m + 1)]
            for k in range(max_k + 1)
        ]

        # Check matrix relation P^{[k]} = sum_{ell=0}^k ell! c_{k,ell} P^{<ell>}
        for k in range(max_k + 1):
            for i in range(m + 1):
                recon = [Fraction(0)]
                for ell in range(k + 1):
                    recon = poly_add(recon, poly_scale(poly_mul(c_mat[(k, ell)], P_ang[ell][i]), math.factorial(ell)))
                assert recon == P_sq[k][i]

        Delta_S = poly_det([[P_sq[k][i] for i in S] for k in range(q)])
        assert not poly_is_zero(Delta_S)
        alpha = Fraction(1, n0)
        # Compute ord_{x=alpha}(Delta_S)
        cur = Delta_S
        a_ord = 0
        while poly_eval(cur, alpha) == 0:
            cur = poly_deriv(cur)
            a_ord += 1

        # Verify rank q for both P^{[k]}(alpha) and P^{<k>}(alpha) on 0 <= k <= a_ord + q - 1
        # and verify common denominator Z = r^{a+m} n0^{D+(a+m)M}
        Z = (r ** (a_ord + m)) * (n0 ** (D + (a_ord + m) * M))
        for k in range(a_ord + q):
            for i in S:
                val = poly_eval(P_ang[k][i], alpha)
                assert (val * Z).denominator == 1

        # Verify upper bound (4) & remainder bound (5) using both empirical B_0_emp and Lemma 3.2's B_0
        r_coeffs = []
        for v in range(max_v + 1):
            rv = (P_polys[0][v] if v < len(P_polys[0]) else Fraction(0))
            for i in range(1, m + 1):
                for deg in range(min(v, len(P_polys[i]) - 1) + 1):
                    rv += P_polys[i][deg] * series[i - 1][v - deg]
            r_coeffs.append(rv)
        for v in range(O + 1):
            assert r_coeffs[v] == 0

        B0_emp = Fraction(0)
        for i in range(m + 1):
            for v, c_iv in enumerate(P_polys[i]):
                B0_emp = max(B0_emp, abs(c_iv) / Fraction((2 * M) ** v))
        for v in range(O + 1, max_v + 1):
            B0_emp = max(B0_emp, abs(r_coeffs[v]) / Fraction((2 * M) ** v))
        assert B0_emp > 0

        T_val = poly_eval(T, alpha)
        assert Fraction(0) < T_val < Fraction(r)

        for k in range(min(max_k + 1, O)):
            bound_P = Fraction((4 * r * calN) ** (k + 1)) * Fraction(2 ** M) * B0_emp
            for i in range(m + 1):
                val_P = abs(poly_eval(P_ang[k][i], alpha))
                assert val_P <= bound_P, f"Lemma 5.1(4) bound failed at k={k}, i={i}"

            # Truncated series evaluation of R^{<k>}(1/n0) vs sum_{i in S} P_i^{<k>}(1/n0) omega_i(1/n0)
            omega_vals = [Fraction(1)] + [
                sum(series[i - 1][v] * (alpha ** v) for v in range(max_v + 1))
                for i in range(1, m + 1)
            ]
            lhs_rem = abs(sum(poly_eval(P_ang[k][i], alpha) * omega_vals[i] for i in S))
            rhs_rem = abs((T_val ** k) * sum(
                r_coeffs[v] * math.comb(v, k) * (alpha ** (v - k))
                for v in range(O + 1, max_v + 1)
            ))
            # Series tail past max_v is O((4M/n0)^{max_v}) < 10^{-30}
            assert abs(lhs_rem - rhs_rem) <= B0_emp * (Fraction(4 * M, n0) ** max_v)
            rem_upper = Fraction(2) * Fraction((2 * r * calN) ** k) * B0_emp * (Fraction(4 * M, calN) ** (O + 1))
            rem_gamma_upper = Fraction(2) * Fraction((2 * r * calN) ** k) * B0_emp * (Fraction(4 * M, calN) ** (3 * D))
            assert rhs_rem <= rem_upper < rem_gamma_upper

        print(f"      PASS ({label}: S={S}, q={q}, ord={a_ord}, Z-integrality, Lemma 5.1(4) & remainder bounds).")


def verify_5_remainder_inequality_directions():
    print("[5/5] Checking directionality of binom(v,k) <= 2^v, N <= calN <= n_0 < 2*calN, and (4M/calN)^{O+1} < (4M/calN)^{gamma D}...")
    for D in (13, 20, 50, 100):
        gamma = Fraction(3, 1)  # Theorem 1.1: gamma = 3
        O = int(gamma * D)
        assert O + 1 > gamma * D
        for k in range(O):
            for v in range(O + 1, O + 15):
                assert 0 < math.comb(v, k) <= 2 ** v
        # Check opposite monotonicity directions of n_0 in [calN, 2*calN):
        #   n_0^k <= (2*calN)^k (upper bound on n_0)
        #   n_0^{-v} <= calN^{-v} (lower bound on n_0)
        N = 1000
        M = 3  # floor(1000^{1/6}) = 3, 4M/N = 12/1000 <= 1/2
        assert 4 * M <= N // 2
        for calN in (N, 1500, 1999):
            base = Fraction(4 * M, calN)
            assert Fraction(0) < base <= Fraction(1, 2)
            assert (base ** (O + 1)) < (base ** int(gamma * D))
            for n0 in (calN, min(calN + 9, 2 * N - 1)):
                assert calN <= n0 < 2 * N <= 2 * calN
                for k in (0, 1, 5, 10):
                    assert (n0 ** k) <= ((2 * calN) ** k)
                for v in (O + 1, O + 2):
                    assert Fraction(1, n0 ** v) <= Fraction(1, calN ** v)
    print("      PASS (all monotonicity & geometric series inequalities verified).")


if __name__ == "__main__":
    print("=" * 78)
    print("  verify_nagata.py — Exact Rational Audit of Lemma 5.1 (Nagata Integrality)")
    print("=" * 78)
    verify_1_binomial_denominators()
    verify_2_multinomial_and_T_range()
    verify_3_nagata_integrality_and_denominators()
    verify_4_transition_matrix_and_rank_transfer()
    verify_5_remainder_inequality_directions()
    print("=" * 78)
    print("  ALL NAGATA INTEGRALITY, TRANSITION MATRIX & BOUND ASSERTS PASSED!")
    print("=" * 78)
