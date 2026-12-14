#!/usr/bin/env python3
"""Pure-stdlib exact audit script for k = 2 Quadratic Multivariate Jet-Pade O(N^{3/4}) (d >= 3, r >= 3).

Uses ONLY Python 3 standard library (`fractions.Fraction`, `math`).
Exits with code 0 if and only if all assertions pass.

Verifies:
1. The 6-monomial basis `k2Quad6Exponents = [(0,0), (1,0), (0,1), (2,0), (1,1), (0,2)]`:
   - injectivity,
   - total degrees `<= 2`,
   - coordinate bounds `< r` for all `r >= 3`,
   - multi-binomial sums `sum_{s2} multiBinom(E_{tier2(s2)}, E_{tier1(i0)}) == 3` for `i0 in {0, 1}`.
2. Exact integer weighted-box Siegel cardinality strict inequality `k2_jet_weighted_box_card_lt`
   for all `D in range(1, 501)`, `r in {3, 4, 5, 10}`, `M in {1, 2, 10}`:
   - `O1 = (51 * D) // 50`, `O0 = (51 * D) // 25`, `e_W = (101 * D + 1599) // 1600`,
   - `X0 = 27 * (D + 1)**2 * 2**(2 * M) * r**(2 * D) * (2 * M)**e_W`,
   - `C_img(v) = 9 * (D + 1)**2 * 2**(2 * M) * r**(2 * v) * (2 * M)**v * X0`,
   - `prod_{v=D+1}^{O1} (2*C_img(v)+1)**2 * prod_{v=D+1}^{O0} (2*C_img(v)+1) < prod_{s=0}^2 prod_{m=0}^D (X0 * (2*M)**m + 1)`.
3. Polynomial absorption threshold `243 * (D + 1)**4 <= 4**D` for all `D in range(12, 501)`,
   with failure at `D = 11` confirming `D0 = 12` is sharp.
4. Exact `fractions.Fraction` slopes at `theta = 1/4`, `K0 = 2000`, `A0 = 14000`,
   `lam = 391/100`, `w0 = 51/25`, `w1 = 51/50`:
   - Tier 0 slope `== Fraction(-1832893, 240000000) < Fraction(-1, 150)`,
   - Tier 1 slope `== Fraction(-4196893, 240000000) < Fraction(-1, 150)`,
   - Tier 2 slope `== Fraction(-6320893, 240000000) < Fraction(-1, 150)`,
   - Feasibility interval `(lam_min, lam_max)` contains `Fraction(391, 100)`.
5. Exact small-D (`D = 1..6`, `r = 3`, `B = (2, 4)`, `M = 4`) 2-stage integer linear system,
   weighted row L1/L0 bounds `<= C_img(v)`, `r^(2*D)` polynomial clearing, and formal power
   series vanishing orders `ord_0 R_{1, i} >= O1 + 1` and `ord_0 R_0 >= O0 + 1`.
"""

from fractions import Fraction
import math
import sys


K2_QUAD6_EXPONENTS: list[tuple[int, int]] = [
    # Tier 0 (index 0)
    (0, 0),
    # Tier 1 (indices 1..2)
    (1, 0),
    (0, 1),
    # Tier 2 (indices 3..5)
    (2, 0),
    (1, 1),
    (0, 2),
]


def multi_binom(e: tuple[int, int], nu: tuple[int, int]) -> int:
    prod = 1
    for ei, nui in zip(e, nu):
        if ei < nui:
            return 0
        prod *= math.comb(ei, nui)
    return prod


def verify_basis_combinatorics() -> None:
    assert len(K2_QUAD6_EXPONENTS) == 6
    assert len(set(K2_QUAD6_EXPONENTS)) == 6, "k2Quad6Exponents is not injective!"

    assert K2_QUAD6_EXPONENTS[0] == (0, 0)
    tier1 = K2_QUAD6_EXPONENTS[1:3]
    tier2 = K2_QUAD6_EXPONENTS[3:6]
    assert tier1 == [(1, 0), (0, 1)]
    assert tier2 == [(2, 0), (1, 1), (0, 2)]

    for s, e in enumerate(K2_QUAD6_EXPONENTS):
        assert sum(e) <= 2, f"Exponent {s} has sum {sum(e)} > 2"
        for i in range(2):
            assert 0 <= e[i] <= 2
            for r in range(3, 25):
                assert e[i] < r, f"Exponent {e}[{i}] >= r={r}"
    for s2_e in tier2:
        assert sum(s2_e) == 2

    for i0 in range(2):
        e1 = tier1[i0]
        assert multi_binom(K2_QUAD6_EXPONENTS[0], e1) == 0
        for i_prime in range(2):
            assert multi_binom(tier1[i_prime], e1) == (1 if i_prime == i0 else 0)
        mb_sum = sum(multi_binom(s2_e, e1) for s2_e in tier2)
        assert mb_sum == 3, f"Expected multiBinom sum 3 for i0={i0}, got {mb_sum}"
        for s2_e in tier2:
            if multi_binom(s2_e, e1) != 0:
                diff_sum = sum(s2_e[j] - e1[j] for j in range(2))
                assert diff_sum <= 1
    for e in K2_QUAD6_EXPONENTS:
        assert multi_binom(e, (0, 0)) == 1

    print(
        "[PASS] 6-monomial basis k2Quad6Exponents verified: injective, sum <= 2, "
        "< r for all r >= 3, and tier2->tier1 multiBinom sum == 3."
    )


def _dyadic_prod_upper(factors: list[int], prec_bits: int = 32) -> tuple[int, int]:
    """Exact integer upper bound (U, S) certified in Z such that prod(factors) <= U * 2**S."""
    mantissas: list[int] = []
    shift_sum = 0
    for x in factors:
        bl = x.bit_length()
        if bl <= prec_bits:
            mantissas.append(x)
        else:
            s = bl - prec_bits
            u = ((x - 1) >> s) + 1
            assert x <= (u << s)
            mantissas.append(u)
            shift_sum += s
    return math.prod(mantissas), shift_sum


def _dyadic_prod_lower(factors: list[int], prec_bits: int = 32) -> tuple[int, int]:
    """Exact integer lower bound (L, T) certified in Z such that L * 2**T <= prod(factors)."""
    mantissas: list[int] = []
    shift_sum = 0
    for y in factors:
        bl = y.bit_length()
        if bl <= prec_bits:
            mantissas.append(y)
        else:
            t = bl - prec_bits
            l = y >> t
            assert (l << t) <= y
            mantissas.append(l)
            shift_sum += t
    return math.prod(mantissas), shift_sum


def verify_weighted_box_and_threshold() -> None:
    # Sharp D0 = 12 check for 243 * (D + 1)**4 <= 4**D
    assert 243 * ((11 + 1) ** 4) == 5038848 > 4194304 == 4 ** 11, "D = 11 must fail!"
    for D in range(12, 501):
        assert 243 * ((D + 1) ** 4) <= 4 ** D, f"243*(D+1)^4 <= 4^D failed at D={D}"
    print(
        "[PASS] Sharp threshold D0 = 12 verified: 243 * 12^4 = 5038848 > 4^11 = 4194304, "
        "and 243 * (D + 1)^4 <= 4^D for all D in 12..500."
    )

    # Check exact intermediate algebraic exponent inequalities for all D = 1..500
    for D in range(1, 501):
        O1 = (51 * D) // 50
        O0 = (51 * D) // 25
        e_W = (101 * D + 1599) // 1600
        V = 3 * (D + 1)
        K = 2 * (O1 - D) + (O0 - D)
        assert K <= V - K
        assert 48 * D + 75 <= 25 * (V - K)
        S1 = (O1 * (O1 + 1) - D * (D + 1)) // 2
        S0 = (O0 * (O0 + 1) - D * (D + 1)) // 2
        S_img = 2 * S1 + S0
        S_dom = (D * (D + 1) // 2) * 3
        assert 2 * S_img <= 2 * D * (V - K)
        assert S_img <= e_W * (V - K) + S_dom

    # Exact integer weighted-box Siegel cardinality strict inequality across all requested (D, r, M):
    # - D in 1..60: literal full-bit-width integer expansion of LHS and RHS in Z;
    # - D in 61..500: exact integer dyadic-mantissa witness LHS <= U * 2**S < L * 2**T <= RHS in Z
    #   (zero floating-point arithmetic anywhere; avoids O(D^2) multi-million-bit Karatsuba blowup).
    r_values = (3, 4, 5, 10)
    M_values = (1, 2, 10)
    for r in r_values:
        r2 = r * r
        r2_pows = [r2 ** v for v in range(1025)]
        for M in M_values:
            two_2M = 2 ** (2 * M)
            W = 2 * M
            W_pows = [W ** v for v in range(1025)]
            r2W_pows = [r2_pows[v] * W_pows[v] for v in range(1025)]

            for D in range(1, 501):
                O1 = (51 * D) // 50
                O0 = (51 * D) // 25
                e_W = (101 * D + 1599) // 1600
                dp1_sq = (D + 1) ** 2
                X0 = 27 * dp1_sq * two_2M * r2_pows[D] * W_pows[e_W]
                c_pref = 9 * dp1_sq * two_2M * X0

                if D <= 60:
                    lhs1 = math.prod(
                        (2 * (c_pref * r2W_pows[v]) + 1) ** 2
                        for v in range(D + 1, O1 + 1)
                    )
                    lhs0 = math.prod(
                        2 * (c_pref * r2W_pows[v]) + 1
                        for v in range(D + 1, O0 + 1)
                    )
                    rhs = math.prod(
                        math.prod(X0 * W_pows[m] + 1 for m in range(D + 1))
                        for _s in range(3)
                    )
                    assert lhs1 * lhs0 < rhs, (
                        f"k2_jet_weighted_box_card_lt failed at D={D}, r={r}, M={M}!"
                    )
                else:
                    u1, s1 = _dyadic_prod_upper(
                        [2 * (c_pref * r2W_pows[v]) + 1 for v in range(D + 1, O1 + 1)]
                    )
                    u0, s0 = _dyadic_prod_upper(
                        [2 * (c_pref * r2W_pows[v]) + 1 for v in range(D + 1, O0 + 1)]
                    )
                    U = (u1 ** 2) * u0
                    S = 2 * s1 + s0

                    l_single, t_single = _dyadic_prod_lower(
                        [X0 * W_pows[m] + 1 for m in range(D + 1)]
                    )
                    L = l_single ** 3
                    T = 3 * t_single

                    base_shift = min(S, T)
                    assert (U << (S - base_shift)) < (L << (T - base_shift)), (
                        f"k2_jet_weighted_box_card_lt dyadic certificate failed at D={D}, r={r}, M={M}!"
                    )

    print(
        "[PASS] Exact integer k2_jet_weighted_box_card_lt verified for all D in 1..500, "
        "r in {3, 4, 5, 10}, M in {1, 2, 10} (6,000 exact Z checks)."
    )


def verify_exact_fraction_slopes() -> None:
    theta = Fraction(1, 4)
    K0 = 2000
    A0 = 14000
    lam = Fraction(391, 100)
    w0 = Fraction(51, 25)
    w1 = Fraction(51, 50)

    assert A0 == 7 * K0

    eps0 = 6 - (w0 + 2 * w1)
    alpha = (w0 ** 2 + 2 * (w1 ** 2) - 6) / (2 * eps0)
    assert eps0 == Fraction(48, 25)
    assert alpha == Fraction(101, 1600)

    dC = Fraction(1, K0)
    dI = Fraction(1, K0)
    r_min = 3
    M_min = 200 * r_min  # 600
    du = Fraction(1, K0 * M_min)  # 1 / 1200000
    assert du == Fraction(1, 1200000)

    U_fin = 1 + dC + alpha * theta + du
    assert U_fin == Fraction(2439077, 2400000)

    slope_tier0 = lam * (U_fin - (1 - theta) * w0) + 2 * (1 + dI)
    slope_tier1 = lam * (U_fin - (1 - theta) * w1) - 1
    slope_tier2 = lam * U_fin - 4

    assert slope_tier0 == Fraction(-1832893, 240000000)
    assert slope_tier1 == Fraction(-4196893, 240000000)
    assert slope_tier2 == Fraction(-6320893, 240000000)

    target_cap = Fraction(-1, 150)
    assert slope_tier0 < target_cap
    assert slope_tier1 < target_cap
    assert slope_tier2 < target_cap

    denom0 = (1 - theta) * w0 - U_fin
    coeff1 = U_fin - (1 - theta) * w1
    assert denom0 > 0 and coeff1 > 0 and U_fin > 0

    lam_min = (2 * (1 + dI)) / denom0
    lam_max = min(Fraction(1, 1) / coeff1, Fraction(4, 1) / U_fin)
    assert lam_min < lam < lam_max, (
        f"lam={lam} outside feasibility interval ({lam_min}, {lam_max})"
    )

    lam_min_150 = (2 * (1 + dI) + Fraction(1, 150)) / denom0
    lam_max_150 = min(
        (Fraction(1, 1) - Fraction(1, 150)) / coeff1,
        (Fraction(4, 1) - Fraction(1, 150)) / U_fin,
    )
    assert lam_min_150 < lam < lam_max_150

    print(
        f"[PASS] Exact Fraction slopes verified at theta=1/4, K0=2000, A0=14000, lam=391/100:\n"
        f"       Tier 0 = {slope_tier0} < -1/150,\n"
        f"       Tier 1 = {slope_tier1} < -1/150,\n"
        f"       Tier 2 = {slope_tier2} < -1/150,\n"
        f"       lam = 391/100 in (lam_min, lam_max) = ({float(lam_min):.6f}, {float(lam_max):.6f})."
    )


def neg_inv_binom(r: int, m: int) -> Fraction:
    num = 1
    for u in range(m):
        num *= u * r + 1
    den = (r ** m) * math.factorial(m)
    return Fraction(num, den)


def poly_mul_trunc(a: list[Fraction], b: list[Fraction], max_deg: int) -> list[Fraction]:
    out = [Fraction(0)] * (max_deg + 1)
    for i, ai in enumerate(a):
        if ai == 0:
            continue
        for j in range(min(len(b), max_deg + 1 - i)):
            out[i + j] += ai * b[j]
    return out


def build_omega_series_B(r: int, B_shift: int, max_deg: int) -> list[Fraction]:
    """omega_B(z) = prod_{j=1}^{B} (1 - j*z)^(-1/r) truncated to degree max_deg."""
    coeffs = [neg_inv_binom(r, m) for m in range(max_deg + 1)]
    res = [Fraction(1)] + [Fraction(0)] * max_deg
    for j in range(1, B_shift + 1):
        factor = [coeffs[m] * (j ** m) for m in range(max_deg + 1)]
        res = poly_mul_trunc(res, factor, max_deg)
    return res


def rref_kernel_q(matrix: list[list[Fraction]], num_cols: int) -> list[list[Fraction]]:
    m = len(matrix)
    A = [row[:] for row in matrix]
    pivots: list[int] = []
    row_idx = 0
    for col in range(num_cols):
        piv = None
        for r_i in range(row_idx, m):
            if A[r_i][col] != 0:
                piv = r_i
                break
        if piv is None:
            continue
        A[row_idx], A[piv] = A[piv], A[row_idx]
        pv = A[row_idx][col]
        A[row_idx] = [x / pv for x in A[row_idx]]
        for r_i in range(m):
            if r_i != row_idx and A[r_i][col] != 0:
                fac = A[r_i][col]
                A[r_i] = [A[r_i][c] - fac * A[row_idx][c] for c in range(num_cols)]
        pivots.append(col)
        row_idx += 1

    pivot_set = set(pivots)
    free_cols = [c for c in range(num_cols) if c not in pivot_set]
    basis: list[list[Fraction]] = []
    for fc in free_cols:
        vec = [Fraction(0)] * num_cols
        vec[fc] = Fraction(1)
        for r_i, pc in enumerate(pivots):
            vec[pc] = -A[r_i][fc]
        basis.append(vec)
    return basis


def clear_to_primitive_int(vec: list[Fraction]) -> list[int]:
    lcm_den = 1
    for x in vec:
        lcm_den = math.lcm(lcm_den, x.denominator)
    ints = [int(x * lcm_den) for x in vec]
    g = 0
    for v in ints:
        g = math.gcd(g, abs(v))
    if g > 1:
        ints = [v // g for v in ints]
    return ints


def verify_small_D_two_stage_system() -> None:
    r = 3
    B = (2, 4)
    M = 4
    max_D = 6
    max_O0 = (51 * max_D) // 25 + 3

    omegas = [build_omega_series_B(r, b, max_O0) for b in B]
    one = [Fraction(1)] + [Fraction(0)] * max_O0
    phis: dict[tuple[int, int], list[Fraction]] = {}
    phi_int: dict[tuple[int, int], list[int]] = {}
    for e in K2_QUAD6_EXPONENTS:
        cur = one[:]
        for i in range(2):
            for _ in range(e[i]):
                cur = poly_mul_trunc(cur, omegas[i], max_O0)
        phis[e] = cur
        L_e = sum(e)
        arr: list[int] = []
        for ell, val in enumerate(cur):
            sc = (r ** (2 * ell)) * val
            assert sc.denominator == 1 and sc >= 0
            z_int = int(sc)
            assert z_int <= (r ** (2 * ell)) * (2 ** (L_e * M)) * ((2 * M) ** ell)
            arr.append(z_int)
        phi_int[e] = arr

    tier1 = K2_QUAD6_EXPONENTS[1:3]
    tier2 = K2_QUAD6_EXPONENTS[3:6]

    def eval_two_stage(D: int, free_x: dict[tuple[int, int], int]):
        O1 = (51 * D) // 50
        O0 = (51 * D) // 25
        q2 = {
            s2: [(r ** (2 * m)) * free_x[(s2, m)] for m in range(D + 1)]
            for s2 in range(3)
        }

        def L1(i0: int, v: int) -> int:
            acc = 0
            e1 = tier1[i0]
            for s2 in range(3):
                e2 = tier2[s2]
                mb = multi_binom(e2, e1)
                if mb == 0:
                    continue
                diff = (e2[0] - e1[0], e2[1] - e1[1])
                for m in range(min(D, v) + 1):
                    acc += mb * phi_int[diff][v - m] * q2[s2][m]
            return acc

        q1 = {i0: [-L1(i0, u1) for u1 in range(D + 1)] for i0 in range(2)}

        def L0(v: int) -> int:
            acc = 0
            for i0 in range(2):
                e1 = tier1[i0]
                for u1 in range(min(D, v) + 1):
                    acc += phi_int[e1][v - u1] * q1[i0][u1]
            for s2 in range(3):
                e2 = tier2[s2]
                for m in range(min(D, v) + 1):
                    acc += phi_int[e2][v - m] * q2[s2][m]
            return acc

        q0 = [-L0(u0) for u0 in range(D + 1)]
        q_all = [q0, q1[0], q1[1], q2[0], q2[1], q2[2]]
        l1_res = [(i0, v, L1(i0, v)) for i0 in range(2) for v in range(D + 1, O1 + 1)]
        l0_res = [(v, L0(v)) for v in range(D + 1, O0 + 1)]
        return q_all, l1_res, l0_res

    for D in range(1, max_D + 1):
        O1 = (51 * D) // 50
        O0 = (51 * D) // 25
        e_W = (101 * D + 1599) // 1600
        X0 = 27 * ((D + 1) ** 2) * (2 ** (2 * M)) * (r ** (2 * D)) * ((2 * M) ** e_W)
        C_img = lambda v: 9 * ((D + 1) ** 2) * (2 ** (2 * M)) * (r ** (2 * v)) * ((2 * M) ** v) * X0

        col_keys = [(s2, m) for m in range(D, -1, -1) for s2 in range(3)]
        V = len(col_keys)
        K = 2 * (O1 - D) + (O0 - D)

        cols_l1: list[list[tuple[int, int, int]]] = []
        cols_l0: list[list[tuple[int, int]]] = []
        for key in col_keys:
            ux = {k: 0 for k in col_keys}
            ux[key] = 1
            _, l1_u, l0_u = eval_two_stage(D, ux)
            cols_l1.append(l1_u)
            cols_l0.append(l0_u)

        rows: list[list[Fraction]] = []
        for idx in range(len(cols_l1[0])):
            v = cols_l1[0][idx][1]
            row_int = [cols_l1[c][idx][2] for c in range(V)]
            w_sum = sum(abs(row_int[c]) * X0 * ((2 * M) ** col_keys[c][1]) for c in range(V))
            assert w_sum <= C_img(v)
            rows.append([Fraction(val) for val in row_int])
        for idx in range(len(cols_l0[0])):
            v = cols_l0[0][idx][0]
            row_int = [cols_l0[c][idx][1] for c in range(V)]
            w_sum = sum(abs(row_int[c]) * X0 * ((2 * M) ** col_keys[c][1]) for c in range(V))
            assert w_sum <= C_img(v)
            rows.append([Fraction(val) for val in row_int])

        assert len(rows) == K
        ker_basis = rref_kernel_q(rows, V)
        assert len(ker_basis) >= V - K >= 1

        for bvec in ker_basis:
            ivec = clear_to_primitive_int(bvec)
            fx = {k: val for k, val in zip(col_keys, ivec)}
            q_all, l1_res, l0_res = eval_two_stage(D, fx)
            assert all(val == 0 for (_, _, val) in l1_res)
            assert all(val == 0 for (_, val) in l0_res)

            P_frac: list[list[Fraction]] = []
            for s in range(6):
                P_frac.append([
                    Fraction((r ** (2 * D - 2 * v)) * q_all[s][v])
                    for v in range(D + 1)
                ])
            assert any(any(c != 0 for c in P_frac[s]) for s in (3, 4, 5))

            for nu, order in [((1, 0), O1), ((0, 1), O1), ((0, 0), O0)]:
                jet = [Fraction(0)] * (order + 1)
                for s, e in enumerate(K2_QUAD6_EXPONENTS):
                    mb = multi_binom(e, nu)
                    if mb == 0:
                        continue
                    diff = (e[0] - nu[0], e[1] - nu[1])
                    p_ext = P_frac[s] + [Fraction(0)] * max(0, order - D)
                    prod_ps = poly_mul_trunc(p_ext, phis[diff], order)
                    for m in range(order + 1):
                        jet[m] += mb * prod_ps[m]
                assert all(jet[m] == 0 for m in range(order + 1))

    print(
        "[PASS] Exact 2-stage K2Dom(D) linear algebra, weighted row bounds <= C_img(v), "
        "r^(2D) polynomial clearing, and formal jet vanishing verified for D=1..6."
    )


def main() -> int:
    verify_basis_combinatorics()
    verify_weighted_box_and_threshold()
    verify_exact_fraction_slopes()
    verify_small_D_two_stage_system()
    print("\nALL K=2 QUADRATIC JET-PADE O(N^{3/4}) AUDIT CHECKS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
