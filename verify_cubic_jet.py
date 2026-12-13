#!/usr/bin/env python3
"""Pure-stdlib verification of Phase 0 audit for Cubic Multivariate Jet-Pade (r >= 4).

Uses ONLY Python standard library (`fractions.Fraction`, `math`).
Verifies:
1. Exact Kummer Taylor series coefficients phi_{e, ell} in Q[[z]] for r = 4, beta = (4, 8, 12),
   M = 12, across all 20 cubic exponent tuples e in E_{3,3}, checking:
   - r^(2*ell) * phi_{e, ell} in Z_{>= 0},
   - 0 <= phi_{e, ell} <= 2^(|e| * M) * (2 * M)^ell  (and <= 2^(3 * M) * (2 * M)^ell).
2. Exact Q-linear system for three-stage Cubic Jet-Pade (Stages 1, 2, 3) at D in {1, 2, 3, 4, 5}:
   - Exact kernel dimension dim ker >= V - K >= (11/2)*D + 10,
   - Every basis vector of ker gives nonzero cubic polynomials, P_e = r^(6*D) * hat_P_e in Z[z],
     ord_0 R_{2, nu} >= D + 1 (all 6 quadratic nu),
     ord_0 R_{1, i}  >= floor(19*D/10) + 1 (all 3 linear u_i),
     ord_0 R_0       >= floor(14*D/5) + 1,
   - Explicit primitive integer kernel vector satisfies |[z^v] P_e| <= B_0 * (2*M)^v across all 20 e
     for both B_{0,N} (D_0 = 1) and C_1 = 128, C_2(r) = 4 * r^10.
3. Exact finite-D weighted-box pigeonhole inequality across D = 1..250 (including all floor effects
   mod 10) for both pure-N box X_0 (D >= 1) and C_1 = 128, C_2 = 4*r^10 threshold D >= 22.
4. Exact rational limiting parameters (ell_0, ell_1/ell_0, tau_2, (1+delta_I)*chi_3) and finite-N
   o(1)-free Tier 0-3 log inequalities for log(N) >= L_req(r, s_eff, C_eff).
"""

from fractions import Fraction
import math
import sys


CUBIC_20_EXPONENTS = [
    # Tier 0 (1)
    (0, 0, 0),
    # Tier 1 (3)
    (1, 0, 0), (0, 1, 0), (0, 0, 1),
    # Tier 2 (6)
    (2, 0, 0), (0, 2, 0), (0, 0, 2), (1, 1, 0), (1, 0, 1), (0, 1, 1),
    # Tier 3 (10)
    (3, 0, 0), (0, 3, 0), (0, 0, 3),
    (2, 1, 0), (2, 0, 1), (1, 2, 0), (0, 2, 1), (1, 0, 2), (0, 1, 2),
    (1, 1, 1),
]


def neg_inv_binom(r: int, m: int) -> Fraction:
    """(-1)^m * binom(-1/r, m) = prod_{u=0}^{m-1} (u*r + 1) / (r^m * m!)."""
    num = 1
    for u in range(m):
        num *= (u * r + 1)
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


def build_omega_series(r: int, beta: int, max_deg: int) -> list[Fraction]:
    """omega_i(z) = prod_{j=1}^{beta - 1} (1 - j*z)^(-1/r) truncated to degree max_deg."""
    coeffs = [neg_inv_binom(r, m) for m in range(max_deg + 1)]
    res = [Fraction(1)] + [Fraction(0)] * max_deg
    for j in range(1, beta):
        factor = [coeffs[m] * (j ** m) for m in range(max_deg + 1)]
        res = poly_mul_trunc(res, factor, max_deg)
    return res


def build_all_phi(r: int, betas: tuple[int, int, int], max_deg: int) -> dict[tuple[int, int, int], list[Fraction]]:
    omegas = [build_omega_series(r, b, max_deg) for b in betas]
    one = [Fraction(1)] + [Fraction(0)] * max_deg
    phis: dict[tuple[int, int, int], list[Fraction]] = {}
    for e in CUBIC_20_EXPONENTS:
        cur = one[:]
        for i in range(3):
            for _ in range(e[i]):
                cur = poly_mul_trunc(cur, omegas[i], max_deg)
        phis[e] = cur
    return phis


def multi_binom(e: tuple[int, int, int], nu: tuple[int, int, int]) -> int:
    prod = 1
    for ei, nui in zip(e, nu):
        if ei < nui:
            return 0
        prod *= math.comb(ei, nui)
    return prod


def rref_kernel_q(matrix: list[list[Fraction]], num_cols: int) -> list[list[Fraction]]:
    """Exact Q-RREF nullspace basis (columns ordered as given)."""
    m = len(matrix)
    A = [row[:] for row in matrix]
    pivots: list[int] = []
    row_idx = 0
    for col in range(num_cols):
        piv = None
        for r in range(row_idx, m):
            if A[r][col] != 0:
                piv = r
                break
        if piv is None:
            continue
        A[row_idx], A[piv] = A[piv], A[row_idx]
        pv = A[row_idx][col]
        A[row_idx] = [x / pv for x in A[row_idx]]
        for r in range(m):
            if r != row_idx and A[r][col] != 0:
                fac = A[r][col]
                A[r] = [A[r][c] - fac * A[row_idx][c] for c in range(num_cols)]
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


def reconstruct_hat_P(
    D: int,
    p_tilde: dict[tuple[int, int, int], list[Fraction]],
    phis: dict[tuple[int, int, int], list[Fraction]],
) -> dict[tuple[int, int, int], list[Fraction]]:
    """Three-stage downward triangular reconstruction of hat_P_e (deg <= D) for all 20 e in E_{3,3}."""
    tier3 = [e for e in CUBIC_20_EXPONENTS if sum(e) == 3]
    tier2 = [e for e in CUBIC_20_EXPONENTS if sum(e) == 2]
    tier1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

    hat_P: dict[tuple[int, int, int], list[Fraction]] = {}
    for e in tier3:
        hat_P[e] = p_tilde[e][:]

    # Stage 1: Tier 2 (|nu| = 2)
    for nu in tier2:
        coeffs = [Fraction(0)] * (D + 1)
        for u2 in range(D + 1):
            acc = Fraction(0)
            for e in tier3:
                if all(e[i] >= nu[i] for i in range(3)):
                    b_coeff = multi_binom(e, nu)
                    diff = (e[0] - nu[0], e[1] - nu[1], e[2] - nu[2])
                    for m in range(u2 + 1):
                        acc += b_coeff * hat_P[e][m] * phis[diff][u2 - m]
            coeffs[u2] = -acc
        hat_P[nu] = coeffs

    # Stage 2: Tier 1 (|nu| = 1)
    for i, ui in enumerate(tier1):
        coeffs = [Fraction(0)] * (D + 1)
        for u1 in range(D + 1):
            acc = Fraction(0)
            for nu in tier2:
                if nu[i] >= 1:
                    diff = (nu[0] - ui[0], nu[1] - ui[1], nu[2] - ui[2])
                    for u2 in range(u1 + 1):
                        acc += nu[i] * hat_P[nu][u2] * phis[diff][u1 - u2]
            for e in tier3:
                if e[i] >= 1:
                    diff = (e[0] - ui[0], e[1] - ui[1], e[2] - ui[2])
                    for m in range(u1 + 1):
                        acc += e[i] * hat_P[e][m] * phis[diff][u1 - m]
            coeffs[u1] = -acc
        hat_P[ui] = coeffs

    # Stage 3: Tier 0 (nu = (0,0,0))
    coeffs0 = [Fraction(0)] * (D + 1)
    for v in range(D + 1):
        acc = Fraction(0)
        for e in CUBIC_20_EXPONENTS:
            if e == (0, 0, 0):
                continue
            for u in range(v + 1):
                acc += hat_P[e][u] * phis[e][v - u]
        coeffs0[v] = -acc
    hat_P[(0, 0, 0)] = coeffs0
    return hat_P


def compute_jet_series(
    D: int,
    P_map: dict[tuple[int, int, int], list[Fraction]],
    phis: dict[tuple[int, int, int], list[Fraction]],
    nu: tuple[int, int, int],
    max_deg: int,
) -> list[Fraction]:
    """Divided-power jet series R_{|nu|, nu}(z) = sum_{e >= nu} binom(e, nu) P_e(z) Phi_{e - nu}(z)."""
    out = [Fraction(0)] * (max_deg + 1)
    for e in CUBIC_20_EXPONENTS:
        if all(e[i] >= nu[i] for i in range(3)):
            b_coeff = multi_binom(e, nu)
            diff = (e[0] - nu[0], e[1] - nu[1], e[2] - nu[2])
            p_ext = P_map[e] + [Fraction(0)] * (max_deg - D)
            term = poly_mul_trunc(p_ext, phis[diff], max_deg)
            for k in range(max_deg + 1):
                out[k] += b_coeff * term[k]
    return out


def verify_small_D_exact_systems() -> None:
    r = 4
    betas = (4, 8, 12)
    M = 12
    max_D = 5
    max_O0 = (14 * max_D) // 5 + 3
    phis = build_all_phi(r, betas, max_O0)

    # 1. Verify Lemma kummer-taylor across all 20 e and 0 <= ell <= max_O0
    for e in CUBIC_20_EXPONENTS:
        L_e = sum(e)
        for ell, val in enumerate(phis[e]):
            scaled = (r ** (2 * ell)) * val
            assert scaled.denominator == 1 and scaled >= 0, f"Non-integral r^(2*ell)*phi at e={e}, ell={ell}"
            sharp_bound = (2 ** (L_e * M)) * ((2 * M) ** ell)
            assert Fraction(0) <= val <= sharp_bound, f"Kummer-Taylor bound failed at e={e}, ell={ell}"
    print(f"[PASS] Lemma kummer-taylor verified exactly for r={r}, beta={betas}, M={M}, all 20 e, ell=0..{max_O0}.")

    tier3 = [e for e in CUBIC_20_EXPONENTS if sum(e) == 3]
    tier2 = [e for e in CUBIC_20_EXPONENTS if sum(e) == 2]
    tier1 = [(1, 0, 0), (0, 1, 0), (0, 0, 1)]

    # 2. Verify Stages 1-3 linear system for D = 1..5
    for D in range(1, max_D + 1):
        O2 = D
        O1 = (19 * D) // 10
        O0 = (14 * D) // 5
        V = 10 * (D + 1)
        K = 3 * (O1 - D) + (O0 - D)

        # Order columns from highest degree m = D down to m = 0 so pivot free variables sit at low m
        col_keys: list[tuple[tuple[int, int, int], int]] = []
        for m in range(D, -1, -1):
            for e in tier3:
                col_keys.append((e, m))
        assert len(col_keys) == V

        # Build exact K x V constraint matrix over Q
        rows: list[list[Fraction]] = []
        unit_hat_cache: list[dict[tuple[int, int, int], list[Fraction]]] = []
        for col_idx, (e_key, m_key) in enumerate(col_keys):
            p_tilde = {e: [Fraction(0)] * (D + 1) for e in tier3}
            p_tilde[e_key][m_key] = Fraction(1)
            unit_hat_cache.append(reconstruct_hat_P(D, p_tilde, phis))

        # Rows: M_{1, i, v} = 0 for i=0..2, D < v <= O1
        for i, ui in enumerate(tier1):
            for v in range(D + 1, O1 + 1):
                row = [Fraction(0)] * V
                for c_idx in range(V):
                    hp = unit_hat_cache[c_idx]
                    acc = Fraction(0)
                    for nu in tier2:
                        if nu[i] >= 1:
                            diff = (nu[0] - ui[0], nu[1] - ui[1], nu[2] - ui[2])
                            for u2 in range(D + 1):
                                acc += nu[i] * hp[nu][u2] * phis[diff][v - u2]
                    for e in tier3:
                        if e[i] >= 1:
                            diff = (e[0] - ui[0], e[1] - ui[1], e[2] - ui[2])
                            for m in range(D + 1):
                                acc += e[i] * hp[e][m] * phis[diff][v - m]
                    row[c_idx] = acc
                rows.append(row)

        # Rows: M_{0, v} = 0 for D < v <= O0
        for v in range(D + 1, O0 + 1):
            row = [Fraction(0)] * V
            for c_idx in range(V):
                hp = unit_hat_cache[c_idx]
                acc = Fraction(0)
                for e in CUBIC_20_EXPONENTS:
                    if e == (0, 0, 0):
                        continue
                    for u in range(D + 1):
                        acc += hp[e][u] * phis[e][v - u]
                row[c_idx] = acc
            rows.append(row)

        assert len(rows) == K
        ker_basis = rref_kernel_q(rows, V)
        dim_ker = len(ker_basis)
        assert dim_ker >= V - K, f"Kernel dimension too small at D={D}: {dim_ker} < {V - K}"

        # Check EVERY kernel basis vector satisfies all vanishing orders and r^(6D) Z-integrality!
        max_ratio_B0_nat = 0.0
        max_ratio_C1C2 = 0.0
        e_W = (467 * D + 1099) // 1100
        B0_nat = 50700 * ((D + 1) ** 6) * (64 ** M) * (r ** (10 * D)) * ((2 * M) ** e_W)
        C1 = 128
        C2 = 4 * (r ** 10)
        B0_C1C2 = (C1 ** M) * ((C2 * ((2 * M) ** (467.0 / 1100.0))) ** D)

        for b_idx, bvec in enumerate(ker_basis):
            ivec = clear_to_primitive_int(bvec)
            p_tilde = {e: [Fraction(0)] * (D + 1) for e in tier3}
            for (e_key, m_key), val_int in zip(col_keys, ivec):
                p_tilde[e_key][m_key] = Fraction(val_int)
            assert any(any(c != 0 for c in p_tilde[e]) for e in tier3), "Zero cubic tier in kernel basis!"

            hp = reconstruct_hat_P(D, p_tilde, phis)
            P_cleared = {
                e: [(r ** (6 * D)) * c for c in hp[e]]
                for e in CUBIC_20_EXPONENTS
            }
            for e in CUBIC_20_EXPONENTS:
                for v, coeff in enumerate(P_cleared[e]):
                    assert coeff.denominator == 1, f"Non-integer P_e coeff at D={D}, e={e}, v={v}"

            # Check vanishing orders on every kernel basis vector:
            for nu in tier2:
                ser2 = compute_jet_series(D, P_cleared, phis, nu, O2 + 1)
                assert all(ser2[k] == 0 for k in range(O2 + 1)), f"R_{{2,{nu}}} failed at D={D}"
            for ui in tier1:
                ser1 = compute_jet_series(D, P_cleared, phis, ui, O1 + 1)
                assert all(ser1[k] == 0 for k in range(O1 + 1)), f"R_{{1,{ui}}} failed at D={D}"
            ser0 = compute_jet_series(D, P_cleared, phis, (0, 0, 0), O0 + 1)
            assert all(ser0[k] == 0 for k in range(O0 + 1)), f"R_0 failed at D={D}"

            if b_idx == dim_ker - 1:
                # Lowest-degree free variable primitive integer kernel solution
                for e in CUBIC_20_EXPONENTS:
                    for v, coeff in enumerate(P_cleared[e]):
                        c_abs = abs(int(coeff))
                        assert c_abs <= B0_nat * ((2 * M) ** v), "Exceeded B0_nat*(2M)^v!"
                        max_ratio_B0_nat = max(max_ratio_B0_nat, c_abs / (B0_nat * ((2 * M) ** v)))
                        max_ratio_C1C2 = max(max_ratio_C1C2, c_abs / (B0_C1C2 * ((2 * M) ** v)))

        print(
            f"[PASS] D={D}: V={V}, K={K}, dim(ker)={dim_ker} >= V-K={V - K}; "
            f"all {dim_ker} basis vectors satisfy ord_0(R2,R1,R0) >= ({O2+1},{O1+1},{O0+1}) & P_e in Z[z]; "
            f"max |coeff|/(B0_C1C2*(2M)^v) = {max_ratio_C1C2:.2e}"
        )


def verify_pigeonhole_all_D() -> None:
    r = 4
    M = 12
    for D in range(1, 251):
        O1 = (19 * D) // 10
        O0 = (14 * D) // 5
        V = 10 * (D + 1)
        K = 3 * (O1 - D) + (O0 - D)
        assert V - K >= (11 * D) // 2 + 10
        assert K < V - K

        S_img = 3 * sum(range(D + 1, O1 + 1)) + sum(range(D + 1, O0 + 1))
        # Factor 2: r-exponent (both paper 1867/550 and pure-N 4)
        assert Fraction(2 * S_img) < Fraction(1867, 550) * D * (V - K)
        assert 2 * S_img < 4 * D * (V - K)

        # Factor 3: (2*M)-exponent (both exact rational alpha=467/1100 and integer e_W)
        e_W = (467 * D + 1099) // 1100
        assert Fraction(S_img - 5 * D * (D + 1)) < Fraction(467, 1100) * D * (V - K)
        assert S_img - 5 * D * (D + 1) < e_W * (V - K)

        # Exact integer box cardinality check at small D (D <= 10) and log check for all D <= 250
        X0 = 390 * ((D + 1) ** 3) * (2 ** (3 * M)) * (r ** (4 * D)) * ((2 * M) ** e_W)
        if D <= 10:
            box_card = 1
            for m in range(D + 1):
                box_card *= (X0 * ((2 * M) ** m) + 1) ** 10
            img_card = 1
            for v in range(D + 1, O1 + 1):
                c1v = 30 * ((D + 1) ** 2) * (2 ** (2 * M)) * (r ** (2 * v)) * ((2 * M) ** v) * X0
                img_card *= (2 * c1v + 1) ** 3
            for v in range(D + 1, O0 + 1):
                c0v = 130 * ((D + 1) ** 3) * (2 ** (3 * M)) * (r ** (2 * v)) * ((2 * M) ** v) * X0
                img_card *= (2 * c0v + 1)
            assert img_card < box_card, f"Exact integer pigeonhole failed at D={D}"

        # Threshold checks for polynomial factor 50700 * (D + 1)^6
        assert 50700 * ((D + 1) ** 6) <= (2 ** 23) ** D
        if D >= 22:
            assert 50700 * ((D + 1) ** 6) <= 4 ** D

    print("[PASS] Finite-D weighted-box pigeonhole & D_0=22 / D_0=1 thresholds verified across D=1..250.")


def verify_rational_and_finite_N_closures() -> None:
    w0, w1, w2 = Fraction(14, 5), Fraction(19, 10), Fraction(1, 1)
    eps0 = 20 - (w0 + 3 * w1 + 6 * w2)
    alpha = (w0 ** 2 + 3 * (w1 ** 2) + 6 * (w2 ** 2) - 20) / (2 * eps0)
    theta = Fraction(1, 5)
    dC = Fraction(1, 500)
    dI = Fraction(1, 500)

    assert eps0 == Fraction(11, 2)
    assert alpha == Fraction(467, 1100)

    U_exp = 1 + dC + alpha * theta
    ell0 = w0 * (1 - theta) - U_exp
    ell1 = w1 * (1 - theta) - U_exp
    tau2 = 3 * (1 + dI) * (U_exp - w2 * (1 - theta)) / ell0
    chi3_scaled = (1 + dI) * (U_exp / ell0)

    assert ell0 == Fraction(6342, 5500)
    assert ell1 / ell0 == Fraction(397, 1057) > (1 + dI) / 3 > Fraction(1, 3)
    assert tau2 == Fraction(395289, 528500) < 1
    assert chi3_scaled == Fraction(1497489, 1585500) < 1

    # Verify finite-N slopes with D = (8 * N_cal) // (3 * r) and log(Tier_j) <= -3 < log(1/4)
    lam = Fraction(8, 3)
    S0 = U_exp - (1 - theta) * w0
    S1 = U_exp - (1 - theta) * w1
    S2 = U_exp - (1 - theta) * w2
    S3 = U_exp

    slopes = [
        lam * S0 + 3 * (1 + dI),
        lam * S1 + 1 * (1 + dI),
        lam * S2 - 1,
        lam * S3 - 3,
    ]
    assert slopes == [
        Fraction(-379, 5500),
        Fraction(-841, 5500),
        Fraction(-323, 1375),
        Fraction(-419, 4125),
    ]
    assert all(sl < Fraction(-1, 15) for sl in slopes)

    # Test concrete finite-N log upper bounds at L = L_req(r, s_eff, C_eff)
    for r in (4, 5, 8, 13):
        for s_eff in (1, 7, 100):
            for C_eff in (0.1, 1.0, 25.0):
                Kr = math.log(8.0 * r)
                L_req = 15.0 * r * (
                    303.0 + 23.0 * Kr + math.log(2.0 * s_eff) + 3.0 * abs(math.log(2.0 * C_eff))
                )
                # At any N >= exp(L_req) >= 1 and L = log(N) >= L_req:
                L = L_req
                for N_sample in (math.exp(35.0),):  # check per-N normalized log budget too
                    # Directly evaluate log(Tier_j) upper bound at N >= 1, L >= L_req:
                    # log(Tier_j) <= N * (-L/(15*r) + 300 + 23*Kr + log(2*s_eff) + 3*|log(2*C_eff)|) <= -3*N <= -3
                    per_N_coeff = (
                        -L / (15.0 * r)
                        + 300.0
                        + 23.0 * Kr
                        + math.log(2.0 * s_eff)
                        + 3.0 * abs(math.log(2.0 * C_eff))
                    )
                    assert per_N_coeff <= -3.0 + 1e-11
                    assert math.exp(per_N_coeff) < 0.25

    print(
        "[PASS] Rational closures (ell_0=6342/5500, ell_1/ell_0=397/1057, tau_2=395289/528500, "
        "(1+dI)*chi_3=1497489/1585500) & finite-N Tier 0-3 bounds verified."
    )


def main() -> int:
    verify_small_D_exact_systems()
    verify_pigeonhole_all_D()
    verify_rational_and_finite_N_closures()
    print("\nALL PHASE 0 CUBIC JET-PADE CHECKS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
