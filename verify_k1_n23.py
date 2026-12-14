#!/usr/bin/env python3
"""Pure-stdlib Phase 0 verification for k = 1 Unconditional O(N^{2/3}) Repulsion (d >= 7).

Uses ONLY Python standard library (`fractions.Fraction`, `math`).
Exits with code 0 if and only if all assertions pass.

Verifies:
1. Kummer Taylor series coefficients phi_{d_exp, ell} in Q[[z]] for r = 7, beta_1 = 7 (B_0 = 6),
   M = 14 across exponents d_exp in {0, 1, 2, 3, 4, 5, 6}:
   - r^(2*ell) * phi_{d_exp, ell} in Z_{>= 0},
   - 0 <= phi_{d_exp, ell} <= 2^(d_exp * M) * (2 * M)^ell.
2. Exact 4-stage Partial-Tier Elimination linear algebra for r = 7, beta_1 = 7, M = 14, D = 1..8:
   - Vanishing orders O_0 = 2*D, O_1 = (29*D)//20, O_2 = (17*D)//20, O_3 = (3*D)//10,
   - Free domain K1Dom(D): full tiers s in {4, 5, 6} (0 <= m <= D), partial tier s = 3
     (O_3 + 1 <= m <= D), partial tier s = 2 (O_2 + 1 <= m <= D),
   - V = 5*D + 3 - O_3 - O_2, K = (O_1 - D) + (O_0 - D), K <= V - K, 24*D + 30 <= 10*(V - K),
   - Exact alpha = 0 (e_W = 0): S_img <= S_box and 2*S_img <= 2*D*(V - K) identically for all D >= 1,
   - Exact integer box cardinality inequality img_card < box_card at X_0 = 1680*(D+1)^4*2^(6*M)*r^(2*D),
   - Exact Q-RREF nullspace has dim(ker) >= V - K >= 1; every basis vector clears by r^(2*D)
     into Z[z] across all 7 polynomials P_0..P_6 (single-stage r^(2*D) lag conservation!),
     has ord_0 R_t >= O_t + 1 for t = 0..3, has at least one of P_2..P_6 nonzero, and obeys
     |[z^v] P_s| <= B0_nat * (2*M)^v with B0_nat = 940800 * (D+1)^8 * 4096^M * (r^4)^D.
3. Weighted-box pigeonhole & polynomial base threshold 940800 * (D + 1)^8 <= 8^D across D = 1..500
   (holding for all D >= 18, with inductive ratio (5/4)^8 = 390625/65536 < 8 for D >= 3).
4. Exact fractions.Fraction verification of all 7 Taylor tier slopes (j = 0..6) at
   theta = 1/3, K_0 = 500, A_0 = 4000, D = (73 * N_cal) // (4 * r) (lambda = 73/4):
   - Every tier slope (both limiting and finite-N with u <= D/700000 + 6) is strictly < -1/30,
   - Explicit finite-N log budget L_req and N_0 ensure log(Tier_j) <= -3 (exp(-3) <= 1/8 < 1/7)
     across all 7 tiers j = 0..6, so sum_{j=0}^6 Tier_j < 7 * (1/7) = 1.
"""

from fractions import Fraction
import math
import sys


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
    """omega_{beta - 1}(z) = prod_{j=1}^{beta - 1} (1 - j*z)^(-1/r) truncated to max_deg."""
    coeffs = [neg_inv_binom(r, m) for m in range(max_deg + 1)]
    res = [Fraction(1)] + [Fraction(0)] * max_deg
    for j in range(1, beta):
        factor = [coeffs[m] * (j ** m) for m in range(max_deg + 1)]
        res = poly_mul_trunc(res, factor, max_deg)
    return res


def build_k1_phis(r: int, beta1: int, max_deg: int) -> dict[int, list[Fraction]]:
    """Phi_d(z) = omega_{beta1 - 1}(z)^d for d in 0..6."""
    omega = build_omega_series(r, beta1, max_deg)
    phis: dict[int, list[Fraction]] = {}
    cur = [Fraction(1)] + [Fraction(0)] * max_deg
    for d_exp in range(7):
        phis[d_exp] = cur[:]
        cur = poly_mul_trunc(cur, omega, max_deg)
    return phis


def rref_kernel_q(matrix: list[list[Fraction]], num_cols: int) -> list[list[Fraction]]:
    """Exact Q-RREF nullspace basis (columns ordered as given)."""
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


def reconstruct_k1_q_forms(
    r: int,
    D: int,
    free_x: dict[tuple[int, int], int],
    phi_int: dict[int, list[int]],
) -> tuple[dict[int, list[int]], list[int], list[int]]:
    """4-stage downward integer elimination producing q_s(u) = r^(2*u) * hat_p_{s,u} in Z.

    Returns:
      - q_all[s][u] for s in 0..6 and u in 0..D
      - L1_res = [L1(v) for v in D+1..O1]
      - L0_res = [L0(v) for v in D+1..O0]
    """
    O0 = 2 * D
    O1 = (29 * D) // 20
    O2 = (17 * D) // 20
    O3 = (3 * D) // 10

    q_all: dict[int, list[int]] = {s: [0] * (D + 1) for s in range(7)}

    # Full free tiers s in {4, 5, 6}
    for s in (4, 5, 6):
        for m in range(D + 1):
            q_all[s][m] = (r ** (2 * m)) * free_x[(s, m)]

    # Stage 1: Partial tier s = 3 (eliminated for 0 <= u <= O3, free for O3 < u <= D)
    for u in range(D + 1):
        if u <= O3:
            acc = 0
            for s in (4, 5, 6):
                b = math.comb(s, 3)
                for m in range(u + 1):
                    acc += b * phi_int[s - 3][u - m] * q_all[s][m]
            q_all[3][u] = -acc
        else:
            q_all[3][u] = (r ** (2 * u)) * free_x[(3, u)]

    # Stage 2: Partial tier s = 2 (eliminated for 0 <= u <= O2, free for O2 < u <= D)
    for u in range(D + 1):
        if u <= O2:
            acc = 0
            for s in (3, 4, 5, 6):
                b = math.comb(s, 2)
                for m in range(u + 1):
                    acc += b * phi_int[s - 2][u - m] * q_all[s][m]
            q_all[2][u] = -acc
        else:
            q_all[2][u] = (r ** (2 * u)) * free_x[(2, u)]

    # Stage 3: Tier s = 1 linear form L1(v) for 0 <= v <= O1
    def eval_L1(v: int) -> int:
        acc = 0
        top_m = min(D, v)
        for s in (2, 3, 4, 5, 6):
            b = math.comb(s, 1)
            for m in range(top_m + 1):
                acc += b * phi_int[s - 1][v - m] * q_all[s][m]
        return acc

    for u in range(D + 1):
        q_all[1][u] = -eval_L1(u)
    L1_res = [eval_L1(v) for v in range(D + 1, O1 + 1)]

    # Stage 4: Tier s = 0 linear form L0(v) for 0 <= v <= O0
    def eval_L0(v: int) -> int:
        acc = 0
        top_m = min(D, v)
        for s in (1, 2, 3, 4, 5, 6):
            for m in range(top_m + 1):
                acc += phi_int[s][v - m] * q_all[s][m]
        return acc

    for u in range(D + 1):
        q_all[0][u] = -eval_L0(u)
    L0_res = [eval_L0(v) for v in range(D + 1, O0 + 1)]

    return q_all, L1_res, L0_res


def compute_k1_jet_series(
    D: int,
    P_map: dict[int, list[Fraction]],
    phis: dict[int, list[Fraction]],
    t: int,
    max_deg: int,
) -> list[Fraction]:
    """R_t(z) = sum_{s=t}^6 binom(s, t) P_s(z) Phi_{s - t}(z) truncated to max_deg."""
    out = [Fraction(0)] * (max_deg + 1)
    for s in range(t, 7):
        b = math.comb(s, t)
        p_ext = P_map[s] + [Fraction(0)] * (max_deg - D)
        term = poly_mul_trunc(p_ext, phis[s - t], max_deg)
        for k in range(max_deg + 1):
            out[k] += b * term[k]
    return out


def verify_small_D_linear_algebra() -> None:
    r = 7
    beta1 = 7
    M = 14
    max_D = 8
    max_O0 = 2 * max_D + 3
    phis = build_k1_phis(r, beta1, max_O0)

    # 1. Verify phi_int integrality and bound across d_exp = 0..6 and ell = 0..max_O0
    phi_int: dict[int, list[int]] = {}
    for d_exp in range(7):
        arr: list[int] = []
        for ell, val in enumerate(phis[d_exp]):
            scaled = (r ** (2 * ell)) * val
            assert scaled.denominator == 1 and scaled >= 0, (
                f"Non-integral r^(2*ell)*phi at d_exp={d_exp}, ell={ell}"
            )
            z_int = int(scaled)
            assert z_int <= (r ** (2 * ell)) * (2 ** (d_exp * M)) * ((2 * M) ** ell), (
                f"phi_int bound exceeded at d_exp={d_exp}, ell={ell}"
            )
            if d_exp == 0:
                assert z_int == (1 if ell == 0 else 0)
            arr.append(z_int)
        phi_int[d_exp] = arr
    print(
        f"[PASS] Kummer Taylor integrality & bounds verified for r={r}, beta_1={beta1}, M={M}, "
        f"d_exp=0..6, ell=0..{max_O0}."
    )

    # 2. Verify 4-stage Partial-Tier Elimination for D = 1..8
    for D in range(1, max_D + 1):
        O0 = 2 * D
        O1 = (29 * D) // 20
        O2 = (17 * D) // 20
        O3 = (3 * D) // 10
        assert O3 < D and O2 < D and D <= O1 and D <= O0

        V = 3 * (D + 1) + (D - O3) + (D - O2)
        assert V == 5 * D + 3 - O3 - O2
        K = (O1 - D) + (O0 - D)
        assert K <= V - K
        assert 24 * D + 30 <= 10 * (V - K)

        S_img = sum(range(D + 1, O1 + 1)) + sum(range(D + 1, O0 + 1))
        S_box = (
            3 * sum(range(0, D + 1))
            + sum(range(O3 + 1, D + 1))
            + sum(range(O2 + 1, D + 1))
        )
        assert S_img <= S_box, f"alpha=0 failed at D={D}: S_img={S_img} > S_box={S_box}"
        assert 2 * S_img <= 2 * D * (V - K)

        # Exact integer box cardinality check (e_W = 0!)
        X0 = 1680 * ((D + 1) ** 4) * (2 ** (6 * M)) * (r ** (2 * D))
        C_img_fn = lambda v: 560 * ((D + 1) ** 4) * (2 ** (6 * M)) * (r ** (2 * v)) * ((2 * M) ** v) * X0

        # Order free variables from highest degree m = D down to m = 0
        col_keys: list[tuple[int, int]] = []
        for m in range(D, -1, -1):
            for s in (6, 5, 4):
                col_keys.append((s, m))
            if m >= O3 + 1:
                col_keys.append((3, m))
            if m >= O2 + 1:
                col_keys.append((2, m))
        assert len(col_keys) == V

        box_card = 1
        for (_s_key, m_key) in col_keys:
            box_card *= X0 * ((2 * M) ** m_key) + 1
        img_card = 1
        for v in range(D + 1, O1 + 1):
            img_card *= 2 * C_img_fn(v) + 1
        for v in range(D + 1, O0 + 1):
            img_card *= 2 * C_img_fn(v) + 1
        assert img_card < box_card, f"Exact integer box pigeonhole failed at D={D}"

        # Build exact K x V integer linear constraint matrix A over Q
        A_cols_L1: list[list[int]] = []
        A_cols_L0: list[list[int]] = []
        unit_q_cache: list[dict[int, list[int]]] = []
        for key in col_keys:
            unit_x = {k: 0 for k in col_keys}
            unit_x[key] = 1
            q_u, l1_u, l0_u = reconstruct_k1_q_forms(r, D, unit_x, phi_int)
            unit_q_cache.append(q_u)
            A_cols_L1.append(l1_u)
            A_cols_L0.append(l0_u)

        rows: list[list[Fraction]] = []
        for idx_v, v in enumerate(range(D + 1, O1 + 1)):
            row_int = [A_cols_L1[c][idx_v] for c in range(V)]
            # Verify weighted L1 row sum bound <= C_img(v)
            weighted_sum = sum(abs(row_int[c]) * X0 * ((2 * M) ** col_keys[c][1]) for c in range(V))
            assert weighted_sum <= C_img_fn(v), f"L1 row bound exceeded at D={D}, v={v}"
            rows.append([Fraction(val) for val in row_int])
        for idx_v, v in enumerate(range(D + 1, O0 + 1)):
            row_int = [A_cols_L0[c][idx_v] for c in range(V)]
            # Verify weighted L0 row sum bound <= C_img(v)
            weighted_sum = sum(abs(row_int[c]) * X0 * ((2 * M) ** col_keys[c][1]) for c in range(V))
            assert weighted_sum <= C_img_fn(v), f"L0 row bound exceeded at D={D}, v={v}"
            rows.append([Fraction(val) for val in row_int])

        assert len(rows) == K
        ker_basis = rref_kernel_q(rows, V)
        dim_ker = len(ker_basis)
        assert dim_ker >= V - K >= 1, f"Kernel dim too small at D={D}: {dim_ker} < {V - K}"

        B0_nat = 940800 * ((D + 1) ** 8) * (4096 ** M) * ((r ** 4) ** D)

        for bvec in ker_basis:
            ivec = clear_to_primitive_int(bvec)
            free_x = {k: val for k, val in zip(col_keys, ivec)}
            assert any(val != 0 for val in ivec), "Zero kernel basis vector!"

            q_all, l1_res, l0_res = reconstruct_k1_q_forms(r, D, free_x, phi_int)
            assert all(z == 0 for z in l1_res), f"Residual L1 != 0 at D={D}"
            assert all(z == 0 for z in l0_res), f"Residual L0 != 0 at D={D}"

            # Check rational hat_P_s(u) = q_all[s][u] / r^(2*u) clears by r^(2*D) into Z[z]!
            hat_P: dict[int, list[Fraction]] = {
                s: [Fraction(q_all[s][u], r ** (2 * u)) for u in range(D + 1)]
                for s in range(7)
            }
            P_int: dict[int, list[int]] = {}
            for s in range(7):
                coeffs_s: list[int] = []
                for v in range(D + 1):
                    cleared = (r ** (2 * D)) * hat_P[s][v]
                    assert cleared.denominator == 1, f"r^(2*D) failed to clear s={s}, v={v} at D={D}"
                    direct_p = (r ** (2 * D - 2 * v)) * q_all[s][v]
                    assert int(cleared) == direct_p
                    coeffs_s.append(direct_p)
                P_int[s] = coeffs_s

            # At least one of P_2..P_6 is nonzero!
            assert any(any(c != 0 for c in P_int[s]) for s in (2, 3, 4, 5, 6)), (
                f"All P_2..P_6 vanished at D={D}!"
            )

            # Check all 4 vanishing orders ord_0 R_t >= O_t + 1 for t = 0, 1, 2, 3!
            P_frac = {s: [Fraction(c) for c in P_int[s]] for s in range(7)}
            for t, O_t in ((0, O0), (1, O1), (2, O2), (3, O3)):
                ser_t = compute_k1_jet_series(D, P_frac, phis, t, O_t + 1)
                assert all(ser_t[m] == 0 for m in range(O_t + 1)), (
                    f"Vanishing order failed for R_{t} at D={D}: {[ser_t[m] for m in range(O_t + 1)]}"
                )

            # Also check if |x_i| <= b_dom(i), then |P_s.coeff v| <= B0_nat * (2*M)^v
            max_box_ratio = max(
                abs(free_x[k]) / (X0 * ((2 * M) ** k[1])) for k in col_keys
            )
            if max_box_ratio <= 1.0:
                for s in range(7):
                    for v in range(D + 1):
                        assert abs(P_int[s][v]) <= B0_nat * ((2 * M) ** v)

        print(
            f"[PASS] D={D}: V={V}, K={K}, dim(ker)={dim_ker} >= V-K={V - K}, "
            f"S_img={S_img} <= S_box={S_box} (alpha=0), img_card < box_card, "
            f"all {dim_ker} basis vectors clear by r^(2D) into Z[z] & satisfy ord_0(R0..R3) >= "
            f"({O0+1},{O1+1},{O2+1},{O3+1})."
        )


def verify_combinatorial_identities_all_D() -> None:
    # Verify exact polynomial inequalities & D = 1..500 checks
    assert 40 ** 2 + 29 ** 2 + 17 ** 2 + 6 ** 2 == 2766 <= 2800
    assert 20 * (40 + 29 + 17 + 6) == 1840 <= 2800
    assert 29 ** 2 + 40 ** 2 - 800 == 1641 <= 1920
    assert 20 * (29 + 40) - 800 == 580 <= 2400
    assert 5 ** 8 == 390625 < 8 * (4 ** 8) == 524288

    for D in range(1, 501):
        O0 = 2 * D
        O1 = (29 * D) // 20
        O2 = (17 * D) // 20
        O3 = (3 * D) // 10
        V = 5 * D + 3 - O3 - O2
        K = (O1 - D) + (O0 - D)
        assert K <= V - K
        assert 24 * D + 30 <= 10 * (V - K)

        S_img = sum(range(D + 1, O1 + 1)) + sum(range(D + 1, O0 + 1))
        S_box = (
            3 * sum(range(0, D + 1))
            + sum(range(O3 + 1, D + 1))
            + sum(range(O2 + 1, D + 1))
        )
        assert 400 * sum(Oj * (Oj + 1) for Oj in (O0, O1, O2, O3)) <= 2766 * (D ** 2) + 1840 * D
        assert S_img <= S_box
        assert 400 * (2 * S_img) <= 1641 * (D ** 2) + 580 * D
        assert 2 * S_img <= 2 * D * (V - K)

        if D >= 18:
            assert 940800 * ((D + 1) ** 8) <= 8 ** D

    assert 940800 * (18 ** 8) > 8 ** 17
    assert 940800 * (19 ** 8) <= 8 ** 18
    print(
        "[PASS] Exact alpha=0 (S_img <= S_box), 2*S_img <= 2*D*(V-K), and D >= 18 threshold "
        "940800*(D+1)^8 <= 8^D verified across D=1..500."
    )


def verify_all_7_tier_slopes_and_finite_N() -> None:
    theta = Fraction(1, 3)
    dC = Fraction(1, 500)
    dI = Fraction(1, 500)
    du = Fraction(1, 700000)  # from 500*(a_mult*M) <= D and M >= 200*r >= 1400
    lam = Fraction(73, 4)
    ws = [Fraction(2, 1), Fraction(29, 20), Fraction(17, 20), Fraction(3, 10)]

    # 1. Limiting slopes (without du = 1/700000)
    lim_slopes = [
        lam * ((1 + dC) - (1 - theta) * ws[0]) + 6 * (1 + dI),
        lam * ((1 + dC) - (1 - theta) * ws[1]) - 1,
        lam * ((1 + dC) - (1 - theta) * ws[2]) - 8,
        lam * ((1 + dC) - (1 - theta) * ws[3]) - 15,
        lam * (1 + dC) - 22,
        lam * (1 + dC) - 29,
        lam * (1 + dC) - 36,
    ]
    assert lim_slopes == [
        Fraction(-209, 6000),
        Fraction(-2131, 6000),
        Fraction(-331, 6000),
        Fraction(-727, 2000),
        Fraction(-7427, 2000),
        Fraction(-21427, 2000),
        Fraction(-35427, 2000),
    ]
    assert all(sl < Fraction(-1, 30) for sl in lim_slopes)

    # 2. Finite-N slopes (including du = 1/700000 from u <= D/700000 + 6)
    fin_slopes = [
        lam * ((1 + dC + du) - (1 - theta) * ws[0]) + 6 * (1 + dI),
        lam * ((1 + dC + du) - (1 - theta) * ws[1]) - 1,
        lam * ((1 + dC + du) - (1 - theta) * ws[2]) - 8,
        lam * ((1 + dC + du) - (1 - theta) * ws[3]) - 15,
        lam * (1 + dC + du) - 22,
        lam * (1 + dC + du) - 29,
        lam * (1 + dC + du) - 36,
    ]
    assert fin_slopes == [
        Fraction(-292381, 8400000),
        Fraction(-2983181, 8400000),
        Fraction(-463181, 8400000),
        Fraction(-1017727, 2800000),
        Fraction(-10397727, 2800000),
        Fraction(-29997727, 2800000),
        Fraction(-49597727, 2800000),
    ]
    assert all(sl < Fraction(-1, 30) for sl in fin_slopes)
    assert fin_slopes[0] < Fraction(-1, 30)
    assert fin_slopes[2] < Fraction(-1, 30)
    for j in (1, 3, 4, 5, 6):
        assert fin_slopes[j] < Fraction(-7, 20)  # strictly < -0.35

    # 3. Verify explicit finite-N log budget across all 7 tiers j = 0..6:
    # C_master = 200 + 28 * log(8*r) + log(2*s_eff) + 6 * |log(2*C_eff)|
    # L_req    = 30 * r * (203 + 28 * log(8*r) + log(2*s_eff) + 6 * |log(2*C_eff)|)
    N_consts = [139, 130, 142, 154, 136, 148, 160]
    Kr_consts = [27, 27, 27, 27, 27, 27, 27]
    assert max(N_consts) <= 200
    assert max(Kr_consts) <= 28

    for r in (7, 8, 11, 20):
        for s_eff in (1, 5, 100):
            for C_eff in (0.1, 1.0, 50.0):
                Kr = math.log(8.0 * r)
                L_req = 30.0 * r * (
                    203.0 + 28.0 * Kr + math.log(2.0 * s_eff) + 6.0 * abs(math.log(2.0 * C_eff))
                )
                L = L_req
                for j in range(7):
                    s_term = math.log(2.0 * s_eff) if j == 0 else 0.0
                    c_term = j * abs(math.log(2.0 * C_eff))
                    per_N_upper = (
                        float(fin_slopes[j]) * (L / r)
                        + N_consts[j]
                        + Kr_consts[j] * Kr
                        + s_term
                        + c_term
                    )
                    master_upper = (
                        -L / (30.0 * r)
                        + 200.0
                        + 28.0 * Kr
                        + math.log(2.0 * s_eff)
                        + 6.0 * abs(math.log(2.0 * C_eff))
                    )
                    assert per_N_upper <= master_upper + 1e-11
                    assert master_upper <= -3.0 + 1e-11
                    assert math.exp(per_N_upper) <= 0.125 + 1e-12 < 1.0 / 7.0

    print(
        "[PASS] All 7 Taylor tier slopes (< -1/30; Tier 0 = -292381/8400000, "
        "Tier 2 = -463181/8400000, Tiers 1,3,4,5,6 < -0.35) & finite-N L_req/N_0 bounds verified."
    )


def main() -> int:
    verify_small_D_linear_algebra()
    verify_combinatorial_identities_all_D()
    verify_all_7_tier_slopes_and_finite_N()
    print("\nALL PHASE 0 K=1 O(N^{2/3}) REPULSION CHECKS PASSED (exit 0).")
    return 0


if __name__ == "__main__":
    sys.exit(main())
