#!/usr/bin/env python3
"""
Parallel Track 1 (Route A): Fuchsian Ordinary-Point Zero-Multiplicity & Wronskian Divisibility Probe
Saved in isolated workspace: /working_dir/c_fd8b58f01e58fc8b/artifacts/file_generation/ttl=63d/intermediate/track1_fuchsian/
"""

import json
import math
import time
from fractions import Fraction
import sympy as sp
from sympy.polys.matrices import DomainMatrix
from sympy.polys.domains import ZZ, QQ


def omega_taylor_coeffs(r: int, beta: int, max_order: int):
    """
    Compute exact Taylor coefficients [x^0, ..., x^max_order] of
    omega(x) = prod_{j=1}^{beta-1} (1 - j*x)^(-1/r) in QQ[[x]].
    For beta <= 1 (including beta_0 = 0), omega(x) = 1.
    """
    coeffs = [QQ.one] + [QQ.zero] * max_order
    if beta <= 1:
        return coeffs
    for j in range(1, beta):
        f = [QQ.one] * (max_order + 1)
        cur = QQ.one
        j_dom = QQ(j)
        for k in range(1, max_order + 1):
            cur = cur * j_dom * QQ((k - 1) * r + 1, k * r)
            f[k] = cur
        new_coeffs = [QQ.zero] * (max_order + 1)
        for a in range(max_order + 1):
            ca = coeffs[a]
            if ca == QQ.zero:
                continue
            for b in range(max_order + 1 - a):
                new_coeffs[a + b] += ca * f[b]
        coeffs = new_coeffs
    return coeffs


def omega_shifted_taylor_coeffs(r: int, beta: int, alpha_frac: Fraction, max_order: int):
    """
    Compute exact Taylor coefficients in t = (x - alpha) of the normalized series
    tilde_omega(alpha + t) = omega(alpha + t) / omega(alpha)
                           = prod_{j=1}^{beta-1} (1 - (j/(1 - j*alpha))*t)^(-1/r) in QQ[[t]].
    """
    coeffs = [QQ.one] + [QQ.zero] * max_order
    if beta <= 1:
        return coeffs
    alpha_q = QQ(alpha_frac.numerator, alpha_frac.denominator)
    for j in range(1, beta):
        j_q = QQ(j)
        gamma_j = j_q / (QQ.one - j_q * alpha_q)
        f = [QQ.one] * (max_order + 1)
        cur = QQ.one
        for k in range(1, max_order + 1):
            cur = cur * gamma_j * QQ((k - 1) * r + 1, k * r)
            f[k] = cur
        new_coeffs = [QQ.zero] * (max_order + 1)
        for a in range(max_order + 1):
            ca = coeffs[a]
            if ca == QQ.zero:
                continue
            for b in range(max_order + 1 - a):
                new_coeffs[a + b] += ca * f[b]
        coeffs = new_coeffs
    return coeffs


def build_pade_system_matrix(r: int, betas, D: int, order_O: int):
    """
    Build the (order_O + 1) x ((m+1)*(D+1)) DomainMatrix over QQ for
    sum_{i=0}^m P_i(x) omega_i(x) = O(x^{order_O + 1}),
    where variables are ordered as [p_{0,0}, ..., p_{0,D}, p_{1,0}, ..., p_{m,D}].
    """
    m_plus_1 = len(betas)
    n_vars = m_plus_1 * (D + 1)
    n_eqs = order_O + 1
    taylors = [omega_taylor_coeffs(r, b, order_O) for b in betas]
    rows = []
    for v in range(n_eqs):
        row = [QQ.zero] * n_vars
        for i in range(m_plus_1):
            base = i * (D + 1)
            t_i = taylors[i]
            k_max = min(D, v)
            for k in range(k_max + 1):
                row[base + k] = t_i[v - k]
        rows.append(row)
    return DomainMatrix(rows, (n_eqs, n_vars), QQ)


def rational_nullspace_to_saturated_zz_basis(dm_qq: DomainMatrix):
    """
    Given a matrix A over QQ, return a saturated ZZ-basis (rows of DomainMatrix over ZZ)
    of ker_QQ(A) cap ZZ^n.
    """
    null_qq = dm_qq.nullspace()
    d, n = null_qq.shape
    if d == 0:
        return DomainMatrix([], (0, n), ZZ)
    rref_qq, _ = null_qq.rref()
    rows_q = rref_qq.to_Matrix()
    denoms = [sp.fraction(rows_q[i, j])[1] for i in range(d) for j in range(n)]
    g = 1
    for dn in denoms:
        g = math.lcm(g, int(dn))
    if g == 1:
        zz_rows = [[ZZ(int(rows_q[i, j])) for j in range(n)] for i in range(d)]
        return DomainMatrix(zz_rows, (d, n), ZZ)
    M_int = [[int(rows_q[i, j] * g) for j in range(n)] for i in range(d)]
    C = [[1 if i == j else 0 for j in range(d)] for i in range(d)]
    for col in range(n):
        vals = [sum(C[r_idx][k] * M_int[k][col] for k in range(d)) % g for r_idx in range(d)]
        if all(v == 0 for v in vals):
            continue
        while sum(1 for v in vals if v != 0) > 1:
            nz = [idx for idx, v in enumerate(vals) if v != 0]
            nz.sort(key=lambda idx: vals[idx])
            i0, i1 = nz[0], nz[1]
            q_div = vals[i1] // vals[i0]
            C[i1] = [C[i1][k] - q_div * C[i0][k] for k in range(d)]
            vals[i1] = vals[i1] % vals[i0]
        nz = [idx for idx, v in enumerate(vals) if v != 0]
        if nz:
            i0 = nz[0]
            v0 = vals[i0]
            mult = g // math.gcd(g, v0)
            C[i0] = [C[i0][k] * mult for k in range(d)]
    sat_rows = []
    for r_idx in range(d):
        row_zz = []
        for j in range(n):
            num = sum(C[r_idx][k] * M_int[k][j] for k in range(d))
            assert num % g == 0
            row_zz.append(ZZ(num // g))
        sat_rows.append(row_zz)
    return DomainMatrix(sat_rows, (d, n), ZZ)


def exact_lll_rows(rows_int, delta_num=3, delta_den=4):
    """
    Fast exact incremental LLL over QQ domain (fixes SymPy 1.13.3's float floor bug in _ddm_lll
    while keeping O(d) incremental Givens updates of mu and g_star without recomputing y_star).
    """
    m = len(rows_int)
    if m <= 1:
        return [list(map(int, r)) for r in rows_int]
    n = len(rows_int[0])
    y = [[ZZ(int(v)) for v in r] for r in rows_int]
    y_star = [[QQ.zero] * n for _ in range(m)]
    mu = [[QQ.zero] * m for _ in range(m)]
    g_star = [QQ.zero] * m
    delta = QQ(delta_num, delta_den)
    half = QQ(1, 2)

    def closest_integer_qq(val):
        # Exact floor(val + 1/2) using arbitrary-precision integer numerator/denominator!
        num = int(QQ.numer(val))
        den = int(QQ.denom(val))
        return ZZ((2 * num + den) // (2 * den))

    def mu_small(i, j):
        return abs(mu[i][j]) <= half

    def reduce_row(i0, i1):
        r = closest_integer_qq(mu[i0][i1])
        if r == 0:
            return
        y[i0] = [y[i0][z] - r * y[i1][z] for z in range(n)]
        r_q = QQ.convert_from(r, ZZ)
        for z in range(i1):
            mu[i0][z] -= r_q * mu[i1][z]
        mu[i0][i1] -= r_q

    for i in range(m):
        y_star[i] = [QQ.convert_from(z, ZZ) for z in y[i]]
        for j in range(i):
            row_dot = sum(QQ.convert_from(y[i][z], ZZ) * y_star[j][z] for z in range(n))
            mu[i][j] = row_dot / g_star[j]
            m_ij = mu[i][j]
            if m_ij != QQ.zero:
                y_star[i] = [y_star[i][z] - m_ij * y_star[j][z] for z in range(n)]
        g_star[i] = sum(y_star[i][z] * y_star[i][z] for z in range(n))

    k = 1
    while k < m:
        if not mu_small(k, k - 1):
            reduce_row(k, k - 1)
        if g_star[k] >= (delta - mu[k][k - 1] ** 2) * g_star[k - 1]:
            for l in range(k - 2, -1, -1):
                if not mu_small(k, l):
                    reduce_row(k, l)
            k += 1
        else:
            nu = mu[k][k - 1]
            alpha = g_star[k] + (nu ** 2) * g_star[k - 1]
            beta = g_star[k - 1] / alpha
            mu[k][k - 1] = nu * beta
            g_star[k] = g_star[k] * beta
            g_star[k - 1] = alpha
            y[k], y[k - 1] = y[k - 1], y[k]
            mu[k][:k - 1], mu[k - 1][:k - 1] = mu[k - 1][:k - 1], mu[k][:k - 1]
            for i in range(k + 1, m):
                xi = mu[i][k]
                mu[i][k] = mu[i][k - 1] - nu * xi
                mu[i][k - 1] = mu[k][k - 1] * mu[i][k] + xi
            k = max(k - 1, 1)

    return [[int(v) for v in row] for row in y]


def tuple_vec_to_polys(vec_zz, m: int, D: int, x_sym):
    polys = []
    for i in range(m + 1):
        coeffs_asc = [int(vec_zz[i * (D + 1) + k]) for k in range(D + 1)]
        p = sp.Poly(list(reversed(coeffs_asc)), x_sym, domain=ZZ)
        polys.append(p)
    return polys


def compute_T_and_TA(r: int, betas, M_bound: int, x_sym):
    factors = [sp.Poly(1 - j * x_sym, x_sym, domain=ZZ) for j in range(1, M_bound + 1)]
    T_poly = sp.Poly(r, x_sym, domain=ZZ)
    for f in factors:
        T_poly = T_poly * f

    n_f = len(factors)
    pref = [sp.Poly(1, x_sym, domain=ZZ)] * (n_f + 1)
    suff = [sp.Poly(1, x_sym, domain=ZZ)] * (n_f + 1)
    for idx in range(n_f):
        pref[idx + 1] = pref[idx] * factors[idx]
    for idx in range(n_f - 1, -1, -1):
        suff[idx] = suff[idx + 1] * factors[idx]

    TA_polys = []
    for b in betas:
        ta = sp.Poly(0, x_sym, domain=ZZ)
        for j in range(1, b):
            idx = j - 1
            term = sp.Poly(j, x_sym, domain=ZZ) * pref[idx] * suff[idx + 1]
            ta = ta + term
        TA_polys.append(ta)
    return T_poly, TA_polys


def compute_wronskian_and_strip(polys, r: int, betas, M_bound: int, x_sym):
    S = [i for i, p in enumerate(polys) if not p.is_zero]
    q = len(S)
    assert q >= 2, f"Expected q >= 2 active polynomials, got S={S}"
    T_poly, TA_polys = compute_T_and_TA(r, betas, M_bound, x_sym)

    mat_polys = [[polys[i] for i in S]]
    for k in range(1, q):
        prev_row = mat_polys[-1]
        cur_row = []
        for col_idx, i in enumerate(S):
            p_prev = prev_row[col_idx]
            p_next = T_poly * p_prev.diff(x_sym) + TA_polys[i] * p_prev
            cur_row.append(p_next)
        mat_polys.append(cur_row)

    ring = ZZ[x_sym]
    dm_rows = [[ring.from_sympy(p.as_expr()) for p in row] for row in mat_polys]
    dm = DomainMatrix(dm_rows, (q, q), ring)
    det_elem = dm.det()
    delta_poly = sp.Poly(ring.to_sympy(det_elem), x_sym, domain=ZZ)
    assert not delta_poly.is_zero, "tilde_Delta_S vanished identically!"

    coeffs_asc = list(reversed(delta_poly.all_coeffs()))
    ord_0 = 0
    while ord_0 < len(coeffs_asc) and coeffs_asc[ord_0] == 0:
        ord_0 += 1

    rem_poly = sp.quo(delta_poly, sp.Poly(x_sym**ord_0, x_sym, domain=ZZ))

    actual_ej = {}
    theory_ej = {}
    for j in range(1, M_bound + 1):
        c_j = sum(1 for i in S if betas[i] <= j)
        p_j = q - c_j
        th = math.comb(c_j, 2) + math.comb(p_j, 2)
        theory_ej[j] = th

        lin_fac = sp.Poly(1 - j * x_sym, x_sym, domain=ZZ)
        cnt = 0
        while True:
            quo_p, r_p = sp.div(rem_poly, lin_fac, domain=ZZ)
            if r_p.is_zero:
                cnt += 1
                rem_poly = quo_p
            else:
                break
        actual_ej[j] = cnt
        assert cnt >= th, f"Divisibility VIOLATION at j={j}: actual={cnt} < theory={th}"

    delta_ord_task2 = rem_poly
    for j in range(1, M_bound + 1):
        extra = actual_ej[j] - theory_ej[j]
        if extra > 0:
            delta_ord_task2 = delta_ord_task2 * (sp.Poly(1 - j * x_sym, x_sym, domain=ZZ) ** extra)

    return {
        "S": S,
        "q": q,
        "deg_tilde_Delta": delta_poly.degree(),
        "ord_0": ord_0,
        "actual_ej": actual_ej,
        "theory_ej": theory_ej,
        "Delta_ord": delta_ord_task2,
        "Delta_ord_fully_stripped": rem_poly,
        "tilde_Delta": delta_poly,
    }


def max_ordinary_multiplicity_fast(poly_zz: sp.Poly, full_factor: bool = False):
    """
    Use square-free decomposition `sqf_list()` (pure polynomial GCDs, microsecond speed even for
    200-digit coefficients!) to compute exact max multiplicity over C/Qbar, and full factor_list()
    only when requested for small-degree Regime (i) display!
    Wait: sqf_list() gives the exact maximum multiplicity over ALL complex roots (both rational AND
    algebraic irrational roots!), which is EVEN STRONGER than rational roots!
    """
    if poly_zz.degree() <= 0:
        return 0, str(poly_zz.as_expr())
    content, sqf_parts = poly_zz.sqf_list()
    max_m = max((mult for _, mult in sqf_parts), default=0)
    if full_factor and poly_zz.degree() <= 10:
        c_f, fac_list = poly_zz.factor_list()
        parts = [f"({f.as_expr()})^{mult}" if mult > 1 else f"({f.as_expr()})" for f, mult in fac_list]
        summary = f"{c_f} * " + " * ".join(parts) if parts else str(c_f)
    else:
        parts = [f"[deg {f.degree()}]^{mult}" for f, mult in sqf_parts]
        summary = " * ".join(parts)
    return max_m, summary


def weighted_lll_basis(sat_zz: DomainMatrix, m: int, D: int, M_bound: int):
    d, n = sat_zz.shape
    W = [int((2 * M_bound) ** (D - (col % (D + 1)))) for col in range(n)]
    mat_zz = sat_zz.to_Matrix()
    scaled_rows = [[int(mat_zz[i, col]) * W[col] for col in range(n)] for i in range(d)]
    lll_rows = exact_lll_rows(scaled_rows)
    unscaled_vecs = []
    weighted_sup_norms = []
    for i in range(d):
        vec = []
        max_wnorm = 0.0
        for col in range(n):
            val_scaled = int(lll_rows[i][col])
            assert val_scaled % W[col] == 0
            val = val_scaled // W[col]
            vec.append(val)
            k = col % (D + 1)
            wn = abs(val) / ((2 * M_bound) ** k)
            if wn > max_wnorm:
                max_wnorm = wn
        unscaled_vecs.append(vec)
        weighted_sup_norms.append(max_wnorm)
    return unscaled_vecs, weighted_sup_norms


def run_all_probes():
    x = sp.Symbol("x")
    report = {
        "regime_i_maximal": [],
        "regime_ii_siegel_lll": [],
        "adversarial_two_point_and_column": [],
        "mahler_and_hn_skew": [],
    }

    print("=== EXPERIMENT 1: REGIME (i) MAXIMAL PADE ORDER O_max = (m+1)(D+1) - 2 ===")
    regime_i_configs = [
        (2, [0, 2], 2, list(range(1, 9))),
        (2, [0, 4], 4, [1, 2, 3, 4, 6, 8]),
        (3, [0, 3], 3, list(range(1, 9))),
        (2, [0, 2, 4], 4, list(range(1, 9))),
        (2, [0, 2, 6], 6, [1, 2, 3, 4, 6]),
        (3, [0, 3, 6], 6, [1, 2, 3, 4, 6, 8]),
        (2, [0, 2, 4, 6], 6, list(range(1, 9))),
        (3, [0, 3, 6, 9], 9, [1, 2, 3, 4, 5, 6]),
        (2, [0, 2, 4, 6, 8], 8, list(range(1, 9))),
        (2, [0, 2, 4, 6, 10], 10, [1, 2, 3, 4, 5]),
    ]

    for r, betas, M_bound, D_list in regime_i_configs:
        m = len(betas) - 1
        tilde_betas = [max(1, b) for b in betas]
        theory_deg_bound = sum(
            tilde_betas[v] - tilde_betas[u] - 1
            for u in range(m + 1)
            for v in range(u + 1, m + 1)
        )
        for D in D_list:
            O_max = (m + 1) * (D + 1) - 2
            dm_qq = build_pade_system_matrix(r, betas, D, O_max)
            sat_zz = rational_nullspace_to_saturated_zz_basis(dm_qq)
            null_dim = sat_zz.shape[0]
            vec = [int(sat_zz.to_Matrix()[0, c]) for c in range(sat_zz.shape[1])]
            polys = tuple_vec_to_polys(vec, m, D, x)
            res = compute_wronskian_and_strip(polys, r, betas, M_bound, x)
            q = res["q"]
            ord_0_lb = O_max + 2 - q
            assert res["ord_0"] >= ord_0_lb
            deg_ord = res["Delta_ord"].degree()
            max_mult, fac_str = max_ordinary_multiplicity_fast(
                res["Delta_ord_fully_stripped"], full_factor=(deg_ord <= 8)
            )
            ej_exact = all(res["actual_ej"][j] == res["theory_ej"][j] for j in range(1, M_bound + 1))

            rec = {
                "r": r,
                "m": m,
                "betas": betas,
                "M": M_bound,
                "D": D,
                "O_max": O_max,
                "null_dim": null_dim,
                "q": q,
                "deg_tilde_Delta": res["deg_tilde_Delta"],
                "ord_0": res["ord_0"],
                "ord_0_theory": ord_0_lb,
                "sum_ej_actual": sum(res["actual_ej"].values()),
                "sum_ej_theory": sum(res["theory_ej"].values()),
                "ej_all_exact": ej_exact,
                "deg_Delta_ord": deg_ord,
                "theory_deg_Delta_ord": theory_deg_bound,
                "max_ord_mult": max_mult,
                "factorization": fac_str,
            }
            report["regime_i_maximal"].append(rec)
        sample_rec = report["regime_i_maximal"][-1]
        print(
            f"  [Regime i] r={r}, m={m}, betas={betas}: D in {D_list} -> "
            f"deg(Delta_ord)={[x_rec['deg_Delta_ord'] for x_rec in report['regime_i_maximal'][-len(D_list):]]} "
            f"(theory={theory_deg_bound}, ej_exact={sample_rec['ej_all_exact']}, max_ord_mult={sample_rec['max_ord_mult']}, "
            f"fac_Dmax={sample_rec['factorization']})"
        )

    print("\n=== EXPERIMENT 2: REGIME (ii) SIEGEL-BOX LLL BASIS & MULTI-TUPLE GCD ===")
    regime_ii_configs = [
        (2, [0, 2, 4], 4, 2, 1, [2, 3, 4, 5, 6, 7, 8]),          # m=2, gamma=2, eps_0=1
        (2, [0, 2, 4, 6], 6, 5, 2, [2, 4, 6, 8]),               # m=3, gamma=2.5, eps_0=1.5
        (2, [0, 2, 4, 6, 8], 8, 3, 1, [2, 3, 4, 5, 6, 7, 8]),   # m=4, gamma=3, eps_0=2 (Table 1 N^{5/6})
        (3, [0, 3, 6, 9, 12], 12, 3, 1, [2, 3, 4, 5, 6]),       # r=3, m=4, gamma=3, eps_0=2
    ]

    for r, betas, M_bound, g_num, g_den, D_list in regime_ii_configs:
        m = len(betas) - 1
        tilde_betas = [max(1, b) for b in betas]
        for D in D_list:
            order_O = (g_num * D) // g_den
            dm_qq = build_pade_system_matrix(r, betas, D, order_O)
            sat_zz = rational_nullspace_to_saturated_zz_basis(dm_qq)
            d_null = sat_zz.shape[0]
            vecs, wnorms = weighted_lll_basis(sat_zz, m, D, M_bound)

            n_check = min(3, d_null)
            tuple_infos = []
            delta_ords = []
            for ell in range(n_check):
                polys_ell = tuple_vec_to_polys(vecs[ell], m, D, x)
                res_ell = compute_wronskian_and_strip(polys_ell, r, betas, M_bound, x)
                q_ell = res_ell["q"]
                S_ell = res_ell["S"]
                th_deg_from_O = (q_ell * D - order_O + q_ell - 2) + sum(
                    tilde_betas[S_ell[v]] - tilde_betas[S_ell[u]] - 1
                    for u in range(q_ell)
                    for v in range(u + 1, q_ell)
                )
                assert res_ell["Delta_ord"].degree() <= th_deg_from_O, (
                    f"Degree bound violated: {res_ell['Delta_ord'].degree()} > {th_deg_from_O}"
                )
                max_m, sqf_str = max_ordinary_multiplicity_fast(res_ell["Delta_ord_fully_stripped"])
                delta_ords.append(res_ell["Delta_ord_fully_stripped"])
                tuple_infos.append({
                    "ell": ell + 1,
                    "q": q_ell,
                    "S": S_ell,
                    "weighted_norm": round(wnorms[ell], 4),
                    "ord_0": res_ell["ord_0"],
                    "ord_0_lb": order_O + 2 - q_ell,
                    "deg_Delta_ord": res_ell["Delta_ord"].degree(),
                    "th_deg_Delta_ord": th_deg_from_O,
                    "max_ord_mult": max_m,
                    "sqf_profile": sqf_str,
                })

            p1_l = tuple_vec_to_polys(vecs[0], m, D, x)
            p2_l = tuple_vec_to_polys(vecs[1], m, D, x)
            lll12_qx_indep = any(
                not (p1_l[i] * p2_l[j] - p1_l[j] * p2_l[i]).is_zero
                for i in range(m + 1)
                for j in range(i + 1, m + 1)
            )

            gcd_12 = sp.gcd(delta_ords[0], delta_ords[1]) if len(delta_ords) >= 2 else delta_ords[0]
            gcd_123 = sp.gcd(gcd_12, delta_ords[2]) if len(delta_ords) >= 3 else gcd_12
            rec = {
                "r": r,
                "m": m,
                "betas": betas,
                "gamma": f"{g_num}/{g_den}",
                "D": D,
                "O": order_O,
                "d_null": d_null,
                "lll12_Qx_independent": lll12_qx_indep,
                "lll_tuples": tuple_infos,
                "deg_gcd_12": sp.Poly(gcd_12, x, domain=ZZ).degree(),
                "deg_gcd_123": sp.Poly(gcd_123, x, domain=ZZ).degree(),
            }
            report["regime_ii_siegel_lll"].append(rec)
            print(
                f"  [Regime ii] r={r}, m={m}, gamma={g_num}/{g_den}, D={D}, O={order_O}, d_null={d_null}: "
                f"LLL1(S={tuple_infos[0]['S']}, deg_ord={tuple_infos[0]['deg_Delta_ord']}/{tuple_infos[0]['th_deg_Delta_ord']}, "
                f"max_mult={tuple_infos[0]['max_ord_mult']}), "
                f"LLL12_Qx_indep={lll12_qx_indep}, deg_gcd(1,2)={rec['deg_gcd_12']}, deg_gcd(1,2,3)={rec['deg_gcd_123']}"
            )

    print("\n=== EXPERIMENT 3: ADVERSARIAL NULLSPACE TEST (PRIMITIVE TWO-POINT PADE & MULTI-TUPLE SUBSPACE) ===")
    r, betas, M_bound = 2, [0, 2, 4, 6, 8], 8
    m = 4
    n0 = 11
    alpha_frac = Fraction(1, n0)

    for D in [2, 3, 4, 5, 6, 7, 8]:
        order_O = 3 * D
        dm_O = build_pade_system_matrix(r, betas, D, order_O)
        null_O = dm_O.nullspace()
        d_null, n_vars = null_O.shape  # 2*D + 4

        # (A) PRIMITIVE TWO-POINT PADE ADVERSARY AT x = 0 (order O) AND x = 1/n0 (order O_alpha = d_null - 2)
        O_alpha = d_null - 2
        shifted_taylors = [omega_shifted_taylor_coeffs(r, b, alpha_frac, O_alpha) for b in betas]
        alpha_q = QQ(1, n0)
        rows_alpha = []
        for v in range(O_alpha + 1):
            row = [QQ.zero] * n_vars
            for i in range(m + 1):
                base = i * (D + 1)
                st_i = shifted_taylors[i]
                for k in range(D + 1):
                    acc = QQ.zero
                    for u in range(min(k, v) + 1):
                        acc += QQ(math.comb(k, u)) * (alpha_q ** (k - u)) * st_i[v - u]
                    row[base + k] = acc
            rows_alpha.append(row)
        dm_alpha = DomainMatrix(rows_alpha, (O_alpha + 1, n_vars), QQ)
        dm_joint = dm_O.vstack(dm_alpha)
        # Note: we only need a single primitive integer vector in ker(dm_joint) (dim=1), no huge HNF needed!
        null_joint = dm_joint.nullspace()
        assert null_joint.shape[0] >= 1
        r0 = null_joint.to_Matrix().row(0)
        den_lcm = 1
        for c in range(n_vars):
            den_lcm = math.lcm(den_lcm, int(sp.fraction(r0[c])[1]))
        vec_adv = [int(r0[c] * den_lcm) for c in range(n_vars)]
        g_vec = 0
        for val in vec_adv:
            g_vec = math.gcd(g_vec, abs(val))
        vec_adv = [val // g_vec for val in vec_adv]
        polys_adv = tuple_vec_to_polys(vec_adv, m, D, x)

        g_poly = polys_adv[0]
        for p in polys_adv[1:]:
            g_poly = sp.gcd(g_poly, p)
        is_primitive = (sp.Poly(g_poly, x).degree() == 0)
        nonzero_at_alpha = sum(1 for p in polys_adv if p.as_expr().subs(x, sp.Rational(1, n0)) != 0)

        res_adv = compute_wronskian_and_strip(polys_adv, r, betas, M_bound, x)
        target_fac = sp.Poly(n0 * x - 1, x, domain=ZZ)
        rem_p = res_adv["Delta_ord"]
        ord_alpha = 0
        while True:
            q_p, r_p = sp.div(rem_p, target_fac, domain=ZZ)
            if r_p.is_zero:
                ord_alpha += 1
                rem_p = q_p
            else:
                break

        # (B) TWO Q(x)-INDEPENDENT TUPLES BOTH VANISHING TO ORDER >= 2*D - 2 AT x = 1/11!
        dm_joint_2 = dm_O.vstack(DomainMatrix(rows_alpha[:-1], (O_alpha, n_vars), QQ))
        null_j2 = dm_joint_2.nullspace()
        assert null_j2.shape[0] >= 2
        pair_vecs = []
        for r_i in range(2):
            rr = null_j2.to_Matrix().row(r_i)
            dl = 1
            for c in range(n_vars):
                dl = math.lcm(dl, int(sp.fraction(rr[c])[1]))
            vv = [int(rr[c] * dl) for c in range(n_vars)]
            gv = 0
            for val in vv:
                gv = math.gcd(gv, abs(val))
            pair_vecs.append([val // gv for val in vv])
        p1_list = tuple_vec_to_polys(pair_vecs[0], m, D, x)
        p2_list = tuple_vec_to_polys(pair_vecs[1], m, D, x)
        qx_indep = any(
            not (p1_list[i] * p2_list[j] - p1_list[j] * p2_list[i]).is_zero
            for i in range(m + 1)
            for j in range(i + 1, m + 1)
        )
        res1 = compute_wronskian_and_strip(p1_list, r, betas, M_bound, x)
        res2 = compute_wronskian_and_strip(p2_list, r, betas, M_bound, x)
        gcd_adv_12 = sp.Poly(sp.gcd(res1["Delta_ord"], res2["Delta_ord"]), x, domain=ZZ)
        ord_alpha_gcd12 = 0
        rem_g = gcd_adv_12
        while True:
            q_p, r_p = sp.div(rem_g, target_fac, domain=ZZ)
            if r_p.is_zero:
                ord_alpha_gcd12 += 1
                rem_g = q_p
            else:
                break

        adv_rec = {
            "D": D,
            "O": order_O,
            "d_null": d_null,
            "n0": n0,
            "two_point_O_alpha": O_alpha,
            "is_primitive_gcd_1": is_primitive,
            "num_Pi_nonzero_at_alpha": nonzero_at_alpha,
            "q": res_adv["q"],
            "deg_Delta_ord": res_adv["Delta_ord"].degree(),
            "ord_at_1_over_n0": ord_alpha,
            "theory_lb_2D_minus_1": O_alpha + 2 - res_adv["q"],
            "pair_Qx_independent": qx_indep,
            "pair_common_ord_at_1_over_n0": ord_alpha_gcd12,
        }
        report["adversarial_two_point_and_column"].append(adv_rec)
        print(
            f"  [Adversary m=4, gamma=3] D={D} (d_null={d_null}): "
            f"primitive(gcd=1)={is_primitive}, #P_i(1/11)!=0 is {nonzero_at_alpha}/5, "
            f"ord_{{1/11}}(Delta_ord) = {ord_alpha} (theory lb={O_alpha + 2 - res_adv['q']}, total deg={res_adv['Delta_ord'].degree()}) | "
            f"2 Q(x)-indep pair: Q(x)-indep={qx_indep}, common ord_{{1/11}}={ord_alpha_gcd12}"
        )

    print("\n=== EXPERIMENT 4: MAHLER BASIS DEGREES & HARDER-NARASIMHAN SUCCESSIVE MINIMA SKEW ===")
    for label, betas_test, M_test in [
        ("skewed_betas", [0, 2, 4, 6, 16], 16),
        ("balanced_betas", [0, 10, 12, 14, 16], 16),
    ]:
        D_test = 6
        O_test = 18
        dims = {}
        for d_deg in range(0, O_test + 2):
            dm_d = build_pade_system_matrix(2, betas_test, d_deg, O_test)
            dims[d_deg] = dm_d.shape[1] - dm_d.rank()
        mahler_degrees = []
        for d_deg in range(0, O_test + 2):
            d_curr = dims[d_deg]
            d_prev1 = dims.get(d_deg - 1, 0)
            d_prev2 = dims.get(d_deg - 2, 0)
            count_at_d = d_curr - 2 * d_prev1 + d_prev2
            mahler_degrees.extend([d_deg] * count_at_d)

        dm_6 = build_pade_system_matrix(2, betas_test, D_test, O_test)
        sat_6 = rational_nullspace_to_saturated_zz_basis(dm_6)
        vecs_6, wnorms_6 = weighted_lll_basis(sat_6, 4, D_test, M_test)
        supports_6 = [[i for i, p in enumerate(tuple_vec_to_polys(v, 4, D_test, x)) if not p.is_zero] for v in vecs_6]

        hn_rec = {
            "label": label,
            "betas": betas_test,
            "M": M_test,
            "D": D_test,
            "O": O_test,
            "mahler_degrees": mahler_degrees,
            "sum_mahler_degrees": sum(mahler_degrees),
            "expected_O_plus_1": O_test + 1,
            "lll_weighted_norms": [round(w, 4) for w in wnorms_6],
            "ratio_max_over_min_norm": round(max(wnorms_6) / max(min(wnorms_6), 1e-30), 2),
            "first_half_supports": supports_6[:8],
            "last_vec_support": supports_6[-1],
        }
        report["mahler_and_hn_skew"].append(hn_rec)
        print(
            f"  [Mahler/HN {label}] betas={betas_test}: Mahler degrees={mahler_degrees} (sum={sum(mahler_degrees)} == O+1={O_test+1}), "
            f"min_wnorm={wnorms_6[0]:.4g}, median_wnorm={wnorms_6[len(wnorms_6)//2]:.4g}, max_wnorm={wnorms_6[-1]:.4g}, "
            f"ratio={hn_rec['ratio_max_over_min_norm']:.4g}, vec[0] support={supports_6[0]}, vec[-1] support={supports_6[-1]}"
        )

    out_path = "fuchsian_multiplicity_results.json"
    with open(out_path, "w") as f:
        json.dump(report, f, indent=2)
    print(f"\nSaved full JSON results to {out_path}")


if __name__ == "__main__":
    t0 = time.time()
    run_all_probes()
    print(f"Total runtime: {time.time() - t0:.2f}s")
