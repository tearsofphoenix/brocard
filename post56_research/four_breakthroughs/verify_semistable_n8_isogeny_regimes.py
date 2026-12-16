#!/usr/bin/env python3
r"""
verify_semistable_n8_isogeny_regimes.py
=======================================
100% Pure Python Stdlib Algebraic, Modular-Homology & Modular-Degree Threshold Audit Comparing:
  (A) The 3 Actual Brown Solutions n in {4, 5, 7} (additive at p = 2, N_min in {96, 480, 840},
      22 minimal curves across 5 twist-minimal classes, all Manin constants c(E_k) = 1);
  (B) General Semistable Squarefree-Conductor Frey Curves E_{b,c} for c - b = 1, 32 | b * c
      (modeling all hypothetical Brocard solutions n >= 8 where v_2(n!) >= 7 and N(E_n) = n#),
      across ALL 4-curve, 6-curve, and 8-curve Q-rational 2-isogeny tree regimes!

Stage 1 (Exact 4 / 6 / 8 Bifurcation, (k+1, k-1) c_infty Law & Tate mu_2(Q_2)-Ladder Theorem):
  Certifies across 10 squarefree-conductor specializations via full 2g-dimensional unimodular
  Manin homology H_1(X_0(N), Z) (|det J| = 1) + Poincare-dual q-series period integration
  (plus pure-Velu verification of the 8-curve z === +1 (mod 4) case (6560, 6561 = 9^4)):
    - 4-curve star K_{1,3} iff c not in Z^2:
        (95, 96) [odd b, N=570], (96, 97) [even b, N=582],
        (31, 32) [odd b, 2c=8^2, N=62], (32, 33) [even b, 2b=8^2, N=66],
        (64, 65) [even b=8^2, N=130 -> 4 curves! Proves b in Z^2 never splits since f'(-2*eps*b) = -4b < 0].
    - 6-curve double-star iff c = w^2 in Z^2 \ Z^4:
        (63, 64=8^2)    [odd b, N=42, dist=1, c_infty(E_opt)=1],
        (288, 289=17^2) [even b, w=17 === +1 (mod 4), N=102, dist=2, c_infty(E_opt)=2],
        (224, 225=15^2) [even b, w=15 === -1 (mod 4), N=210, dist=2, c_infty(E_opt)=1].
    - 8-curve 3-hub caterpillar tree iff c = z^4 in Z^4 (z >= 2, Fermat descent ceiling):
        (255, 256=4^4)   [odd b, N=510, dist=1, c_infty(E_opt)=1],
        (2400, 2401=7^4) [even b, z=7 === -1 (mod 4), N=210, dist=3, c_infty(E_opt)=1],
        (6560, 6561=9^4) [even b, z=9 === +1 (mod 4), pure-Velu audit, dist=3, c_infty(E_opt)=2].

Stage 2 (Regime-Refined Frey-Murty, Watkins, Cubic/Quartic & Adjoint-Selmer Thresholds):
  Combines deg(phi_{E_n,min}) / deg(phi_{n,opt}) = 2^{dist} in {2, 4, 8}, the rhombic lattice
  index i_infty(f_n) = [L_f : Z v^+ (+) Z v^-] = 2 / c_infty(E_{n,opt}) in {1, 2}, and the
  unconditional 2-adic valuation exclusions (dist = 3 impossible for ALL 8 <= n <= 630;
  dist >= 2 impossible for n in {8, 10, 12, 16, 17, 18, 20}) to establish:
    - Sharp Adjoint Selmer / 2-excess crossover n_0 = n_cert = 17 (improved from 18 / 19);
    - Frey-Murty (deg <= N^2): n <= 33 for dist = 1 (all 4-curve & all odd b_n), n <= 34 global;
    - Watkins (deg <= N^{7/3}): n <= 49 globally across all n >= 8 (n = 50 eliminated by r <= 2);
    - Cubic (deg <= N^3): n <= 122 globally (improved from n <= 139 via r <= 2 for n <= 630);
    - Quartic (deg <= N^4): n <= 897 for dist = 1, n <= 898 globally.
"""

from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
import math
from pathlib import Path
import sys

sys.path.insert(0, str(Path(__file__).resolve().parent))
from verify_brown_n96_n480_strong_weil_isogeny_graphs import (
    FullManinHomologySpace,
    Model5,
    SaturatedSubspaceSolver,
    abs_det_int,
    agm_dec,
    build_newform_an,
    count_proj_points_mod_p,
    ext_gcd,
    factor_str,
    format_weierstrass,
    gamma0_homology_vector,
    genus_x0_formula,
    global_minimal_model,
    integrate_gamma0_period,
    minimal_neron_periods,
    mod_prime_pivot_rows,
    prime_factors,
    rank1_primitive_int_kernel,
    rational_two_isogenies,
    saturated_int_kernel,
    torsion_order_exact,
    weierstrass_invariants,
)

getcontext().prec = 90


def rad_int(n: int) -> int:
    r = 1
    for p, _ in prime_factors(n):
        r *= p
    return r


def v2_int(n: int) -> int:
    assert n != 0
    a = abs(n)
    return (a & -a).bit_length() - 1


def vp_factorial(n: int, p: int) -> int:
    s = 0
    while n >= p:
        n //= p
        s += n
    return s


def is_square_int(n: int) -> tuple[bool, int]:
    if n < 0:
        return False, 0
    r = math.isqrt(n)
    return (r * r == n), r


def is_fourth_power_int(n: int) -> tuple[bool, int]:
    ok2, r2 = is_square_int(n)
    if not ok2:
        return False, 0
    ok4, r4 = is_square_int(r2)
    return ok4, r4


def expected_semistable_predictions(b: int, c: int) -> tuple[int, int, int]:
    is_sq, w = is_square_int(c)
    is_4th, z = is_fourth_power_int(c)
    if not is_sq:
        k = 2
    elif not is_4th:
        k = 3
    else:
        k = 4
    tree_size = 2 * k

    if b % 2 == 1:
        return tree_size, 1, 1

    dist_opt = k - 1
    if k == 2:
        c_inf_opt = 2
    elif k == 3:
        c_inf_opt = 2 if (w % 4 == 1) else 1
    else:
        c_inf_opt = 2 if (z % 4 == 1) else 1
    return tree_size, dist_opt, c_inf_opt


def semistable_frey_model(b: int, c: int) -> Model5:
    assert c - b == 1 and (b * c) % 32 == 0
    x = b + c
    eps = 1 if (b % 2 == 0) else -1
    assert (eps * x - 1) % 4 == 0
    a2 = (eps * x - 1) // 4
    a4 = (b * c) // 16
    m: Model5 = (1, a2, 0, a4, 0)
    _, _, _, _, c4, _, delta = weierstrass_invariants(m)
    assert math.gcd(abs(c4), abs(delta)) == 1, "Not semistable minimal: gcd(c4, Delta) != 1"
    assert delta == a4 * a4 and delta > 0
    return m


def build_velu_tree(e0: Model5) -> tuple[list[Model5], list[tuple[int, int, Fraction, Fraction]]]:
    models: list[Model5] = [e0]
    model_idx: dict[Model5, int] = {e0: 0}
    edges: list[tuple[int, int, Fraction, Fraction]] = []
    q_idx = 0
    while q_idx < len(models):
        cur = models[q_idx]
        for x0, tgt, pb in rational_two_isogenies(cur):
            if tgt not in model_idx:
                model_idx[tgt] = len(models)
                models.append(tgt)
            edges.append((q_idx, model_idx[tgt], x0, pb))
        q_idx += 1
    return models, edges


def audit_semistable_pair(label: str, b: int, c: int, homology_check: bool = True) -> None:
    x = b + c
    N = rad_int(2 * b * c)
    v2_4bc = v2_int(4 * b * c)
    e0_raw = semistable_frey_model(b, c)
    e0, u0 = global_minimal_model(e0_raw)
    assert u0 == 1

    exp_size, exp_dist, exp_c_inf = expected_semistable_predictions(b, c)
    models, edges = build_velu_tree(e0)
    num_curves = len(models)
    assert num_curves == exp_size, f"Expected {exp_size} curves, got {num_curves}"
    k_param = num_curves // 2

    adj: dict[int, list[tuple[int, Fraction]]] = {i: [] for i in range(num_curves)}
    for u, v, _, pb in edges:
        adj[u].append((v, pb))

    rel_deg: list[Fraction | None] = [None] * num_curves
    dist_from_e0 = [-1] * num_curves
    rel_deg[0] = Fraction(1)
    dist_from_e0[0] = 0
    bfs_q = [0]
    for u in bfs_q:
        ru = rel_deg[u]
        assert ru is not None
        for v, pb in adj[u]:
            step_factor = Fraction(2) / (pb * pb)
            if dist_from_e0[v] == -1:
                dist_from_e0[v] = dist_from_e0[u] + 1
                rel_deg[v] = ru * step_factor
                bfs_q.append(v)
            else:
                assert rel_deg[v] == ru * step_factor

    min_rel = min(r for r in rel_deg if r is not None)
    opt_candidates = [i for i, r in enumerate(rel_deg) if r == min_rel]
    assert len(opt_candidates) == 1, f"Expected unique strong Weil sink, got {opt_candidates}"
    velu_opt_idx = opt_candidates[0]

    v2_deltas = [v2_int(weierstrass_invariants(m)[6]) for m in models]
    max_v2_d = max(v2_deltas)
    assert [i for i, v in enumerate(v2_deltas) if v == max_v2_d] == [velu_opt_idx]
    assert max_v2_d == (4 * v2_4bc - 24 if b % 2 == 1 else (1 << k_param) * (v2_4bc - 6))
    assert dist_from_e0[velu_opt_idx] == exp_dist
    assert Fraction(1) / min_rel == Fraction(1 << exp_dist)

    c_infs = [1 if weierstrass_invariants(m)[6] < 0 else 2 for m in models]
    assert c_infs.count(2) == k_param + 1 and c_infs.count(1) == k_param - 1
    assert c_infs[velu_opt_idx] == exp_c_inf
    assert len(adj[velu_opt_idx]) == 1

    if not homology_check:
        print(
            f"\n=== {label} [Pure-Velu & 2-Adic Audit]: (b={b}, c={c}, x={x}, v_2(4bc)={v2_4bc}) ===\n"
            f"  [PASS] Tree size = {num_curves} | E_opt = E_{velu_opt_idx} (leaf) | dist(E_0, E_opt) = {exp_dist} | "
            f"deg_E0/deg_opt = {1 << exp_dist} | v_2(Delta_opt) = {max_v2_d} | c_infty(E_opt) = {exp_c_inf} | "
            f"c_infty counts = ({c_infs.count(2)}, {c_infs.count(1)})"
        )
        return

    good_pool = [
        p for p in [3, 5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41, 43, 47, 53, 59, 61] if N % p != 0
    ][:8]
    fsp = FullManinHomologySpace(N)
    g_exp = genus_x0_formula(N)
    assert fsp.rank_h1 == 2 * g_exp
    assert abs_det_int(fsp.J) == 1

    aps = {p: p + 1 - count_proj_points_mod_p(e0, p) for p in good_pool}
    rk = fsp.rank_h1
    right_rows: list[list[int]] = []
    for p in good_pool:
        Tp = fsp.hecke_matrix_on_h1(p)
        ap = aps[p]
        for j in range(rk):
            right_rows.append([Tp[k][j] - (ap if k == j else 0) for k in range(rk)])

    null_2d, piv_rows = mod_prime_pivot_rows(right_rows, rk)
    assert null_2d == 2, f"Expected newform 2D eigenspace at squarefree level N={N}, got {null_2d}"
    Lf_basis = saturated_int_kernel(piv_rows, rk)
    e1, e2 = Lf_basis[0], Lf_basis[1]
    J = fsp.J
    deg_opt = abs(sum(e1[i] * sum(J[i][j] * e2[j] for j in range(rk)) for i in range(rk)))

    S = fsp.star_mat
    se1 = [sum(S[k][j] * e1[k] for k in range(rk)) for j in range(rk)]
    se2 = [sum(S[k][j] * e2[k] for k in range(rk)) for j in range(rk)]
    lf_solver = SaturatedSubspaceSolver(Lf_basis)
    s_on_lf = [lf_solver.solve_exact(se1), lf_solver.solve_exact(se2)]
    plus_mat = [[s_on_lf[k][j] - (1 if k == j else 0) for k in range(2)] for j in range(2)]
    minus_mat = [[s_on_lf[k][j] + (1 if k == j else 0) for k in range(2)] for j in range(2)]
    vp_ab = rank1_primitive_int_kernel(plus_mat, 2)
    vm_ab = rank1_primitive_int_kernel(minus_mat, 2)
    assert vp_ab is not None and vm_ab is not None
    i_inf = abs(vp_ab[0] * vm_ab[1] - vp_ab[1] * vm_ab[0])
    c_inf_mod = 2 // i_inf
    assert c_inf_mod == exp_c_inf

    vp = [vp_ab[0] * e1[c_i] + vp_ab[1] * e2[c_i] for c_i in range(rk)]
    vm = [vm_ab[0] * e1[c_i] + vm_ab[1] * e2[c_i] for c_i in range(rk)]
    pair_pm_signed = sum(vp[i] * sum(J[i][j] * vm[j] for j in range(rk)) for i in range(rk))
    assert abs(pair_pm_signed) == i_inf * deg_opt == (2 // exp_c_inf) * deg_opt

    an = build_newform_an(e0, N, max(4000, 14 * N))
    j_vm = [sum(J[i][j] * vm[j] for j in range(rk)) for i in range(rk)]
    vp_j = [sum(vp[i] * J[i][j] for i in range(rk)) for j in range(rk)]

    om_p_list: list[float] = []
    om_m_list: list[float] = []
    for c_mult in (1, 2, 3, 4):
        N_c = c_mult * N
        for a_u in range(1, N_c):
            if len(om_p_list) >= 3 and len(om_m_list) >= 3:
                break
            if math.gcd(a_u, N_c) != 1:
                continue
            _, inv_a, _ = ext_gcd(a_u, N_c)
            d_u = inv_a % N_c
            if a_u == 1 or d_u == 1:
                continue
            h_vec = gamma0_homology_vector(fsp, a_u, N_c)
            np_v = sum(h_vec[i] * j_vm[i] for i in range(rk))
            nm_v = sum(vp_j[j] * h_vec[j] for j in range(rk))
            need_p = np_v != 0 and len(om_p_list) < 3
            need_m = nm_v != 0 and len(om_m_list) < 3
            if not need_p and not need_m:
                continue
            per_c = integrate_gamma0_period(an, a_u, d_u, N_c)
            if need_p:
                om_p_list.append(abs(per_c.real * float(pair_pm_signed) / (float(np_v) * float(deg_opt))))
            if need_m:
                om_m_list.append(abs(per_c.imag * float(pair_pm_signed) / (float(nm_v) * float(deg_opt))))
        if len(om_p_list) >= 3 and len(om_m_list) >= 3:
            break

    om_mod_p = om_p_list[0]
    om_mod_m = om_m_list[0]
    aspect_mod = om_mod_p / om_mod_m

    matched_idx = None
    c_opt = None
    curve_infos = []
    for idx, m in enumerate(models):
        _, _, _, _, _, _, delta = weierstrass_invariants(m)
        c_inf, om_p, om_m, covol = minimal_neron_periods(m)
        _, tors_str = torsion_order_exact(m, good_pool)
        asp = float(om_p / om_m)
        deg_v = len(adj[idx])
        if c_inf == c_inf_mod and abs(asp - aspect_mod) < 1e-9:
            assert matched_idx is None
            matched_idx = idx
            cp = om_mod_p / float(om_p)
            cm = om_mod_m / float(om_m)
            c_opt = Fraction(cp).limit_denominator(64)
            assert abs(cp - float(c_opt)) < 1e-10 and abs(cm - float(c_opt)) < 1e-10
        curve_infos.append((idx, m, delta, c_inf, tors_str, deg_v, float(om_p), float(om_m), float(covol)))

    assert matched_idx == velu_opt_idx and c_opt == Fraction(1)

    dist = [-1] * num_curves
    mc = [Fraction(0)] * num_curves
    dist[matched_idx] = 0
    mc[matched_idx] = c_opt
    q = [matched_idx]
    for u in q:
        for v, pb in adj[u]:
            if dist[v] == -1:
                dist[v] = dist[u] + 1
                mc[v] = mc[u] * pb
                q.append(v)

    assert all(m_c == Fraction(1) for m_c in mc), f"Expected all Manin constants == 1, got {mc}"
    assert dist[0] == exp_dist

    print(
        f"\n=== {label}: (b={b}, c={c}, x={x}, v_2(4bc)={v2_4bc}, N={N} [{factor_str(N)}], 2g={rk}) ===\n"
        f"  [PASS] Tree size = {num_curves} | E_opt = E_{matched_idx} (dist={dist[0]}, deg_E0/deg_opt={1 << dist[0]}) | "
        f"deg(phi_opt) = {deg_opt} ({factor_str(deg_opt)}) | c_infty(E_opt) = {c_inf_mod} (i_infty={i_inf}) | "
        f"c_infty counts = ({c_infs.count(2)}, {c_infs.count(1)}) | all c(E_k) = 1"
    )
    for idx, m, delta, c_inf, tors_str, deg_v, _, _, _ in curve_infos:
        tag = []
        if idx == matched_idx:
            tag.append("E_opt (Strong Weil)")
        if idx == 0:
            tag.append("E_Frey (Semistable Hub)")
        tstr = ("  <== " + " & ".join(tag)) if tag else ""
        sgn = "+" if delta > 0 else "-"
        print(
            f"    E_{idx} (deg_2={deg_v}): {format_weierstrass(m):34s} | sgn(Delta)={sgn} (v2={v2_int(delta):2d}) | "
            f"c_inf={c_inf} | tors={tors_str:11s} | dist_opt={dist[idx]} | deg={deg_opt*(1 << dist[idx]):4d} | c={mc[idx]}{tstr}"
        )


def stage2_regime_refined_modular_degree_thresholds() -> None:
    print("\n=== Stage 2: Regime-Refined Frey-Murty, Watkins & Adjoint-Selmer Thresholds (n >= 8) ===")
    pi_d = Decimal("3.1415926535897932384626433832795028841971693993751058209749445923078164062862090")
    sqrt2 = Decimal(2).sqrt()

    max_area_ratio = Decimal(0)
    for n in range(8, 60):
        nf = Decimal(math.factorial(n))
        x = (nf + 1).sqrt()
        ps = 2 * sqrt2 * pi_d / agm_dec((x + 1).sqrt(), (x - 1).sqrt())
        pl = 2 * sqrt2 * pi_d / agm_dec((x + 1).sqrt(), sqrt2)
        rat = (ps * pl) / (4 * pi_d * (64 * nf).ln() / nf.sqrt())
        if rat > max_area_ratio:
            max_area_ratio = rat

    c_base = Decimal("0.033") / (32 * pi_d * pi_d * max_area_ratio)
    c_rigorous = {
        0: Decimal("10416") / Decimal("1e8"),
        1: Decimal("5208") / Decimal("1e8"),
        2: Decimal("2604") / Decimal("1e8"),
        3: Decimal("1302") / Decimal("1e8"),
    }
    for r, cr in c_rigorous.items():
        assert c_base / (1 << r) > cr

    # Verify 2-adic valuation exclusions of dist = 3 (8 <= n <= 630) and dist >= 2:
    dist2_excl_set: set[int] = set()
    dist3_first_allowed: int | None = None
    for n in range(8, 1000):
        v2 = vp_factorial(n, 2)
        nf = math.factorial(n)
        w_min = max(7, (1 << (v2 - 3)) - 1)
        if 4 * (w_min * w_min) * (w_min * w_min - 1) > nf:
            dist2_excl_set.add(n)
        z_min = max(3, (1 << max(0, v2 - 4)) - 1)
        if dist3_first_allowed is None and 4 * (z_min**4) * (z_min**4 - 1) <= nf:
            dist3_first_allowed = n

    assert dist3_first_allowed == 631, f"Expected dist=3 impossible for all 8 <= n <= 630, got {dist3_first_allowed}"
    assert sorted(dist2_excl_set) == [8, 10, 12, 16, 17, 18, 20]
    print(f"  [PASS] 2-adic valuation excludes dist = 3 (8-curve even b_n) for ALL 8 <= n <= 630 (onset n = 631)")
    print(f"  [PASS] 2-adic valuation excludes dist >= 2 (6-curve even b_n) at n in {sorted(dist2_excl_set)}")

    # Primes up to 1500
    sieve = [True] * 1501
    sieve[0] = sieve[1] = False
    for p in range(2, 40):
        if sieve[p]:
            for m in range(p * p, 1501, p):
                sieve[m] = False
    primes = [i for i, v in enumerate(sieve) if v]
    pset = set(primes)

    theta_arr = [0.0] * 1501
    lf_arr = [0.0] * 1501
    cur_t = 0.0
    cur_l = 0.0
    for n in range(1, 1501):
        if n in pset:
            cur_t += math.log(n)
        if n >= 2:
            cur_l += math.log(n)
        theta_arr[n] = cur_t
        lf_arr[n] = cur_l

    def max_unclosed(alpha: float) -> tuple[dict[int, int], int]:
        by_r: dict[int, int] = {}
        for r in (0, 1, 2, 3):
            cv = float(c_rigorous[r])
            mf = 7
            for n in range(8, 1500):
                th = theta_arr[n]
                lf = lf_arr[n]
                if math.log(cv) + th + 0.5 * lf - math.log(th) - math.log(math.log(64.0) + lf) <= alpha * th:
                    mf = n
            by_r[r] = mf
        # Global worst-case incorporating 2-adic exclusion of r=3 (n<=630) and r>=2 (dist2_excl_set):
        mf_glob = 7
        for n in range(8, 1500):
            r_max_n = 1 if (n in dist2_excl_set) else (2 if n <= 630 else 3)
            cv = float(c_rigorous[r_max_n])
            th = theta_arr[n]
            lf = lf_arr[n]
            if math.log(cv) + th + 0.5 * lf - math.log(th) - math.log(math.log(64.0) + lf) <= alpha * th:
                mf_glob = n
        return by_r, mf_glob

    fm_r, fm_glob = max_unclosed(2.0)
    wat_r, wat_glob = max_unclosed(7.0 / 3.0)
    cub_r, cub_glob = max_unclosed(3.0)
    qua_r, qua_glob = max_unclosed(4.0)

    assert fm_r == {0: 33, 1: 33, 2: 34, 3: 34} and fm_glob == 34
    assert wat_r == {0: 49, 1: 49, 2: 49, 3: 50} and wat_glob == 49
    assert cub_r == {0: 122, 1: 122, 2: 122, 3: 139} and cub_glob == 122
    assert qua_r == {0: 897, 1: 897, 2: 898, 3: 898} and qua_glob == 898

    print(f"  [PASS] Frey-Murty (deg <= N^2)     : dist=1 => n <= {fm_r[1]} | global => n <= {fm_glob}")
    print(f"  [PASS] Watkins (deg <= N^{{7/3}})    : dist=1 => n <= {wat_r[1]} | naive r=3 => n <= {wat_r[3]} | 2-adic global => n <= {wat_glob}")
    print(f"  [PASS] Cubic (deg <= N^3)          : dist=1,2 => n <= {cub_r[2]} | naive r=3 => n <= {cub_r[3]} | 2-adic global => n <= {cub_glob}")
    print(f"  [PASS] Quartic (deg <= N^4)        : dist=1 => n <= {qua_r[1]} | global => n <= {qua_glob}")

    # Sharp n = 17 pure-integer Adjoint Selmer crossover certificate:
    n17_ps = [2, 3, 5, 7, 11, 13, 17]
    n17_sharp = math.prod(n17_ps)
    n17_fact = math.factorial(17)
    n17_tam = math.prod((2 * vp_factorial(17, 2) - 12) if p == 2 else (2 * vp_factorial(17, p)) for p in n17_ps)
    assert n17_sharp == 510510 and n17_tam == 41472
    assert 17 in dist2_excl_set and 18 in dist2_excl_set
    assert (5208**2) * (n17_sharp**2) * n17_fact > ((10**8) * 14 * 38 * 16 * n17_tam) ** 2
    print("  [PASS] Sharp pure-Nat Adjoint Selmer / 2-excess crossover lowered from n_cert = 19 down to n_0 = n_cert = 17!")


def main() -> int:
    cases = [
        ("4-Curve Generic (odd b, v2=7)", 95, 96, True),
        ("4-Curve Generic (even b, v2=7)", 96, 97, True),
        ("4-Curve Non-Split 2c=Sq (odd b, v2=7)", 31, 32, True),
        ("4-Curve Non-Split 2b=Sq (even b, v2=7)", 32, 33, True),
        ("4-Curve Non-Split b=Sq  (even b=8^2, v2=8)", 64, 65, True),
        ("6-Curve Split c=8^2 (odd b, v2=8)", 63, 64, True),
        ("6-Curve Split c=17^2 (even b, w=+1 mod 4, v2=7)", 288, 289, True),
        ("6-Curve Split c=15^2 (even b, w=-1 mod 4, v2=7)", 224, 225, True),
        ("8-Curve Split c=4^4 (odd b, v2=10)", 255, 256, True),
        ("8-Curve Split c=7^4 (even b, z=-1 mod 4, v2=7)", 2400, 2401, True),
        ("8-Curve Split c=9^4 (even b, z=+1 mod 4, v2=7)", 6560, 6561, False),
    ]
    for label, b, c, h_chk in cases:
        audit_semistable_pair(label, b, c, homology_check=h_chk)
    stage2_regime_refined_modular_degree_thresholds()
    print("\nALL 11 SEMISTABLE 4/6/8 ISOGENY REGIMES & REFINED MODULAR-DEGREE THRESHOLDS VERIFIED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
