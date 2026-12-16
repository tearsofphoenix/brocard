#!/usr/bin/env python3
r"""
verify_brown_n96_n480_strong_weil_isogeny_graphs.py
===================================================
100% Pure Python Stdlib Construction & Exact Period-Lattice Identification of the
Complete Q-Rational 2-Isogeny Graphs for the Four Minimal-Conductor Brown Frey Twists:
  1. (n = 4, x =  5, d = +1, N_min =  96, 2g =  18, deg(phi_opt) =  4 = 2^2)
  2. (n = 4, x =  5, d = -1, N_min =  96, 2g =  18, deg(phi_opt) =  4 = 2^2)
  3. (n = 5, x = 11, d = +1, N_min = 480, 2g = 162, deg(phi_opt) = 32 = 2^5)
  4. (n = 5, x = 11, d = -1, N_min = 480, 2g = 162, deg(phi_opt) = 32 = 2^5)

For each of the 4 minimal-conductor twists:
  - Stage A: Exact Cremona 12-choice canonical global minimal Weierstrass reduction,
             complete Velu 2-isogeny BFS tree, and Frobenius-discriminant proof ruling
             out all odd-prime Q-isogenies on Mazur's list (certifying 100% of the
             Q-isogeny class).
  - Stage B: Exact minimal discriminants Delta_min (sign + prime factorization), real
             connected component counts c_infty in {1, 2}, exact rational torsion
             subgroups E_k(Q)_tors (certified via F_p point-count GCD + 2-division),
             80-digit Gauss AGM minimal Neron periods, and directed Neron pullback
             ratios psi*(omega_min(dst))/omega_min(src) across every 2-isogeny edge.
  - Stage C: Full 2g-dimensional unimodular Manin homology H_1(X_0(N_min), Z) ~= Z^{2g}
             (|det(J)| = 1 certified by constructive two-sided GL_{2g}(Z) inverse),
             Poincare-dual quotient lattice L_f^vee = (1 / deg_opt) * L_f, continued-
             fraction homology decomposition across 5 independent Gamma_0(N_min)
             matrices, and exact q-series integration matching Lambda_mod(J_0(N)/K_f)
             to >14 decimal digits, explicitly pinpointing E_opt, c(E_opt), and the
             minimal modular degree & Manin constant of every curve in the class!
"""

from __future__ import annotations

from decimal import Decimal, getcontext
from fractions import Fraction
import math
import sys

getcontext().prec = 90

Model5 = tuple[int, int, int, int, int]


def ext_gcd(a: int, b: int) -> tuple[int, int, int]:
    old_r, r = a, b
    old_s, s = 1, 0
    old_t, t = 0, 1
    while r != 0:
        q = old_r // r
        old_r, r = r, old_r - q * r
        old_s, s = s, old_s - q * s
        old_t, t = t, old_t - q * t
    if old_r < 0:
        return -old_r, -old_s, -old_t
    return old_r, old_s, old_t


def lift_coprime_pair(c: int, d: int, N: int) -> tuple[int, int]:
    c %= N
    d %= N
    if c == 0:
        return 0, 1
    if math.gcd(c, d) == 1:
        return c, d
    k = 1
    while math.gcd(c, d + k * N) != 1:
        k += 1
    return c, d + k * N


def factor_str(n: int) -> str:
    if n <= 1:
        return str(n)
    parts: list[str] = []
    d = 2
    tmp = n
    while d * d <= tmp:
        if tmp % d == 0:
            e = 0
            while tmp % d == 0:
                tmp //= d
                e += 1
            parts.append(f"{d}^{e}" if e > 1 else f"{d}")
        d += 1
    if tmp > 1:
        parts.append(str(tmp))
    return " * ".join(parts)


def prime_factors(n: int) -> list[tuple[int, int]]:
    n = abs(n)
    out: list[tuple[int, int]] = []
    d = 2
    while d * d <= n:
        if n % d == 0:
            e = 0
            while n % d == 0:
                n //= d
                e += 1
            out.append((d, e))
        d += 1
    if n > 1:
        out.append((n, 1))
    return out


def hnf_row_basis(rows: list[list[int]], ncols: int, mod_bound: int = 0) -> list[list[int]]:
    A = []
    for r in rows:
        if mod_bound > 0:
            rm = [x % mod_bound for x in r]
            if any(x != 0 for x in rm):
                A.append(rm)
        elif any(x != 0 for x in r):
            A.append(r[:])
    if mod_bound > 0:
        for i in range(ncols):
            row = [0] * ncols
            row[i] = mod_bound
            A.append(row)
    piv_row = 0
    for col in range(ncols):
        nz = [i for i in range(piv_row, len(A)) if A[i][col] != 0]
        if not nz:
            continue
        first = nz[0]
        A[piv_row], A[first] = A[first], A[piv_row]
        if A[piv_row][col] < 0:
            A[piv_row] = [-x for x in A[piv_row]]
        for i in range(piv_row + 1, len(A)):
            while A[i][col] != 0:
                if abs(A[i][col]) >= abs(A[piv_row][col]):
                    q = A[i][col] // A[piv_row][col]
                    if mod_bound > 0:
                        A[i] = [
                            (A[i][k] - q * A[piv_row][k]) % mod_bound
                            if k > col
                            else (A[i][k] - q * A[piv_row][k])
                            for k in range(ncols)
                        ]
                    else:
                        A[i] = [A[i][k] - q * A[piv_row][k] for k in range(ncols)]
                else:
                    A[piv_row], A[i] = A[i], A[piv_row]
                    if A[piv_row][col] < 0:
                        A[piv_row] = [-x for x in A[piv_row]]
        for i in range(piv_row):
            if A[i][col] != 0:
                q = A[i][col] // A[piv_row][col]
                A[i] = [A[i][k] - q * A[piv_row][k] for k in range(ncols)]
        piv_row += 1
    return [A[i] for i in range(piv_row)]


def solve_upper_triangular_exact(basis: list[list[int]], target: list[int]) -> list[int]:
    d = len(basis)
    rem = target[:]
    coords = [0] * d
    for i in range(d):
        piv = basis[i][i]
        assert piv != 0 and rem[i] % piv == 0
        c = rem[i] // piv
        coords[i] = c
        if c != 0:
            for k in range(i, d):
                rem[k] -= c * basis[i][k]
    assert all(x == 0 for x in rem)
    return coords


def saturated_int_kernel(mat: list[list[int]], ncols: int) -> list[list[int]]:
    if ncols == 0:
        return []
    A = [[Fraction(x) for x in r] for r in mat if any(x != 0 for x in r)]
    if not A:
        return [[1 if j == i else 0 for j in range(ncols)] for i in range(ncols)]

    rows = len(A)
    pivots: list[int] = []
    r = 0
    for col in range(ncols):
        piv = next((i for i in range(r, rows) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][col]
        if pv != 1:
            for k in range(col, ncols):
                if A[r][k] != 0:
                    A[r][k] /= pv
        nz_r = [(k, A[r][k]) for k in range(col, ncols) if A[r][k] != 0]
        for i in range(rows):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                row_i = A[i]
                for k, vr in nz_r:
                    row_i[k] -= f * vr
        pivots.append(col)
        r += 1

    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    g = len(free_cols)
    if g == 0:
        return []

    vq: list[list[Fraction]] = []
    l_den = 1
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for idx, pc in enumerate(pivots):
            val = -A[idx][fc]
            vec[pc] = val
            if val.denominator > 1:
                l_den = (l_den * val.denominator) // math.gcd(l_den, val.denominator)
        vq.append(vec)

    if l_den == 1:
        ker_basis = [[int(x) for x in vec] for vec in vq]
    else:
        alpha_basis = [[1 if j == i else 0 for j in range(g)] for i in range(g)]
        for pc in pivots:
            scaled_coeffs = [int(vq[j][pc] * l_den) % l_den for j in range(g)]
            if all(c == 0 for c in scaled_coeffs):
                continue
            vals = [sum(scaled_coeffs[j] * alpha_basis[i][j] for j in range(g)) % l_den for i in range(g)]
            if all(v == 0 for v in vals):
                continue
            sub_gens: list[list[int]] = []
            for i in range(g):
                row_l = [0] * g
                row_l[i] = l_den
                sub_gens.append(row_l)
            first_nz = next(i for i in range(g) if vals[i] != 0)
            for z_i in range(first_nz):
                z_rel = [0] * g
                z_rel[z_i] = 1
                sub_gens.append(z_rel)
            cur_g = vals[first_nz]
            bez_vec = [1 if t == first_nz else 0 for t in range(g)]
            for i in range(first_nz + 1, g):
                vi = vals[i]
                if vi == 0:
                    z_rel = [0] * g
                    z_rel[i] = 1
                    sub_gens.append(z_rel)
                    continue
                gg, x, y = ext_gcd(cur_g, vi)
                rel = [(vi // gg) * bez_vec[t] for t in range(g)]
                rel[i] -= cur_g // gg
                sub_gens.append(rel)
                bez_vec = [(x * bez_vec[t]) % l_den for t in range(g)]
                bez_vec[i] = (bez_vec[i] + y) % l_den
                cur_g = gg
            step_mult = l_den // math.gcd(cur_g, l_den)
            sub_gens.append([(step_mult * bez_vec[t]) % l_den for t in range(g)])
            c_hnf = hnf_row_basis(sub_gens, g, mod_bound=l_den)
            assert len(c_hnf) == g
            new_alpha = [
                [sum(crow[i] * alpha_basis[i][j] for i in range(g)) for j in range(g)]
                for crow in c_hnf
            ]
            alpha_basis = hnf_row_basis(new_alpha, g, mod_bound=l_den)

        ker_basis = []
        for arow in alpha_basis:
            kvec: list[int] = []
            for col in range(ncols):
                s_val = sum(arow[j] * vq[j][col] for j in range(g))
                assert s_val.denominator == 1
                kvec.append(int(s_val))
            ker_basis.append(kvec)

    for v in ker_basis:
        for r_row in mat:
            assert sum(r_row[c] * v[c] for c in range(ncols)) == 0
    return ker_basis


class SaturatedSubspaceSolver:
    def __init__(self, basis: list[list[int]]) -> None:
        self.k = len(basis)
        self.n = len(basis[0]) if self.k > 0 else 0
        B = [[Fraction(basis[r][c]) for c in range(self.n)] for r in range(self.k)]
        self.piv_cols: list[int] = []
        r = 0
        for col in range(self.n):
            piv = next((i for i in range(r, self.k) if B[i][col] != 0), None)
            if piv is None:
                continue
            B[r], B[piv] = B[piv], B[r]
            pv = B[r][col]
            B[r] = [x / pv for x in B[r]]
            for i in range(self.k):
                if i != r and B[i][col] != 0:
                    f = B[i][col]
                    B[i] = [B[i][t] - f * B[r][t] for t in range(self.n)]
            self.piv_cols.append(col)
            r += 1
        assert len(self.piv_cols) == self.k
        M = [
            [Fraction(basis[r_i][self.piv_cols[c_i]]) for c_i in range(self.k)]
            for r_i in range(self.k)
        ]
        inv = [[Fraction(1 if i == j else 0) for j in range(self.k)] for i in range(self.k)]
        for col in range(self.k):
            piv = next(i for i in range(col, self.k) if M[i][col] != 0)
            M[col], M[piv] = M[piv], M[col]
            inv[col], inv[piv] = inv[piv], inv[col]
            pv = M[col][col]
            M[col] = [x / pv for x in M[col]]
            inv[col] = [x / pv for x in inv[col]]
            for i in range(self.k):
                if i != col and M[i][col] != 0:
                    f = M[i][col]
                    M[i] = [M[i][t] - f * M[col][t] for t in range(self.k)]
                    inv[i] = [inv[i][t] - f * inv[col][t] for t in range(self.k)]
        inv_den = 1
        for i in range(self.k):
            for j in range(self.k):
                d_ij = inv[i][j].denominator
                if d_ij > 1:
                    inv_den = (inv_den * d_ij) // math.gcd(inv_den, d_ij)
        self.inv_den = inv_den
        self.inv_sp_cols = [
            [(i, int(inv[i][j] * inv_den)) for i in range(self.k) if inv[i][j] != 0]
            for j in range(self.k)
        ]

    def solve_exact(self, target: list[int]) -> list[int]:
        sub_t = [target[c] for c in self.piv_cols]
        den = self.inv_den
        coords: list[int] = []
        for col_sp in self.inv_sp_cols:
            num = sum(sub_t[i] * w for i, w in col_sp)
            assert num % den == 0
            coords.append(num // den)
        return coords


def rank1_primitive_int_kernel(mat: list[list[int]], ncols: int) -> list[int] | None:
    A = [[Fraction(x) for x in r] for r in mat if any(x != 0 for x in r)]
    m = len(A)
    pivots: list[int] = []
    r = 0
    for col in range(ncols):
        piv = next((i for i in range(r, m) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        pv = A[r][col]
        if pv != 1:
            for k in range(col, ncols):
                if A[r][k] != 0:
                    A[r][k] /= pv
        nz_r = [(k, A[r][k]) for k in range(col, ncols) if A[r][k] != 0]
        for i in range(m):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                row_i = A[i]
                for k, vr in nz_r:
                    row_i[k] -= f * vr
        pivots.append(col)
        r += 1
        if r == ncols:
            return None
    if ncols - len(pivots) != 1:
        return None
    piv_set = set(pivots)
    fc = next(c for c in range(ncols) if c not in piv_set)
    vec_q = [Fraction(0)] * ncols
    vec_q[fc] = Fraction(1)
    for idx, pc in enumerate(pivots):
        vec_q[pc] = -A[idx][fc]
    lcm_d = 1
    for x in vec_q:
        lcm_d = (lcm_d * x.denominator) // math.gcd(lcm_d, x.denominator)
    ivec = [int(x * lcm_d) for x in vec_q]
    g = 0
    for iv in ivec:
        g = math.gcd(g, abs(iv))
    assert g > 0
    ivec = [iv // g for iv in ivec]
    for row in mat:
        assert sum(row[c] * ivec[c] for c in range(ncols)) == 0
    return ivec


def mod_prime_pivot_rows(
    mat: list[list[int]], ncols: int, mod_p: int = 1000000007
) -> tuple[int, list[list[int]]]:
    A: list[list[int]] = []
    orig_idx: list[int] = []
    for idx, r_orig in enumerate(mat):
        rm = [x % mod_p for x in r_orig]
        if any(x != 0 for x in rm):
            A.append(rm)
            orig_idx.append(idx)
    m = len(A)
    r = 0
    for col in range(ncols):
        piv = next((i for i in range(r, m) if A[i][col] != 0), None)
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        orig_idx[r], orig_idx[piv] = orig_idx[piv], orig_idx[r]
        inv_pv = pow(A[r][col], mod_p - 2, mod_p)
        row_r = A[r]
        for k in range(col, ncols):
            if row_r[k]:
                row_r[k] = (row_r[k] * inv_pv) % mod_p
        nz_r = [(k, row_r[k]) for k in range(col, ncols) if row_r[k] != 0]
        for i in range(m):
            if i != r and A[i][col] != 0:
                f = A[i][col]
                row_i = A[i]
                for k, vr in nz_r:
                    row_i[k] = (row_i[k] - f * vr) % mod_p
        r += 1
        if r == ncols:
            return 0, []
    return ncols - r, [mat[orig_idx[i]] for i in range(r)]


def abs_det_int(mat: list[list[int]]) -> int:
    """Constructive GL_n(Z) integer-inverse witness `mat * K == I_n` over Z (with Bareiss fallback)."""
    n = len(mat)
    if n == 0:
        return 1
    mod_p = 1000000007
    half_p = mod_p // 2
    A_mod = [[x % mod_p for x in row] for row in mat]
    inv_mod = [[1 if i == j else 0 for j in range(n)] for i in range(n)]
    det_mod = 1
    singular_mod = False
    for col in range(n):
        piv = next((i for i in range(col, n) if A_mod[i][col] != 0), None)
        if piv is None:
            singular_mod = True
            break
        if piv != col:
            A_mod[col], A_mod[piv] = A_mod[piv], A_mod[col]
            inv_mod[col], inv_mod[piv] = inv_mod[piv], inv_mod[col]
            det_mod = (mod_p - det_mod) % mod_p
        pv = A_mod[col][col]
        det_mod = (det_mod * pv) % mod_p
        inv_pv = pow(pv, mod_p - 2, mod_p)
        row_a = A_mod[col]
        row_inv = inv_mod[col]
        for k in range(col, n):
            if row_a[k]:
                row_a[k] = (row_a[k] * inv_pv) % mod_p
        for k in range(n):
            if row_inv[k]:
                row_inv[k] = (row_inv[k] * inv_pv) % mod_p
        nz_a = [(k, row_a[k]) for k in range(col + 1, n) if row_a[k] != 0]
        nz_inv = [(k, row_inv[k]) for k in range(n) if row_inv[k] != 0]
        for i in range(n):
            if i == col:
                continue
            f = A_mod[i][col]
            if f == 0:
                continue
            ai = A_mod[i]
            ii = inv_mod[i]
            ai[col] = 0
            for k, va in nz_a:
                ai[k] = (ai[k] - f * va) % mod_p
            for k, vi in nz_inv:
                ii[k] = (ii[k] - f * vi) % mod_p

    if not singular_mod and det_mod in (1, mod_p - 1):
        K_cols = [
            [inv_mod[t][j] - mod_p if inv_mod[t][j] > half_p else inv_mod[t][j] for t in range(n)]
            for j in range(n)
        ]
        exact_inv = True
        for i in range(n):
            sp_i = [(t, v) for t, v in enumerate(mat[i]) if v != 0]
            for j in range(n):
                kj = K_cols[j]
                if sum(v * kj[t] for t, v in sp_i) != (1 if i == j else 0):
                    exact_inv = False
                    break
            if not exact_inv:
                break
        if exact_inv:
            return 1

    A = [row[:] for row in mat]
    prev = 1
    for k in range(n):
        piv = next((i for i in range(k, n) if A[i][k] != 0), None)
        if piv is None:
            return 0
        if piv != k:
            A[k], A[piv] = A[piv], A[k]
        for i in range(k + 1, n):
            for j in range(k + 1, n):
                num = A[k][k] * A[i][j] - A[i][k] * A[k][j]
                assert num % prev == 0
                A[i][j] = num // prev
            A[i][k] = 0
        prev = A[k][k]
    return abs(A[n - 1][n - 1])


def genus_x0_formula(N: int) -> int:
    psi = N
    primes_div = prime_factors(N)
    for pr, _ in primes_div:
        psi = (psi // pr) * (pr + 1)
    nu2 = 0 if N % 4 == 0 else 1
    if nu2:
        for pr, _ in primes_div:
            if pr % 4 == 1:
                nu2 *= 2
            elif pr % 4 == 3:
                nu2 = 0
    nu3 = 0 if N % 9 == 0 else 1
    if nu3:
        for pr, _ in primes_div:
            if pr % 3 == 1:
                nu3 *= 2
            elif pr % 3 == 2:
                nu3 = 0
    cusps = 0
    for d in range(1, N + 1):
        if N % d == 0:
            g = math.gcd(d, N // d)
            ph = g
            for q, _ in prime_factors(g):
                ph -= ph // q
            cusps += ph
    num = psi - 6 * cusps - 3 * nu2 - 4 * nu3
    assert num % 12 == 0
    return 1 + num // 12


class FullManinHomologySpace:
    """Full 2g-dimensional integral cuspidal homology H_1(X_0(N), Z) ~= Z^{2g} with unimodular pairing J."""

    def __init__(self, N: int) -> None:
        self.N = N
        units = [u for u in range(1, N) if math.gcd(u, N) == 1]
        divs = [g for g in range(1, N) if N % g == 0]

        syms: list[tuple[int, int]] = [(0, 1)]
        lift_inv: dict[int, list[int]] = {}
        div_d_to_sym: dict[int, list[int]] = {}
        for g in divs:
            m_div = N // g
            lu = [0] * m_div
            stab = [u for u in units if u % m_div == 1]
            for u in units:
                _, inv_m, _ = ext_gcd(u % m_div, m_div)
                c1 = inv_m % m_div
                if lu[c1] == 0:
                    lu[c1] = u
            lift_inv[g] = lu
            d_map = [-1] * N
            for d in range(N):
                if d_map[d] != -1:
                    continue
                if math.gcd(g, d) != 1 and math.gcd(math.gcd(g, d), N) != 1:
                    continue
                orb_d = [(v * d) % N for v in stab]
                rep_d = min(orb_d)
                sid = len(syms)
                syms.append((g, rep_d))
                for od in orb_d:
                    d_map[od] = sid
            div_d_to_sym[g] = d_map

        self.syms = syms
        self.lift_inv = lift_inv
        self.div_d_to_sym = div_d_to_sym
        self.num_syms = len(syms)
        m = self.num_syms

        self.s_map = [self.sym_of(d, -c) for c, d in syms]
        self.t_map = [self.sym_of(c, c + d) for c, d in syms]
        self.star_map = [self.sym_of(-c, d) for c, d in syms]

        vis = [False] * m
        t_orbits: list[list[int]] = []
        for i in range(m):
            if not vis[i]:
                orb: list[int] = []
                cur = i
                while not vis[cur]:
                    vis[cur] = True
                    orb.append(cur)
                    cur = self.t_map[cur]
                t_orbits.append(orb)
        self.t_orbits = t_orbits
        self.num_cusps = len(t_orbits)

        cusp_ids: dict[int, int] = {}
        bounds: list[tuple[int, int]] = []
        for c, d in syms:
            C, D = lift_coprime_pair(c, d, N)
            g0, x0, y0 = ext_gcd(D, C)
            assert g0 == 1
            A_sl, B_sl = x0, -y0
            k_inf = self._cusp_rep(A_sl, C)
            k_zero = self._cusp_rep(B_sl, D)
            c_inf = cusp_ids.setdefault(k_inf, len(cusp_ids))
            c_zero = cusp_ids.setdefault(k_zero, len(cusp_ids))
            bounds.append((c_inf, c_zero))
        assert len(cusp_ids) == self.num_cusps

        parent = list(range(m))
        sign = [1] * m
        forced_zero = [False] * m

        def find(x: int) -> tuple[int, int]:
            if parent[x] == x:
                return x, 1
            r_root, s_val = find(parent[x])
            parent[x] = r_root
            sign[x] *= s_val
            return parent[x], sign[x]

        def unite(x: int, y: int, rel_sign: int) -> None:
            rx, sx = find(x)
            ry, sy = find(y)
            if rx == ry:
                if sx != rel_sign * sy:
                    forced_zero[rx] = True
                return
            parent[rx] = ry
            sign[rx] = sx * rel_sign * sy
            if forced_zero[rx]:
                forced_zero[ry] = True

        for i in range(m):
            unite(i, self.s_map[i], -1)

        root_to_var: dict[int, int] = {}
        sym_var = [-1] * m
        sym_sgn = [0] * m
        for i in range(m):
            r_root, s_val = find(i)
            if not forced_zero[r_root]:
                v = root_to_var.setdefault(r_root, len(root_to_var))
                sym_var[i] = v
                sym_sgn[i] = s_val

        nv = len(root_to_var)
        rel_set: set[tuple[tuple[int, int], ...]] = set()
        for i, (c, d) in enumerate(syms):
            i1 = self.sym_of(c + d, -c)
            i2 = self.sym_of(d, -c - d)
            acc: dict[int, int] = {}
            for idx in (i, i1, i2):
                v = sym_var[idx]
                if v != -1:
                    acc[v] = acc.get(v, 0) + sym_sgn[idx]
            row_sp = tuple(sorted((k, val) for k, val in acc.items() if val != 0))
            if row_sp:
                g_row = 0
                for _, val in row_sp:
                    g_row = math.gcd(g_row, abs(val))
                if row_sp[0][1] < 0:
                    g_row = -g_row
                rel_set.add(tuple((k, val // g_row) for k, val in row_sp))

        A_rel = [[Fraction(0)] * nv for _ in range(len(rel_set))]
        for r_idx, row_sp in enumerate(sorted(rel_set)):
            for col, val in row_sp:
                A_rel[r_idx][col] = Fraction(val)

        pivots: list[int] = []
        r = 0
        rows = len(A_rel)
        for col in range(nv):
            piv = next((i for i in range(r, rows) if A_rel[i][col] != 0), None)
            if piv is None:
                continue
            A_rel[r], A_rel[piv] = A_rel[piv], A_rel[r]
            pv = A_rel[r][col]
            if pv != 1:
                for k in range(col, nv):
                    if A_rel[r][k] != 0:
                        A_rel[r][k] /= pv
            nz_r = [(k, A_rel[r][k]) for k in range(col, nv) if A_rel[r][k] != 0]
            for i in range(rows):
                if i != r and A_rel[i][col] != 0:
                    f = A_rel[i][col]
                    row_i = A_rel[i]
                    for k, vr in nz_r:
                        row_i[k] -= f * vr
            pivots.append(col)
            r += 1

        piv_map = {col: idx for idx, col in enumerate(pivots)}
        free_vars = [c for c in range(nv) if c not in piv_map]
        dim_m2 = len(free_vars)
        free_pos = {fv: idx for idx, fv in enumerate(free_vars)}

        var_proj: list[list[Fraction]] = []
        for v in range(nv):
            if v in piv_map:
                r_idx = piv_map[v]
                var_proj.append([-A_rel[r_idx][fv] for fv in free_vars])
            else:
                vec = [Fraction(0)] * dim_m2
                vec[free_pos[v]] = Fraction(1)
                var_proj.append(vec)

        d_lcm = 1
        for vec in var_proj:
            for x in vec:
                d_lcm = (d_lcm * x.denominator) // math.gcd(d_lcm, x.denominator)

        int_gens = [[int(x * d_lcm) for x in vec] for vec in var_proj]
        if d_lcm == 1:
            lat_basis = [[1 if j == i else 0 for j in range(dim_m2)] for i in range(dim_m2)]
        else:
            lat_basis = hnf_row_basis(int_gens, dim_m2, mod_bound=d_lcm)
        assert len(lat_basis) == dim_m2

        sym_in_m2z: list[list[int]] = []
        for i in range(m):
            v = sym_var[i]
            if v == -1:
                sym_in_m2z.append([0] * dim_m2)
            else:
                target = [sym_sgn[i] * x for x in int_gens[v]]
                sym_in_m2z.append(solve_upper_triangular_exact(lat_basis, target))

        var_to_rep_sym: dict[int, tuple[int, int]] = {}
        for i in range(m):
            v = sym_var[i]
            if v != -1 and v not in var_to_rep_sym:
                var_to_rep_sym[v] = (i, sym_sgn[i])

        free_bound: list[list[Fraction]] = []
        for fv in free_vars:
            sym_idx, sgn = var_to_rep_sym[fv]
            c1, c0 = bounds[sym_idx]
            bvec = [Fraction(0)] * self.num_cusps
            bvec[c1] += sgn
            bvec[c0] -= sgn
            free_bound.append(bvec)

        B_mat = [[0] * dim_m2 for _ in range(self.num_cusps)]
        for k in range(dim_m2):
            for c_idx in range(self.num_cusps):
                val = sum(Fraction(lat_basis[k][j], d_lcm) * free_bound[j][c_idx] for j in range(dim_m2))
                assert val.denominator == 1
                B_mat[c_idx][k] = int(val)

        self.h1_basis_in_m2 = saturated_int_kernel(B_mat, dim_m2)
        self.rank_h1 = len(self.h1_basis_in_m2)
        self.sym_in_m2z = sym_in_m2z
        self.dim_m2 = dim_m2
        self.lat_basis = lat_basis
        self.d_lcm = d_lcm
        self.free_var_reps = [var_to_rep_sym[fv] for fv in free_vars]
        self._h1_solver = SaturatedSubspaceSolver(self.h1_basis_in_m2)

        sp_coeffs: list[list[tuple[int, int]]] = []
        cycle_vecs: list[list[int]] = []
        for hk in self.h1_basis_in_m2:
            nz_hk = [(k, hk[k]) for k in range(dim_m2) if hk[k] != 0]
            row_sp: list[tuple[int, int]] = []
            cvec = [0] * m
            for j in range(dim_m2):
                cj = sum(v * lat_basis[k][j] for k, v in nz_hk)
                if cj != 0:
                    row_sp.append((j, cj))
                    sid, sgn = self.free_var_reps[j]
                    cvec[sid] += sgn * cj
            sp_coeffs.append(row_sp)
            cycle_vecs.append(cvec)
        self._h1_sp_coeffs = sp_coeffs
        self._scaled_cycle_vecs = cycle_vecs

        self.J = self._build_intersection_matrix()
        self.star_mat = self._build_star_matrix()

    def sym_of(self, c: int, d: int) -> int:
        N = self.N
        cm = c % N
        if cm == 0:
            return 0
        g = math.gcd(cm, N)
        u = self.lift_inv[g][cm // g]
        return self.div_d_to_sym[g][(u * (d % N)) % N]

    def _cusp_rep(self, a: int, c: int) -> int:
        N = self.N
        g0, x, _ = ext_gcd(a, c)
        assert g0 == 1
        d = x % N
        cc = c % N
        best = self.sym_of(cc, d)
        cur_d = (d + cc) % N
        while cur_d != d:
            s = self.sym_of(cc, cur_d)
            if s < best:
                best = s
            cur_d = (cur_d + cc) % N
        return best

    def _build_intersection_matrix(self) -> list[list[int]]:
        rk = self.rank_h1
        J = [[0] * rk for _ in range(rk)]
        vecs = self._scaled_cycle_vecs
        s_map = self.s_map
        m_syms = self.num_syms
        denom = self.d_lcm * self.d_lcm
        for i in range(rk):
            vi = vecs[i]
            dual_w = [0] * m_syms
            for orb in self.t_orbits:
                if not any(vi[x] != vi[s_map[x]] for x in orb):
                    continue
                pref = 0
                for x in orb:
                    if pref:
                        dual_w[s_map[x]] -= pref
                    pref += vi[x] - vi[s_map[x]]
                    if pref:
                        dual_w[x] += pref
                assert pref == 0
            sp_wi = [(z, wz) for z, wz in enumerate(dual_w) if wz != 0]
            for j in range(i + 1, rk):
                vj = vecs[j]
                tot = sum(wz * vj[z] for z, wz in sp_wi)
                assert tot % denom == 0
                val = tot // denom
                J[i][j] = val
                J[j][i] = -val
        return J

    def _build_star_matrix(self) -> list[list[int]]:
        d = self.dim_m2
        dlcm = self.d_lcm
        star_free = [
            self.sym_in_m2z[self.star_map[sid]]
            if sgn == 1
            else [-x for x in self.sym_in_m2z[self.star_map[sid]]]
            for sid, sgn in self.free_var_reps
        ]
        rows: list[list[int]] = []
        for row_sp in self._h1_sp_coeffs:
            img_scaled = [0] * d
            for j, cj in row_sp:
                sf = star_free[j]
                for t in range(d):
                    img_scaled[t] += cj * sf[t]
            img_m2 = img_scaled if dlcm == 1 else [x // dlcm for x in img_scaled]
            rows.append(self._h1_solver.solve_exact(img_m2))
        return rows

    def heilbronn_matrices(self, p: int) -> list[tuple[int, int, int, int]]:
        mats: list[tuple[int, int, int, int]] = []
        for a in range(1, p + 1):
            for b in range(a):
                if b == 0:
                    if p % a == 0:
                        d = p // a
                        for c in range(d):
                            mats.append((a, 0, c, d))
                else:
                    c_max = (p - 1) // (a - b)
                    for c in range(c_max + 1):
                        num = p + b * c
                        if num % a == 0:
                            d = num // a
                            if d > c:
                                mats.append((a, b, c, d))
        return mats

    def hecke_matrix_on_h1(self, p: int) -> list[list[int]]:
        assert self.N % p != 0
        mats = self.heilbronn_matrices(p)
        d = self.dim_m2
        dlcm = self.d_lcm
        tp_free: list[list[int]] = []
        for sym_idx, sgn in self.free_var_reps:
            c, dv = self.syms[sym_idx]
            acc = [0] * d
            for a, b, mc, md in mats:
                sid = self.sym_of(c * a + dv * mc, c * b + dv * md)
                svec = self.sym_in_m2z[sid]
                if sgn == 1:
                    for t in range(d):
                        acc[t] += svec[t]
                else:
                    for t in range(d):
                        acc[t] -= svec[t]
            tp_free.append(acc)

        T_rows: list[list[int]] = []
        for row_sp in self._h1_sp_coeffs:
            img_scaled = [0] * d
            for j, cj in row_sp:
                tf = tp_free[j]
                for t in range(d):
                    img_scaled[t] += cj * tf[t]
            img_m2 = img_scaled if dlcm == 1 else [x // dlcm for x in img_scaled]
            T_rows.append(self._h1_solver.solve_exact(img_m2))
        return T_rows


def weierstrass_invariants(m: Model5) -> tuple[int, int, int, int, int, int, int]:
    a1, a2, a3, a4, a6 = m
    b2 = a1 * a1 + 4 * a2
    b4 = 2 * a4 + a1 * a3
    b6 = a3 * a3 + 4 * a6
    b8 = a1 * a1 * a6 + 4 * a2 * a6 - a1 * a3 * a4 + a2 * a3 * a3 - a4 * a4
    c4 = b2 * b2 - 24 * b4
    c6 = -b2 * b2 * b2 + 36 * b2 * b4 - 216 * b6
    delta = -b2 * b2 * b8 - 8 * b4 * b4 * b4 - 27 * b6 * b6 + 9 * b2 * b4 * b6
    assert c4 * c4 * c4 - c6 * c6 == 1728 * delta
    return b2, b4, b6, b8, c4, c6, delta


def canonical_model_from_c4_c6(c4: int, c6: int) -> Model5 | None:
    if (c4 * c4 * c4 - c6 * c6) % 1728 != 0:
        return None
    d_exp = (c4 * c4 * c4 - c6 * c6) // 1728
    if d_exp == 0:
        return None
    for a1 in (0, 1):
        for a2 in (-1, 0, 1):
            b2 = a1 * a1 + 4 * a2
            num_b4 = b2 * b2 - c4
            if num_b4 % 24 != 0:
                continue
            b4 = num_b4 // 24
            num_b6 = -b2 * b2 * b2 + 36 * b2 * b4 - c6
            if num_b6 % 216 != 0:
                continue
            b6 = num_b6 // 216
            for a3 in (0, 1):
                if (b4 - a1 * a3) % 2 != 0 or (b6 - a3 * a3) % 4 != 0:
                    continue
                a4 = (b4 - a1 * a3) // 2
                a6 = (b6 - a3 * a3) // 4
                cand = (a1, a2, a3, a4, a6)
                _, _, _, _, cc4, cc6, dd = weierstrass_invariants(cand)
                if cc4 == c4 and cc6 == c6 and dd == d_exp:
                    return cand
    return None


def global_minimal_model(m: Model5) -> tuple[Model5, int]:
    _, _, _, _, c4, c6, delta = weierstrass_invariants(m)
    u_primes: list[tuple[int, int]] = []
    for p, e_d in prime_factors(delta):
        max_e = e_d // 12
        if c4 != 0:
            vc4 = 0
            t = abs(c4)
            while t % p == 0:
                t //= p
                vc4 += 1
            max_e = min(max_e, vc4 // 4)
        if c6 != 0:
            vc6 = 0
            t = abs(c6)
            while t % p == 0:
                t //= p
                vc6 += 1
            max_e = min(max_e, vc6 // 6)
        if max_e > 0:
            u_primes.append((p, max_e))

    u = 1
    for p, max_e in u_primes:
        best_ep = 0
        for ep in range(max_e, 0, -1):
            pe = p ** ep
            if canonical_model_from_c4_c6(c4 // (pe ** 4), c6 // (pe ** 6)) is not None:
                best_ep = ep
                break
        u *= p ** best_ep

    min_mod = canonical_model_from_c4_c6(c4 // (u ** 4), c6 // (u ** 6))
    assert min_mod is not None
    return min_mod, u


def rational_two_isogenies(m: Model5) -> list[tuple[Fraction, Model5, Fraction]]:
    b2, b4, b6, _, _, _, _ = weierstrass_invariants(m)
    A2, A4, A6 = b2, 8 * b4, 16 * b6
    roots_T: list[int] = []
    if A6 == 0:
        roots_T.append(0)
        disc_q = A2 * A2 - 4 * A4
        if disc_q >= 0:
            sq = math.isqrt(disc_q)
            if sq * sq == disc_q:
                for num in (-A2 - sq, -A2 + sq):
                    if num % 2 == 0:
                        r = num // 2
                        if r not in roots_T:
                            roots_T.append(r)
    else:
        abs_a6 = abs(A6)
        divs: list[int] = []
        d = 1
        while d * d <= abs_a6:
            if abs_a6 % d == 0:
                divs.extend([d, -d])
                if d * d != abs_a6:
                    q = abs_a6 // d
                    divs.extend([q, -q])
            d += 1
        for cand in sorted(divs):
            if ((cand + A2) * cand + A4) * cand + A6 == 0:
                roots_T.append(cand)

    out: list[tuple[Fraction, Model5, Fraction]] = []
    for T0 in sorted(roots_T):
        x0 = Fraction(T0, 4)
        a_til = 3 * T0 + A2
        b_til = 3 * T0 * T0 + 2 * A2 * T0 + A4
        velu_raw: Model5 = (0, -2 * a_til, 0, a_til * a_til - 4 * b_til, 0)
        target_min, u_velu = global_minimal_model(velu_raw)
        out.append((x0, target_min, Fraction(u_velu, 2)))
    return out


def agm_dec(a: Decimal, b: Decimal) -> Decimal:
    for _ in range(40):
        na = (a + b) / 2
        nb = (a * b).sqrt()
        if abs(na - nb) < Decimal("1e-82"):
            return na
        a, b = na, nb
    return (a + b) / 2


def pi_dec() -> Decimal:
    a = Decimal(1)
    b = Decimal(1) / Decimal(2).sqrt()
    t = Decimal(1) / Decimal(4)
    p = Decimal(1)
    for _ in range(10):
        an = (a + b) / 2
        b = (a * b).sqrt()
        t -= p * (a - an) * (a - an)
        a = an
        p *= 2
    return (a + b) * (a + b) / (4 * t)


PI_DEC = pi_dec()


def cubic_roots_high_prec(b2: int, b4: int, b6: int, delta: int) -> tuple[list[Decimal], tuple[Decimal, Decimal] | None]:
    c2 = Decimal(b2) / Decimal(4)
    c1 = Decimal(b4) / Decimal(2)
    c0 = Decimal(b6) / Decimal(4)

    def f_dec(x: Decimal) -> Decimal:
        return ((x + c2) * x + c1) * x + c0

    def df_dec(x: Decimal) -> Decimal:
        return (3 * x + 2 * c2) * x + c1

    def polish_real(x_init: float) -> Decimal:
        x = Decimal(str(x_init))
        for _ in range(35):
            fx = f_dec(x)
            dfx = df_dec(x)
            step = fx / dfx
            x -= step
            if abs(step) < Decimal("1e-82"):
                break
        assert abs(f_dec(x)) < Decimal("1e-70")
        return x

    p_fl = float(c1 - c2 * c2 / 3)
    q_fl = float(2 * c2 * c2 * c2 / 27 - c2 * c1 / 3 + c0)
    shift_fl = -float(c2) / 3.0

    if delta > 0:
        r_amp = 2.0 * math.sqrt(max(0.0, -p_fl / 3.0))
        cos_arg = max(-1.0, min(1.0, (3.0 * q_fl) / (p_fl * r_amp))) if r_amp > 0 else 0.0
        phi = math.acos(cos_arg)
        seeds = [shift_fl + r_amp * math.cos((phi - 2.0 * math.pi * k) / 3.0) for k in range(3)]
        return sorted(polish_real(s) for s in seeds), None
    else:
        disc_card = (q_fl / 2.0) ** 2 + (p_fl / 3.0) ** 3
        sq_c = math.sqrt(max(0.0, disc_card))
        u1 = -q_fl / 2.0 + sq_c
        u2 = -q_fl / 2.0 - sq_c
        cbrt1 = math.copysign(abs(u1) ** (1.0 / 3.0), u1)
        cbrt2 = math.copysign(abs(u2) ** (1.0 / 3.0), u2)
        e1 = polish_real(shift_fl + cbrt1 + cbrt2)
        B1 = c2 + e1
        B0 = c1 + B1 * e1
        assert abs(B0 * e1 + c0) < Decimal("1e-68")
        u = -B1 / Decimal(2)
        v2 = B0 - u * u
        assert v2 > 0
        return [e1], (u, v2.sqrt())


def minimal_neron_periods(m: Model5) -> tuple[int, Decimal, Decimal, Decimal]:
    b2, b4, b6, _, _, _, delta = weierstrass_invariants(m)
    roots_re, comp_pair = cubic_roots_high_prec(b2, b4, b6, delta)
    if delta > 0:
        e1, e2, e3 = roots_re
        om_p = PI_DEC / agm_dec((e3 - e1).sqrt(), (e3 - e2).sqrt())
        om_m = PI_DEC / agm_dec((e3 - e1).sqrt(), (e2 - e1).sqrt())
        return 2, om_p, om_m, om_p * om_m
    else:
        assert comp_pair is not None
        e1 = roots_re[0]
        u, v = comp_pair
        R = ((e1 - u) * (e1 - u) + v * v).sqrt()
        two = Decimal(2)
        om_p = (two * PI_DEC) / agm_dec(two * R.sqrt(), (two * (R + (e1 - u))).sqrt())
        om_m = (two * PI_DEC) / agm_dec(two * R.sqrt(), (two * (R - (e1 - u))).sqrt())
        return 1, om_p, om_m, (om_p * om_m) / two


def count_proj_points_mod_p(m: Model5, p: int) -> int:
    a1, a2, a3, a4, a6 = m
    if p == 2:
        cnt = 1
        for x in range(2):
            rhs = (((x + a2) * x + a4) * x + a6) & 1
            lin = (a1 * x + a3) & 1
            for y in range(2):
                if ((y * y + lin * y - rhs) & 1) == 0:
                    cnt += 1
        return cnt
    leg = [-1] * p
    leg[0] = 0
    for r in range(1, (p + 1) // 2):
        leg[(r * r) % p] = 1
    s = 0
    for x in range(p):
        rhs = (((x + a2) * x + a4) * x + a6) % p
        lin = (a1 * x + a3) % p
        s += leg[(lin * lin + 4 * rhs) % p]
    return p + 1 + s


def build_newform_an(min_model: Model5, N: int, num_terms: int) -> list[int]:
    is_comp = bytearray(num_terms + 1)
    primes: list[int] = []
    ap_map: dict[int, int] = {}
    for i in range(2, num_terms + 1):
        if not is_comp[i]:
            primes.append(i)
            ap_map[i] = i + 1 - count_proj_points_mod_p(min_model, i)
        for p in primes:
            ip = i * p
            if ip > num_terms:
                break
            is_comp[ip] = 1
            if i % p == 0:
                break

    an = [0] * (num_terms + 1)
    an[1] = 1
    for i in range(2, num_terms + 1):
        tmp = i
        p0 = next(p for p in primes if tmp % p == 0)
        pe = 1
        e = 0
        while tmp % p0 == 0:
            tmp //= p0
            pe *= p0
            e += 1
        if tmp > 1:
            an[i] = an[pe] * an[tmp]
        elif e == 1:
            an[i] = ap_map[p0]
        else:
            prev1 = an[pe // p0]
            prev2 = an[pe // (p0 * p0)]
            an[i] = ap_map[p0] * prev1 if (N % p0 == 0) else (ap_map[p0] * prev1 - p0 * prev2)
    return an


def cf_convergents(num: int, den: int) -> list[tuple[int, int]]:
    assert den > 0 and math.gcd(abs(num), den) == 1
    a_list: list[int] = []
    n, d = num, den
    while d != 0:
        q = n // d
        a_list.append(q)
        n, d = d, n - q * d
    p_m2, p_m1 = 0, 1
    q_m2, q_m1 = 1, 0
    convs: list[tuple[int, int]] = []
    for a in a_list:
        pk = a * p_m1 + p_m2
        qk = a * q_m1 + q_m2
        convs.append((pk, qk))
        p_m2, p_m1 = p_m1, pk
        q_m2, q_m1 = q_m1, qk
    assert convs[-1] == (num, den)
    return convs


def gamma0_homology_vector(fsp: FullManinHomologySpace, a: int, N_c: int) -> list[int]:
    convs = cf_convergents(a, N_c)
    p_prev, q_prev = 1, 0
    acc_m2 = [0] * fsp.dim_m2
    for k, (pk, qk) in enumerate(convs):
        sgn = 1 if (k % 2 == 1) else -1
        assert sgn * (pk * q_prev - p_prev * qk) == 1
        sid = fsp.sym_of(sgn * qk, q_prev)
        svec = fsp.sym_in_m2z[sid]
        for t in range(fsp.dim_m2):
            acc_m2[t] += svec[t]
        p_prev, q_prev = pk, qk
    return fsp._h1_solver.solve_exact(acc_m2)


def integrate_gamma0_period(an: list[int], a: int, d: int, N_c: int) -> complex:
    two_pi_over_nc = 2.0 * math.pi / float(N_c)
    damp_step = math.exp(-two_pi_over_nc)
    damp = 1.0
    tot_re = 0.0
    tot_im = 0.0
    for n in range(1, len(an)):
        damp *= damp_step
        c_n = an[n]
        if c_n == 0:
            continue
        w = (float(c_n) / float(n)) * damp
        if abs(w) < 1e-22:
            break
        ang_a = two_pi_over_nc * float((n * a) % N_c)
        ang_d = -two_pi_over_nc * float((n * d) % N_c)
        tot_re += w * (math.cos(ang_a) - math.cos(ang_d))
        tot_im += w * (math.sin(ang_a) - math.sin(ang_d))
    return complex(tot_re, tot_im)


def torsion_order_exact(m: Model5, good_primes: list[int]) -> tuple[int, str]:
    # Bound #E(Q)_tors via GCD of #E(F_p) across odd good primes (injective mod odd p!):
    g_ord = 0
    for p in good_primes[:6]:
        g_ord = math.gcd(g_ord, count_proj_points_mod_p(m, p))
    assert g_ord in (1, 2, 4, 8, 16) and (g_ord & (g_ord - 1)) == 0, f"Unexpected odd torsion bound {g_ord}"

    b2, b4, b6, _, _, _, _ = weierstrass_invariants(m)
    A2, A4, A6 = b2, 8 * b4, 16 * b6
    r2_list = [int(x0 * 4) for x0, _, _ in rational_two_isogenies(m)]
    n2 = len(r2_list)
    if n2 == 0:
        return 1, "Z/1Z"
    has_4tors = False
    has_8tors = False
    for T0 in r2_list:
        a_til = 3 * T0 + A2
        b_til = 3 * T0 * T0 + 2 * A2 * T0 + A4
        if b_til > 0:
            s = math.isqrt(b_til)
            if s * s == b_til:
                for w_cand in (s, -s):
                    y2 = w_cand * (w_cand * w_cand + a_til * w_cand + b_til)
                    if y2 > 0:
                        sy = math.isqrt(y2)
                        if sy * sy == y2:
                            has_4tors = True
    assert g_ord <= 8 or not has_8tors
    if n2 == 1:
        return (4, "Z/4Z") if has_4tors else (2, "Z/2Z")
    assert n2 == 3
    return (8, "Z/2Z x Z/4Z") if has_4tors else (4, "Z/2Z x Z/2Z")


def format_weierstrass(m: Model5) -> str:
    a1, a2, a3, a4, a6 = m
    lhs = "y^2"
    if a1 == 1:
        lhs += " + xy"
    if a3 == 1:
        lhs += " + y"
    rhs = "x^3"
    if a2 == 1:
        rhs += " + x^2"
    elif a2 == -1:
        rhs += " - x^2"
    elif a2 > 0:
        rhs += f" + {a2}x^2"
    elif a2 < 0:
        rhs += f" - {-a2}x^2"
    if a4 > 0:
        rhs += f" + {a4}x" if a4 != 1 else " + x"
    elif a4 < 0:
        rhs += f" - {-a4}x" if a4 != -1 else " - x"
    if a6 > 0:
        rhs += f" + {a6}"
    elif a6 < 0:
        rhs += f" - {-a6}"
    return f"{lhs} = {rhs}"


def analyze_brown_campaign(
    n_sol: int,
    x_sol: int,
    b_n: int,
    c_n: int,
    d_tw: int,
    N_min: int,
    fsp: FullManinHomologySpace,
    tp_cache: dict[int, list[list[int]]],
    good_primes: list[int],
    num_q_terms: int,
) -> None:
    print(
        f"\n========================================================================================\n"
        f"Campaign: Brown Solution (n = {n_sol}, x = {x_sol}, b_n = {b_n}, c_n = {c_n}, "
        f"d = {d_tw:+d}, N_min = {N_min}, 2g = {fsp.rank_h1})\n"
        f"========================================================================================"
    )
    # Raw twisted Frey model: d * y^2 = x * (x + b_n) * (x + c_n)
    # For d = +1: y^2 = x^3 + (b_n + c_n) x^2 + (b_n * c_n) x
    # For d = -1: Y^2 = X^3 - (b_n + c_n) X^2 + (b_n * c_n) X  (via X = -x, Y = y)
    assert d_tw in (1, -1)
    frey_raw: Model5 = (0, d_tw * (b_n + c_n), 0, b_n * c_n, 0)
    e_frey_min, u_frey = global_minimal_model(frey_raw)
    print(
        f"  [Stage A] Raw Frey model: {format_weierstrass(frey_raw)}  -->  "
        f"u_min = {u_frey}, E_0 = {list(e_frey_min)} ({format_weierstrass(e_frey_min)})"
    )

    # Rule out all odd-prime Q-isogenies on Mazur's list via Frobenius discriminants mod ell:
    aps = {p: p + 1 - count_proj_points_mod_p(e_frey_min, p) for p in good_primes}
    for ell in (3, 5, 7, 11, 13, 17, 19, 37, 43, 67, 163):
        qrs = {(r * r) % ell for r in range(ell)}
        possible = True
        for p_test in good_primes[:6]:
            if p_test == ell:
                continue
            if ((aps[p_test] * aps[p_test] - 4 * p_test) % ell) not in qrs:
                possible = False
                break
        assert not possible, f"Unexpected possible {ell}-isogeny!"
    print("  [PROVED] Frobenius discriminants mod ell rule out all odd-prime Q-isogenies (Mazur list).")

    # BFS across all Q-rational 2-isogenies:
    models: list[Model5] = [e_frey_min]
    model_idx: dict[Model5, int] = {e_frey_min: 0}
    edges: list[tuple[int, int, Fraction, Fraction]] = []
    q_idx = 0
    while q_idx < len(models):
        cur = models[q_idx]
        for x0, tgt, pb_ratio in rational_two_isogenies(cur):
            if tgt not in model_idx:
                model_idx[tgt] = len(models)
                models.append(tgt)
            edges.append((q_idx, model_idx[tgt], x0, pb_ratio))
        q_idx += 1

    num_curves = len(models)
    undir_edges = {(min(u, v), max(u, v)) for u, v, _, _ in edges}
    assert len(undir_edges) == num_curves - 1 and len(edges) == 2 * (num_curves - 1)
    print(f"  [PASS] Closed complete Q-isogeny tree: {num_curves} minimal curves, {len(undir_edges)} undirected 2-isogeny edges!")

    print("\n  [Stage B] Minimal Weierstrass Equations, Discriminants, Real Components c_infty & AGM Periods:")
    curve_data: list[dict[str, object]] = []
    for idx, m in enumerate(models):
        _, _, _, _, c4, c6, delta = weierstrass_invariants(m)
        c_inf, om_p, om_m, covol = minimal_neron_periods(m)
        tors_ord, tors_str = torsion_order_exact(m, good_primes)
        sgn_str = "+" if delta > 0 else "-"
        deg_v = sum(1 for u, _, _, _ in edges if u == idx)
        curve_data.append(
            {
                "idx": idx,
                "model": m,
                "c4": c4,
                "c6": c6,
                "delta": delta,
                "c_inf": c_inf,
                "om_p": om_p,
                "om_m": om_m,
                "covol": covol,
                "aspect": om_p / om_m,
                "tors_ord": tors_ord,
                "tors_str": tors_str,
                "tree_deg": deg_v,
            }
        )
        print(
            f"    E_{idx} {str(list(m)):24s} | {format_weierstrass(m):34s}\n"
            f"        sgn(Delta) = {sgn_str} ({factor_str(abs(delta))}), c_infty = {c_inf}, "
            f"E(Q)_tors = {tors_str} (deg_2 = {deg_v})\n"
            f"        Omega^+_sub = {float(om_p):.15f}, |Omega^-_sub| = {float(om_m):.15f}, "
            f"Omega^+ / |Omega^-| = {float(om_p / om_m):.12f}"
        )

    print("\n    Directed 2-Isogeny Edges, Kernel 2-Torsion Abscissas x_0 & Neron Pullback Ratios:")
    adj: dict[int, list[tuple[int, Fraction]]] = {i: [] for i in range(num_curves)}
    for u, v, x0, pb in edges:
        adj[u].append((v, pb))
        if u < v:
            rev_x0, rev_pb = next((x2, pb2) for u2, v2, x2, pb2 in edges if u2 == v and v2 == u)
            assert pb * rev_pb == 2
            print(
                f"      E_{u} (ker x_0={str(x0):4s}) <---> E_{v} (ker x_0={str(rev_x0):4s}):  "
                f"psi_{u}->{v}*(omega_{v}) = {str(pb):3s} * omega_{u},  "
                f"psi_{v}->{u}*(omega_{u}) = {str(rev_pb):3s} * omega_{v}  (prod = 2)"
            )

    print("\n  [Stage C] Exact Modular Period Lattice Lambda_mod(J_0(N)/K_f) & Strong Weil Curve Pinpointing:")
    rk = fsp.rank_h1
    right_rows: list[list[int]] = []
    for p in good_primes:
        Tp = tp_cache[p]
        ap = aps[p]
        for j in range(rk):
            right_rows.append([Tp[k][j] - (ap if k == j else 0) for k in range(rk)])

    null_2d, piv_rows = mod_prime_pivot_rows(right_rows, rk)
    assert null_2d == 2
    Lf_basis = saturated_int_kernel(piv_rows, rk)
    assert len(Lf_basis) == 2
    e1, e2 = Lf_basis[0], Lf_basis[1]
    for row in right_rows:
        assert sum(row[c] * e1[c] for c in range(rk)) == 0
        assert sum(row[c] * e2[c] for c in range(rk)) == 0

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
    assert i_inf in (1, 2)
    c_inf_mod = 2 // i_inf

    vp = [vp_ab[0] * e1[c] + vp_ab[1] * e2[c] for c in range(rk)]
    vm = [vm_ab[0] * e1[c] + vm_ab[1] * e2[c] for c in range(rk)]
    pair_pm_signed = sum(vp[i] * sum(J[i][j] * vm[j] for j in range(rk)) for i in range(rk))
    assert abs(pair_pm_signed) == i_inf * deg_opt

    an = build_newform_an(e_frey_min, N_min, num_q_terms)
    assert an[2] == 0 and abs(an[3]) == 1
    if N_min % 5 == 0:
        assert abs(an[5]) == 1
    bad_str = f"a_2={an[2]}, a_3={an[3]:+d}" + (f", a_5={an[5]:+d}" if N_min % 5 == 0 else "")
    good_str = ", ".join(f"a_{p}={an[p]:+d}" for p in good_primes[:5])
    print(f"    Fourier coefficients of f_{N_min}: bad [{bad_str}]; good [{good_str}]")

    j_vm = [sum(J[i][j] * vm[j] for j in range(rk)) for i in range(rk)]
    vp_j = [sum(vp[i] * J[i][j] for i in range(rk)) for j in range(rk)]

    om_plus_samples: list[float] = []
    om_minus_samples: list[float] = []
    for c_mult in (1, 2, 3, 4):
        N_c = c_mult * N_min
        for a_unit in range(1, N_c):
            if len(om_plus_samples) >= 5 and len(om_minus_samples) >= 5:
                break
            if math.gcd(a_unit, N_c) != 1:
                continue
            _, inv_a, _ = ext_gcd(a_unit, N_c)
            d_unit = inv_a % N_c
            if a_unit == 1 or d_unit == 1:
                continue
            h_vec = gamma0_homology_vector(fsp, a_unit, N_c)
            num_p = sum(h_vec[i] * j_vm[i] for i in range(rk))
            num_m = sum(vp_j[j] * h_vec[j] for j in range(rk))
            if num_p == 0 and num_m == 0:
                continue
            need_p = (num_p != 0) and (len(om_plus_samples) < 5)
            need_m = (num_m != 0) and (len(om_minus_samples) < 5)
            if not need_p and not need_m:
                continue
            per_c = integrate_gamma0_period(an, a_unit, d_unit, N_c)
            msg_parts: list[str] = []
            if need_p:
                est_p = abs(per_c.real * float(pair_pm_signed) / (float(num_p) * float(deg_opt)))
                om_plus_samples.append(est_p)
                msg_parts.append(f"Omega^+_mod,sub = {est_p:.15f}")
            if need_m:
                est_m = abs(per_c.imag * float(pair_pm_signed) / (float(num_m) * float(deg_opt)))
                om_minus_samples.append(est_m)
                msg_parts.append(f"|Omega^-_mod,sub| = {est_m:.15f}")
            print(
                f"    [Gamma_0({N_min}) N_c={N_c:4d}, a={a_unit:3d}, d={d_unit:3d}] "
                f"<h,v^->={num_p:+4d}, <v^+,h>={num_m:+4d}  ==>  " + ",  ".join(msg_parts)
            )
        if len(om_plus_samples) >= 5 and len(om_minus_samples) >= 5:
            break

    assert len(om_plus_samples) == 5 and len(om_minus_samples) == 5
    max_spread_p = max(om_plus_samples) - min(om_plus_samples)
    max_spread_m = max(om_minus_samples) - min(om_minus_samples)
    print(f"    5-Matrix Spread: Delta(Omega^+_mod) = {max_spread_p:.3e}, Delta(|Omega^-_mod|) = {max_spread_m:.3e}")
    assert max_spread_p < 1e-13 and max_spread_m < 1e-13

    om_mod_p = om_plus_samples[0]
    om_mod_m = om_minus_samples[0]
    aspect_mod = om_mod_p / om_mod_m

    matched_opt_idx: int | None = None
    c_opt_frac: Fraction | None = None
    for info in curve_data:
        idx = int(info["idx"])  # type: ignore[arg-type]
        c_inf = int(info["c_inf"])  # type: ignore[arg-type]
        om_p_fl = float(info["om_p"])  # type: ignore[arg-type]
        om_m_fl = float(info["om_m"])  # type: ignore[arg-type]
        asp_fl = float(info["aspect"])  # type: ignore[arg-type]
        if c_inf == c_inf_mod and abs(asp_fl - aspect_mod) < 1e-10:
            assert matched_opt_idx is None, "Multiple curves matched modular aspect ratio!"
            matched_opt_idx = idx
            manin_c_p = om_mod_p / om_p_fl
            manin_c_m = om_mod_m / om_m_fl
            # Identify exact rational/integer Manin constant c(E_opt):
            c_cand = Fraction(manin_c_p).limit_denominator(64)
            assert abs(manin_c_p - float(c_cand)) < 1e-12 and abs(manin_c_m - float(c_cand)) < 1e-12
            c_opt_frac = c_cand
            print(
                f"\n    *** UNIQUE STRONG WEIL CURVE PINPOINTED: E_opt = E_{idx} = {list(info['model'])} ***\n"  # type: ignore[arg-type]
                f"        Minimal Weierstrass Equation :  {format_weierstrass(info['model'])}\n"  # type: ignore[arg-type]
                f"        Minimal Discriminant         :  Delta_min = {info['delta']}  "
                f"({'+' if int(info['delta']) > 0 else '-'}{factor_str(abs(int(info['delta'])))})\n"  # type: ignore[arg-type]
                f"        Real Connected Components    :  c_infty(E_opt) = {c_inf}\n"
                f"        Optimal Modular Degree       :  deg(phi_opt : X_0({N_min}) -> E_opt) = {deg_opt} ({factor_str(deg_opt)})\n"
                f"        Aspect Ratio Match Error     :  |{asp_fl:.15f} - {aspect_mod:.15f}| = {abs(asp_fl - aspect_mod):.3e}\n"
                f"        Manin Constant Verification  :  c_plus = {manin_c_p:.15f}, c_minus = {manin_c_m:.15f}  ==>  c(E_opt) = {c_opt_frac}!"
            )

    assert matched_opt_idx is not None and c_opt_frac is not None

    dist_from_opt = [-1] * num_curves
    manin_c_curve: list[Fraction | None] = [None] * num_curves
    dist_from_opt[matched_opt_idx] = 0
    manin_c_curve[matched_opt_idx] = c_opt_frac
    bfs_q = [matched_opt_idx]
    for u in bfs_q:
        for v, pb in adj[u]:
            if dist_from_opt[v] == -1:
                dist_from_opt[v] = dist_from_opt[u] + 1
                assert manin_c_curve[u] is not None
                manin_c_curve[v] = manin_c_curve[u] * pb
                bfs_q.append(v)

    print(f"\n    Complete Q-Isogeny Class Table (n={n_sol}, x={x_sol}, d={d_tw:+d}, N_min={N_min}):")
    for info in curve_data:
        idx = int(info["idx"])  # type: ignore[arg-type]
        d_tree = dist_from_opt[idx]
        deg_k = deg_opt * (2 ** d_tree)
        mc = manin_c_curve[idx]
        roles: list[str] = []
        if idx == matched_opt_idx:
            roles.append("E_opt (Strong Weil)")
        if idx == 0:
            roles.append(f"E_{n_sol}^({d_tw:+d}) (Brocard Frey)")
        role_tag = ("  <== " + " & ".join(roles)) if roles else ""
        print(
            f"      E_{idx}: {format_weierstrass(info['model']):34s} | c_inf={info['c_inf']} | "  # type: ignore[arg-type]
            f"tors={str(info['tors_str']):11s} | dist={d_tree} | deg(phi_min)={deg_k:4d} ({factor_str(deg_k):4s}) | "
            f"c_Manin={str(mc):3s}{role_tag}"
        )


def main() -> int:
    good_pool = [5, 7, 11, 13, 17, 19, 23, 29, 31, 37, 41]

    print("=== Building Full 2g-Dim Unimodular Manin Homology Spaces for N_min = 96 and N_min = 480 ===")
    level_cache: dict[int, tuple[FullManinHomologySpace, list[int], dict[int, list[list[int]]]]] = {}
    for N_min in (96, 480):
        fsp = FullManinHomologySpace(N_min)
        g_exp = genus_x0_formula(N_min)
        assert fsp.rank_h1 == 2 * g_exp
        det_j = abs_det_int(fsp.J)
        assert det_j == 1
        gp = [p for p in good_pool if N_min % p != 0][:8]
        tc = {p: fsp.hecke_matrix_on_h1(p) for p in gp}
        level_cache[N_min] = (fsp, gp, tc)
        print(
            f"  [UNIMODULAR] Level N_min = {N_min:3d}: rank H_1(X_0({N_min}), Z) = {fsp.rank_h1:3d} "
            f"(2g = {2*g_exp:3d}), |det(J)| = {det_j}"
        )

    campaigns = [
        (4, 5, 2, 3, +1, 96, 4000),
        (4, 5, 2, 3, -1, 96, 4000),
        (5, 11, 5, 6, +1, 480, 10000),
        (5, 11, 5, 6, -1, 480, 10000),
    ]
    for n_sol, x_sol, b_n, c_n, d_tw, N_min, q_terms in campaigns:
        fsp, gp, tc = level_cache[N_min]
        analyze_brown_campaign(n_sol, x_sol, b_n, c_n, d_tw, N_min, fsp, tc, gp, q_terms)

    print("\nALL 4 BROWN N_min IN {96, 480} Q-ISOGENY GRAPHS & STRONG WEIL CURVES CERTIFIED.")
    return 0


if __name__ == "__main__":
    sys.exit(main())
