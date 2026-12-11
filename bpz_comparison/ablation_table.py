#!/usr/bin/env python3
"""Reproduce the BPZ-comparison ablation table (tab:ablation in bpz_comparison.tex).

Model (kappa = 2, general polynomials): the Pade contradiction requires
    chi = (1 + alpha*theta) / ((gamma-1) - (alpha+gamma)*theta) < 1
<=> theta < theta_Pade = (gamma-2) / (2*alpha + gamma),   gamma = m + 1 - eps0,
and the multiplicity step caps theta <= 1/(m+2).

Height exponents alpha(m, eps0):
  BPZ uniform cube  : (m - eps0)(m + 1 - eps0) / eps0      (BPZ 2023, Lemma 4.4)
  row bound only    : (gamma^2 - 1) / (2 eps0)
  weighted box      : (gamma^2 - (m+1)) / (2 eps0)         (Lemma 3.2), needs gamma^2 > m+1
eps0 ranges: (0,1) without support restriction, (0,m) with it.
"""
import math

def alpha_bpz(m, e): return (m - e) * (m + 1 - e) / e
def alpha_row(m, e): g = m + 1 - e; return (g * g - 1) / (2 * e)
def alpha_wbox(m, e): g = m + 1 - e; return (g * g - (m + 1)) / (2 * e)

def theta(m, e, af):
    g = m + 1 - e
    return (g - 2) / (2 * af(m, e) + g)

def sup_theta(m, af, emax, need_g2=False):
    """sup over eps0 in (0, emax); grid search then golden-section refinement."""
    def f(e):
        g = m + 1 - e
        if need_g2 and g * g <= m + 1:
            return -1.0
        return theta(m, e, af)
    N = 20000
    best_e = max((emax * i / N for i in range(1, N)), key=f)
    lo, hi = max(1e-12, best_e - emax / N), min(emax - 1e-12, best_e + emax / N)
    phi = (math.sqrt(5) - 1) / 2
    for _ in range(200):
        a, b = hi - phi * (hi - lo), lo + phi * (hi - lo)
        if f(a) < f(b): lo = a
        else: hi = b
    e = (lo + hi) / 2
    # supremum at the open endpoint emax?
    if abs(e - emax) < 1e-6:
        return f(emax - 1e-12), emax, True
    return f(e), e, False

COLS = [("BPZ uniform", alpha_bpz, 1, False),
        ("BPZ + supp.", alpha_bpz, None, False),
        ("row + supp.", alpha_row, None, False),
        ("wbox only", alpha_wbox, 1, True),
        ("wbox + supp.", alpha_wbox, None, True)]

def table():
    rows = []
    for m in (2, 3, 4, 5):
        cells = []
        for _, af, emax, g2 in COLS:
            t, e, at_end = sup_theta(m, af, m if emax is None else emax, g2)
            cells.append((t, e, at_end))
        rows.append((m, cells))
    return rows

if __name__ == "__main__":
    # closed-form checks
    assert abs(sup_theta(2, alpha_bpz, 1)[0] - (17 - 12 * math.sqrt(2))) < 1e-12
    for m in (2, 3, 4, 5):
        t, e, _ = sup_theta(m, alpha_wbox, m, True)
        assert abs(t - (math.sqrt(m) - 1) ** 2 / (m + 1)) < 1e-12, m
        assert abs(e - (m - math.sqrt(m))) < 1e-6, m
    assert max(range(2, 50), key=lambda m: min((math.sqrt(m) - 1) ** 2 / (m + 1), 1 / (m + 2))) == 4
    print("closed forms OK: BPZ limit 17-12*sqrt(2); wbox+supp sup = (sqrt m - 1)^2/(m+1) at eps0 = m - sqrt m; argmax_m min(.,1/(m+2)) = 4")
    print(" m  cap      " + "  ".join(f"{c[0]:>20}" for c in COLS))
    for m, cells in table():
        print(f" {m}  {1/(m+2):.5f}  " + "  ".join(
            f"{t:.5f} (e0{'->' if end else '='}{e:.3f})".rjust(20) for t, e, end in cells))
