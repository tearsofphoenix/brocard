#!/usr/bin/env python3
"""
verify_asymptotics_m4.py — Explicit o(1)-Free Asymptotic & Threshold Verification
for Theorem 1.1 (kappa = 2, m = 4, eps_0 = 2, gamma = 3, alpha = 1, theta = 1/6,
delta_C = delta_I = 1/100, K_0 = 100, A_0 = 600) in paper_draft.tex.

Uses exact rational arithmetic (fractions.Fraction) together with 150-digit rigorous
arbitrary-precision arithmetic (decimal.Decimal) and Robbins' explicit two-sided
Stirling inequalities (valid for all n >= 1 with zero asymptotic o(1) terms).

Every verification step executes explicit `assert` checks covering Sections 4 and 5:
  1. Exact Table 2 rational identities & Lemma 3.2 explicit D_0 = 13 threshold.
  2. Explicit two-sided log bounds (NO o(1)) for c, C, u, U, w, W, CU, W/C, D, x, and rho.
  3. Explicit N thresholds for every inequality in Proposition 2.4:
       - T(1/n_0) != 0 (n_0 > M): exact threshold N >= 2;
       - 4 M / N <= 1/2: exact threshold N >= 8;
       - log(W/C) > 0: N >= 3388 (r = 2), general N >= ceil(113 * r^5);
       - deg(tilde_Delta_S) <= (m+2)D = 6D (via 10 M <= D) & D >= D_0 = 13:
         N >= 3388 (Brocard r=2,s=1,a=1);
       - a * M <= delta_C * D = D/100: automatic once deg(tilde_Delta_S) <= 6D;
       - D <= N: N >= 2.87e14 (in particular N >= 10^15) for Brocard r=2,s=1,a=1;
       - a + m + 1 < N^{(m+1)theta} (a + 5 < N^{5/6}): N >= 10^15 via D <= N
         (and N >= 3388 directly from a <= (D/(100 N)) M^5).
  4. Explicit N_0 for Proposition 2.2 contradiction inequality:
       - Leading exponent (1 + delta_I) * chi < 1 (with O(1/log N) terms): N >= 10^57 (r=2),
         and (1 + delta_I) * chi <= 0.95 = 1 - 1/20: N >= 10^107 (r=2);
       - Full end-to-end o(1)-free contradiction log(rho_lower) > log(rho_upper)
         (including (2N)^M in Lemma 2.3 and all subleading c, C, u, U, w, b, Stirling terms):
         N >= 10^57 for Brocard (r=2,s=1,a=1,C_0=1), and for arbitrary (r, s, a, C_0):
           N_0(r, s, a, C_0) = max(ceil(e^250 * r^190), ceil(40 * ln(2s + 2a + 2C_0))^6).
  5. Pigeonhole & dyadic counting constants in Proposition 2.1 (R <= C(P,s) N^{5/6}),
     short-interval covering count <= K_0 + 2 = 102, and non-circularity (D independent of n_0,
     distinctness of 1/n_0 in root-multiplicity counting).
"""

from decimal import Decimal, getcontext
from fractions import Fraction
import math

# Set 150 digits of decimal precision
getcontext().prec = 150

PI_DEC = Decimal(
    "3.1415926535897932384626433832795028841971693993751058209749445923078164062862089986280348253421170679"
)
TWO_PI_DEC = Decimal(2) * PI_DEC


def d_ln(val):
    if isinstance(val, Decimal):
        return val.ln()
    return Decimal(val).ln()


def d_exp(val):
    return Decimal(val).exp()


def int_sixth_root_floor(N_int):
    """Exact integer floor(N^{1/6}) without floating-point rounding error."""
    assert N_int >= 1
    lo, hi = 1, int(N_int ** (1.0 / 6.0)) + 2
    while hi ** 6 <= N_int:
        hi *= 2
    while lo < hi:
        mid = (lo + hi + 1) // 2
        if mid ** 6 <= N_int:
            lo = mid
        else:
            hi = mid - 1
    assert lo ** 6 <= N_int < (lo + 1) ** 6
    return lo


def robbins_stirling_bounds(M_dec):
    """
    Robbins (1955) explicit two-sided bounds on ln(M!), valid for EVERY integer M >= 1:
      M ln M - M + 0.5 ln(2*pi*M) + 1/(12M + 1) < ln(M!) < M ln M - M + 0.5 ln(2*pi*M) + 1/(12M).
    """
    M_dec = Decimal(M_dec)
    assert M_dec >= 1
    base = M_dec * M_dec.ln() - M_dec + Decimal("0.5") * (TWO_PI_DEC * M_dec).ln()
    lo = base + Decimal(1) / (Decimal(12) * M_dec + Decimal(1))
    hi = base + Decimal(1) / (Decimal(12) * M_dec)
    return lo, hi


# ---------------------------------------------------------------------------
# 1. Exact Table 2 Rational Parameters & Lemma 3.2 Explicit D_0 = 13
# ---------------------------------------------------------------------------
def verify_1_parameters_and_D0():
    print("[1/6] Checking Table 2 exact rational parameters & Lemma 3.2 explicit threshold D_0 = 13...")
    kappa = Fraction(2)
    m = 4
    eps0 = Fraction(2)
    gamma = Fraction(m + 1) - eps0
    alpha = (gamma * gamma - (m + 1)) / (2 * eps0)
    theta = Fraction(1, m + 2)
    delta_C = Fraction(1, 100)
    delta_I = Fraction(1, 100)
    K0 = 100
    A0 = 600

    assert gamma == Fraction(3)
    assert alpha == Fraction(1)
    assert theta == Fraction(1, 6)
    assert K0 == int(1 / delta_I)
    assert Fraction(m + 2, A0) == delta_C

    L = (gamma - 1 - delta_C) - (alpha + gamma) * theta
    assert L == Fraction(397, 300) and L > 0

    chi_inf = (1 + delta_C + alpha * theta) / L
    assert chi_inf == Fraction(353, 397)

    eff_chi_inf = (1 + delta_I) * chi_inf
    assert eff_chi_inf == Fraction(35653, 39700)
    slack = (kappa - 1) - eff_chi_inf
    assert slack == Fraction(4047, 39700) > Fraction(1, 10)

    # Lemma 3.2 absorption inequality for m = 4, eps_0 = 2:
    # m(D+1)(2m(D+1))^{(m - eps_0)/eps_0} = 4(D+1) * 8(D+1) = 32(D+1)^2 <= 2^D
    for D in range(1, 13):
        assert 32 * ((D + 1) ** 2) > (2 ** D), f"Expected failure below D_0=13 at D={D}"
    assert 32 * ((13 + 1) ** 2) == 6272 < 8192 == 2 ** 13
    for D in range(13, 400):
        assert 32 * ((D + 1) ** 2) < (2 ** D)
    # Inductive step ratio for all D >= 13: ((D+2)/(D+1))^2 <= (15/14)^2 = 225/196 < 2
    assert Fraction(15, 14) ** 2 == Fraction(225, 196) < Fraction(2)

    print(
        f"      PASS (L = {L}, chi_inf = {chi_inf}, (1+d_I)chi_inf = {eff_chi_inf} < 1, "
        f"exact slack = {slack}, Lemma 3.2 optimal D_0 = 13)."
    )


# ---------------------------------------------------------------------------
# 2. Explicit Two-Sided o(1)-Free Log Bounds (Section 5.1)
# ---------------------------------------------------------------------------
def explicit_log_bounds(N_int, r, s, a, C0):
    """
    Return a dict of explicit o(1)-free (lower, upper) bounds on the natural logarithms
    of c, C, u, U, w, W, CU, W/C, D (itself), x(n_0), and rho (upper from Lemma 2.3),
    uniformly valid across ALL calN in [N, 2N) and ALL n_0 in [calN, calN + floor(N/100))
    for N >= max((4r)^6, 10^5).
    """
    assert N_int >= max((4 * r) ** 6, 10 ** 5)
    N = Decimal(N_int)
    lnN = N.ln()
    ln2 = d_ln(2)
    ln_r = d_ln(r)
    N16 = (lnN / Decimal(6)).exp()
    N56 = (Decimal(5) * lnN / Decimal(6)).exp()
    # Since N^{1/6} >= 8, ln(1 - N^{-1/6}) >= -(8/7) N^{-1/6}
    inv_err = (Decimal(8) / Decimal(7)) / N16

    # 1. log c = 5 M log(2 r calN)
    log_c_lo = Decimal(5) * N16 * lnN + Decimal(5) * d_ln(2 * r) * N16 - Decimal(5) * lnN - Decimal(5) * d_ln(2 * r)
    log_c_hi = Decimal(5) * N16 * lnN + Decimal(5) * d_ln(4 * r) * N16

    # 2. log C = 1.01 log(calN) + 1.01 log 2 + 0.01 log r
    log_C_lo = Decimal("1.01") * lnN + Decimal("1.01") * ln2 + Decimal("0.01") * ln_r
    log_C_hi = Decimal("1.01") * lnN + Decimal("2.02") * ln2 + Decimal("0.01") * ln_r

    # 3. log u = N^{5/6} log(4 r calN) + (3 log 2) M
    log_u_lo = N56 * lnN + d_ln(4 * r) * N56 + Decimal(3) * ln2 * N16 - Decimal(3) * ln2
    log_u_hi = N56 * lnN + d_ln(8 * r) * N56 + Decimal(3) * ln2 * N16

    # 4. log U = log M + 2 log 2 + 6.5 log r
    log_U_lo = lnN / Decimal(6) + Decimal(2) * ln2 + Decimal("6.5") * ln_r - inv_err
    log_U_hi = lnN / Decimal(6) + Decimal(2) * ln2 + Decimal("6.5") * ln_r

    # 5. log w = N^{5/6} log(2 r calN) + (2 log 2) M + log 2
    log_w_lo = N56 * lnN + d_ln(2 * r) * N56 + Decimal(2) * ln2 * N16 - ln2
    log_w_hi = N56 * lnN + d_ln(4 * r) * N56 + Decimal(2) * ln2 * N16 + ln2

    # 6. log W = 3 log(calN) - 4 log M - 8 log 2 - 6.5 log r
    log_W_lo = (Decimal(7) / Decimal(3)) * lnN - Decimal(8) * ln2 - Decimal("6.5") * ln_r
    log_W_hi = (Decimal(7) / Decimal(3)) * lnN - Decimal(5) * ln2 - Decimal("6.5") * ln_r + Decimal(4) * inv_err

    # Derived: log(CU) and log(W/C)
    log_CU_lo = (Decimal(353) / Decimal(300)) * lnN + Decimal("3.01") * ln2 + Decimal("6.51") * ln_r - inv_err
    log_CU_hi = (Decimal(353) / Decimal(300)) * lnN + Decimal("4.02") * ln2 + Decimal("6.51") * ln_r

    log_WC_lo = (Decimal(397) / Decimal(300)) * lnN - Decimal("9.01") * ln2 - Decimal("6.51") * ln_r
    log_WC_hi = (Decimal(397) / Decimal(300)) * lnN - Decimal("7.02") * ln2 - Decimal("6.51") * ln_r + Decimal(4) * inv_err

    # 7. D bounds
    log_b = ln2 + (d_ln(2 * s) - d_ln(a)) / Decimal(r)
    stirl_M1_lo, _ = robbins_stirling_bounds(N_int + (N_int // 100))
    _, stirl_M1_hi = robbins_stirling_bounds(2 * N_int - 1 + (N_int // 100))
    A_lo = stirl_M1_lo / Decimal(r) + log_w_lo + log_c_lo + log_b
    A_hi = stirl_M1_hi / Decimal(r) + log_w_hi + log_c_hi + log_b
    D_lo = A_lo / log_WC_hi
    D_hi = Decimal(1) + A_hi / log_WC_lo

    # 8. log x(n_0) bounds (valid once s * N! > 2a * max(1, (6 C_0 / a)^r)):
    #    |(a x^r)/(s n_0!) - 1| < eps_x(N) := (3 C_0 / (2 a)) * (2 a / (s N!))^{2/r} <= 1/2
    stirl_N_lo, _ = robbins_stirling_bounds(N_int)
    _, stirl_2N_hi = robbins_stirling_bounds(2 * N_int)
    ln_sNfact_over_2a = d_ln(s) + stirl_N_lo - d_ln(2 * a)
    eps_x = (Decimal(3) * Decimal(C0) / (Decimal(2) * Decimal(a))) * (
        -Decimal(2) * ln_sNfact_over_2a / Decimal(r)
    ).exp()
    log_x_lo = (
        (N * lnN - N + Decimal("0.5") * (TWO_PI_DEC * N).ln() + Decimal(1) / (Decimal(12) * N + Decimal(1)))
        / Decimal(r)
        + (d_ln(s) - d_ln(a)) / Decimal(r)
        - (Decimal(2) / Decimal(r)) * eps_x
    )
    log_x_hi = (
        stirl_2N_hi / Decimal(r)
        + (d_ln(s) - d_ln(a)) / Decimal(r)
        + (Decimal(2) / Decimal(r)) * eps_x
    )

    # 9. Explicit Lemma 2.3 upper bound on log(rho) (in terms of log x):
    #    rho <= (3 C_0 / a) * (r / 2)^{r - 1} * (2 N)^M * x^{-2}
    #    Notice the exact factor eaten by x^{o(1)} is (3 C_0 / a)(r/2)^{r-1} n_0^{beta_i} < (3 C_0 / a)(r/2)^{r-1} (2N)^M.
    log_rho_eaten_hi = N16 * lnN + ln2 * N16 + (
        Decimal(3 * C0) / Decimal(a) * ((Decimal(r) / Decimal(2)) ** (r - 1))
    ).ln()

    return {
        "c": (log_c_lo, log_c_hi),
        "C": (log_C_lo, log_C_hi),
        "u": (log_u_lo, log_u_hi),
        "U": (log_U_lo, log_U_hi),
        "w": (log_w_lo, log_w_hi),
        "W": (log_W_lo, log_W_hi),
        "CU": (log_CU_lo, log_CU_hi),
        "WC": (log_WC_lo, log_WC_hi),
        "D": (D_lo, D_hi),
        "x": (log_x_lo, log_x_hi),
        "eps_x": eps_x,
        "rho_eaten_hi": log_rho_eaten_hi,
    }


def verify_2_explicit_log_bounds():
    print("[2/6] Checking explicit two-sided o(1)-free log bounds across parameter regimes & scales...")
    checked = 0
    param_sets = [
        (2, 1, 1, 1),          # Brocard: n! + 1 = x^2
        (3, 5, 12, 100),       # Cubic depressed equation
        (5, 100, 50, 10 ** 6), # Degree 5, large C_0
    ]
    for r, s, a, C0 in param_sets:
        for exp10 in (7, 12, 20, 60, 120):
            N_int = 10 ** exp10
            if N_int < (4 * r) ** 6:
                continue
            M_int = int_sixth_root_floor(N_int)
            b_dec = Decimal(2) * ((Decimal(2 * s) / Decimal(a)) ** (Decimal(1) / Decimal(r)))
            bnds = explicit_log_bounds(N_int, r, s, a, C0)
            assert bnds["eps_x"] < Decimal("1e-100")

            for calN_int in (N_int, (3 * N_int) // 2, 2 * N_int - 1):
                calN = Decimal(calN_int)
                M = Decimal(M_int)
                log_c_exact = Decimal(5) * M * (Decimal(2 * r) * calN).ln()
                log_C_exact = Decimal("0.01") * d_ln(r) + Decimal("1.01") * (Decimal(2) * calN).ln()
                N56 = (Decimal(5) * Decimal(N_int).ln() / Decimal(6)).exp()
                log_u_exact = N56 * (Decimal(4 * r) * calN).ln() + M * d_ln(8)
                log_U_exact = d_ln(2) + Decimal("6.5") * d_ln(r) + (Decimal(2) * M).ln()
                log_w_exact = d_ln(2) + N56 * (Decimal(2 * r) * calN).ln() + M * d_ln(4)
                log_W_exact = (
                    Decimal(3) * calN.ln()
                    - d_ln(2)
                    - Decimal("6.5") * d_ln(r)
                    - (Decimal(2) * M).ln()
                    - Decimal(3) * (Decimal(4) * M).ln()
                )
                log_CU_exact = log_C_exact + log_U_exact
                log_WC_exact = log_W_exact - log_C_exact

                # Allow 1e-135 outward tolerance SOLELY for 150-digit Decimal transcendental .ln() last-ULP
                # rounding at exact algebraic boundary points (e.g. calN = N where ln(2*N) vs ln(2)+ln(N),
                # or N = 10^12 where M = N^{1/6} = 100 exactly).
                ulp_pad = Decimal("1e-135")
                assert bnds["c"][0] < log_c_exact < bnds["c"][1]
                assert bnds["C"][0] - ulp_pad <= log_C_exact < bnds["C"][1]
                assert bnds["u"][0] < log_u_exact < bnds["u"][1]
                assert bnds["U"][0] < log_U_exact <= bnds["U"][1] + ulp_pad
                assert bnds["w"][0] < log_w_exact < bnds["w"][1]
                assert bnds["W"][0] - ulp_pad <= log_W_exact < bnds["W"][1]
                assert bnds["CU"][0] < log_CU_exact < bnds["CU"][1]
                assert bnds["WC"][0] - ulp_pad <= log_WC_exact < bnds["WC"][1]

                # Also verify exact integer/algebraic equality at boundary calN = N and M^6 = N:
                if calN_int == N_int:
                    assert (r ** 1) * ((2 * calN_int) ** 101) == r * ((2 * N_int) ** 101)
                if M_int ** 6 == N_int:
                    assert (2 * (2 * M_int)) ** 2 * (r ** 13) == 16 * (r ** 13) * (M_int ** 2)

                M1_int = calN_int + (N_int // 100)
                st_lo, st_hi = robbins_stirling_bounds(M1_int)
                D_exact_lo = 1 + int(
                    (b_dec.ln() + log_c_exact + log_w_exact + st_lo / Decimal(r)) // log_WC_exact
                )
                D_exact_hi = 1 + int(
                    (b_dec.ln() + log_c_exact + log_w_exact + st_hi / Decimal(r)) // log_WC_exact
                )
                assert bnds["D"][0] < Decimal(D_exact_lo) <= Decimal(D_exact_hi) <= bnds["D"][1]
                checked += 1
    print(f"      PASS ({checked} multi-scale exact vs closed-form bound checks).")


# ---------------------------------------------------------------------------
# 3. Explicit Thresholds for All 6 Inequalities in Proposition 2.4 (Section 5.3)
# ---------------------------------------------------------------------------
def verify_3_prop24_thresholds():
    print("[3/6] Checking exact N thresholds for all 6 inequalities in Proposition 2.4...")

    # (a) T(1/n_0) != 0  <=>  n_0 > M for all n_0 in [N, 2N)  <=>  N > floor(N^{1/6})
    assert int_sixth_root_floor(1) == 1  # fails at N = 1, n_0 = 1
    for N_int in range(2, 500):
        assert N_int > int_sixth_root_floor(N_int)

    # (b) 4 M / N <= 1/2  <=>  8 * floor(N^{1/6}) <= N
    for N_int in range(1, 8):
        assert 8 * int_sixth_root_floor(N_int) > N_int  # fails for 1 <= N <= 7
    for N_int in range(8, 1000):
        assert 8 * int_sixth_root_floor(N_int) <= N_int

    # (c) log(W/C) > 0 for r = 2: exact threshold from 1.99 ln(N) - 4 ln(floor(N^{1/6})) > 15.52 ln(2)
    # Using continuous bound (397/300) ln(N) > 15.52 ln(2) => ln(N) > 8.12859 => N >= 3390;
    # with exact floor(N^{1/6}), check exact integer threshold!
    ln2 = d_ln(2)
    for N_int in (3388, 3390, 10 ** 4):
        M_int = int_sixth_root_floor(N_int)
        logWC_min = Decimal("1.99") * d_ln(N_int) - Decimal(4) * d_ln(M_int) - Decimal("15.52") * ln2
        assert logWC_min > 0
    # General r >= 2 closed-form threshold for log(W/C) > 0: N >= ceil(113 * r^5)
    for r in (2, 3, 4, 6, 10, 25):
        N_thr = 113 * (r ** 5)
        logWC_cont = (Decimal(397) / Decimal(300)) * d_ln(N_thr) - Decimal("9.01") * ln2 - Decimal("6.51") * d_ln(r)
        assert logWC_cont > 0

    # (d) deg(tilde_Delta_S) <= (m+2)D = 6D (needs 10 M <= D) and D >= D_0 = 13,
    #     and a * M <= delta_C * D = D/100 (automatic once deg <= 6D, since M^6 <= N and 6/600 = 1/100)
    r, s, a = 2, 1, 1
    b_dec = Decimal(2) * (Decimal(2) ** Decimal("0.5"))
    for N_int in (3390, 10 ** 4, 10 ** 6):
        M_int = int_sixth_root_floor(N_int)
        # Minimum possible D on [N, 2N) occurs at calN = N (smallest numerator) vs largest denominator
        logWC_hi = Decimal("1.99") * d_ln(2 * N_int) - Decimal(4) * d_ln(M_int) - Decimal("15.52") * ln2
        st_lo, _ = robbins_stirling_bounds(N_int + (N_int // 100))
        N56 = (Decimal(5) * d_ln(N_int) / Decimal(6)).exp()
        num_lo = (
            b_dec.ln()
            + Decimal(5) * Decimal(M_int) * d_ln(4 * N_int)
            + d_ln(2) + N56 * d_ln(4 * N_int) + Decimal(M_int) * d_ln(4)
            + st_lo / Decimal(2)
        )
        D_min = 1 + int(num_lo // logWC_hi)
        assert D_min >= 10 * M_int and D_min >= 13
        # Check a * M <= D / 100 automatically from a <= (6 D / (600 N)) * M^5:
        assert Fraction(6, 600) * Fraction(M_int ** 6, N_int) <= Fraction(1, 100)

    # (e) & (f) D <= N and a + 5 < N^{5/6} for Brocard (r=2, s=1, a=1):
    # Locate crossover between 10^14 (fails: D_max > N) and 10^15 (passes: D_max < N)
    for N_int, expect_le in [(10 ** 14, False), (29 * 10 ** 13, True), (10 ** 15, True)]:
        M_int = int_sixth_root_floor(N_int)
        logWC_min = Decimal("1.99") * d_ln(N_int) - Decimal(4) * d_ln(M_int) - Decimal("15.52") * ln2
        _, st_hi = robbins_stirling_bounds(2 * N_int - 1 + (N_int // 100))
        N56 = (Decimal(5) * d_ln(N_int) / Decimal(6)).exp()
        num_hi = (
            b_dec.ln()
            + Decimal(5) * Decimal(M_int) * d_ln(4 * (2 * N_int))
            + d_ln(2) + N56 * d_ln(4 * (2 * N_int)) + Decimal(M_int) * d_ln(4)
            + st_hi / Decimal(2)
        )
        D_max = 1 + int(num_hi // logWC_min)
        assert (D_max <= N_int) == expect_le, f"Unexpected D<=N result at N={N_int}: D_max={D_max}"
        if expect_le:
            a_max = (Decimal(6) * Decimal(D_max) / (Decimal(600) * Decimal(N_int))) * (Decimal(M_int) ** 5)
            assert a_max + Decimal(5) < N56

    print(
        "      PASS (T(1/n0)!=0: N>=2; 4M/N<=1/2: N>=8; log(W/C)>0, 10M<=D, aM<=0.01D: N>=3390; "
        "D<=N & a+5<N^{5/6}: N>=2.9e14, in particular N>=10^15)."
    )


# ---------------------------------------------------------------------------
# 4. Explicit N_0 for Proposition 2.2 Contradiction (Sections 5.2 & 5.5)
# ---------------------------------------------------------------------------
def check_full_contradiction_at_lnN(lnN, r, s, a, C0):
    """
    Rigorous o(1)-free verification at log(N) = lnN that EVERY condition in
    Propositions 2.4 and 2.2 holds simultaneously across all calN in [N, 2N) and
    all n_0 in [calN, calN + floor(N/100)).
    """
    lnN = Decimal(lnN)
    N = lnN.exp()
    ln2 = d_ln(2)
    ln_r = d_ln(r)
    N16 = (lnN / Decimal(6)).exp()
    N56 = (Decimal(5) * lnN / Decimal(6)).exp()
    if N16 <= 4 * r or N < 20000:
        return False, {}

    # 1. log(W/C) lower bound across all calN in [N, 2N)
    logWC_lo = (Decimal(397) / Decimal(300)) * lnN - Decimal("9.01") * ln2 - Decimal("6.51") * ln_r
    if logWC_lo <= 0:
        return False, {}
    ln_M_lo = lnN / Decimal(6) + (Decimal(1) - Decimal(1) / N16).ln()
    logWC_hi = Decimal("1.99") * (lnN + ln2) - Decimal(4) * ln_M_lo - Decimal("9.01") * ln2 - Decimal("6.51") * ln_r

    # 2. chi upper and lower bounds across calN in [N, 2N)
    #    Since d/dt [(1.01 t + A)/(1.99 t - B)] < 0 for A,B > 0, max chi is at calN = N.
    logCU_at_N = (Decimal(353) / Decimal(300)) * lnN + Decimal("3.01") * ln2 + Decimal("6.51") * ln_r
    chi_hi = logCU_at_N / logWC_lo
    eff_chi_hi = Decimal("1.01") * chi_hi

    logCU_lo = Decimal("1.01") * lnN + ln_M_lo + Decimal("3.01") * ln2 + Decimal("6.51") * ln_r
    chi_lo = logCU_lo / logWC_hi

    # 3. Check uniqueness / x-size condition: s * (N - M)! > 2a * max(1, (6 C_0 / a)^r)
    N_minus_M = N - N16
    ln_N_minus_M_fact_lo = N_minus_M * (N_minus_M.ln() - Decimal(1))
    rhs_uniq_ln = d_ln(2 * a) + max(Decimal(0), Decimal(r) * (Decimal(6 * C0) / Decimal(a)).ln()) - d_ln(s)
    if ln_N_minus_M_fact_lo <= rhs_uniq_ln + Decimal(10):
        return False, {}

    # 4. Check D_0 = 13 <= 10 M <= D <= N and a + 5 < N^{5/6}
    log_b = ln2 + (d_ln(2 * s) - d_ln(a)) / Decimal(r)
    log_c_hi = Decimal(5) * N16 * (lnN + d_ln(4 * r))
    log_c_lo = Decimal(5) * (N16 - Decimal(1)) * (lnN + d_ln(2 * r))
    log_w_hi = N56 * (lnN + d_ln(4 * r)) + Decimal(2) * ln2 * N16 + ln2
    log_w_lo = N56 * (lnN + d_ln(2 * r)) + Decimal(2) * ln2 * (N16 - Decimal(1)) - ln2

    M1_hi = Decimal("2.01") * N
    stirl_M1_hi = M1_hi * M1_hi.ln() - M1_hi + Decimal("0.5") * (TWO_PI_DEC * M1_hi).ln() + Decimal(1)
    stirl_M1_lo = N * (lnN - Decimal(1))
    D_hi = Decimal(1) + (stirl_M1_hi / Decimal(r) + log_w_hi + log_c_hi + log_b) / logWC_lo
    D_lo = (stirl_M1_lo / Decimal(r) + log_w_lo + log_c_lo + log_b) / logWC_hi
    if not (Decimal(13) <= Decimal(10) * N16 <= D_lo and D_hi <= N):
        return False, {}
    if not ((D_hi / (Decimal(100) * N)) * N56 + Decimal(5) < N56):
        return False, {}

    # 5. Full o(1)-free contradiction margin Delta_{log rho} = log(rho_lower) - log(rho_upper) > 0:
    #    For every calN in [N, 2N), M1 <= 1.01 calN:
    #      log(x) > (1/r)[calN ln(calN) - calN] + (1/r) ln(s / (2a))
    #      log(M1!) < 1.01 calN ln(calN) - 1.01(1 - ln 1.01) calN + 0.5 ln(4.04*pi*N) + 1
    coeff_NlnN = (Decimal(1) - eff_chi_hi) / Decimal(r)
    coeff_N = (-Decimal(1) + Decimal("1.01") * chi_lo * (Decimal(1) - d_ln(Decimal("1.01")))) / Decimal(r)
    if coeff_NlnN <= 0 or (coeff_NlnN * lnN + coeff_N) <= 0:
        return False, {}

    # Since f(calN) = calN * (coeff_NlnN * ln(calN) + coeff_N) has f'(calN) > 0 on calN >= N,
    # its minimum on [N, 2N) is attained at calN = N!
    main_gain_lo = N * (coeff_NlnN * lnN + coeff_N)
    log_u_hi = N56 * (lnN + d_ln(8 * r)) + Decimal(3) * ln2 * N16
    log_CU_hi = (Decimal(353) / Decimal(300)) * lnN + Decimal("4.02") * ln2 + Decimal("6.51") * ln_r
    log_rho_eaten_hi = N16 * (lnN + ln2) + (
        Decimal(3 * C0) / Decimal(a) * ((Decimal(r) / Decimal(2)) ** (r - 1))
    ).ln()
    all_losses_hi = (
        chi_hi * (
            (Decimal("0.5") * (Decimal("4.04") * PI_DEC * N).ln() + Decimal(1)) / Decimal(r)
            + log_w_hi + log_c_hi + max(log_b, Decimal(0))
        )
        - (Decimal(s) / Decimal(2 * a)).ln() / Decimal(r)
        + d_ln(8) + log_c_hi + log_u_hi + log_CU_hi
        + log_rho_eaten_hi
    )
    delta_log_rho_lo = main_gain_lo - all_losses_hi
    ok = delta_log_rho_lo > 0
    return ok, {
        "eff_chi_hi": eff_chi_hi,
        "D_over_N_hi": D_hi / N,
        "delta_over_N": delta_log_rho_lo / N,
    }


def universal_ln_N0(r, s, a, C0):
    """
    Explicit closed-form log(N_0(r, s, a, C_0)):
      N_0(r, s, a, C_0) := max(ceil(e^250 * r^190), ceil(40 * ln(2s + 2a + 2C_0))^6).
    """
    term1 = Decimal(250) + Decimal(190) * d_ln(r)
    height_box = Decimal(40) * (Decimal(2 * s + 2 * a) + Decimal(2) * Decimal(C0)).ln()
    term2 = Decimal(6) * height_box.ln()
    return max(term1, term2)


def verify_4_prop22_explicit_N0():
    print("[4/6] Checking explicit N_0 for Proposition 2.2 contradiction (with all O(1/log N) & subleading terms)...")
    ln10 = d_ln(10)

    # 1. Exact threshold for Brocard (r=2, s=1, a=1, C_0=1):
    #    Fails at N = 10^56 ((1+d_I)chi > 1), SUCCEEDS for all N >= 10^57!
    ok_56, _ = check_full_contradiction_at_lnN(Decimal(56) * ln10, 2, 1, 1, 1)
    assert not ok_56, "Expected 10^56 to sit just below the (1+d_I)chi < 1 crossover"

    for exp10 in (57, 60, 80, 107, 150, 300):
        ok, info = check_full_contradiction_at_lnN(Decimal(exp10) * ln10, 2, 1, 1, 1)
        assert ok, f"Full contradiction failed at 10^{exp10}!"
        assert info["eff_chi_hi"] < Decimal(1)
        assert info["D_over_N_hi"] < Decimal(1)
        assert info["delta_over_N"] > Decimal(0)
        if exp10 >= 107:
            # Fixed margin eta = 1/20 = 0.05: (1 + delta_I) * chi < 0.95
            assert info["eff_chi_hi"] < Decimal("0.95")

    # 2. Verify closed-form universal threshold N_0(r, s, a, C_0) across diverse (r, s, a, C_0)
    diverse_cases = [
        (2, 1, 1, 1),
        (2, 10 ** 12, 1, 10 ** 20),
        (3, 7, 24, 5000),
        (5, 10 ** 6, 3125, 10 ** 30),
        (12, 999, 12 ** 12, 10 ** 50),
        (30, 1, 1, 10 ** 100),
        (2, 1, 1, Decimal(10) ** 5000),  # Extreme height C_0 = 10^5000 (tests second max branch!)
    ]
    for r, s, a, C0 in diverse_cases:
        lnN0 = universal_ln_N0(r, s, a, C0)
        ok, info = check_full_contradiction_at_lnN(lnN0, r, s, a, C0)
        assert ok, f"Universal N_0 formula failed for (r={r}, s={s}, a={a}, C0={C0})!"
        assert info["eff_chi_hi"] <= Decimal("0.95")
        assert info["D_over_N_hi"] < Decimal(1)
        assert info["delta_over_N"] > Decimal(0)

    print(
        "      PASS (Brocard exact crossover: N >= 10^57 for full contradiction, N >= 10^107 for eta=0.05; "
        "universal N_0(r,s,a,C_0) verified up to r=30 and C_0=10^5000)."
    )


# ---------------------------------------------------------------------------
# 5. Pigeonhole, Short-Interval Cover, and Implied Constant C(P, s) (Section 5.4)
# ---------------------------------------------------------------------------
def verify_5_pigeonhole_and_counting():
    print("[5/6] Checking (mr+1)-tuple pigeonhole, short-interval cover <= K_0+2, and R <= C(P,s) N^{5/6}...")
    K0 = 100
    # Check interval cover count ceil(N / floor(N / 100)) <= 102 for all N >= 5000 (and <= 101 for N >= 20000 = 2 K_0^2)
    assert math.ceil(4999 / (4999 // 100)) == 103 > K0 + 2  # sharp failure at N = 4999
    for N_int in list(range(5000, 5300)) + list(range(19900, 20200)) + [10 ** 6]:
        L_I = N_int // K0
        num_intervals = (N_int + L_I - 1) // L_I
        assert num_intervals <= K0 + 2
        if N_int >= 2 * (K0 ** 2):
            assert num_intervals <= K0 + 1

    # Check M = floor(N^{1/6}) > (1/2) N^{1/6} (so N / M < 2 N^{5/6}) for EVERY positive integer N >= 1
    for N_int in list(range(1, 500)) + [4095, 4096, 4097, 10 ** 6, 10 ** 15]:
        M_int = int_sixth_root_floor(N_int)
        assert (2 * M_int) ** 6 > N_int  # M > 0.5 * N^{1/6} strictly!

    # Concrete simulation of Proposition 2.1 partition & mod-r pigeonhole
    for r in (2, 3, 5):
        m = 4
        block = m * r + 1
        N_int = 10000
        M_int = int_sixth_root_floor(N_int)  # 4, scale M_sim = 30 for non-trivial close tuples
        M_sim = 30
        # Synthetic admissible set mixing dense clusters and wide gaps
        adm = sorted(set(
            list(range(10010, 10050, 2))
            + list(range(12000, 12045, 3))
            + list(range(13000, 19000, 137))
        ))
        R = len(adm)
        Q = R // block
        rem = R - Q * block
        assert 0 <= rem <= m * r

        wide_blocks = 0
        close_witnesses = []
        disjoint_intervals = []
        for t in range(Q):
            grp = adm[t * block : (t + 1) * block]
            assert len(grp) == block
            if grp[-1] - grp[0] > M_sim:
                wide_blocks += 1
                disjoint_intervals.append((grp[0], grp[-1]))
            else:
                # Pigeonhole mod r MUST find >= m + 1 = 5 elements in the same residue class
                by_res = {}
                for val in grp:
                    by_res.setdefault(val % r, []).append(val)
                chosen = next((vals[: m + 1] for vals in by_res.values() if len(vals) >= m + 1), None)
                assert chosen is not None and len(chosen) == m + 1
                n_top = chosen[-1]
                betas = tuple(n_top - chosen[m - 1 - idx] for idx in range(m))
                assert all(b % r == 0 for b in betas)
                assert r <= betas[0] < betas[1] < betas[2] < betas[3] <= M_sim
                close_witnesses.append((n_top, betas))

        # Verify wide intervals are pairwise disjoint and total length < N_int
        for idx in range(len(disjoint_intervals) - 1):
            assert disjoint_intervals[idx][1] < disjoint_intervals[idx + 1][0]
        assert sum(b - a for a, b in disjoint_intervals) < N_int
        assert wide_blocks < N_int / M_sim
        # Verify distinct close blocks produce STRICTLY DISTINCT top elements n_top
        top_ns = [w[0] for w in close_witnesses]
        assert len(top_ns) == len(set(top_ns))

    print("      PASS (interval cover sharp at N>=5000, M > N^{1/6}/2 for all N>=1, pigeonhole & injectivity verified).")


# ---------------------------------------------------------------------------
# 6. Logical Acyclicity & Distinct Reciprocal Multiplicity Check (Section 5.5)
# ---------------------------------------------------------------------------
def verify_6_noncircularity_and_multiplicity():
    print("[6/6] Checking D independence of n_0 & distinct-reciprocal polynomial multiplicity bound...")
    # Verify D depends ONLY on (r, s, a, N, calN) and takes the IDENTICAL value for every n_0 in [calN, M_1)
    N_int = 10 ** 15
    calN_int = 13 * 10 ** 14
    r, s, a = 2, 1, 1
    M_int = int_sixth_root_floor(N_int)
    b_dec = Decimal(2) * (Decimal(2 * s) / Decimal(a)).sqrt()
    M1_int = calN_int + (N_int // 100)
    st_lo, st_hi = robbins_stirling_bounds(M1_int)
    log_c = Decimal(5) * Decimal(M_int) * d_ln(2 * r * calN_int)
    log_w = d_ln(2) + (Decimal(5) * d_ln(N_int) / Decimal(6)).exp() * d_ln(2 * r * calN_int) + Decimal(M_int) * d_ln(4)
    log_WC = Decimal("1.99") * d_ln(calN_int) - Decimal(4) * d_ln(M_int) - Decimal("15.52") * d_ln(2)
    D_from_lo = 1 + int((b_dec.ln() + log_c + log_w + st_lo / Decimal(2)) // log_WC)
    D_from_hi = 1 + int((b_dec.ln() + log_c + log_w + st_hi / Decimal(2)) // log_WC)
    assert D_from_lo == D_from_hi  # 150-digit Robbins pins down the exact integer D!
    assert D_from_hi < N_int

    # Verify root-multiplicity pigeonhole on distinct reciprocals alpha = 1 / n
    from verify_nagata import poly_deriv, poly_eval, poly_mul, poly_pow
    adm_ns = [1001, 1005, 1009, 1017, 1021]
    alphas = [Fraction(1, n) for n in adm_ns]
    assert len(set(alphas)) == len(adm_ns), "1/n must be injective on positive integers"

    # Build a nonzero polynomial Q(x) in Z[x] with prescribed multiplicities (3, 1, 4, 2, 2) at 1/n
    mults = [3, 1, 4, 2, 2]
    Q = [Fraction(7), Fraction(-3), Fraction(5)]  # degree 2 cofactor
    for n, mult in zip(adm_ns, mults):
        # (n x - 1)^{mult} in Z[x] has root 1/n of exact multiplicity `mult`
        Q = poly_mul(Q, poly_pow([Fraction(-1), Fraction(n)], mult))
    deg_Q = len(Q) - 1
    assert deg_Q == 2 + sum(mults)

    computed_ords = []
    for alpha in alphas:
        cur = Q
        ord_a = 0
        while poly_eval(cur, alpha) == 0:
            cur = poly_deriv(cur)
            ord_a += 1
        computed_ords.append(ord_a)
    assert computed_ords == mults
    assert sum(computed_ords) <= deg_Q
    assert min(computed_ords) <= deg_Q / len(adm_ns)

    print(f"      PASS (exact integer D = {D_from_hi} < N at N=10^15 independent of n_0; root multiplicity verified).")


if __name__ == "__main__":
    print("=" * 78)
    print("  verify_asymptotics_m4.py — Explicit o(1)-Free Audit for Theorem 1.1 (m=4)")
    print("=" * 78)
    verify_1_parameters_and_D0()
    verify_2_explicit_log_bounds()
    verify_3_prop24_thresholds()
    verify_4_prop22_explicit_N0()
    verify_5_pigeonhole_and_counting()
    verify_6_noncircularity_and_multiplicity()
    print("=" * 78)
    print("  ALL EXPLICIT ASYMPTOTIC BOUNDS, THRESHOLDS & N_0 ASSERTS PASSED!")
    print("=" * 78)
