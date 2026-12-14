module

public import Mathlib.Data.Fintype.Pi
public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.NumberTheory.Wilson
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.Tactic
public import PadeLean.OverholtAbc

/-!
# Generalized Pell Repulsion, Coprime GCD-Splitting Equivalence, and Hypercube Max-Cut Barriers

End-to-end Lean 4 formalization of the unconditional algebraic and combinatorial core of the
generalized Pell investigation for close Brocard solution pairs `(n - beta, n)` and
`s`-tuples `(n - beta_{s-1}, ..., n - beta_1, n)`:

1. **Falling-Factorial Generalized Pell Identity**:
   * `PadeLean.fallingProd`: `∏ j ∈ Finset.range beta, (n - j)`.
   * `PadeLean.fallingProd_mul_factorial`: `fallingProd n beta * (n - beta)! = n!`.
   * `PadeLean.fallingProd_sub_one_coprime_factorial`: `Nat.Coprime (fallingProd n beta - 1) (beta!)`.
   * `PadeLean.brocard_pair_pell_eq`: `(x : ℤ)^2 - Π * (y : ℤ)^2 = 1 - Π`.
2. **Coprime GCD Splitting, Principal-Orbit Equivalence & Cramer Conservation Laws**:
   * `PadeLean.eq_gcd_mul_gcd_of_coprime_of_dvd_mul`: exact multiplicative splitting lemma.
   * `PadeLean.brocard_pair_gcd_splitting`: extracts `(A, a, d1, d2, u1, u2, v1, v2)` with
     pairwise coprime `(u1, u2, v1, v2)` from any Brocard pair `(n - beta, n)` (`4 ≤ n - beta`).
   * `PadeLean.cramer_delta_identities` & `PadeLean.cramer_delta_pos_and_conservation`: proves
     `delta1 * delta2 = d1 * d2 - 1`, `1 ≤ delta1`, `1 ≤ delta2`, `d2 * v1^2 = delta1 * a + u2 * v1`,
     `u1 * v1 < (d1 * d2) * v1^2`, `u1 * v1 < (d1 * d2) * u2^2`, and
     `(d1 * d2 - 1) * (u1 * v1) * (u2 * v2) < (d2 * v1 * v2)^2`.
   * `PadeLean.principal_orbit_iff_delta_min_eq_one_of_even`: exact two-way equivalence between
     `delta1 = 1 ∨ delta2 = 1` and the principal norm-`+1` Pell orbit of `(1, 1)` for even `d1 * d2`
     (with `delta1 ∈ {1, 2} ∨ delta2 ∈ {1, 2}` for arbitrary parity).
3. **Unconditional Wide-Gap (`n ≤ 2 * beta`) Prime-`(Π_β(n) - 1)` Exclusion Theorem**:
   * `PadeLean.wide_gap_nine_factorial_lt_four_fallingProd`: for `4 ≤ n - beta` and `n ≤ 2 * beta`,
     `9 * ((n - beta)! + 1) < 4 * fallingProd n beta`.
   * `PadeLean.wide_gap_brocard_pair_min_delta_gt_one` &
     `PadeLean.wide_gap_brocard_pair_prime_pim1_impossible`: unconditionally excludes every
     wide-gap Brocard pair `(n - beta, n)` (`4 ≤ n - beta`, `n ≤ 2 * beta`) whenever
     `fallingProd n beta - 1` is prime.
4. **Triple-Solution Equatorial `C_6` (`1/3`) & `s`-Cube Max-Cut (`> 1/4`) Barriers**:
   * `PadeLean.equatorial_six_cycle_third_bound`: minimum of the 6 equatorial pair-complexity
     sums on `{0, 1}^3` is at most `(1 / 3 : ℝ)` of total complexity.
   * `PadeLean.hypercube_max_cut_gt_quarter`: for every `s ≥ 2`, the middle-slice weight witness
     `w = s / 2` satisfies `((w * (s - w) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) > (1 / 4 : ℝ)`.
-/

@[expose] public section

namespace PadeLean

open scoped Nat

/-! ### 1. Falling-Factorial Product and Generalized Pell Equation -/

/-- The falling-factorial product `Π_β(n) = ∏_{j=0}^{β-1} (n - j)`. -/
def fallingProd (n beta : ℕ) : ℕ :=
  ∏ j ∈ Finset.range beta, (n - j)

/-- Exact factorial factorization `fallingProd n beta * (n - beta)! = n!` for `beta ≤ n`. -/
theorem fallingProd_mul_factorial {n beta : ℕ} (h : beta ≤ n) :
    fallingProd n beta * (n - beta) ! = n ! := by
  induction beta with
  | zero =>
    simp [fallingProd]
  | succ b ih =>
    have hb_le : b ≤ n := Nat.le_of_succ_le h
    have hstep : fallingProd n (b + 1) = fallingProd n b * (n - b) := by
      simp [fallingProd, Finset.prod_range_succ]
    have hsub : n - b = (n - (b + 1)) + 1 := by omega
    have hfac : (n - b) ! = (n - b) * (n - (b + 1)) ! := by
      rw [hsub, Nat.factorial_succ, ← hsub]
    calc
      fallingProd n (b + 1) * (n - (b + 1)) !
          = fallingProd n b * ((n - b) * (n - (b + 1)) !) := by
            rw [hstep, Nat.mul_assoc]
      _ = fallingProd n b * (n - b) ! := by rw [← hfac]
      _ = n ! := ih hb_le

/-- Every falling product `fallingProd n beta` with `beta ≤ n` is positive. -/
theorem fallingProd_pos {n beta : ℕ} (h : beta ≤ n) :
    0 < fallingProd n beta := by
  have hmul : fallingProd n beta * (n - beta) ! = n ! := fallingProd_mul_factorial h
  have hn_pos : 0 < n ! := Nat.factorial_pos n
  by_contra hzero
  have h0 : fallingProd n beta = 0 := by omega
  rw [h0, Nat.zero_mul] at hmul
  omega

/-- Binomial identity `fallingProd n beta = Nat.choose n beta * beta!` for `beta ≤ n`. -/
theorem fallingProd_eq_choose_mul_factorial {n beta : ℕ} (h : beta ≤ n) :
    fallingProd n beta = Nat.choose n beta * beta ! := by
  have h1 : fallingProd n beta * (n - beta) ! = n ! := fallingProd_mul_factorial h
  have h2 : Nat.choose n beta * beta ! * (n - beta) ! = n ! :=
    Nat.choose_mul_factorial_mul_factorial h
  exact Nat.mul_right_cancel (Nat.factorial_pos (n - beta)) (h1.trans h2.symm)

/-- `beta!` divides `fallingProd n beta` for all `beta ≤ n`. -/
theorem factorial_dvd_fallingProd {n beta : ℕ} (h : beta ≤ n) :
    beta ! ∣ fallingProd n beta := by
  rw [fallingProd_eq_choose_mul_factorial h]
  exact ⟨Nat.choose n beta, by ring⟩

/-- `2` divides `fallingProd n beta` whenever `2 ≤ beta ≤ n`. -/
theorem two_dvd_fallingProd {n beta : ℕ} (hb2 : 2 ≤ beta) (h : beta ≤ n) :
    2 ∣ fallingProd n beta := by
  have h2_fac : 2 ∣ beta ! :=
    dvd_trans (show 2 ∣ (2 !) by decide) (Nat.factorial_dvd_factorial hb2)
  exact dvd_trans h2_fac (factorial_dvd_fallingProd h)

/-- `fallingProd n beta - 1` is coprime to `beta!` for all `1 ≤ beta ≤ n`. -/
theorem fallingProd_sub_one_coprime_factorial {n beta : ℕ}
    (_h1 : 1 ≤ beta) (h2 : beta ≤ n) :
    Nat.Coprime (fallingProd n beta - 1) (beta !) := by
  rw [Nat.coprime_iff_gcd_eq_one]
  apply Nat.eq_one_of_dvd_one
  let g : ℕ := Nat.gcd (fallingProd n beta - 1) (beta !)
  have hg_sub : g ∣ fallingProd n beta - 1 := Nat.gcd_dvd_left _ _
  have hg_fac : g ∣ beta ! := Nat.gcd_dvd_right _ _
  have hg_pi : g ∣ fallingProd n beta := dvd_trans hg_fac (factorial_dvd_fallingProd h2)
  have hpos : 1 ≤ fallingProd n beta := fallingProd_pos h2
  have hadd : (fallingProd n beta - 1) + 1 = fallingProd n beta := by omega
  rw [← hadd] at hg_pi
  exact (Nat.dvd_add_right hg_sub).mp hg_pi

/-- If `(n - beta)! + 1 = y^2` and `n! + 1 = x^2` (`beta ≤ n`), then `(x, y)` satisfies the
generalized Pell equation `x^2 - Π_β(n) * y^2 = 1 - Π_β(n)` over `ℤ`. -/
theorem brocard_pair_pell_eq {n beta x y : ℕ} (h : beta ≤ n)
    (hy : (n - beta) ! + 1 = y ^ 2) (hx : n ! + 1 = x ^ 2) :
    (x : ℤ) ^ 2 - (fallingProd n beta : ℤ) * (y : ℤ) ^ 2 =
      1 - (fallingProd n beta : ℤ) := by
  have hmul : (fallingProd n beta : ℤ) * ((n - beta) ! : ℤ) = (n ! : ℤ) := by
    exact_mod_cast fallingProd_mul_factorial h
  have hy_z : ((n - beta) ! : ℤ) + 1 = (y : ℤ) ^ 2 := by exact_mod_cast hy
  have hx_z : (n ! : ℤ) + 1 = (x : ℤ) ^ 2 := by exact_mod_cast hx
  calc
    (x : ℤ) ^ 2 - (fallingProd n beta : ℤ) * (y : ℤ) ^ 2
        = ((n ! : ℤ) + 1) - (fallingProd n beta : ℤ) * (((n - beta) ! : ℤ) + 1) := by
          rw [← hx_z, ← hy_z]
    _ = ((fallingProd n beta : ℤ) * ((n - beta) ! : ℤ) + 1) -
          (fallingProd n beta : ℤ) * (((n - beta) ! : ℤ) + 1) := by rw [hmul]
    _ = 1 - (fallingProd n beta : ℤ) := by ring

/-! ### 2. Coprime Multiplicative Splitting & Cramer Conservation Identities -/

/-- Elementary coprime multiplicative splitting: if `Nat.Coprime Y Z` and `M ∣ Y * Z`,
then `M = Nat.gcd M Y * Nat.gcd M Z`. -/
theorem eq_gcd_mul_gcd_of_coprime_of_dvd_mul {M Y Z : ℕ}
    (hcop : Nat.Coprime Y Z) (hdvd : M ∣ Y * Z) :
    M = Nat.gcd M Y * Nat.gcd M Z := by
  by_cases hM : M = 0
  · subst hM
    rcases Nat.mul_eq_zero.mp (Nat.eq_zero_of_zero_dvd hdvd) with hY | hZ
    · simp [hY]
    · simp [hZ]
  · have hM_pos : 0 < M := Nat.pos_of_ne_zero hM
    let g1 : ℕ := Nat.gcd M Y
    let g2 : ℕ := Nat.gcd M Z
    have hg1_pos : 0 < g1 := Nat.gcd_pos_of_pos_left Y hM_pos
    have hcop_g1_g2 : Nat.Coprime g1 g2 :=
      (hcop.coprime_dvd_left (Nat.gcd_dvd_right M Y)).coprime_dvd_right (Nat.gcd_dvd_right M Z)
    have hprod_dvd_M : g1 * g2 ∣ M :=
      hcop_g1_g2.mul_dvd_of_dvd_of_dvd (Nat.gcd_dvd_left M Y) (Nat.gcd_dvd_left M Z)
    have hM_eq : g1 * (M / g1) = M := Nat.mul_div_cancel' (Nat.gcd_dvd_left M Y)
    have hY_eq : g1 * (Y / g1) = Y := Nat.mul_div_cancel' (Nat.gcd_dvd_right M Y)
    have hdvd_scaled : g1 * (M / g1) ∣ g1 * ((Y / g1) * Z) := by
      have hYZ : g1 * ((Y / g1) * Z) = Y * Z := by
        rw [← Nat.mul_assoc, hY_eq]
      rw [hM_eq, hYZ]
      exact hdvd
    have hdiv_dvd : M / g1 ∣ (Y / g1) * Z :=
      (Nat.mul_dvd_mul_iff_left hg1_pos).mp hdvd_scaled
    have hcop_div : Nat.Coprime (M / g1) (Y / g1) :=
      Nat.coprime_div_gcd_div_gcd hg1_pos
    have hdiv_Z : M / g1 ∣ Z := hcop_div.dvd_of_dvd_mul_left hdiv_dvd
    have hdiv_M : M / g1 ∣ M := ⟨g1, by rw [Nat.mul_comm, hM_eq]⟩
    have hdiv_g2 : M / g1 ∣ g2 := Nat.dvd_gcd hdiv_M hdiv_Z
    have hM_dvd_prod : M ∣ g1 * g2 := by
      rw [← hM_eq]
      exact Nat.mul_dvd_mul_left g1 hdiv_g2
    exact Nat.dvd_antisymm hM_dvd_prod hprod_dvd_M

/-- Full coprime 4-way GCD splitting of any Brocard pair `(n - beta, n)` (`4 ≤ n - beta`, `beta ≤ n`). -/
theorem brocard_pair_gcd_splitting {n beta x y : ℕ}
    (hbeta : beta ≤ n) (hm : 4 ≤ n - beta)
    (hy : (n - beta) ! + 1 = y ^ 2) (hx : n ! + 1 = x ^ 2) :
    ∃ (A a d1 d2 u1 u2 v1 v2 : ℕ),
      1 ≤ A ∧ 1 ≤ a ∧ 1 ≤ d1 ∧ 1 ≤ d2 ∧ 1 ≤ u1 ∧ 1 ≤ u2 ∧ 1 ≤ v1 ∧ 1 ≤ v2 ∧
      x = 2 * A + 1 ∧ y = 2 * a + 1 ∧
      d1 * d2 = fallingProd n beta ∧
      Nat.Coprime d1 d2 ∧
      Nat.Coprime u1 u2 ∧ Nat.Coprime u1 v1 ∧ Nat.Coprime u1 v2 ∧
      Nat.Coprime u2 v1 ∧ Nat.Coprime u2 v2 ∧ Nat.Coprime v1 v2 ∧
      A = d1 * u1 * u2 ∧ A + 1 = d2 * v1 * v2 ∧
      a = u1 * v1 ∧ a + 1 = u2 * v2 := by
  have hn4 : 4 ≤ n := by omega
  obtain ⟨A, hA1, hxA, hfacA⟩ := brocard_odd_factorization hn4 hx
  obtain ⟨a, ha1, hya, hfaca⟩ := brocard_odd_factorization hm hy
  let Pi : ℕ := fallingProd n beta
  have hPi_pos : 1 ≤ Pi := fallingProd_pos hbeta
  have hprod_eq : A * (A + 1) = Pi * (a * (a + 1)) := by
    have hmul : Pi * (n - beta) ! = n ! := fallingProd_mul_factorial hbeta
    have h4 : 4 * (A * (A + 1)) = 4 * (Pi * (a * (a + 1))) := by
      calc
        4 * (A * (A + 1)) = 4 * A * (A + 1) := by ring
        _ = n ! := hfacA
        _ = Pi * (n - beta) ! := hmul.symm
        _ = Pi * (4 * a * (a + 1)) := by rw [← hfaca]
        _ = 4 * (Pi * (a * (a + 1))) := by ring
    exact Nat.mul_left_cancel (by decide : 0 < 4) h4
  have hcopA : Nat.Coprime A (A + 1) := by simp
  have hcopa : Nat.Coprime a (a + 1) := by simp
  let d1 : ℕ := Nat.gcd Pi A
  let d2 : ℕ := Nat.gcd Pi (A + 1)
  have hPi_split : Pi = d1 * d2 :=
    eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcopA ⟨a * (a + 1), hprod_eq⟩
  have hd1_pos : 1 ≤ d1 := by
    by_contra h0
    have hd10 : d1 = 0 := by omega
    rw [hd10, Nat.zero_mul] at hPi_split
    omega
  have hd2_pos : 1 ≤ d2 := by
    by_contra h0
    have hd20 : d2 = 0 := by omega
    rw [hd20, Nat.mul_zero] at hPi_split
    omega
  have hd1_A : d1 ∣ A := Nat.gcd_dvd_right Pi A
  have hd2_A1 : d2 ∣ A + 1 := Nat.gcd_dvd_right Pi (A + 1)
  let Q1 : ℕ := A / d1
  let Q2 : ℕ := (A + 1) / d2
  have hA_Q1 : d1 * Q1 = A := Nat.mul_div_cancel' hd1_A
  have hA1_Q2 : d2 * Q2 = A + 1 := Nat.mul_div_cancel' hd2_A1
  have hQ_prod : Q1 * Q2 = a * (a + 1) := by
    have hscaled : (d1 * d2) * (Q1 * Q2) = (d1 * d2) * (a * (a + 1)) := by
      calc
        (d1 * d2) * (Q1 * Q2) = (d1 * Q1) * (d2 * Q2) := by ring
        _ = A * (A + 1) := by rw [hA_Q1, hA1_Q2]
        _ = Pi * (a * (a + 1)) := hprod_eq
        _ = (d1 * d2) * (a * (a + 1)) := by rw [hPi_split]
    exact Nat.mul_left_cancel (Nat.mul_pos hd1_pos hd2_pos) hscaled
  have hQ1_dvd_A : Q1 ∣ A := ⟨d1, by rw [Nat.mul_comm, hA_Q1]⟩
  have hQ2_dvd_A1 : Q2 ∣ A + 1 := ⟨d2, by rw [Nat.mul_comm, hA1_Q2]⟩
  have hcopQ : Nat.Coprime Q1 Q2 :=
    (hcopA.coprime_dvd_left hQ1_dvd_A).coprime_dvd_right hQ2_dvd_A1
  let u1 : ℕ := Nat.gcd Q1 a
  let u2 : ℕ := Nat.gcd Q1 (a + 1)
  let v1 : ℕ := Nat.gcd Q2 a
  let v2 : ℕ := Nat.gcd Q2 (a + 1)
  have hQ1_split : Q1 = u1 * u2 :=
    eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcopa ⟨Q2, hQ_prod.symm⟩
  have hQ2_split : Q2 = v1 * v2 :=
    eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcopa ⟨Q1, by rw [Nat.mul_comm Q2 Q1, hQ_prod]⟩
  have ha_split : a = u1 * v1 := by
    have h := eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcopQ ⟨a + 1, hQ_prod⟩
    simpa [u1, v1, Nat.gcd_comm] using h
  have ha1_split : a + 1 = u2 * v2 := by
    have h := eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcopQ
      ⟨a, by rw [Nat.mul_comm (a + 1) a, hQ_prod]⟩
    simpa [u2, v2, Nat.gcd_comm] using h
  have hu1_pos : 1 ≤ u1 := by
    by_contra h0
    have : u1 = 0 := by omega
    rw [this, Nat.zero_mul] at ha_split
    omega
  have hv1_pos : 1 ≤ v1 := by
    by_contra h0
    have : v1 = 0 := by omega
    rw [this, Nat.mul_zero] at ha_split
    omega
  have hu2_pos : 1 ≤ u2 := by
    by_contra h0
    have : u2 = 0 := by omega
    rw [this, Nat.zero_mul] at ha1_split
    omega
  have hv2_pos : 1 ≤ v2 := by
    by_contra h0
    have : v2 = 0 := by omega
    rw [this, Nat.mul_zero] at ha1_split
    omega
  have hA_full : A = d1 * u1 * u2 := by
    calc
      A = d1 * Q1 := hA_Q1.symm
      _ = d1 * (u1 * u2) := by rw [hQ1_split]
      _ = d1 * u1 * u2 := by ring
  have hA1_full : A + 1 = d2 * v1 * v2 := by
    calc
      A + 1 = d2 * Q2 := hA1_Q2.symm
      _ = d2 * (v1 * v2) := by rw [hQ2_split]
      _ = d2 * v1 * v2 := by ring
  have hcop_d : Nat.Coprime d1 d2 :=
    (hcopA.coprime_dvd_left hd1_A).coprime_dvd_right hd2_A1
  have hcop_u1_u2 : Nat.Coprime u1 u2 :=
    (hcopa.coprime_dvd_left (Nat.gcd_dvd_right Q1 a)).coprime_dvd_right
      (Nat.gcd_dvd_right Q1 (a + 1))
  have hcop_v1_v2 : Nat.Coprime v1 v2 :=
    (hcopa.coprime_dvd_left (Nat.gcd_dvd_right Q2 a)).coprime_dvd_right
      (Nat.gcd_dvd_right Q2 (a + 1))
  have hcop_u1_v1 : Nat.Coprime u1 v1 :=
    (hcopQ.coprime_dvd_left (Nat.gcd_dvd_left Q1 a)).coprime_dvd_right (Nat.gcd_dvd_left Q2 a)
  have hcop_u1_v2 : Nat.Coprime u1 v2 :=
    (hcopQ.coprime_dvd_left (Nat.gcd_dvd_left Q1 a)).coprime_dvd_right
      (Nat.gcd_dvd_left Q2 (a + 1))
  have hcop_u2_v1 : Nat.Coprime u2 v1 :=
    (hcopQ.coprime_dvd_left (Nat.gcd_dvd_left Q1 (a + 1))).coprime_dvd_right
      (Nat.gcd_dvd_left Q2 a)
  have hcop_u2_v2 : Nat.Coprime u2 v2 :=
    (hcopQ.coprime_dvd_left (Nat.gcd_dvd_left Q1 (a + 1))).coprime_dvd_right
      (Nat.gcd_dvd_left Q2 (a + 1))
  exact ⟨A, a, d1, d2, u1, u2, v1, v2,
    hA1, ha1, hd1_pos, hd2_pos, hu1_pos, hu2_pos, hv1_pos, hv2_pos,
    hxA, hya, hPi_split.symm, hcop_d,
    hcop_u1_u2, hcop_u1_v1, hcop_u1_v2, hcop_u2_v1, hcop_u2_v2, hcop_v1_v2,
    hA_full, hA1_full, ha_split, ha1_split⟩

/-- Exact Cramer and divisor-product identities for the coupled quadratic forms
`delta1 = d1 * u2^2 - d2 * v1^2` and `delta2 = d2 * v2^2 - d1 * u1^2`. -/
theorem cramer_delta_identities {d1 d2 u1 u2 v1 v2 : ℤ}
    (h1 : u2 * v2 - u1 * v1 = 1)
    (h2 : d2 * v1 * v2 - d1 * u1 * u2 = 1) :
    (d1 * u2 ^ 2 - d2 * v1 ^ 2) * (d2 * v2 ^ 2 - d1 * u1 ^ 2) = d1 * d2 - 1 ∧
      (d1 * u2 ^ 2 - d2 * v1 ^ 2) * u1 = d2 * v1 - u2 ∧
      (d1 * u2 ^ 2 - d2 * v1 ^ 2) * v2 = d1 * u2 - v1 ∧
      (d2 * v2 ^ 2 - d1 * u1 ^ 2) * u2 = d2 * v2 + u1 ∧
      (d2 * v2 ^ 2 - d1 * u1 ^ 2) * v1 = d1 * u1 + v2 ∧
      d2 * v1 ^ 2 = (d1 * u2 ^ 2 - d2 * v1 ^ 2) * (u1 * v1) + u2 * v1 ∧
      d2 * v2 ^ 2 = (d2 * v2 ^ 2 - d1 * u1 ^ 2) * (u2 * v2) - u1 * v2 := by
  have hc1 : (d1 * u2 ^ 2 - d2 * v1 ^ 2) * u1 = d2 * v1 - u2 := by
    calc
      (d1 * u2 ^ 2 - d2 * v1 ^ 2) * u1
          = d2 * v1 * (u2 * v2 - u1 * v1) - u2 * (d2 * v1 * v2 - d1 * u1 * u2) := by ring
      _ = d2 * v1 * 1 - u2 * 1 := by rw [h1, h2]
      _ = d2 * v1 - u2 := by ring
  have hc2 : (d1 * u2 ^ 2 - d2 * v1 ^ 2) * v2 = d1 * u2 - v1 := by
    calc
      (d1 * u2 ^ 2 - d2 * v1 ^ 2) * v2
          = d1 * u2 * (u2 * v2 - u1 * v1) - v1 * (d2 * v1 * v2 - d1 * u1 * u2) := by ring
      _ = d1 * u2 * 1 - v1 * 1 := by rw [h1, h2]
      _ = d1 * u2 - v1 := by ring
  have hc3 : (d2 * v2 ^ 2 - d1 * u1 ^ 2) * u2 = d2 * v2 + u1 := by
    calc
      (d2 * v2 ^ 2 - d1 * u1 ^ 2) * u2
          = d2 * v2 * (u2 * v2 - u1 * v1) + u1 * (d2 * v1 * v2 - d1 * u1 * u2) := by ring
      _ = d2 * v2 * 1 + u1 * 1 := by rw [h1, h2]
      _ = d2 * v2 + u1 := by ring
  have hc4 : (d2 * v2 ^ 2 - d1 * u1 ^ 2) * v1 = d1 * u1 + v2 := by
    calc
      (d2 * v2 ^ 2 - d1 * u1 ^ 2) * v1
          = d1 * u1 * (u2 * v2 - u1 * v1) + v2 * (d2 * v1 * v2 - d1 * u1 * u2) := by ring
      _ = d1 * u1 * 1 + v2 * 1 := by rw [h1, h2]
      _ = d1 * u1 + v2 := by ring
  refine ⟨?_, hc1, hc2, hc3, hc4, ?_, ?_⟩
  · calc
      (d1 * u2 ^ 2 - d2 * v1 ^ 2) * (d2 * v2 ^ 2 - d1 * u1 ^ 2)
          = d1 * d2 * (u2 * v2 - u1 * v1) ^ 2 - (d2 * v1 * v2 - d1 * u1 * u2) ^ 2 := by ring
      _ = d1 * d2 * 1 ^ 2 - 1 ^ 2 := by rw [h1, h2]
      _ = d1 * d2 - 1 := by ring
  · calc
      d2 * v1 ^ 2 = (d2 * v1 - u2) * v1 + u2 * v1 := by ring
      _ = ((d1 * u2 ^ 2 - d2 * v1 ^ 2) * u1) * v1 + u2 * v1 := by rw [← hc1]
      _ = (d1 * u2 ^ 2 - d2 * v1 ^ 2) * (u1 * v1) + u2 * v1 := by ring
  · calc
      d2 * v2 ^ 2 = (d2 * v2 + u1) * v2 - u1 * v2 := by ring
      _ = ((d2 * v2 ^ 2 - d1 * u1 ^ 2) * u2) * v2 - u1 * v2 := by rw [← hc3]
      _ = (d2 * v2 ^ 2 - d1 * u1 ^ 2) * (u2 * v2) - u1 * v2 := by ring

/-- Positivity, cancellation bounds `u1 * v1 < Pi * v1^2`, `u1 * v1 < Pi * u2^2`,
and Product Conservation `(Pi - 1) * a * (a + 1) < (A + 1)^2`. -/
theorem cramer_delta_pos_and_conservation {d1 d2 u1 u2 v1 v2 : ℤ}
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hPi : 2 ≤ d1 * d2)
    (hu1 : 1 ≤ u1) (hu2 : 1 ≤ u2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (h1 : u2 * v2 - u1 * v1 = 1)
    (h2 : d2 * v1 * v2 - d1 * u1 * u2 = 1) :
    1 ≤ d1 * u2 ^ 2 - d2 * v1 ^ 2 ∧
      1 ≤ d2 * v2 ^ 2 - d1 * u1 ^ 2 ∧
      (d1 * u2 ^ 2 - d2 * v1 ^ 2) * (u1 * v1) < d2 * v1 ^ 2 ∧
      u1 * v1 < (d1 * d2) * v1 ^ 2 ∧
      u1 * v1 < (d1 * d2) * u2 ^ 2 ∧
      (d1 * d2 - 1) * (u1 * v1) * (u2 * v2) < (d2 * v1 * v2) ^ 2 := by
  obtain ⟨hprod, hcu1, hcv2, _, _, hcancel1, _⟩ := cramer_delta_identities h1 h2
  have hdelta1_pos : 1 ≤ d1 * u2 ^ 2 - d2 * v1 ^ 2 := by
    by_contra hle0
    have h1_le : d1 * u2 ^ 2 - d2 * v1 ^ 2 ≤ 0 := by omega
    have hmul1 : (d1 * u2 ^ 2 - d2 * v1 ^ 2) * u1 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1_le (by omega)
    have hmul2 : (d1 * u2 ^ 2 - d2 * v1 ^ 2) * v2 ≤ 0 :=
      mul_nonpos_of_nonpos_of_nonneg h1_le (by omega)
    have hd2v1_le : d2 * v1 ≤ u2 := by linarith
    have hd1u2_le : d1 * u2 ≤ v1 := by linarith
    have hchain : (d1 * d2) * v1 ≤ v1 := by
      calc
        (d1 * d2) * v1 = d1 * (d2 * v1) := by ring
        _ ≤ d1 * u2 := mul_le_mul_of_nonneg_left hd2v1_le (by omega)
        _ ≤ v1 := hd1u2_le
    nlinarith
  have hdelta2_pos : 1 ≤ d2 * v2 ^ 2 - d1 * u1 ^ 2 := by
    by_contra hle0
    have : d2 * v2 ^ 2 - d1 * u1 ^ 2 ≤ 0 := by omega
    have : (d1 * u2 ^ 2 - d2 * v1 ^ 2) * (d2 * v2 ^ 2 - d1 * u1 ^ 2) ≤ 0 :=
      mul_nonpos_of_nonneg_of_nonpos (by omega) this
    linarith
  have hu2v1_pos : 1 ≤ u2 * v1 := one_le_mul_of_one_le_of_one_le hu2 hv1
  have hu1v1_pos : 1 ≤ u1 * v1 := one_le_mul_of_one_le_of_one_le hu1 hv1
  have hu2v2_pos : 1 ≤ u2 * v2 := one_le_mul_of_one_le_of_one_le hu2 hv2
  have hlt_d2v1 : (d1 * u2 ^ 2 - d2 * v1 ^ 2) * (u1 * v1) < d2 * v1 ^ 2 := by
    linarith [hcancel1, hu2v1_pos]
  have ha_le_prod : u1 * v1 ≤ (d1 * u2 ^ 2 - d2 * v1 ^ 2) * (u1 * v1) := by
    simpa [one_mul] using mul_le_mul_of_nonneg_right hdelta1_pos (by omega : 0 ≤ u1 * v1)
  have ha_lt_d2v1 : u1 * v1 < d2 * v1 ^ 2 := lt_of_le_of_lt ha_le_prod hlt_d2v1
  have hd2v1_nonneg : 0 ≤ d2 * v1 ^ 2 := mul_nonneg (by omega) (sq_nonneg v1)
  have hd2_le_Pi : d2 * v1 ^ 2 ≤ (d1 * d2) * v1 ^ 2 := by
    have : 1 * (d2 * v1 ^ 2) ≤ d1 * (d2 * v1 ^ 2) :=
      mul_le_mul_of_nonneg_right hd1 hd2v1_nonneg
    linarith
  have ha_lt_Piv1 : u1 * v1 < (d1 * d2) * v1 ^ 2 := lt_of_lt_of_le ha_lt_d2v1 hd2_le_Pi
  have hd2v1_lt_d1u2 : d2 * v1 ^ 2 < d1 * u2 ^ 2 := by omega
  have ha_lt_d1u2 : u1 * v1 < d1 * u2 ^ 2 := lt_of_lt_of_le ha_lt_d2v1 (le_of_lt hd2v1_lt_d1u2)
  have hd1u2_nonneg : 0 ≤ d1 * u2 ^ 2 := mul_nonneg (by omega) (sq_nonneg u2)
  have hd1_le_Pi : d1 * u2 ^ 2 ≤ (d1 * d2) * u2 ^ 2 := by
    have : 1 * (d1 * u2 ^ 2) ≤ d2 * (d1 * u2 ^ 2) :=
      mul_le_mul_of_nonneg_right hd2 hd1u2_nonneg
    have hcomm : d2 * (d1 * u2 ^ 2) = (d1 * d2) * u2 ^ 2 := by ring
    linarith
  have ha_lt_Piu2 : u1 * v1 < (d1 * d2) * u2 ^ 2 := lt_of_lt_of_le ha_lt_d1u2 hd1_le_Pi
  have hcons : (d1 * d2 - 1) * (u1 * v1) * (u2 * v2) < (d2 * v1 * v2) ^ 2 := by
    have hA1_pos : 1 ≤ d2 * v1 * v2 :=
      one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hd2 hv1) hv2
    have hA_eq : d1 * u1 * u2 = d2 * v1 * v2 - 1 := by linarith
    have hid : (d1 * d2 - 1) * (u1 * v1) * (u2 * v2) =
        (d1 * u1 * u2) * (d2 * v1 * v2) - (u1 * v1) * (u2 * v2) := by ring
    have hsq : (d1 * u1 * u2) * (d2 * v1 * v2) = (d2 * v1 * v2) ^ 2 - d2 * v1 * v2 := by
      rw [hA_eq]; ring
    have hprod_uv : 1 ≤ (u1 * v1) * (u2 * v2) :=
      one_le_mul_of_one_le_of_one_le hu1v1_pos hu2v2_pos
    linarith
  exact ⟨hdelta1_pos, hdelta2_pos, hlt_d2v1, ha_lt_Piv1, ha_lt_Piu2, hcons⟩

/-! ### 3. Principal-Orbit <-> GCD-Splitting Algebraic Equivalence -/

/-- Helper lemma: any integer `d ≥ 1` dividing `2` equals `1` or `2`. -/
theorem int_eq_one_or_two_of_pos_of_dvd_two {d : ℤ} (hpos : 1 ≤ d) (hdvd : d ∣ 2) :
    d = 1 ∨ d = 2 := by
  have hle : d ≤ 2 := Int.le_of_dvd (by decide : (0 : ℤ) < 2) hdvd
  omega

/-- Forward direction (`delta1 = 1`): produces a norm-`+1` unit `(U, V)` of `ℤ[√(d1*d2)]`
with `V = 2 * u2 * v1 ≥ 2`, `x = (d1 * d2) * V - U`, and `y = U - V`. -/
theorem principal_orbit_of_delta1_eq_one {d1 d2 u1 u2 v1 v2 : ℤ}
    (hu2 : 1 ≤ u2) (hv1 : 1 ≤ v1)
    (h1 : u2 * v2 - u1 * v1 = 1)
    (h2 : d2 * v1 * v2 - d1 * u1 * u2 = 1)
    (hdelta1 : d1 * u2 ^ 2 - d2 * v1 ^ 2 = 1) :
    2 ≤ 2 * u2 * v1 ∧
      (d1 * u2 ^ 2 + d2 * v1 ^ 2) ^ 2 - (d1 * d2) * (2 * u2 * v1) ^ 2 = 1 ∧
      2 * (d1 * u1 * u2) + 1 = (d1 * d2) * (2 * u2 * v1) - (d1 * u2 ^ 2 + d2 * v1 ^ 2) ∧
      2 * (u1 * v1) + 1 = (d1 * u2 ^ 2 + d2 * v1 ^ 2) - 2 * u2 * v1 := by
  obtain ⟨_, hcu1, _, _, _, _, _⟩ := cramer_delta_identities h1 h2
  rw [hdelta1, one_mul] at hcu1
  have hu2v1 : 1 ≤ u2 * v1 := one_le_mul_of_one_le_of_one_le hu2 hv1
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · calc
      (d1 * u2 ^ 2 + d2 * v1 ^ 2) ^ 2 - (d1 * d2) * (2 * u2 * v1) ^ 2
          = (d1 * u2 ^ 2 - d2 * v1 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hdelta1]; ring
  · calc
      2 * (d1 * u1 * u2) + 1 = 2 * d1 * (d2 * v1 - u2) * u2 + 1 := by rw [hcu1]; ring
      _ = (d1 * d2) * (2 * u2 * v1) - (d1 * u2 ^ 2 + d2 * v1 ^ 2) -
            (d1 * u2 ^ 2 - d2 * v1 ^ 2 - 1) := by ring
      _ = (d1 * d2) * (2 * u2 * v1) - (d1 * u2 ^ 2 + d2 * v1 ^ 2) := by
            rw [hdelta1]; ring
  · calc
      2 * (u1 * v1) + 1 = 2 * (d2 * v1 - u2) * v1 + 1 := by rw [hcu1]; ring
      _ = (d1 * u2 ^ 2 + d2 * v1 ^ 2) - 2 * u2 * v1 -
            (d1 * u2 ^ 2 - d2 * v1 ^ 2 - 1) := by ring
      _ = (d1 * u2 ^ 2 + d2 * v1 ^ 2) - 2 * u2 * v1 := by rw [hdelta1]; ring

/-- Forward direction (`delta2 = 1`): produces a norm-`+1` unit `(U, V)` of `ℤ[√(d1*d2)]`
with `V = 2 * u1 * v2 ≥ 2`, `x = (d1 * d2) * V + U`, and `y = U + V`. -/
theorem principal_orbit_of_delta2_eq_one {d1 d2 u1 u2 v1 v2 : ℤ}
    (hu1 : 1 ≤ u1) (hv2 : 1 ≤ v2)
    (h1 : u2 * v2 - u1 * v1 = 1)
    (h2 : d2 * v1 * v2 - d1 * u1 * u2 = 1)
    (hdelta2 : d2 * v2 ^ 2 - d1 * u1 ^ 2 = 1) :
    2 ≤ 2 * u1 * v2 ∧
      (d2 * v2 ^ 2 + d1 * u1 ^ 2) ^ 2 - (d1 * d2) * (2 * u1 * v2) ^ 2 = 1 ∧
      2 * (d1 * u1 * u2) + 1 = (d1 * d2) * (2 * u1 * v2) + (d2 * v2 ^ 2 + d1 * u1 ^ 2) ∧
      2 * (u1 * v1) + 1 = (d2 * v2 ^ 2 + d1 * u1 ^ 2) + 2 * u1 * v2 := by
  obtain ⟨_, _, _, hcu2, hcv1, _, _⟩ := cramer_delta_identities h1 h2
  rw [hdelta2, one_mul] at hcu2 hcv1
  have hu1v2 : 1 ≤ u1 * v2 := one_le_mul_of_one_le_of_one_le hu1 hv2
  refine ⟨by linarith, ?_, ?_, ?_⟩
  · calc
      (d2 * v2 ^ 2 + d1 * u1 ^ 2) ^ 2 - (d1 * d2) * (2 * u1 * v2) ^ 2
          = (d2 * v2 ^ 2 - d1 * u1 ^ 2) ^ 2 := by ring
      _ = 1 := by rw [hdelta2]; ring
  · calc
      2 * (d1 * u1 * u2) + 1 = 2 * d1 * u1 * (d2 * v2 + u1) + 1 := by rw [hcu2]; ring
      _ = (d1 * d2) * (2 * u1 * v2) + (d2 * v2 ^ 2 + d1 * u1 ^ 2) -
            (d2 * v2 ^ 2 - d1 * u1 ^ 2 - 1) := by ring
      _ = (d1 * d2) * (2 * u1 * v2) + (d2 * v2 ^ 2 + d1 * u1 ^ 2) := by
            rw [hdelta2]; ring
  · calc
      2 * (u1 * v1) + 1 = 2 * u1 * (d1 * u1 + v2) + 1 := by rw [hcv1]; ring
      _ = (d2 * v2 ^ 2 + d1 * u1 ^ 2) + 2 * u1 * v2 -
            (d2 * v2 ^ 2 - d1 * u1 ^ 2 - 1) := by ring
      _ = (d2 * v2 ^ 2 + d1 * u1 ^ 2) + 2 * u1 * v2 := by rw [hdelta2]; ring

/-- Converse direction (arbitrary parity of `d1 * d2`): whenever `(x, y)` lies on a norm-`+1`
principal Pell orbit `(d1*d2*V ∓ U, U ∓ V)`, `delta1 ∈ {1, 2}` or `delta2 ∈ {1, 2}`. -/
theorem delta_dvd_two_of_principal_orbit {d1 d2 u1 u2 v1 v2 U V : ℤ}
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hPi : 2 ≤ d1 * d2)
    (hu1 : 1 ≤ u1) (hu2 : 1 ≤ u2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (h1 : u2 * v2 - u1 * v1 = 1)
    (h2 : d2 * v1 * v2 - d1 * u1 * u2 = 1)
    (horbit : (2 * (d1 * u1 * u2) + 1 = (d1 * d2) * V - U ∧ 2 * (u1 * v1) + 1 = U - V) ∨
              (2 * (d1 * u1 * u2) + 1 = (d1 * d2) * V + U ∧ 2 * (u1 * v1) + 1 = U + V)) :
    ((d1 * u2 ^ 2 - d2 * v1 ^ 2 = 1) ∨ (d1 * u2 ^ 2 - d2 * v1 ^ 2 = 2)) ∨
      ((d2 * v2 ^ 2 - d1 * u1 ^ 2 = 1) ∨ (d2 * v2 ^ 2 - d1 * u1 ^ 2 = 2)) := by
  obtain ⟨_, hcu1, hcv2, hcu2, hcv1, _, _⟩ := cramer_delta_identities h1 h2
  obtain ⟨hd1_pos, hd2_pos, _, _, _, _⟩ :=
    cramer_delta_pos_and_conservation hd1 hd2 hPi hu1 hu2 hv1 hv2 h1 h2
  have hPi_ne_1 : d1 * d2 - 1 ≠ 0 := by omega
  rcases horbit with ⟨hx, hy⟩ | ⟨hx, hy⟩
  · left
    set delta1 : ℤ := d1 * u2 ^ 2 - d2 * v1 ^ 2
    have hV_eq : (d1 * d2 - 1) * V = 2 * u1 * (d1 * u2 + v1) + 2 := by
      calc
        (d1 * d2 - 1) * V = ((d1 * d2) * V - U) + (U - V) := by ring
        _ = (2 * (d1 * u1 * u2) + 1) + (2 * (u1 * v1) + 1) := by rw [← hx, ← hy]
        _ = 2 * u1 * (d1 * u2 + v1) + 2 := by ring
    have hV0 : (d1 * d2 - 1) * (2 * u2 * v1) =
        (d1 * d2 - 1) * (delta1 * V) := by
      calc
        (d1 * d2 - 1) * (2 * u2 * v1)
            = 2 * d1 * u2 * (d2 * v1 - u2) + 2 * (d1 * u2 ^ 2 - d2 * v1 ^ 2) +
              2 * v1 * (d2 * v1 - u2) := by ring
        _ = 2 * d1 * u2 * (delta1 * u1) + 2 * delta1 + 2 * v1 * (delta1 * u1) := by
              rw [← hcu1]
        _ = delta1 * (2 * u1 * (d1 * u2 + v1) + 2) := by ring
        _ = delta1 * ((d1 * d2 - 1) * V) := by rw [← hV_eq]
        _ = (d1 * d2 - 1) * (delta1 * V) := by ring
    have hV_scale : 2 * u2 * v1 = delta1 * V := mul_left_cancel₀ hPi_ne_1 hV0
    have hu2_sub : d2 * v1 - delta1 * u1 = u2 := by linarith [hcu1]
    have hv1_sub : d1 * u2 - delta1 * v2 = v1 := by linarith [hcv2]
    have hbez1 : v1 * (d2 * v2 - u1) - delta1 * (u1 * v2) = 1 := by
      calc
        v1 * (d2 * v2 - u1) - delta1 * (u1 * v2)
            = (d2 * v1 - delta1 * u1) * v2 - u1 * v1 := by ring
        _ = u2 * v2 - u1 * v1 := by rw [hu2_sub]
        _ = 1 := h1
    have hbez2 : u2 * (v2 - d1 * u1) + delta1 * (u1 * v2) = 1 := by
      calc
        u2 * (v2 - d1 * u1) + delta1 * (u1 * v2)
            = u2 * v2 - u1 * (d1 * u2 - delta1 * v2) := by ring
        _ = u2 * v2 - u1 * v1 := by rw [hv1_sub]
        _ = 1 := h1
    have hdvd2 : delta1 ∣ 2 := by
      refine ⟨V * (v2 - d1 * u1) * (d2 * v2 - u1) +
        2 * (u1 * v2) * (v1 * (d2 * v2 - u1) - u2 * (v2 - d1 * u1) - delta1 * (u1 * v2)), ?_⟩
      calc
        2 = 2 * ((u2 * (v2 - d1 * u1) + delta1 * (u1 * v2)) *
              (v1 * (d2 * v2 - u1) - delta1 * (u1 * v2))) := by
              rw [hbez1, hbez2]; ring
        _ = (2 * u2 * v1) * ((v2 - d1 * u1) * (d2 * v2 - u1)) +
              delta1 * (2 * (u1 * v2) *
                (v1 * (d2 * v2 - u1) - u2 * (v2 - d1 * u1) - delta1 * (u1 * v2))) := by ring
        _ = delta1 * (V * (v2 - d1 * u1) * (d2 * v2 - u1) +
              2 * (u1 * v2) *
                (v1 * (d2 * v2 - u1) - u2 * (v2 - d1 * u1) - delta1 * (u1 * v2))) := by
              rw [hV_scale]; ring
    exact int_eq_one_or_two_of_pos_of_dvd_two hd1_pos hdvd2
  · right
    set delta2 : ℤ := d2 * v2 ^ 2 - d1 * u1 ^ 2
    have hV_eq : (d1 * d2 - 1) * V = 2 * v2 * (d2 * v1 - u2) := by
      calc
        (d1 * d2 - 1) * V = ((d1 * d2) * V + U) - (U + V) := by ring
        _ = (2 * (d1 * u1 * u2) + 1) - (2 * (u1 * v1) + 1) := by rw [← hx, ← hy]
        _ = 2 * (d2 * v1 * v2 - (d2 * v1 * v2 - d1 * u1 * u2)) - 2 * (u1 * v1) := by ring
        _ = 2 * (d2 * v1 * v2 - 1) - 2 * (u1 * v1) := by rw [h2]
        _ = 2 * d2 * v1 * v2 - 2 * ((u2 * v2 - u1 * v1) + u1 * v1) := by rw [h1]; ring
        _ = 2 * v2 * (d2 * v1 - u2) := by ring
    have hV0 : (d1 * d2 - 1) * (2 * u1 * v2) =
        (d1 * d2 - 1) * (delta2 * V) := by
      calc
        (d1 * d2 - 1) * (2 * u1 * v2)
            = 2 * d2 * v2 * (d1 * u1 + v2) - 2 * (d2 * v2 ^ 2 - d1 * u1 ^ 2) -
              2 * u1 * (d1 * u1 + v2) := by ring
        _ = 2 * d2 * v2 * (delta2 * v1) - 2 * delta2 - 2 * u1 * (delta2 * v1) := by
              rw [← hcv1]
        _ = delta2 * (2 * d2 * v1 * v2 - 2 * ((u2 * v2 - u1 * v1) + u1 * v1)) := by
              rw [h1]; ring
        _ = delta2 * (2 * v2 * (d2 * v1 - u2)) := by ring
        _ = delta2 * ((d1 * d2 - 1) * V) := by rw [← hV_eq]
        _ = (d1 * d2 - 1) * (delta2 * V) := by ring
    have hV_scale : 2 * u1 * v2 = delta2 * V := mul_left_cancel₀ hPi_ne_1 hV0
    have hu1_sub : delta2 * u2 - d2 * v2 = u1 := by linarith [hcu2]
    have hv2_sub : delta2 * v1 - d1 * u1 = v2 := by linarith [hcv1]
    have hbez1 : v2 * (u2 + d2 * v1) - delta2 * (u2 * v1) = 1 := by
      calc
        v2 * (u2 + d2 * v1) - delta2 * (u2 * v1)
            = u2 * v2 - (delta2 * u2 - d2 * v2) * v1 := by ring
        _ = u2 * v2 - u1 * v1 := by rw [hu1_sub]
        _ = 1 := h1
    have hbez2 : u1 * (-d1 * u2 - v1) + delta2 * (u2 * v1) = 1 := by
      calc
        u1 * (-d1 * u2 - v1) + delta2 * (u2 * v1)
            = u2 * (delta2 * v1 - d1 * u1) - u1 * v1 := by ring
        _ = u2 * v2 - u1 * v1 := by rw [hv2_sub]
        _ = 1 := h1
    have hdvd2 : delta2 ∣ 2 := by
      refine ⟨V * (-d1 * u2 - v1) * (u2 + d2 * v1) +
        2 * (u2 * v1) * (v2 * (u2 + d2 * v1) - u1 * (-d1 * u2 - v1) - delta2 * (u2 * v1)), ?_⟩
      calc
        2 = 2 * ((u1 * (-d1 * u2 - v1) + delta2 * (u2 * v1)) *
              (v2 * (u2 + d2 * v1) - delta2 * (u2 * v1))) := by
              rw [hbez1, hbez2]; ring
        _ = (2 * u1 * v2) * ((-d1 * u2 - v1) * (u2 + d2 * v1)) +
              delta2 * (2 * (u2 * v1) *
                (v2 * (u2 + d2 * v1) - u1 * (-d1 * u2 - v1) - delta2 * (u2 * v1))) := by ring
        _ = delta2 * (V * (-d1 * u2 - v1) * (u2 + d2 * v1) +
              2 * (u2 * v1) *
                (v2 * (u2 + d2 * v1) - u1 * (-d1 * u2 - v1) - delta2 * (u2 * v1))) := by
              rw [hV_scale]; ring
    exact int_eq_one_or_two_of_pos_of_dvd_two hd2_pos hdvd2

/-- **Principal-Orbit <-> GCD-Splitting Equivalence Theorem** (for even `d1 * d2`, covering all
`beta ≥ 2` and even `n` at `beta = 1`): `(x, y)` lies on the principal norm-`+1` Pell orbit of
`(1, 1)` if and only if `delta1 = 1 ∨ delta2 = 1`. -/
theorem principal_orbit_iff_delta_min_eq_one_of_even {d1 d2 u1 u2 v1 v2 : ℤ}
    (hd1 : 1 ≤ d1) (hd2 : 1 ≤ d2) (hPi_even : 2 ∣ d1 * d2)
    (hu1 : 1 ≤ u1) (hu2 : 1 ≤ u2) (hv1 : 1 ≤ v1) (hv2 : 1 ≤ v2)
    (h1 : u2 * v2 - u1 * v1 = 1)
    (h2 : d2 * v1 * v2 - d1 * u1 * u2 = 1) :
    (∃ U V : ℤ, 1 ≤ V ∧ U ^ 2 - (d1 * d2) * V ^ 2 = 1 ∧
      ((2 * (d1 * u1 * u2) + 1 = (d1 * d2) * V - U ∧ 2 * (u1 * v1) + 1 = U - V) ∨
       (2 * (d1 * u1 * u2) + 1 = (d1 * d2) * V + U ∧ 2 * (u1 * v1) + 1 = U + V))) ↔
      (d1 * u2 ^ 2 - d2 * v1 ^ 2 = 1 ∨ d2 * v2 ^ 2 - d1 * u1 ^ 2 = 1) := by
  have hPi_pos : 1 ≤ d1 * d2 := one_le_mul_of_one_le_of_one_le hd1 hd2
  have hPi_ge2 : 2 ≤ d1 * d2 := by
    rcases hPi_even with ⟨k, hk⟩
    omega
  constructor
  · rintro ⟨U, V, _, _, horbit⟩
    obtain ⟨hprod, _, _, _, _, _, _⟩ := cramer_delta_identities h1 h2
    rcases hPi_even with ⟨m, hm⟩
    rcases delta_dvd_two_of_principal_orbit hd1 hd2 hPi_ge2 hu1 hu2 hv1 hv2 h1 h2 horbit with
      (h11 | h12) | (h21 | h22)
    · exact Or.inl h11
    · exfalso
      rw [h12, hm] at hprod
      omega
    · exact Or.inr h21
    · exfalso
      rw [h22, hm] at hprod
      omega
  · rintro (hd1_one | hd2_one)
    · obtain ⟨hV2, hunit, hx, hy⟩ := principal_orbit_of_delta1_eq_one hu2 hv1 h1 h2 hd1_one
      exact ⟨d1 * u2 ^ 2 + d2 * v1 ^ 2, 2 * u2 * v1, by omega, hunit, Or.inl ⟨hx, hy⟩⟩
    · obtain ⟨hV2, hunit, hx, hy⟩ := principal_orbit_of_delta2_eq_one hu1 hv2 h1 h2 hd2_one
      exact ⟨d2 * v2 ^ 2 + d1 * u1 ^ 2, 2 * u1 * v2, by omega, hunit, Or.inr ⟨hx, hy⟩⟩

/-! ### 4. Unconditional Wide-Gap (`n ≤ 2 * beta`) Prime-`(Π_β(n) - 1)` Exclusion Theorem -/

/-- Central falling-product domination `9 * (m! + 1) < 4 * fallingProd (2 * m) m` for `4 ≤ m`. -/
theorem nine_factorial_lt_four_fallingProd_double {m : ℕ} (hm : 4 ≤ m) :
    9 * (m ! + 1) < 4 * fallingProd (2 * m) m := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  induction k with
  | zero =>
    decide
  | succ k ih =>
    have ih' : 9 * ((k + 4) ! + 1) < 4 * fallingProd (2 * (k + 4)) (k + 4) :=
      ih (by omega)
    set M := k + 4
    have hleft_id :
        fallingProd (2 * (M + 1)) (M + 1) * (M + 1) ! =
          (2 * (2 * M + 1) * fallingProd (2 * M) M) * (M + 1) ! := by
      have h1 : fallingProd (2 * (M + 1)) (M + 1) * (M + 1) ! = (2 * M + 2) ! := by
        have hsub : 2 * (M + 1) - (M + 1) = M + 1 := by omega
        have h := fallingProd_mul_factorial (n := 2 * (M + 1)) (beta := M + 1) (by omega)
        rw [hsub] at h
        simpa [Nat.mul_add] using h
      have h2 : fallingProd (2 * M) M * M ! = (2 * M) ! := by
        have hsub : 2 * M - M = M := by omega
        have h := fallingProd_mul_factorial (n := 2 * M) (beta := M) (by omega)
        rw [hsub] at h
        exact h
      rw [h1]
      calc
        (2 * M + 2) ! = (2 * M + 2) * ((2 * M + 1) * (2 * M) !) := by
          simp [Nat.factorial_succ, Nat.add_assoc]
        _ = (2 * M + 2) * ((2 * M + 1) * (fallingProd (2 * M) M * M !)) := by rw [← h2]
        _ = (2 * (2 * M + 1) * fallingProd (2 * M) M) * ((M + 1) * M !) := by ring
        _ = (2 * (2 * M + 1) * fallingProd (2 * M) M) * (M + 1) ! := by
          rw [← Nat.factorial_succ]
    have hstep_pi :
        fallingProd (2 * (M + 1)) (M + 1) = 2 * (2 * M + 1) * fallingProd (2 * M) M :=
      Nat.mul_right_cancel (Nat.factorial_pos (M + 1)) hleft_id
    have hrhs_le : (M + 1) ! + 1 ≤ (M + 1) * (M ! + 1) := by
      rw [Nat.factorial_succ]
      nlinarith
    rw [hstep_pi]
    calc
      9 * ((M + 1) ! + 1) ≤ 9 * ((M + 1) * (M ! + 1)) := Nat.mul_le_mul_left 9 hrhs_le
      _ = (M + 1) * (9 * (M ! + 1)) := by ring
      _ < (M + 1) * (4 * fallingProd (2 * M) M) :=
          Nat.mul_lt_mul_of_pos_left ih' (by omega)
      _ ≤ 2 * (2 * M + 1) * (4 * fallingProd (2 * M) M) :=
          Nat.mul_le_mul_right _ (by omega)
      _ = 4 * (2 * (2 * M + 1) * fallingProd (2 * M) M) := by ring

/-- Monotonicity of `fallingProd` in `n` for fixed `m = n - beta`: if `4 ≤ n - beta` and
`n ≤ 2 * beta`, then `9 * ((n - beta)! + 1) < 4 * fallingProd n beta`. -/
theorem wide_gap_nine_factorial_lt_four_fallingProd {n beta : ℕ}
    (hbeta : beta ≤ n) (hm : 4 ≤ n - beta) (hwide : n ≤ 2 * beta) :
    9 * ((n - beta) ! + 1) < 4 * fallingProd n beta := by
  set m := n - beta
  have h2m_le_n : 2 * m ≤ n := by omega
  have hfac_le : (2 * m) ! ≤ n ! := Nat.factorial_le h2m_le_n
  have h1 : fallingProd (2 * m) m * m ! = (2 * m) ! := by
    have hsub : 2 * m - m = m := by omega
    have h := fallingProd_mul_factorial (n := 2 * m) (beta := m) (by omega)
    rw [hsub] at h
    exact h
  have h2 : fallingProd n beta * m ! = n ! := fallingProd_mul_factorial hbeta
  have hpi_le : fallingProd (2 * m) m ≤ fallingProd n beta := by
    have hmul_le : fallingProd (2 * m) m * m ! ≤ fallingProd n beta * m ! := by
      rw [h1, h2]
      exact hfac_le
    exact Nat.le_of_mul_le_mul_right hmul_le (Nat.factorial_pos m)
  exact lt_of_lt_of_le (nine_factorial_lt_four_fallingProd_double hm)
    (Nat.mul_le_mul_left 4 hpi_le)

/-- Elementary `ℤ` inequality helper: any norm-`+1` Pell unit `(U, V)` of `ℤ[√Pi]` with
`9 ≤ Pi`, `0 ≤ U`, `2 ≤ V`, and `y = U - V ∨ y = U + V` (`0 ≤ y`) contradicts `9 * y^2 < 4 * Pi`. -/
theorem pell_unit_orbit_contradicts_wide_gap {Pi U V y : ℤ}
    (hPi : 9 ≤ Pi) (hU : 0 ≤ U) (hV : 2 ≤ V) (hy : 0 ≤ y)
    (hunit : U ^ 2 - Pi * V ^ 2 = 1)
    (hdom : 9 * y ^ 2 < 4 * Pi)
    (horb : y = U - V ∨ y = U + V) : False := by
  have hV2_ge4 : 4 ≤ V ^ 2 := by
    calc
      (4 : ℤ) = 2 * 2 := by norm_num
      _ ≤ V * V := mul_le_mul hV hV (by norm_num) (by omega)
      _ = V ^ 2 := by ring
  have hPiV2 : 4 * Pi ≤ Pi * V ^ 2 := by
    calc
      4 * Pi = Pi * 4 := by ring
      _ ≤ Pi * V ^ 2 := mul_le_mul_of_nonneg_left hV2_ge4 (by omega)
  rcases horb with hy_sub | hy_add
  · have h9V2_lt_U2 : (3 * V) ^ 2 < U ^ 2 := by
      have h1 : (3 * V) ^ 2 = 9 * V ^ 2 := by ring
      have h2 : 9 * V ^ 2 ≤ Pi * V ^ 2 := mul_le_mul_of_nonneg_right hPi (sq_nonneg V)
      linarith [hunit, h1, h2]
    have h3V_lt_U : 3 * V < U := by
      by_contra hnot
      have hle : U ≤ 3 * V := le_of_not_gt hnot
      have hsq_le : U ^ 2 ≤ (3 * V) ^ 2 := by
        calc
          U ^ 2 = U * U := by ring
          _ ≤ (3 * V) * (3 * V) := mul_le_mul hle hle (by omega) (by omega)
          _ = (3 * V) ^ 2 := by ring
      linarith
    have h2U_lt_3y : 2 * U < 3 * y := by linarith [hy_sub, h3V_lt_U]
    have h4U2_le_9y2 : 4 * U ^ 2 ≤ 9 * y ^ 2 := by
      have hle : 2 * U ≤ 3 * y := le_of_lt h2U_lt_3y
      calc
        4 * U ^ 2 = (2 * U) * (2 * U) := by ring
        _ ≤ (3 * y) * (3 * y) := mul_le_mul hle hle (by omega) (by omega)
        _ = 9 * y ^ 2 := by ring
    linarith [hunit, hPiV2, h4U2_le_9y2, hdom]
  · have hU_lt_y : U < y := by linarith [hy_add, hV]
    have hU2_le_y2 : U ^ 2 ≤ y ^ 2 := by
      have hle : U ≤ y := le_of_lt hU_lt_y
      calc
        U ^ 2 = U * U := by ring
        _ ≤ y * y := mul_le_mul hle hle (by omega) (by omega)
        _ = y ^ 2 := by ring
    have hy2_nonneg : 0 ≤ y ^ 2 := sq_nonneg y
    linarith [hunit, hPiV2, hU2_le_y2, hy2_nonneg, hdom]

/-- **Unconditional Wide-Gap Principal-Orbit Exclusion Theorem**:
For any Brocard pair `(n - beta, n)` with `4 ≤ n - beta`, `beta ≤ n`, and `n ≤ 2 * beta`,
the induced Cramer divisors `delta1, delta2` satisfy `2 ≤ delta1` and `2 ≤ delta2`
(the entire principal Pell orbit `min(delta1, delta2) = 1` is unconditionally empty). -/
theorem wide_gap_brocard_pair_min_delta_gt_one {n beta x y : ℕ}
    (hbeta : beta ≤ n) (hm : 4 ≤ n - beta) (hwide : n ≤ 2 * beta)
    (hy : (n - beta) ! + 1 = y ^ 2) (_hx : n ! + 1 = x ^ 2) :
    ∀ (A a d1 d2 u1 u2 v1 v2 : ℕ),
      1 ≤ d1 → 1 ≤ d2 → 1 ≤ u1 → 1 ≤ u2 → 1 ≤ v1 → 1 ≤ v2 →
      y = 2 * a + 1 → d1 * d2 = fallingProd n beta →
      A = d1 * u1 * u2 → A + 1 = d2 * v1 * v2 →
      a = u1 * v1 → a + 1 = u2 * v2 →
      2 ≤ (d1 : ℤ) * (u2 : ℤ) ^ 2 - (d2 : ℤ) * (v1 : ℤ) ^ 2 ∧
        2 ≤ (d2 : ℤ) * (v2 : ℤ) ^ 2 - (d1 : ℤ) * (u1 : ℤ) ^ 2 := by
  intro A a d1 d2 u1 u2 v1 v2 hd1 hd2 hu1 hu2 hv1 hv2 hya hPi_eq hA hA1 ha ha1
  have hdom : 9 * (y ^ 2) < 4 * fallingProd n beta := by
    rw [← hy]
    exact wide_gap_nine_factorial_lt_four_fallingProd hbeta hm hwide
  have hPi_ge9 : (9 : ℤ) ≤ (d1 : ℤ) * (d2 : ℤ) := by
    have h4 : 4 ≤ beta := by omega
    have h24 : 24 ≤ fallingProd n beta := by
      have hfac24 : 24 ≤ beta ! := by
        calc
          24 = 4 ! := by decide
          _ ≤ beta ! := Nat.factorial_le h4
      exact le_trans hfac24 (Nat.le_of_dvd (fallingProd_pos hbeta) (factorial_dvd_fallingProd hbeta))
    have : 9 ≤ d1 * d2 := by omega
    exact_mod_cast this
  have h1 : (u2 : ℤ) * (v2 : ℤ) - (u1 : ℤ) * (v1 : ℤ) = 1 := by
    have ha_z : (a : ℤ) = (u1 : ℤ) * (v1 : ℤ) := by exact_mod_cast ha
    have ha1_z : ((a + 1 : ℕ) : ℤ) = (u2 : ℤ) * (v2 : ℤ) := by exact_mod_cast ha1
    push_cast at ha1_z
    linarith
  have h2 : (d2 : ℤ) * (v1 : ℤ) * (v2 : ℤ) - (d1 : ℤ) * (u1 : ℤ) * (u2 : ℤ) = 1 := by
    have hA_z : (A : ℤ) = (d1 : ℤ) * (u1 : ℤ) * (u2 : ℤ) := by exact_mod_cast hA
    have hA1_z : ((A + 1 : ℕ) : ℤ) = (d2 : ℤ) * (v1 : ℤ) * (v2 : ℤ) := by exact_mod_cast hA1
    push_cast at hA1_z
    linarith
  obtain ⟨hd1_pos, hd2_pos, _, _, _, _⟩ :=
    cramer_delta_pos_and_conservation
      (by exact_mod_cast hd1) (by exact_mod_cast hd2) (by linarith)
      (by exact_mod_cast hu1) (by exact_mod_cast hu2)
      (by exact_mod_cast hv1) (by exact_mod_cast hv2) h1 h2
  have hy_z : (y : ℤ) = 2 * ((u1 : ℤ) * (v1 : ℤ)) + 1 := by
    have : (y : ℤ) = 2 * (a : ℤ) + 1 := by exact_mod_cast hya
    have ha_z : (a : ℤ) = (u1 : ℤ) * (v1 : ℤ) := by exact_mod_cast ha
    linarith
  have hdom_z : 9 * (y : ℤ) ^ 2 < 4 * ((d1 : ℤ) * (d2 : ℤ)) := by
    rw [← hPi_eq] at hdom
    exact_mod_cast hdom
  have hy0 : (0 : ℤ) ≤ y := Nat.cast_nonneg y
  constructor
  · by_contra hlt2
    have heq1 : (d1 : ℤ) * (u2 : ℤ) ^ 2 - (d2 : ℤ) * (v1 : ℤ) ^ 2 = 1 := by omega
    obtain ⟨hV2, hunit, _, hy_orb⟩ :=
      principal_orbit_of_delta1_eq_one (by exact_mod_cast hu2) (by exact_mod_cast hv1) h1 h2 heq1
    have hU0 : (0 : ℤ) ≤ (d1 : ℤ) * (u2 : ℤ) ^ 2 + (d2 : ℤ) * (v1 : ℤ) ^ 2 :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg d1) (sq_nonneg _))
        (mul_nonneg (Nat.cast_nonneg d2) (sq_nonneg _))
    exact pell_unit_orbit_contradicts_wide_gap hPi_ge9 hU0 hV2 hy0 hunit hdom_z
      (Or.inl (hy_z.trans hy_orb))
  · by_contra hlt2
    have heq1 : (d2 : ℤ) * (v2 : ℤ) ^ 2 - (d1 : ℤ) * (u1 : ℤ) ^ 2 = 1 := by omega
    obtain ⟨hV2, hunit, _, hy_orb⟩ :=
      principal_orbit_of_delta2_eq_one (by exact_mod_cast hu1) (by exact_mod_cast hv2) h1 h2 heq1
    have hU0 : (0 : ℤ) ≤ (d2 : ℤ) * (v2 : ℤ) ^ 2 + (d1 : ℤ) * (u1 : ℤ) ^ 2 :=
      add_nonneg (mul_nonneg (Nat.cast_nonneg d2) (sq_nonneg _))
        (mul_nonneg (Nat.cast_nonneg d1) (sq_nonneg _))
    exact pell_unit_orbit_contradicts_wide_gap hPi_ge9 hU0 hV2 hy0 hunit hdom_z
      (Or.inr (hy_z.trans hy_orb))

/-- **Unconditional Wide-Gap Prime-`(Π_β(n) - 1)` Pair Exclusion Theorem**:
For every `n` and `beta` with `beta ≤ n`, `4 ≤ n - beta`, and `n ≤ 2 * beta`
(equivalently `⌈n / 2⌉ ≤ beta ≤ n - 4`), if `fallingProd n beta - 1` is a prime number,
then `(n - beta)` and `n` CANNOT both solve Brocard's equation! -/
theorem wide_gap_brocard_pair_prime_pim1_impossible {n beta x y : ℕ}
    (hbeta : beta ≤ n) (hm : 4 ≤ n - beta) (hwide : n ≤ 2 * beta)
    (hprime : Nat.Prime (fallingProd n beta - 1))
    (hy : (n - beta) ! + 1 = y ^ 2) (hx : n ! + 1 = x ^ 2) : False := by
  obtain ⟨A, a, d1, d2, u1, u2, v1, v2,
    _, _, hd1, hd2, hu1, hu2, hv1, hv2,
    _, hya, hPi_eq, _, _, _, _, _, _, _,
    hA, hA1, ha, ha1⟩ := brocard_pair_gcd_splitting hbeta hm hy hx
  obtain ⟨hge2_1, hge2_2⟩ :=
    wide_gap_brocard_pair_min_delta_gt_one hbeta hm hwide hy hx
      A a d1 d2 u1 u2 v1 v2 hd1 hd2 hu1 hu2 hv1 hv2 hya hPi_eq hA hA1 ha ha1
  have h1 : (u2 : ℤ) * (v2 : ℤ) - (u1 : ℤ) * (v1 : ℤ) = 1 := by
    have ha_z : (a : ℤ) = (u1 : ℤ) * (v1 : ℤ) := by exact_mod_cast ha
    have ha1_z : ((a + 1 : ℕ) : ℤ) = (u2 : ℤ) * (v2 : ℤ) := by exact_mod_cast ha1
    push_cast at ha1_z
    linarith
  have h2 : (d2 : ℤ) * (v1 : ℤ) * (v2 : ℤ) - (d1 : ℤ) * (u1 : ℤ) * (u2 : ℤ) = 1 := by
    have hA_z : (A : ℤ) = (d1 : ℤ) * (u1 : ℤ) * (u2 : ℤ) := by exact_mod_cast hA
    have hA1_z : ((A + 1 : ℕ) : ℤ) = (d2 : ℤ) * (v1 : ℤ) * (v2 : ℤ) := by exact_mod_cast hA1
    push_cast at hA1_z
    linarith
  obtain ⟨hprod, _, _, _, _, _, _⟩ := cramer_delta_identities h1 h2
  set delta1_z : ℤ := (d1 : ℤ) * (u2 : ℤ) ^ 2 - (d2 : ℤ) * (v1 : ℤ) ^ 2
  set delta2_z : ℤ := (d2 : ℤ) * (v2 : ℤ) ^ 2 - (d1 : ℤ) * (u1 : ℤ) ^ 2
  let delta1_n : ℕ := delta1_z.toNat
  let delta2_n : ℕ := delta2_z.toNat
  have hd1n_ge2 : 2 ≤ delta1_n := by
    dsimp [delta1_n]; omega
  have hd2n_ge2 : 2 ≤ delta2_n := by
    dsimp [delta2_n]; omega
  have hPi_pos : 1 ≤ fallingProd n beta := fallingProd_pos hbeta
  have hprod_nat : delta1_n * delta2_n = fallingProd n beta - 1 := by
    have hz1 : (delta1_n : ℤ) = delta1_z := Int.toNat_of_nonneg (by omega)
    have hz2 : (delta2_n : ℤ) = delta2_z := Int.toNat_of_nonneg (by omega)
    have hpi_z : ((fallingProd n beta - 1 : ℕ) : ℤ) = (d1 : ℤ) * (d2 : ℤ) - 1 := by
      rw [Nat.cast_sub hPi_pos, ← hPi_eq]
      push_cast
      rfl
    have heq_z : ((delta1_n * delta2_n : ℕ) : ℤ) = ((fallingProd n beta - 1 : ℕ) : ℤ) := by
      push_cast
      rw [hz1, hz2, hprod, ← hpi_z]
    exact_mod_cast heq_z
  have hdvd : delta1_n ∣ fallingProd n beta - 1 := ⟨delta2_n, hprod_nat.symm⟩
  rcases hprime.eq_one_or_self_of_dvd delta1_n hdvd with h_one | h_self
  · omega
  · rw [h_self] at hprod_nat
    have hpos_p : 0 < fallingProd n beta - 1 := hprime.pos
    have : delta2_n = 1 := by
      have hmul1 : (fallingProd n beta - 1) * delta2_n = (fallingProd n beta - 1) * 1 := by
        simpa using hprod_nat
      exact Nat.mul_left_cancel hpos_p hmul1
    omega

/-! ### 5. Triple-Solution Equatorial `C_6` (`1/3`) & `s`-Tuple Hypercube Max-Cut (`> 1/4`) Barriers -/

/-- **Equatorial 6-Cycle Third-Set Bound (`s = 3` Close Brocard Solutions)**:
For any 8 non-negative prime-set complexity weights `L000 .. L111 : ℝ`, at least one of the
six active pairwise Yu bounding-set sums on the equatorial hexagon
`100 - 101 - 001 - 011 - 010 - 110 - 100` is at most `(1 / 3 : ℝ)` of total complexity. -/
theorem equatorial_six_cycle_third_bound
    (L000 L001 L010 L011 L100 L101 L110 L111 : ℝ)
    (h000 : 0 ≤ L000) (h111 : 0 ≤ L111) :
    let L_tot := L000 + L001 + L010 + L011 + L100 + L101 + L110 + L111
    (L100 + L101 ≤ (1 / 3 : ℝ) * L_tot) ∨
      (L101 + L001 ≤ (1 / 3 : ℝ) * L_tot) ∨
      (L001 + L011 ≤ (1 / 3 : ℝ) * L_tot) ∨
      (L011 + L010 ≤ (1 / 3 : ℝ) * L_tot) ∨
      (L010 + L110 ≤ (1 / 3 : ℝ) * L_tot) ∨
      (L110 + L100 ≤ (1 / 3 : ℝ) * L_tot) := by
  set L_tot := L000 + L001 + L010 + L011 + L100 + L101 + L110 + L111
  by_contra h_all
  have e1 : L100 + L101 > (1 / 3 : ℝ) * L_tot :=
    lt_of_not_ge fun h => h_all (Or.inl h)
  have e2 : L101 + L001 > (1 / 3 : ℝ) * L_tot :=
    lt_of_not_ge fun h => h_all (Or.inr (Or.inl h))
  have e3 : L001 + L011 > (1 / 3 : ℝ) * L_tot :=
    lt_of_not_ge fun h => h_all (Or.inr (Or.inr (Or.inl h)))
  have e4 : L011 + L010 > (1 / 3 : ℝ) * L_tot :=
    lt_of_not_ge fun h => h_all (Or.inr (Or.inr (Or.inr (Or.inl h))))
  have e5 : L010 + L110 > (1 / 3 : ℝ) * L_tot :=
    lt_of_not_ge fun h => h_all (Or.inr (Or.inr (Or.inr (Or.inr (Or.inl h)))))
  have e6 : L110 + L100 > (1 / 3 : ℝ) * L_tot :=
    lt_of_not_ge fun h => h_all (Or.inr (Or.inr (Or.inr (Or.inr (Or.inr h)))))
  linarith

/-- **Hypercube Max-Cut Quarter Lower Barrier (`s ≥ 2` Close Brocard Solutions)**:
For every tuple size `s ≥ 2`, the balanced middle Hamming slice `w = s / 2` satisfies
`w * (s - w) / (s * (s - 1)) > 1 / 4` (attaining `1 / 2` at `s = 2` and `1 / 3` at `s = 3, 4`,
and strictly exceeding `1 / 4` for all `s ≥ 2`). -/
theorem hypercube_max_cut_gt_quarter {s : ℕ} (hs : 2 ≤ s) :
    (1 / 4 : ℝ) <
      (((s / 2) * (s - s / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) := by
  have hdenom_pos_nat : 0 < s * (s - 1) := Nat.mul_pos (by omega) (by omega)
  have hdenom_pos : (0 : ℝ) < ((s * (s - 1) : ℕ) : ℝ) := by exact_mod_cast hdenom_pos_nat
  rw [lt_div_iff₀ hdenom_pos]
  have hnat_ineq : s * (s - 1) < 4 * ((s / 2) * (s - s / 2)) := by
    let w : ℕ := s / 2
    let u : ℕ := s - s / 2
    change s * (s - 1) < 4 * (w * u)
    rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
    · have hk_ge1 : 1 ≤ k := by omega
      have hs_eq : s = 2 * k := by omega
      have hw : w = k := by dsimp [w]; omega
      have hu : u = k := by dsimp [u]; omega
      have hsub1 : s - 1 = 2 * k - 1 := by omega
      rw [hw, hu, hsub1, hs_eq]
      have h1 : 2 * k * (2 * k - 1) + 2 * k = 4 * (k * k) := by
        zify [show 1 ≤ 2 * k by omega]
        ring
      omega
    · have hk_ge1 : 1 ≤ k := by omega
      have hw : w = k := by dsimp [w]; omega
      have hu : u = k + 1 := by dsimp [u]; omega
      have hsub1 : s - 1 = 2 * k := by omega
      rw [hw, hu, hsub1, hk]
      have h1 : (2 * k + 1) * (2 * k) + 2 * k = 4 * (k * (k + 1)) := by ring
      omega
  have hreal_ineq :
      ((s * (s - 1) : ℕ) : ℝ) < 4 * (((s / 2) * (s - s / 2) : ℕ) : ℝ) := by
    exact_mod_cast hnat_ineq
  linarith

/-! ### 6. Triple-Solution 8-Way Pairwise-Coprime GCD Splitting & Brown Triple `(4, 5, 7)` Witness -/

/-- Helper lemma: if `Nat.Coprime P Q`, `a ∣ P`, and `b ∣ Q`, then `Nat.Coprime a b`. -/
theorem coprime_of_dvd_of_dvd {P Q a b : ℕ}
    (hcop : Nat.Coprime P Q) (ha : a ∣ P) (hb : b ∣ Q) : Nat.Coprime a b :=
  (hcop.coprime_dvd_left ha).coprime_dvd_right hb

/-- **Triple-Solution 8-Way Pairwise-Coprime GCD Splitting Theorem**:
For any three Brocard solutions `(n - beta2, n - beta1, n)` with `beta1 ≤ beta2 ≤ n` and
`4 ≤ n - beta2`, the base factorial quotient `(n - beta2)! / 4 = A0 * (A0 + 1)` splits
into 8 positive, **pairwise-coprime** factors `w : Bool × Bool × Bool → ℕ` indexed by the
3-cube `{false, true}^3` such that all six shifted factors `(A0, A0+1, A1, A1+1, A2, A2+1)`
factorize across the three coordinate hyperplanes and the top-pair base factors localize onto
the remaining two equatorial edges `w(0,0,1)*w(1,0,1)` and `w(0,1,0)*w(1,1,0)`. -/
theorem brocard_triple_eight_way_splitting {n beta1 beta2 x0 x1 x2 : ℕ}
    (hb12 : beta1 ≤ beta2) (hb2 : beta2 ≤ n) (hm : 4 ≤ n - beta2)
    (hx0 : (n - beta2) ! + 1 = x0 ^ 2)
    (hx1 : (n - beta1) ! + 1 = x1 ^ 2)
    (hx2 : n ! + 1 = x2 ^ 2) :
    ∃ (A0 A1 A2 dA0 dA1 dC0 dC1 dB0 dB1 uB1 uB2 vB1 vB2 : ℕ)
      (w : Bool × Bool × Bool → ℕ),
      (∀ b, 1 ≤ w b) ∧
      (∀ b c, b ≠ c → Nat.Coprime (w b) (w c)) ∧
      x0 = 2 * A0 + 1 ∧ x1 = 2 * A1 + 1 ∧ x2 = 2 * A2 + 1 ∧
      dA0 * dA1 = fallingProd (n - beta1) (beta2 - beta1) ∧ Nat.Coprime dA0 dA1 ∧
      dC0 * dC1 = fallingProd n beta2 ∧ Nat.Coprime dC0 dC1 ∧
      dB0 * dB1 = fallingProd n beta1 ∧ Nat.Coprime dB0 dB1 ∧
      A0 = w (false, false, false) * w (false, false, true) *
            w (false, true, false) * w (false, true, true) ∧
      A0 + 1 = w (true, false, false) * w (true, false, true) *
                w (true, true, false) * w (true, true, true) ∧
      4 * (w (false, false, false) * w (false, false, true) *
            w (false, true, false) * w (false, true, true) *
            w (true, false, false) * w (true, false, true) *
            w (true, true, false) * w (true, true, true)) = (n - beta2) ! ∧
      A1 = dA0 * (w (false, false, false) * w (false, false, true) *
                    w (true, false, false) * w (true, false, true)) ∧
      A1 + 1 = dA1 * (w (false, true, false) * w (false, true, true) *
                        w (true, true, false) * w (true, true, true)) ∧
      A2 = dC0 * (w (false, false, false) * w (false, true, false) *
                    w (true, false, false) * w (true, true, false)) ∧
      A2 + 1 = dC1 * (w (false, false, true) * w (false, true, true) *
                        w (true, false, true) * w (true, true, true)) ∧
      A2 = dB0 * uB1 * uB2 ∧ A2 + 1 = dB1 * vB1 * vB2 ∧
      A1 = uB1 * vB1 ∧ A1 + 1 = uB2 * vB2 ∧
      Nat.gcd vB1 (A0 * (A0 + 1)) ∣ w (false, false, true) * w (true, false, true) ∧
      Nat.gcd uB2 (A0 * (A0 + 1)) ∣ w (false, true, false) * w (true, true, false) := by
  have hsubA : beta2 - beta1 ≤ n - beta1 := by omega
  have hbaseA : (n - beta1) - (beta2 - beta1) = n - beta2 := by omega
  have hx0_A : ((n - beta1) - (beta2 - beta1)) ! + 1 = x0 ^ 2 := by rw [hbaseA]; exact hx0
  obtain ⟨A1, A0, dA0, dA1, uA1, uA2, vA1, vA2,
    _, _, _, _, huA1, huA2, hvA1, hvA2,
    hx1_eq, hx0_eq, hdA_eq, hcop_dA,
    _, hcop_uA1_vA1, _, _, _, _,
    hA1_eq, hA1_1_eq, hA0_A, hA0_1_A⟩ :=
    brocard_pair_gcd_splitting hsubA (by omega) hx0_A hx1
  obtain ⟨A2, A0', dC0, dC1, uC1, uC2, vC1, vC2,
    _, _, _, _, _, _, _, _,
    hx2_eq, hx0'_eq, hdC_eq, hcop_dC,
    _, hcop_uC1_vC1, _, _, _, _,
    hA2_eq, hA2_1_eq, hA0'_C, hA0'_1_C⟩ :=
    brocard_pair_gcd_splitting hb2 hm hx0 hx2
  have hA0_same : A0' = A0 := by omega
  rw [hA0_same] at hA0'_C hA0'_1_C
  obtain ⟨A2b, A1b, dB0, dB1, uB1, uB2, vB1, vB2,
    _, _, _, _, _, _, _, _,
    hx2b_eq, hx1b_eq, hdB_eq, hcop_dB,
    _, _, _, _, _, _,
    hA2B_eq, hA2B_1_eq, hA1B_eq, hA1B_1_eq⟩ :=
    brocard_pair_gcd_splitting (le_trans hb12 hb2) (by omega) hx1 hx2
  have hA2b : A2b = A2 := by omega
  have hA1b : A1b = A1 := by omega
  rw [hA2b] at hA2B_eq hA2B_1_eq
  rw [hA1b] at hA1B_eq hA1B_1_eq
  have hcopA0 : Nat.Coprime A0 (A0 + 1) := by simp
  have hcopA1 : Nat.Coprime A1 (A1 + 1) := by simp
  have hcopA2 : Nat.Coprime A2 (A2 + 1) := by simp
  have hcop_uA2_vA2 : Nat.Coprime uA2 vA2 := by
    apply coprime_of_dvd_of_dvd hcopA1
    · rw [hA1_eq]; exact ⟨dA0 * uA1, by ring⟩
    · rw [hA1_1_eq]; exact ⟨dA1 * vA1, by ring⟩
  have hcop_uC2_vC2 : Nat.Coprime uC2 vC2 := by
    apply coprime_of_dvd_of_dvd hcopA2
    · rw [hA2_eq]; exact ⟨dC0 * uC1, by ring⟩
    · rw [hA2_1_eq]; exact ⟨dC1 * vC1, by ring⟩
  let w : Bool × Bool × Bool → ℕ
    | (false, false, false) => Nat.gcd uA1 uC1
    | (false, false, true)  => Nat.gcd uA1 vC1
    | (false, true, false)  => Nat.gcd vA1 uC1
    | (false, true, true)   => Nat.gcd vA1 vC1
    | (true, false, false)  => Nat.gcd uA2 uC2
    | (true, false, true)   => Nat.gcd uA2 vC2
    | (true, true, false)   => Nat.gcd vA2 uC2
    | (true, true, true)    => Nat.gcd vA2 vC2
  have huA1_split : uA1 = w (false, false, false) * w (false, false, true) :=
    eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcop_uC1_vC1 ⟨vA1, hA0'_C.symm.trans hA0_A⟩
  have hvA1_split : vA1 = w (false, true, false) * w (false, true, true) :=
    eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcop_uC1_vC1
      ⟨uA1, by rw [← hA0'_C, hA0_A, Nat.mul_comm]⟩
  have huC1_split : uC1 = w (false, false, false) * w (false, true, false) := by
    have h := eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcop_uA1_vA1 ⟨vC1, hA0_A.symm.trans hA0'_C⟩
    simpa [w, Nat.gcd_comm] using h
  have hvC1_split : vC1 = w (false, false, true) * w (false, true, true) := by
    have h := eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcop_uA1_vA1
      ⟨uC1, by rw [← hA0_A, hA0'_C, Nat.mul_comm]⟩
    simpa [w, Nat.gcd_comm] using h
  have huA2_split : uA2 = w (true, false, false) * w (true, false, true) :=
    eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcop_uC2_vC2 ⟨vA2, hA0'_1_C.symm.trans hA0_1_A⟩
  have hvA2_split : vA2 = w (true, true, false) * w (true, true, true) :=
    eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcop_uC2_vC2
      ⟨uA2, by rw [← hA0'_1_C, hA0_1_A, Nat.mul_comm]⟩
  have huC2_split : uC2 = w (true, false, false) * w (true, true, false) := by
    have h := eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcop_uA2_vA2 ⟨vC2, hA0_1_A.symm.trans hA0'_1_C⟩
    simpa [w, Nat.gcd_comm] using h
  have hvC2_split : vC2 = w (true, false, true) * w (true, true, true) := by
    have h := eq_gcd_mul_gcd_of_coprime_of_dvd_mul hcop_uA2_vA2
      ⟨uC2, by rw [← hA0_1_A, hA0'_1_C, Nat.mul_comm]⟩
    simpa [w, Nat.gcd_comm] using h
  have hw_pos : ∀ b, 1 ≤ w b := by
    rintro ⟨b0, b1, b2⟩
    cases b0 <;> cases b1 <;> cases b2 <;>
      exact Nat.gcd_pos_of_pos_left _ (by omega)
  have hdvd_A0 : ∀ b1 b2, w (false, b1, b2) ∣ A0 := by
    intro b1 b2
    rw [hA0_A]
    cases b1 <;> cases b2
    · exact dvd_trans (Nat.gcd_dvd_left _ _) ⟨vA1, rfl⟩
    · exact dvd_trans (Nat.gcd_dvd_left _ _) ⟨vA1, rfl⟩
    · exact dvd_trans (Nat.gcd_dvd_left _ _) ⟨uA1, by ring⟩
    · exact dvd_trans (Nat.gcd_dvd_left _ _) ⟨uA1, by ring⟩
  have hdvd_A0_1 : ∀ b1 b2, w (true, b1, b2) ∣ A0 + 1 := by
    intro b1 b2
    rw [hA0_1_A]
    cases b1 <;> cases b2
    · exact dvd_trans (Nat.gcd_dvd_left _ _) ⟨vA2, rfl⟩
    · exact dvd_trans (Nat.gcd_dvd_left _ _) ⟨vA2, rfl⟩
    · exact dvd_trans (Nat.gcd_dvd_left _ _) ⟨uA2, by ring⟩
    · exact dvd_trans (Nat.gcd_dvd_left _ _) ⟨uA2, by ring⟩
  have hw_cop : ∀ b c, b ≠ c → Nat.Coprime (w b) (w c) := by
    rintro ⟨b0, b1, b2⟩ ⟨c0, c1, c2⟩ hne
    cases b0 <;> cases c0
    · cases b1 <;> cases c1
      · cases b2 <;> cases c2
        · exfalso; exact hne rfl
        · exact coprime_of_dvd_of_dvd hcop_uC1_vC1 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        · exact (coprime_of_dvd_of_dvd hcop_uC1_vC1 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)).symm
        · exfalso; exact hne rfl
      · cases b2 <;> cases c2 <;>
          exact coprime_of_dvd_of_dvd hcop_uA1_vA1 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · cases b2 <;> cases c2 <;>
          exact (coprime_of_dvd_of_dvd hcop_uA1_vA1 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)).symm
      · cases b2 <;> cases c2
        · exfalso; exact hne rfl
        · exact coprime_of_dvd_of_dvd hcop_uC1_vC1 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        · exact (coprime_of_dvd_of_dvd hcop_uC1_vC1 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)).symm
        · exfalso; exact hne rfl
    · exact coprime_of_dvd_of_dvd hcopA0 (hdvd_A0 b1 b2) (hdvd_A0_1 c1 c2)
    · exact (coprime_of_dvd_of_dvd hcopA0 (hdvd_A0 c1 c2) (hdvd_A0_1 b1 b2)).symm
    · cases b1 <;> cases c1
      · cases b2 <;> cases c2
        · exfalso; exact hne rfl
        · exact coprime_of_dvd_of_dvd hcop_uC2_vC2 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        · exact (coprime_of_dvd_of_dvd hcop_uC2_vC2 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)).symm
        · exfalso; exact hne rfl
      · cases b2 <;> cases c2 <;>
          exact coprime_of_dvd_of_dvd hcop_uA2_vA2 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)
      · cases b2 <;> cases c2 <;>
          exact (coprime_of_dvd_of_dvd hcop_uA2_vA2 (Nat.gcd_dvd_left _ _) (Nat.gcd_dvd_left _ _)).symm
      · cases b2 <;> cases c2
        · exfalso; exact hne rfl
        · exact coprime_of_dvd_of_dvd hcop_uC2_vC2 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)
        · exact (coprime_of_dvd_of_dvd hcop_uC2_vC2 (Nat.gcd_dvd_right _ _) (Nat.gcd_dvd_right _ _)).symm
        · exfalso; exact hne rfl
  have hA0_w :
      A0 = w (false, false, false) * w (false, false, true) *
            w (false, true, false) * w (false, true, true) := by
    rw [hA0_A, huA1_split, hvA1_split]; ring
  have hA0_1_w :
      A0 + 1 = w (true, false, false) * w (true, false, true) *
                w (true, true, false) * w (true, true, true) := by
    rw [hA0_1_A, huA2_split, hvA2_split]; ring
  have hfac0 : 4 * A0 * (A0 + 1) = (n - beta2) ! := by
    have hsq : x0 ^ 2 = 4 * A0 * (A0 + 1) + 1 := by rw [hx0_eq]; ring
    omega
  have hfac_w :
      4 * (w (false, false, false) * w (false, false, true) *
            w (false, true, false) * w (false, true, true) *
            w (true, false, false) * w (true, false, true) *
            w (true, true, false) * w (true, true, true)) = (n - beta2) ! := by
    calc
      4 * (w (false, false, false) * w (false, false, true) *
            w (false, true, false) * w (false, true, true) *
            w (true, false, false) * w (true, false, true) *
            w (true, true, false) * w (true, true, true))
          = 4 * A0 * (A0 + 1) := by rw [hA0_1_w, hA0_w]; ring
      _ = (n - beta2) ! := hfac0
  have hA1_w :
      A1 = dA0 * (w (false, false, false) * w (false, false, true) *
                    w (true, false, false) * w (true, false, true)) := by
    rw [hA1_eq, huA1_split, huA2_split]; ring
  have hA1_1_w :
      A1 + 1 = dA1 * (w (false, true, false) * w (false, true, true) *
                        w (true, true, false) * w (true, true, true)) := by
    rw [hA1_1_eq, hvA1_split, hvA2_split]; ring
  have hA2_w :
      A2 = dC0 * (w (false, false, false) * w (false, true, false) *
                    w (true, false, false) * w (true, true, false)) := by
    rw [hA2_eq, huC1_split, huC2_split]; ring
  have hA2_1_w :
      A2 + 1 = dC1 * (w (false, false, true) * w (false, true, true) *
                        w (true, false, true) * w (true, true, true)) := by
    rw [hA2_1_eq, hvC1_split, hvC2_split]; ring
  have hvB1_loc :
      Nat.gcd vB1 (A0 * (A0 + 1)) ∣ w (false, false, true) * w (true, false, true) := by
    let g := Nat.gcd vB1 (A0 * (A0 + 1))
    have hg_vB1 : g ∣ vB1 := Nat.gcd_dvd_left _ _
    have hg_base : g ∣ A0 * (A0 + 1) := Nat.gcd_dvd_right _ _
    have hg_A1 : g ∣ A1 := dvd_trans hg_vB1 ⟨uB1, by rw [hA1B_eq]; ring⟩
    have hg_A2_1 : g ∣ A2 + 1 := dvd_trans hg_vB1 ⟨dB1 * vB2, by rw [hA2B_1_eq]; ring⟩
    have hcop_g_A1_1 : Nat.Coprime g (A1 + 1) :=
      coprime_of_dvd_of_dvd hcopA1 hg_A1 (dvd_refl _)
    have hcop_g_A2 : Nat.Coprime g A2 :=
      (coprime_of_dvd_of_dvd hcopA2 (dvd_refl _) hg_A2_1).symm
    have hcop_g_vA : Nat.Coprime g (vA1 * vA2) :=
      hcop_g_A1_1.coprime_dvd_right ⟨dA1, by rw [hA1_1_eq]; ring⟩
    have hcop_g_uC : Nat.Coprime g (uC1 * uC2) :=
      hcop_g_A2.coprime_dvd_right ⟨dC0, by rw [hA2_eq]; ring⟩
    have hbase_fact :
        A0 * (A0 + 1) =
          (w (false, false, true) * w (true, false, true)) *
            ((vA1 * vA2) * (w (false, false, false) * w (true, false, false))) := by
      rw [hA0_1_w, hA0_w, hvA1_split, hvA2_split]; ring
    have hcop_rest :
        Nat.Coprime g ((vA1 * vA2) * (w (false, false, false) * w (true, false, false))) := by
      apply Nat.Coprime.mul_right hcop_g_vA
      exact hcop_g_uC.coprime_dvd_right
        ⟨w (false, true, false) * w (true, true, false),
          by rw [huC1_split, huC2_split]; ring⟩
    rw [hbase_fact, Nat.mul_comm] at hg_base
    exact hcop_rest.dvd_of_dvd_mul_left hg_base
  have huB2_loc :
      Nat.gcd uB2 (A0 * (A0 + 1)) ∣ w (false, true, false) * w (true, true, false) := by
    let g := Nat.gcd uB2 (A0 * (A0 + 1))
    have hg_uB2 : g ∣ uB2 := Nat.gcd_dvd_left _ _
    have hg_base : g ∣ A0 * (A0 + 1) := Nat.gcd_dvd_right _ _
    have hg_A1_1 : g ∣ A1 + 1 := dvd_trans hg_uB2 ⟨vB2, by rw [hA1B_1_eq]⟩
    have hg_A2 : g ∣ A2 := dvd_trans hg_uB2 ⟨dB0 * uB1, by rw [hA2B_eq]; ring⟩
    have hcop_g_A1 : Nat.Coprime g A1 :=
      (coprime_of_dvd_of_dvd hcopA1 (dvd_refl _) hg_A1_1).symm
    have hcop_g_A2_1 : Nat.Coprime g (A2 + 1) :=
      coprime_of_dvd_of_dvd hcopA2 hg_A2 (dvd_refl _)
    have hcop_g_uA : Nat.Coprime g (uA1 * uA2) :=
      hcop_g_A1.coprime_dvd_right ⟨dA0, by rw [hA1_eq]; ring⟩
    have hcop_g_vC : Nat.Coprime g (vC1 * vC2) :=
      hcop_g_A2_1.coprime_dvd_right ⟨dC1, by rw [hA2_1_eq]; ring⟩
    have hbase_fact :
        A0 * (A0 + 1) =
          (w (false, true, false) * w (true, true, false)) *
            ((uA1 * uA2) * (w (false, true, true) * w (true, true, true))) := by
      rw [hA0_1_w, hA0_w, huA1_split, huA2_split]; ring
    have hcop_rest :
        Nat.Coprime g ((uA1 * uA2) * (w (false, true, true) * w (true, true, true))) := by
      apply Nat.Coprime.mul_right hcop_g_uA
      exact hcop_g_vC.coprime_dvd_right
        ⟨w (false, false, true) * w (true, false, true),
          by rw [hvC1_split, hvC2_split]; ring⟩
    rw [hbase_fact, Nat.mul_comm] at hg_base
    exact hcop_rest.dvd_of_dvd_mul_left hg_base
  exact ⟨A0, A1, A2, dA0, dA1, dC0, dC1, dB0, dB1, uB1, uB2, vB1, vB2, w,
    hw_pos, hw_cop, hx0_eq, hx1_eq, hx2_eq,
    hdA_eq, hcop_dA, hdC_eq, hcop_dC, hdB_eq, hcop_dB,
    hA0_w, hA0_1_w, hfac_w, hA1_w, hA1_1_w, hA2_w, hA2_1_w,
    hA2B_eq, hA2B_1_eq, hA1B_eq, hA1B_1_eq,
    hvB1_loc, huB2_loc⟩

/-- Explicit 8-way factor assignment for the known Brown triple `(4, 5, 7)`:
`w_{011} = 2`, `w_{111} = 3`, and all other six factors equal `1`. -/
def brownTripleW : Bool × Bool × Bool → ℕ
  | (false, true, true) => 2
  | (true, true, true)  => 3
  | _                   => 1

/-- **Certified Brown Triple `(4, 5, 7)` 8-Way Splitting & Cramer Divisors Witness**:
Machine-verifies that `(4, 5, 7)` solves Brocard's equation with `(5, 11, 71)`, induces the
pairwise-coprime 8-way splitting `brownTripleW` (`w_{011} = 2`, `w_{111} = 3`), falling products
`(5, 42, 210)`, and Cramer divisor pairs `((1, 4), (1, 41), (11, 19))`. -/
theorem brown_triple_4_5_7_eight_way_witness :
    (4 ! + 1 = 5 ^ 2 ∧ 5 ! + 1 = 11 ^ 2 ∧ 7 ! + 1 = 71 ^ 2) ∧
    (fallingProd 5 1 = 5 ∧ fallingProd 7 2 = 42 ∧ fallingProd 7 3 = 210) ∧
    (∀ b, 1 ≤ brownTripleW b) ∧
    (∀ b c, b ≠ c → Nat.Coprime (brownTripleW b) (brownTripleW c)) ∧
    (2 = brownTripleW (false, false, false) * brownTripleW (false, false, true) *
          brownTripleW (false, true, false) * brownTripleW (false, true, true) ∧
     3 = brownTripleW (true, false, false) * brownTripleW (true, false, true) *
          brownTripleW (true, true, false) * brownTripleW (true, true, true) ∧
     5 = 5 * (brownTripleW (false, false, false) * brownTripleW (false, false, true) *
                brownTripleW (true, false, false) * brownTripleW (true, false, true)) ∧
     6 = 1 * (brownTripleW (false, true, false) * brownTripleW (false, true, true) *
                brownTripleW (true, true, false) * brownTripleW (true, true, true)) ∧
     35 = 35 * (brownTripleW (false, false, false) * brownTripleW (false, true, false) *
                  brownTripleW (true, false, false) * brownTripleW (true, true, false)) ∧
     36 = 6 * (brownTripleW (false, false, true) * brownTripleW (false, true, true) *
                  brownTripleW (true, false, true) * brownTripleW (true, true, true))) ∧
    ((5 * 1 ^ 2 - 1 * 2 ^ 2 = 1 ∧ 1 * 3 ^ 2 - 5 * 1 ^ 2 = 4) ∧
     (7 * 1 ^ 2 - 6 * 1 ^ 2 = 1 ∧ 6 * 6 ^ 2 - 7 * 5 ^ 2 = 41) ∧
     (35 * 1 ^ 2 - 6 * 2 ^ 2 = 11 ∧ 6 * 3 ^ 2 - 35 * 1 ^ 2 = 19)) := by
  decide

/-! ### 7. General `s ≥ 2` Hypercube Ordered-Cut Average Upper Bound & Exact Minimax Equality -/

/-- Self-contained Finset partition cardinality identity. -/
theorem card_filter_add_card_filter_not {α : Type*} [DecidableEq α]
    (S : Finset α) (P : α → Prop) [DecidablePred P] :
    (S.filter P).card + (S.filter (fun x => ¬ P x)).card = S.card := by
  have hdisj : Disjoint (S.filter P) (S.filter (fun x => ¬ P x)) :=
    Finset.disjoint_filter.mpr fun _ _ hp hnp => hnp hp
  have hunion : S.filter P ∪ S.filter (fun x => ¬ P x) = S := by
    ext x
    simp only [Finset.mem_union, Finset.mem_filter]
    by_cases hx : P x <;> simp [hx]
  rw [← Finset.card_union_of_disjoint hdisj, hunion]

/-- Ceiling half identity `⌈s / 2⌉ = (s + 1) / 2 = s - s / 2` for all `s : ℕ`. -/
theorem nat_ceil_half_eq_sub_half (s : ℕ) : (s + 1) / 2 = s - s / 2 := by
  omega

/-- Discrete AM-GM upper bound: for all `w ≤ s`, `w * (s - w) ≤ ⌊s / 2⌋ * ⌈s / 2⌉`. -/
theorem nat_mul_sub_le_half_mul_ceil_half {s w : ℕ} (hw : w ≤ s) :
    w * (s - w) ≤ (s / 2) * ((s + 1) / 2) := by
  rcases Nat.even_or_odd s with ⟨k, hk⟩ | ⟨k, hk⟩
  · have hs_eq : s = 2 * k := by omega
    have h1 : s / 2 = k := by omega
    have h2 : (s + 1) / 2 = k := by omega
    rw [h1, h2]
    zify [hw]
    rw [hs_eq]
    push_cast
    have hsq : (0 : ℤ) ≤ ((w : ℤ) - (k : ℤ)) ^ 2 := sq_nonneg _
    have hid : (k : ℤ) * (k : ℤ) - (w : ℤ) * (2 * (k : ℤ) - (w : ℤ)) =
        ((w : ℤ) - (k : ℤ)) ^ 2 := by ring
    linarith
  · have h1 : s / 2 = k := by omega
    have h2 : (s + 1) / 2 = k + 1 := by omega
    rw [h1, h2]
    zify [hw]
    rw [hk]
    push_cast
    have hprod : (0 : ℤ) ≤ ((w : ℤ) - (k : ℤ)) * ((w : ℤ) - (k : ℤ) - 1) := by
      by_cases hwk : (w : ℤ) - (k : ℤ) ≤ 0
      · exact mul_nonneg_of_nonpos_of_nonpos hwk (by omega)
      · exact mul_nonneg (by omega) (by omega)
    have hid : (k : ℤ) * ((k : ℤ) + 1) - (w : ℤ) * (2 * (k : ℤ) + 1 - (w : ℤ)) =
        ((w : ℤ) - (k : ℤ)) * ((w : ℤ) - (k : ℤ) - 1) := by ring
    linarith

/-- The `s * (s - 1)` ordered distinct coordinate pairs `{(i, j) ∈ (Fin s)² | i ≠ j}`. -/
def hypercubeOrderedPairs (s : ℕ) : Finset (Fin s × Fin s) :=
  Finset.univ.filter (fun p : Fin s × Fin s => p.1 ≠ p.2)

/-- The ordered pairwise Yu cut-set `H_{i, j} = {b ∈ {false, true}^s | b i = true ∧ b j = false}`
representing the active `p`-adic linear form on coordinate pair `(i, j)` (`i ≠ j`). -/
def hypercubeOrderedCut (s : ℕ) (i j : Fin s) : Finset (Fin s → Bool) :=
  Finset.univ.filter (fun b : Fin s → Bool => b i = true ∧ b j = false)

/-- Hamming weight `|{i : Fin s | b i = true}|` of a hypercube vertex `b : Fin s → Bool`. -/
def hypercubeHammingWeight {s : ℕ} (b : Fin s → Bool) : ℕ :=
  (Finset.univ.filter (fun i : Fin s => b i = true)).card

/-- Every vertex `b : Fin s → Bool` has Hamming weight at most `s`. -/
theorem hypercubeHammingWeight_le {s : ℕ} (b : Fin s → Bool) :
    hypercubeHammingWeight b ≤ s := by
  simpa [hypercubeHammingWeight] using
    (Finset.card_le_univ (Finset.univ.filter (fun i : Fin s => b i = true)))

/-- Exact cardinality `|hypercubeOrderedPairs s| = s * (s - 1)`. -/
theorem card_hypercubeOrderedPairs (s : ℕ) :
    (hypercubeOrderedPairs s).card = s * (s - 1) := by
  have hpart :=
    card_filter_add_card_filter_not (Finset.univ : Finset (Fin s × Fin s))
      (fun p : Fin s × Fin s => p.1 ≠ p.2)
  have hdiag_eq :
      (Finset.univ.filter (fun p : Fin s × Fin s => ¬ p.1 ≠ p.2)) =
        (Finset.univ : Finset (Fin s)).image (fun i : Fin s => (i, i)) := by
    ext ⟨i, j⟩
    simp only [Finset.mem_filter, Finset.mem_univ, true_and, not_not, Finset.mem_image,
      Prod.mk.injEq]
    constructor
    · intro hij; exact ⟨i, rfl, hij⟩
    · rintro ⟨_, rfl, rfl⟩; rfl
  have hdiag_card :
      ((Finset.univ : Finset (Fin s)).image (fun i : Fin s => (i, i))).card = s := by
    rw [Finset.card_image_of_injective _ (fun a b h => (Prod.mk.inj h).1)]
    simp
  have huniv_card : (Finset.univ : Finset (Fin s × Fin s)).card = s * s := by
    simp
  have hsum : (hypercubeOrderedPairs s).card + s = s * s := by
    dsimp [hypercubeOrderedPairs]
    rw [hdiag_eq, hdiag_card, huniv_card] at hpart
    exact hpart
  have hss : s * (s - 1) + s = s * s := by
    cases s with
    | zero => simp
    | succ k =>
      simp [Nat.mul_succ]
  omega

/-- A hypercube vertex `b` of Hamming weight `w` belongs to exactly `w * (s - w)` ordered
cut-sets `hypercubeOrderedCut s i j` (`i ≠ j`). -/
theorem card_orderedPairs_containing_vertex {s : ℕ} (b : Fin s → Bool) :
    ((hypercubeOrderedPairs s).filter
      (fun p : Fin s × Fin s => b ∈ hypercubeOrderedCut s p.1 p.2)).card =
    hypercubeHammingWeight b * (s - hypercubeHammingWeight b) := by
  let ones : Finset (Fin s) := Finset.univ.filter (fun i : Fin s => b i = true)
  let zeros : Finset (Fin s) := Finset.univ.filter (fun j : Fin s => b j = false)
  have hset :
      (hypercubeOrderedPairs s).filter
        (fun p : Fin s × Fin s => b ∈ hypercubeOrderedCut s p.1 p.2) =
      ones ×ˢ zeros := by
    ext ⟨i, j⟩
    simp only [hypercubeOrderedPairs, hypercubeOrderedCut, ones, zeros,
      Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_product]
    constructor
    · rintro ⟨_, hi, hj⟩; exact ⟨hi, hj⟩
    · rintro ⟨hi, hj⟩
      refine ⟨?_, hi, hj⟩
      intro heq
      rw [heq, hj] at hi
      cases hi
  have hzeros_eq : zeros = Finset.univ.filter (fun j : Fin s => ¬ (b j = true)) := by
    ext j
    simp [zeros]
  have hpart : ones.card + zeros.card = s := by
    have h := card_filter_add_card_filter_not (Finset.univ : Finset (Fin s))
      (fun i : Fin s => b i = true)
    rw [← hzeros_eq] at h
    simpa [ones] using h
  rw [hset, Finset.card_product]
  have hz : zeros.card = s - ones.card := by omega
  rw [hz]
  rfl

/-- Exact double-counting identity across all `s * (s - 1)` ordered pairwise cut-sets on
the `s`-cube `Fin s → Bool`. -/
theorem hypercube_ordered_cut_sum_eq {s : ℕ} (L : (Fin s → Bool) → ℝ) :
    ∑ p ∈ hypercubeOrderedPairs s,
      (∑ b ∈ hypercubeOrderedCut s p.1 p.2, L b) =
    ∑ b : Fin s → Bool,
      ((hypercubeHammingWeight b * (s - hypercubeHammingWeight b) : ℕ) : ℝ) * L b := by
  calc
    ∑ p ∈ hypercubeOrderedPairs s, (∑ b ∈ hypercubeOrderedCut s p.1 p.2, L b)
        = ∑ p ∈ hypercubeOrderedPairs s,
            ∑ b : Fin s → Bool,
              if (b p.1 = true ∧ b p.2 = false) then L b else 0 := by
          refine Finset.sum_congr rfl fun p _ => ?_
          simp only [hypercubeOrderedCut, Finset.sum_filter]
    _ = ∑ b : Fin s → Bool,
          ∑ p ∈ hypercubeOrderedPairs s,
            if (b p.1 = true ∧ b p.2 = false) then L b else 0 := by
          rw [Finset.sum_comm]
    _ = ∑ b : Fin s → Bool,
          ((hypercubeHammingWeight b * (s - hypercubeHammingWeight b) : ℕ) : ℝ) * L b := by
          refine Finset.sum_congr rfl fun b _ => ?_
          have hfilt :
              (∑ p ∈ hypercubeOrderedPairs s,
                if (b p.1 = true ∧ b p.2 = false) then L b else 0) =
              ∑ p ∈ (hypercubeOrderedPairs s).filter
                (fun p : Fin s × Fin s => b ∈ hypercubeOrderedCut s p.1 p.2), L b := by
            rw [Finset.sum_filter]
            refine Finset.sum_congr rfl fun p _ => ?_
            simp only [hypercubeOrderedCut, Finset.mem_filter, Finset.mem_univ, true_and]
          rw [hfilt, Finset.sum_const, nsmul_eq_mul, card_orderedPairs_containing_vertex]

/-- **Hypercube Ordered-Cut Total Sum Upper Bound**:
For any non-negative vertex weight distribution `L : (Fin s → Bool) → ℝ`, the sum of weights
across all `s * (s - 1)` ordered cut-sets is at most `⌊s / 2⌋ * ⌈s / 2⌉ * ∑ b, L b`. -/
theorem hypercube_ordered_cut_sum_le {s : ℕ} (L : (Fin s → Bool) → ℝ)
    (hL : ∀ b, 0 ≤ L b) :
    ∑ p ∈ hypercubeOrderedPairs s,
      (∑ b ∈ hypercubeOrderedCut s p.1 p.2, L b) ≤
    (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) * (∑ b : Fin s → Bool, L b) := by
  rw [hypercube_ordered_cut_sum_eq, Finset.mul_sum]
  refine Finset.sum_le_sum fun b _ => ?_
  have hnat : hypercubeHammingWeight b * (s - hypercubeHammingWeight b) ≤
      (s / 2) * ((s + 1) / 2) :=
    nat_mul_sub_le_half_mul_ceil_half (hypercubeHammingWeight_le b)
  have hreal :
      ((hypercubeHammingWeight b * (s - hypercubeHammingWeight b) : ℕ) : ℝ) ≤
      (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) := by exact_mod_cast hnat
  exact mul_le_mul_of_nonneg_right hreal (hL b)

/-- **General `s ≥ 2` Hypercube Ordered-Cut Minimax Upper Bound Theorem**:
For every tuple size `s ≥ 2` and every non-negative prime-block weight distribution
`L : (Fin s → Bool) → ℝ`, there exists at least one ordered distinct coordinate pair `(i, j)`
(`i ≠ j`) whose cut-set weight is at most `⌊s / 2⌋ * ⌈s / 2⌉ / (s * (s - 1)) * L_tot`. -/
theorem exists_hypercube_ordered_cut_le_minimax {s : ℕ} (hs : 2 ≤ s)
    (L : (Fin s → Bool) → ℝ) (hL : ∀ b, 0 ≤ L b) :
    ∃ (i j : Fin s), i ≠ j ∧
      (∑ b ∈ hypercubeOrderedCut s i j, L b) ≤
        (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) *
          (∑ b : Fin s → Bool, L b) := by
  set L_tot : ℝ := ∑ b : Fin s → Bool, L b
  set bound : ℝ := (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) * L_tot
  have hcard : (hypercubeOrderedPairs s).card = s * (s - 1) := card_hypercubeOrderedPairs s
  have hpos_nat : 0 < s * (s - 1) := Nat.mul_pos (by omega) (by omega)
  have hpos_real : (0 : ℝ) < ((s * (s - 1) : ℕ) : ℝ) := by exact_mod_cast hpos_nat
  have hne_zero : ((s * (s - 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos_real
  have hnonempty : (hypercubeOrderedPairs s).Nonempty :=
    Finset.card_pos.mp (by rw [hcard]; exact hpos_nat)
  by_contra h_none
  have hall_gt : ∀ p ∈ hypercubeOrderedPairs s,
      bound < ∑ b ∈ hypercubeOrderedCut s p.1 p.2, L b := by
    intro p hp
    have hp_ne : p.1 ≠ p.2 := (Finset.mem_filter.mp hp).2
    exact lt_of_not_ge fun hle => h_none ⟨p.1, p.2, hp_ne, hle⟩
  have hsum_gt :
      (∑ _p ∈ hypercubeOrderedPairs s, bound) <
      ∑ p ∈ hypercubeOrderedPairs s, (∑ b ∈ hypercubeOrderedCut s p.1 p.2, L b) :=
    Finset.sum_lt_sum_of_nonempty hnonempty hall_gt
  have hlhs :
      (∑ _p ∈ hypercubeOrderedPairs s, bound) =
      (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) * L_tot := by
    rw [Finset.sum_const, nsmul_eq_mul, hcard]
    dsimp [bound]
    calc
      ((s * (s - 1) : ℕ) : ℝ) *
          ((((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) * L_tot)
          = (((s * (s - 1) : ℕ) : ℝ) *
              ((((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ))) * L_tot := by
            ring
      _ = (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) * L_tot := by
            rw [mul_div_cancel₀ _ hne_zero]
  have hsum_le := hypercube_ordered_cut_sum_le L hL
  linarith

/-- Middle-slice indicator distribution on `Fin s → Bool`, assigning weight `1` to vertices
of Hamming weight `⌊s / 2⌋` and `0` elsewhere. -/
def hypercubeMiddleSliceWeight (s : ℕ) (b : Fin s → Bool) : ℝ :=
  if hypercubeHammingWeight b = s / 2 then 1 else 0

/-- **Exact Sharpness / LP-Dual Attainment Theorem on the `s`-Cube (`s ≥ 2`)**:
For every `s ≥ 2`, the non-zero non-negative middle-slice distribution
`L = hypercubeMiddleSliceWeight s` attains **exact equality**
`∑ b ∈ H_{i, j}, L b = ⌊s / 2⌋ * ⌈s / 2⌉ / (s * (s - 1)) * L_tot` simultaneously across
ALL `s * (s - 1)` ordered distinct coordinate pairs `(i, j)` (`i ≠ j`), proving that the
average upper bound in `exists_hypercube_ordered_cut_le_minimax` is the exact minimax optimum. -/
theorem exists_weight_all_hypercube_ordered_cuts_eq_minimax {s : ℕ} (hs : 2 ≤ s) :
    ∃ (L : (Fin s → Bool) → ℝ),
      (∀ b, 0 ≤ L b) ∧
      (0 : ℝ) < (∑ b : Fin s → Bool, L b) ∧
      ∀ (i j : Fin s), i ≠ j →
        (∑ b ∈ hypercubeOrderedCut s i j, L b) =
          (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) *
            (∑ b : Fin s → Bool, L b) := by
  let L : (Fin s → Bool) → ℝ := hypercubeMiddleSliceWeight s
  have hL_nonneg : ∀ b, 0 ≤ L b := by
    intro b
    dsimp [L, hypercubeMiddleSliceWeight]
    split_ifs <;> norm_num
  -- 1) Non-emptiness / strict positivity of `∑ b, L b` via canonical prefix vertex `b0`
  let b0 : Fin s → Bool := fun i => decide (i.val < s / 2)
  have hb0_wt : hypercubeHammingWeight b0 = s / 2 := by
    have hdiv_le : s / 2 ≤ s := Nat.div_le_self s 2
    let emb : Fin (s / 2) → Fin s := fun k => ⟨k.val, lt_of_lt_of_le k.isLt hdiv_le⟩
    have hemb_inj : Function.Injective emb := by
      intro a b h
      ext
      exact Fin.mk.inj h
    have hset :
        Finset.univ.filter (fun i : Fin s => b0 i = true) =
        (Finset.univ : Finset (Fin (s / 2))).image emb := by
      ext i
      simp only [b0, emb, Finset.mem_filter, Finset.mem_univ, true_and, decide_eq_true_eq,
        Finset.mem_image]
      constructor
      · intro hi
        exact ⟨⟨i.val, hi⟩, rfl⟩
      · rintro ⟨k, rfl⟩
        exact k.isLt
    dsimp [hypercubeHammingWeight]
    rw [hset, Finset.card_image_of_injective _ hemb_inj]
    simp
  have hL_pos : (0 : ℝ) < ∑ b : Fin s → Bool, L b := by
    have hb0_eq : L b0 = 1 := by simp [L, hypercubeMiddleSliceWeight, hb0_wt]
    have hle : L b0 ≤ ∑ b : Fin s → Bool, L b :=
      Finset.single_le_sum (fun b _ => hL_nonneg b) (Finset.mem_univ b0)
    linarith
  -- 2) Permutation symmetry: all `s * (s - 1)` ordered cut-sets have equal weight under `L`
  have hsymm : ∀ (i1 j1 i2 j2 : Fin s), i1 ≠ j1 → i2 ≠ j2 →
      (∑ b ∈ hypercubeOrderedCut s i1 j1, L b) =
      (∑ b ∈ hypercubeOrderedCut s i2 j2, L b) := by
    intro i1 j1 i2 j2 h1 h2
    let τ1 : Equiv.Perm (Fin s) := Equiv.swap i1 i2
    have hτ1_i1 : τ1 i1 = i2 := Equiv.swap_apply_left i1 i2
    have hi2_ne_τ1j1 : i2 ≠ τ1 j1 := by
      intro heq
      apply h1
      apply τ1.injective
      rw [hτ1_i1, heq]
    let τ2 : Equiv.Perm (Fin s) := Equiv.swap (τ1 j1) j2
    let σ : Equiv.Perm (Fin s) := τ1.trans τ2
    have hσ_i1 : σ i1 = i2 := by
      dsimp [σ, τ2]
      rw [hτ1_i1]
      exact Equiv.swap_apply_of_ne_of_ne hi2_ne_τ1j1 h2
    have hσ_j1 : σ j1 = j2 := by
      dsimp [σ, τ2]
      exact Equiv.swap_apply_left (τ1 j1) j2
    have hσ_symm_i2 : σ.symm i2 = i1 := by rw [← hσ_i1]; simp
    have hσ_symm_j2 : σ.symm j2 = j1 := by rw [← hσ_j1]; simp
    let e : (Fin s → Bool) ≃ (Fin s → Bool) :=
      { toFun := fun b k => b (σ.symm k)
        invFun := fun b k => b (σ k)
        left_inv := fun b => funext fun k => by simp
        right_inv := fun b => funext fun k => by simp }
    have hwt_e : ∀ b : Fin s → Bool, hypercubeHammingWeight (e b) = hypercubeHammingWeight b := by
      intro b
      have himg :
          Finset.univ.filter (fun k : Fin s => (e b) k = true) =
          (Finset.univ.filter (fun x : Fin s => b x = true)).image σ := by
        ext k
        simp only [e, Equiv.coe_fn_mk, Finset.mem_filter, Finset.mem_univ, true_and,
          Finset.mem_image]
        constructor
        · intro hk
          exact ⟨σ.symm k, hk, by simp⟩
        · rintro ⟨x, hx, rfl⟩
          simpa using hx
      dsimp [hypercubeHammingWeight]
      rw [himg, Finset.card_image_of_injective _ σ.injective]
    have hL_e : ∀ b : Fin s → Bool, L (e b) = L b := by
      intro b
      simp [L, hypercubeMiddleSliceWeight, hwt_e b]
    simp only [hypercubeOrderedCut, Finset.sum_filter]
    symm
    rw [← Equiv.sum_comp e]
    refine Finset.sum_congr rfl fun b _ => ?_
    have hcond : ((e b) i2 = true ∧ (e b) j2 = false) ↔ (b i1 = true ∧ b j1 = false) := by
      dsimp [e]
      rw [hσ_symm_i2, hσ_symm_j2]
    by_cases hc : b i1 = true ∧ b j1 = false
    · have hc' : (e b) i2 = true ∧ (e b) j2 = false := hcond.mpr hc
      simp [hc, hc', hL_e b]
    · have hc' : ¬ ((e b) i2 = true ∧ (e b) j2 = false) := fun h => hc (hcond.mp h)
      simp [hc, hc']
  -- 3) Exact sum equality from `hypercube_ordered_cut_sum_eq`
  have hsum_exact :
      ∑ p ∈ hypercubeOrderedPairs s, (∑ b ∈ hypercubeOrderedCut s p.1 p.2, L b) =
      (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) * (∑ b : Fin s → Bool, L b) := by
    rw [hypercube_ordered_cut_sum_eq, Finset.mul_sum]
    refine Finset.sum_congr rfl fun b _ => ?_
    by_cases hbw : hypercubeHammingWeight b = s / 2
    · have hsub : s - s / 2 = (s + 1) / 2 := (nat_ceil_half_eq_sub_half s).symm
      rw [hbw, hsub]
    · have hLb : L b = 0 := by simp [L, hypercubeMiddleSliceWeight, hbw]
      simp [hLb]
  refine ⟨L, hL_nonneg, hL_pos, ?_⟩
  intro i j hij
  have hconst :
      ∑ p ∈ hypercubeOrderedPairs s, (∑ b ∈ hypercubeOrderedCut s p.1 p.2, L b) =
      ((s * (s - 1) : ℕ) : ℝ) * (∑ b ∈ hypercubeOrderedCut s i j, L b) := by
    have hcongr :
        ∑ p ∈ hypercubeOrderedPairs s, (∑ b ∈ hypercubeOrderedCut s p.1 p.2, L b) =
        ∑ _p ∈ hypercubeOrderedPairs s, (∑ b ∈ hypercubeOrderedCut s i j, L b) := by
      refine Finset.sum_congr rfl fun p hp => ?_
      exact hsymm p.1 p.2 i j (Finset.mem_filter.mp hp).2 hij
    rw [hcongr, Finset.sum_const, nsmul_eq_mul, card_hypercubeOrderedPairs]
  have hpos_nat : 0 < s * (s - 1) := Nat.mul_pos (by omega) (by omega)
  have hpos_real : (0 : ℝ) < ((s * (s - 1) : ℕ) : ℝ) := by exact_mod_cast hpos_nat
  have hne_zero : ((s * (s - 1) : ℕ) : ℝ) ≠ 0 := ne_of_gt hpos_real
  have hmul_eq :
      ((s * (s - 1) : ℕ) : ℝ) * (∑ b ∈ hypercubeOrderedCut s i j, L b) =
      ((s * (s - 1) : ℕ) : ℝ) *
        ((((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) *
          (∑ b : Fin s → Bool, L b)) := by
    calc
      ((s * (s - 1) : ℕ) : ℝ) * (∑ b ∈ hypercubeOrderedCut s i j, L b)
          = (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) * (∑ b : Fin s → Bool, L b) := by
            rw [← hconst, hsum_exact]
      _ = (((s * (s - 1) : ℕ) : ℝ) *
            ((((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ))) *
            (∑ b : Fin s → Bool, L b) := by
            rw [mul_div_cancel₀ _ hne_zero]
      _ = ((s * (s - 1) : ℕ) : ℝ) *
            ((((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) *
              (∑ b : Fin s → Bool, L b)) := by
            ring
  exact mul_left_cancel₀ hne_zero hmul_eq

/-! ### 8. Hypercube `{-1, +1}^s` Hyperplane Half-Cube Support Bound & Pair-Difference Sharpness -/

section SignHypercubeHyperplane

open scoped Classical

/-- The `s`-dimensional Rademacher sign hypercube `{-1, +1}^s ⊂ (Fin s → ℝ)` as a `Finset`. -/
noncomputable def signHypercube (s : ℕ) : Finset (Fin s → ℝ) :=
  Fintype.piFinset (fun _ : Fin s => ({(-1 : ℝ), (1 : ℝ)} : Finset ℝ))

/-- Membership in `signHypercube s`: every coordinate equals `-1` or `1`. -/
theorem mem_signHypercube_iff {s : ℕ} {v : Fin s → ℝ} :
    v ∈ signHypercube s ↔ ∀ r : Fin s, v r = -1 ∨ v r = 1 := by
  simp [signHypercube, Fintype.mem_piFinset]

/-- Exact cardinality `|{-1, +1}^s| = 2 ^ s`. -/
theorem card_signHypercube (s : ℕ) :
    (signHypercube s).card = 2 ^ s := by
  dsimp [signHypercube]
  rw [Fintype.card_piFinset]
  have hpair : (({(-1 : ℝ), (1 : ℝ)} : Finset ℝ)).card = 2 :=
    Finset.card_pair (by norm_num)
  simp [hpair]

/-- Coordinate sign-flip involution on `Fin s → ℝ` at index `r0`. -/
def flipSignCoord {s : ℕ} (r0 : Fin s) (v : Fin s → ℝ) : Fin s → ℝ :=
  fun r => if r = r0 then -v r else v r

/-- `flipSignCoord r0` is an involution (`flipSignCoord r0 (flipSignCoord r0 v) = v`). -/
theorem flipSignCoord_involutive {s : ℕ} (r0 : Fin s) :
    Function.Involutive (flipSignCoord r0) := by
  intro v
  funext r
  by_cases hr : r = r0 <;> simp [flipSignCoord, hr]

/-- `flipSignCoord r0` is injective on `Fin s → ℝ`. -/
theorem flipSignCoord_injective {s : ℕ} (r0 : Fin s) :
    Function.Injective (flipSignCoord r0) :=
  (flipSignCoord_involutive r0).injective

/-- `flipSignCoord r0` maps `signHypercube s` into `signHypercube s`. -/
theorem flipSignCoord_mem_signHypercube {s : ℕ} (r0 : Fin s) {v : Fin s → ℝ}
    (hv : v ∈ signHypercube s) :
    flipSignCoord r0 v ∈ signHypercube s := by
  rw [mem_signHypercube_iff] at hv ⊢
  intro r
  by_cases hr : r = r0
  · subst hr
    rcases hv r with h | h <;> simp [flipSignCoord, h]
  · simp [flipSignCoord, hr, hv r]

/-- Flipping coordinate `r0` shifts `∑ r, c r * v r` by `2 * c r0 * v r0`. -/
theorem linear_comb_sub_flipSignCoord {s : ℕ} (c : Fin s → ℝ) (r0 : Fin s) (v : Fin s → ℝ) :
    (∑ r : Fin s, c r * v r) - (∑ r : Fin s, c r * flipSignCoord r0 v r) =
      2 * c r0 * v r0 := by
  rw [← Finset.sum_sub_distrib]
  rw [Finset.sum_eq_single r0]
  · simp [flipSignCoord]
    ring
  · intro r _ hne
    simp [flipSignCoord, hne]
  · intro hnot
    exact absurd (Finset.mem_univ r0) hnot

/-- **Affine Hyperplane Half-Cube Non-Zero Support Lemma on `{-1, +1}^s`**:
For every `s ≥ 1`, every real coefficient vector `c : Fin s → ℝ` with `c ≠ 0`, and every
real constant offset `c0 : ℝ`, the affine linear form `(∑ r, c r * v r) + c0` is non-zero on
at least `2 ^ (s - 1)` vertices `v ∈ {-1, +1}^s`. -/
theorem signHypercube_affine_hyperplane_nonzero_card_ge {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ℝ) (hc : c ≠ 0) (c0 : ℝ) :
    2 ^ (s - 1) ≤
      ((signHypercube s).filter
        (fun v : Fin s → ℝ => (∑ r : Fin s, c r * v r) + c0 ≠ 0)).card := by
  have hex : ∃ r0 : Fin s, c r0 ≠ 0 := by
    simpa using Function.ne_iff.mp hc
  obtain ⟨r0, hcr0⟩ := hex
  let P : (Fin s → ℝ) → Prop := fun v => (∑ r : Fin s, c r * v r) + c0 ≠ 0
  let N : Finset (Fin s → ℝ) := (signHypercube s).filter P
  let Z : Finset (Fin s → ℝ) := (signHypercube s).filter (fun v => ¬ P v)
  have hpart : N.card + Z.card = 2 ^ s := by
    have h := card_filter_add_card_filter_not (signHypercube s) P
    rw [card_signHypercube] at h
    exact h
  have himg_sub : Z.image (flipSignCoord r0) ⊆ N := by
    intro w hw
    obtain ⟨v, hvZ, rfl⟩ := Finset.mem_image.mp hw
    have hv_mem : v ∈ signHypercube s := (Finset.mem_filter.mp hvZ).1
    have hv_zero : (∑ r : Fin s, c r * v r) + c0 = 0 :=
      not_not.mp (Finset.mem_filter.mp hvZ).2
    refine Finset.mem_filter.mpr ⟨flipSignCoord_mem_signHypercube r0 hv_mem, ?_⟩
    dsimp [P]
    intro hflip_zero
    have hdiff :
        ((∑ r : Fin s, c r * v r) + c0) -
          ((∑ r : Fin s, c r * flipSignCoord r0 v r) + c0) =
        2 * c r0 * v r0 := by
      linarith [linear_comb_sub_flipSignCoord c r0 v]
    rw [hv_zero, hflip_zero, sub_self] at hdiff
    have hvr0_ne : v r0 ≠ 0 := by
      rcases (mem_signHypercube_iff.mp hv_mem) r0 with h | h <;> linarith
    have hprod_ne : 2 * c r0 * v r0 ≠ 0 :=
      mul_ne_zero (mul_ne_zero (by norm_num) hcr0) hvr0_ne
    exact hprod_ne hdiff.symm
  have hZ_le_N : Z.card ≤ N.card := by
    calc
      Z.card = (Z.image (flipSignCoord r0)).card :=
        (Finset.card_image_of_injective Z (flipSignCoord_injective r0)).symm
      _ ≤ N.card := Finset.card_le_card himg_sub
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    have hs_eq : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hs_eq, Nat.pow_succ]
    ring
  change 2 ^ (s - 1) ≤ N.card
  omega

/-- **Homogeneous Hyperplane Half-Cube Non-Zero Support Theorem on `{-1, +1}^s`**:
For every `s ≥ 1` and every non-zero real coefficient vector `c : Fin s → ℝ` (`c ≠ 0`),
the coordinate linear combination `∑ r : Fin s, c r * v r` is non-zero on at least `2 ^ (s - 1)`
vertices `v ∈ signHypercube s = {-1, +1}^s`. -/
theorem signHypercube_hyperplane_nonzero_card_ge {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ℝ) (hc : c ≠ 0) :
    2 ^ (s - 1) ≤
      ((signHypercube s).filter
        (fun v : Fin s → ℝ => (∑ r : Fin s, c r * v r) ≠ 0)).card := by
  have h := signHypercube_affine_hyperplane_nonzero_card_ge hs c hc 0
  simpa using h

/-- **Exact `2 ^ (s - 1)` Sharpness Theorem for Pairwise Differences on `{-1, +1}^s`**:
For every `s ≥ 2` and any distinct coordinates `i0 ≠ j0` in `Fin s`, the non-zero pairwise
difference vector `c = e_{i0} - e_{j0}` (representing a coupled Brocard pair form) is non-zero
on **exact** `2 ^ (s - 1)` vertices of `{-1, +1}^s`, proving `2 ^ (s - 1)` is tight. -/
theorem signHypercube_pair_diff_nonzero_card_eq {s : ℕ} (hs : 2 ≤ s)
    (i0 j0 : Fin s) (hij : i0 ≠ j0) :
    let c : Fin s → ℝ :=
      fun r => (if r = i0 then (1 : ℝ) else 0) - (if r = j0 then (1 : ℝ) else 0)
    c ≠ 0 ∧
      ((signHypercube s).filter
        (fun v : Fin s → ℝ => (∑ r : Fin s, c r * v r) ≠ 0)).card = 2 ^ (s - 1) := by
  let c : Fin s → ℝ :=
    fun r => (if r = i0 then (1 : ℝ) else 0) - (if r = j0 then (1 : ℝ) else 0)
  have hci0 : c i0 = 1 := by simp [c, hij]
  have hc_ne : c ≠ 0 := by
    intro h0
    have : c i0 = 0 := congrFun h0 i0
    linarith
  have hsum_v : ∀ v : Fin s → ℝ, (∑ r : Fin s, c r * v r) = v i0 - v j0 := by
    intro v
    have hsplit :
        (∑ r : Fin s, c r * v r) =
          (∑ r : Fin s, (if r = i0 then (1 : ℝ) else 0) * v r) -
          (∑ r : Fin s, (if r = j0 then (1 : ℝ) else 0) * v r) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.sum_congr rfl fun r _ => ?_
      dsimp [c]
      ring
    have hs1 : (∑ r : Fin s, (if r = i0 then (1 : ℝ) else 0) * v r) = v i0 := by
      rw [Finset.sum_eq_single i0]
      · simp
      · intro r _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ i0) hnot
    have hs2 : (∑ r : Fin s, (if r = j0 then (1 : ℝ) else 0) * v r) = v j0 := by
      rw [Finset.sum_eq_single j0]
      · simp
      · intro r _ hne; simp [hne]
      · intro hnot; exact absurd (Finset.mem_univ j0) hnot
    rw [hsplit, hs1, hs2]
  let P : (Fin s → ℝ) → Prop := fun v => (∑ r : Fin s, c r * v r) ≠ 0
  let N : Finset (Fin s → ℝ) := (signHypercube s).filter P
  let Z : Finset (Fin s → ℝ) := (signHypercube s).filter (fun v => ¬ P v)
  have hge : 2 ^ (s - 1) ≤ N.card :=
    signHypercube_hyperplane_nonzero_card_ge (by omega) c hc_ne
  have hpart : N.card + Z.card = 2 ^ s := by
    have h := card_filter_add_card_filter_not (signHypercube s) P
    rw [card_signHypercube] at h
    exact h
  have himg_N_to_Z : N.image (flipSignCoord i0) ⊆ Z := by
    intro w hw
    obtain ⟨v, hvN, rfl⟩ := Finset.mem_image.mp hw
    have hv_mem : v ∈ signHypercube s := (Finset.mem_filter.mp hvN).1
    have hv_ne : v i0 - v j0 ≠ 0 := by
      have hp : P v := (Finset.mem_filter.mp hvN).2
      simpa [P, hsum_v v] using hp
    refine Finset.mem_filter.mpr ⟨flipSignCoord_mem_signHypercube i0 hv_mem, ?_⟩
    dsimp [P]
    rw [not_not, hsum_v (flipSignCoord i0 v)]
    have hfi : flipSignCoord i0 v i0 = -v i0 := by simp [flipSignCoord]
    have hfj : flipSignCoord i0 v j0 = v j0 := by simp [flipSignCoord, hij.symm]
    rw [hfi, hfj]
    rcases (mem_signHypercube_iff.mp hv_mem) i0 with hi | hi <;>
      rcases (mem_signHypercube_iff.mp hv_mem) j0 with hj | hj
    · exfalso; apply hv_ne; rw [hi, hj]; ring
    · rw [hi, hj]; ring
    · rw [hi, hj]; ring
    · exfalso; apply hv_ne; rw [hi, hj]; ring
  have hN_le_Z : N.card ≤ Z.card := by
    calc
      N.card = (N.image (flipSignCoord i0)).card :=
        (Finset.card_image_of_injective N (flipSignCoord_injective i0)).symm
      _ ≤ Z.card := Finset.card_le_card himg_N_to_Z
  have hpow : 2 ^ s = 2 * 2 ^ (s - 1) := by
    have hs_eq : s = (s - 1) + 1 := by omega
    conv_lhs => rw [hs_eq, Nat.pow_succ]
    ring
  refine ⟨hc_ne, ?_⟩
  change N.card = 2 ^ (s - 1)
  omega

/-- Sign character `false ↦ -1`, `true ↦ +1` on `Bool`. -/
def boolToRealSign (b : Bool) : ℝ :=
  if b then 1 else -1

/-- Companion Boolean-hypercube formulation (`Fin s → Bool`): for every `s ≥ 1` and non-zero
`c : Fin s → ℝ`, `∑ r, c r * boolToRealSign (b r)` is non-zero on at least `2 ^ (s - 1)`
vertices `b : Fin s → Bool`. -/
theorem boolHypercube_hyperplane_nonzero_card_ge {s : ℕ} (hs : 1 ≤ s)
    (c : Fin s → ℝ) (hc : c ≠ 0) :
    2 ^ (s - 1) ≤
      ((Finset.univ : Finset (Fin s → Bool)).filter
        (fun b : Fin s → Bool =>
          (∑ r : Fin s, c r * boolToRealSign (b r)) ≠ 0)).card := by
  let psi : (Fin s → Bool) → (Fin s → ℝ) := fun b r => boolToRealSign (b r)
  have hpsi_inj : Function.Injective psi := by
    intro b1 b2 h
    funext r
    have hr : boolToRealSign (b1 r) = boolToRealSign (b2 r) := congrFun h r
    cases h1 : b1 r <;> cases h2 : b2 r
    · rfl
    · exfalso; simp [boolToRealSign, h1, h2] at hr; norm_num at hr
    · exfalso; simp [boolToRealSign, h1, h2] at hr; norm_num at hr
    · rfl
  have hpsi_surj : ∀ v ∈ signHypercube s, ∃ b : Fin s → Bool, psi b = v := by
    intro v hv
    refine ⟨fun r => decide (v r = 1), ?_⟩
    funext r
    rcases (mem_signHypercube_iff.mp hv) r with h | h
    · have hne : (-1 : ℝ) ≠ 1 := by norm_num
      simp [psi, boolToRealSign, h, hne]
    · simp [psi, boolToRealSign, h]
  let B_nz : Finset (Fin s → Bool) :=
    (Finset.univ : Finset (Fin s → Bool)).filter
      (fun b : Fin s → Bool => (∑ r : Fin s, c r * boolToRealSign (b r)) ≠ 0)
  let V_nz : Finset (Fin s → ℝ) :=
    (signHypercube s).filter (fun v : Fin s → ℝ => (∑ r : Fin s, c r * v r) ≠ 0)
  have himg_sup : V_nz ⊆ B_nz.image psi := by
    intro v hv
    have hv_mem : v ∈ signHypercube s := (Finset.mem_filter.mp hv).1
    have hv_ne : (∑ r : Fin s, c r * v r) ≠ 0 := (Finset.mem_filter.mp hv).2
    obtain ⟨b, rfl⟩ := hpsi_surj v hv_mem
    refine Finset.mem_image.mpr ⟨b, ?_, rfl⟩
    exact Finset.mem_filter.mpr ⟨Finset.mem_univ b, hv_ne⟩
  have hle : V_nz.card ≤ B_nz.card := by
    calc
      V_nz.card ≤ (B_nz.image psi).card := Finset.card_le_card himg_sup
      _ = B_nz.card := Finset.card_image_of_injective B_nz hpsi_inj
  exact le_trans (signHypercube_hyperplane_nonzero_card_ge hs c hc) hle

end SignHypercubeHyperplane

/-! ### 9. General `s`-Tuple `2^s`-Way Pairwise-Coprime Splitting & End-to-End Cluster Cut-Weight Bounds -/

section GeneralSTupleSplitting

/-- Helper lemma: for a pairwise-coprime family `w : ι → ℕ` of positive integers, the number of
distinct prime factors of `∏ i ∈ S, w i` equals `∑ i ∈ S, (w i).primeFactors.card`. -/
theorem card_primeFactors_prod_of_pairwise_coprime {ι : Type*} [DecidableEq ι]
    (S : Finset ι) (w : ι → ℕ)
    (hpos : ∀ i ∈ S, 1 ≤ w i)
    (hcop : ∀ i ∈ S, ∀ j ∈ S, i ≠ j → Nat.Coprime (w i) (w j)) :
    (∏ i ∈ S, w i).primeFactors.card = ∑ i ∈ S, (w i).primeFactors.card := by
  induction S using Finset.induction_on with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.sum_insert ha]
    have hwa_ne : w a ≠ 0 := by
      have := hpos a (Finset.mem_insert_self a s); omega
    have hprod_pos : 0 < ∏ i ∈ s, w i :=
      Finset.prod_pos fun i hi => by have := hpos i (Finset.mem_insert_of_mem hi); omega
    have hprod_ne : (∏ i ∈ s, w i) ≠ 0 := Nat.pos_iff_ne_zero.mp hprod_pos
    have hcop_as : Nat.Coprime (w a) (∏ i ∈ s, w i) :=
      Nat.Coprime.prod_right fun i hi =>
        hcop a (Finset.mem_insert_self a s) i (Finset.mem_insert_of_mem hi) (fun h => ha (h ▸ hi))
    rw [Nat.primeFactors_mul hwa_ne hprod_ne,
      Finset.card_union_of_disjoint hcop_as.disjoint_primeFactors]
    rw [ih (fun i hi => hpos i (Finset.mem_insert_of_mem hi))
      (fun i hi j hj hij =>
        hcop i (Finset.mem_insert_of_mem hi) j (Finset.mem_insert_of_mem hj) hij)]

/-- **General `2^s`-Way Pairwise-Coprime Hypercube Splitting Theorem**:
For every `s : ℕ`, positive integer `M ≥ 1`, and `s` coprime factor pairs `(A r, B r)` with
`M ∣ A r * B r`, `M` splits into `2^s` positive pairwise-coprime factors `w : (Fin s → Bool) → ℕ`
whose coordinate half-cube products divide `A r` (on `b r = false`) and `B r` (on `b r = true`). -/
theorem coprime_hypercube_splitting :
    ∀ {s : ℕ} {M : ℕ}, 1 ≤ M →
      ∀ (A B : Fin s → ℕ),
        (∀ r, Nat.Coprime (A r) (B r)) →
        (∀ r, M ∣ A r * B r) →
        ∃ w : (Fin s → Bool) → ℕ,
          (∀ b, 1 ≤ w b) ∧
          (∀ b c, b ≠ c → Nat.Coprime (w b) (w c)) ∧
          (∏ b : Fin s → Bool, w b) = M ∧
          (∀ r : Fin s,
            (∏ b ∈ Finset.univ.filter (fun b : Fin s → Bool => b r = false), w b) ∣ A r) ∧
          (∀ r : Fin s,
            (∏ b ∈ Finset.univ.filter (fun b : Fin s → Bool => b r = true), w b) ∣ B r)
  | 0, M, hM, A, B, _, _ => by
    refine ⟨fun _ => M, fun _ => hM, ?_, ?_, fun r => Fin.elim0 r, fun r => Fin.elim0 r⟩
    · intro b c hne
      exact absurd (Subsingleton.elim b c) hne
    · simp
  | s + 1, M, hM, A, B, hcop, hdvd => by
    let M0 : ℕ := Nat.gcd M (A 0)
    let M1 : ℕ := Nat.gcd M (B 0)
    have hM_split : M = M0 * M1 :=
      eq_gcd_mul_gcd_of_coprime_of_dvd_mul (hcop 0) (hdvd 0)
    have hM0_pos : 1 ≤ M0 := by
      by_contra h0
      have : M0 = 0 := by omega
      rw [this, Nat.zero_mul] at hM_split
      omega
    have hM1_pos : 1 ≤ M1 := by
      by_contra h0
      have : M1 = 0 := by omega
      rw [this, Nat.mul_zero] at hM_split
      omega
    have hM0_dvd_A0 : M0 ∣ A 0 := Nat.gcd_dvd_right M (A 0)
    have hM1_dvd_B0 : M1 ∣ B 0 := Nat.gcd_dvd_right M (B 0)
    have hM0_dvd_M : M0 ∣ M := Nat.gcd_dvd_left M (A 0)
    have hM1_dvd_M : M1 ∣ M := Nat.gcd_dvd_left M (B 0)
    have hcop_M0_M1 : Nat.Coprime M0 M1 :=
      coprime_of_dvd_of_dvd (hcop 0) hM0_dvd_A0 hM1_dvd_B0
    obtain ⟨w0, hw0_pos, hw0_cop, hw0_prod, hw0_A, hw0_B⟩ :=
      coprime_hypercube_splitting hM0_pos (fun r : Fin s => A r.succ) (fun r : Fin s => B r.succ)
        (fun r => hcop r.succ) (fun r => dvd_trans hM0_dvd_M (hdvd r.succ))
    obtain ⟨w1, hw1_pos, hw1_cop, hw1_prod, hw1_A, hw1_B⟩ :=
      coprime_hypercube_splitting hM1_pos (fun r : Fin s => A r.succ) (fun r : Fin s => B r.succ)
        (fun r => hcop r.succ) (fun r => dvd_trans hM1_dvd_M (hdvd r.succ))
    let tail : (Fin (s + 1) → Bool) → (Fin s → Bool) := fun b r => b r.succ
    let w : (Fin (s + 1) → Bool) → ℕ := fun b =>
      if b 0 = false then w0 (tail b) else w1 (tail b)
    have hw_pos : ∀ b, 1 ≤ w b := by
      intro b
      dsimp [w]
      split_ifs
      · exact hw0_pos (tail b)
      · exact hw1_pos (tail b)
    have hw0_dvd_M0 : ∀ b', w0 b' ∣ M0 := fun b' => by
      rw [← hw0_prod]
      exact Finset.dvd_prod_of_mem w0 (Finset.mem_univ b')
    have hw1_dvd_M1 : ∀ b', w1 b' ∣ M1 := fun b' => by
      rw [← hw1_prod]
      exact Finset.dvd_prod_of_mem w1 (Finset.mem_univ b')
    have hw_cop : ∀ b c, b ≠ c → Nat.Coprime (w b) (w c) := by
      intro b c hne
      dsimp [w]
      cases hb0 : b 0 <;> cases hc0 : c 0
      · simp only [↓reduceIte]
        apply hw0_cop
        intro htail
        apply hne
        funext i
        refine Fin.cases ?_ ?_ i
        · rw [hb0, hc0]
        · intro r; exact congrFun htail r
      · simp only [↓reduceIte, Bool.true_eq_false]
        exact coprime_of_dvd_of_dvd hcop_M0_M1 (hw0_dvd_M0 (tail b)) (hw1_dvd_M1 (tail c))
      · simp only [↓reduceIte, Bool.true_eq_false]
        exact (coprime_of_dvd_of_dvd hcop_M0_M1 (hw0_dvd_M0 (tail c)) (hw1_dvd_M1 (tail b))).symm
      · simp only [↓reduceIte, Bool.true_eq_false]
        apply hw1_cop
        intro htail
        apply hne
        funext i
        refine Fin.cases ?_ ?_ i
        · rw [hb0, hc0]
        · intro r; exact congrFun htail r
    -- Reindexing helper for any predicate `P : (Fin s → Bool) → Prop` on the tail
    have hprod_false :
        ∀ (P : (Fin s → Bool) → Prop) [DecidablePred P],
          (∏ b ∈ Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = false ∧ P (tail b)), w b) =
            ∏ b' ∈ Finset.univ.filter P, w0 b' := by
      intro P _
      let emb : (Fin s → Bool) → (Fin (s + 1) → Bool) := fun b' => Fin.cons false b'
      have hemb_inj : Function.Injective emb := by
        intro a b h
        funext r
        have := congrFun h r.succ
        simpa [emb] using this
      have hset :
          Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = false ∧ P (tail b)) =
            (Finset.univ.filter P).image emb := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hb0, hP⟩
          refine ⟨tail b, hP, ?_⟩
          funext i
          refine Fin.cases ?_ ?_ i
          · simpa [emb] using hb0.symm
          · intro r; simp [emb, tail]
        · rintro ⟨b', hP, rfl⟩
          refine ⟨by simp [emb], ?_⟩
          have htail : tail (emb b') = b' := by funext r; simp [emb, tail]
          rw [htail]; exact hP
      rw [hset, Finset.prod_image (fun a _ b _ h => hemb_inj h)]
      refine Finset.prod_congr rfl fun b' _ => ?_
      have htail : tail (emb b') = b' := by funext r; simp [emb, tail]
      simp [w, emb, htail]
    have hprod_true :
        ∀ (P : (Fin s → Bool) → Prop) [DecidablePred P],
          (∏ b ∈ Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = true ∧ P (tail b)), w b) =
            ∏ b' ∈ Finset.univ.filter P, w1 b' := by
      intro P _
      let emb : (Fin s → Bool) → (Fin (s + 1) → Bool) := fun b' => Fin.cons true b'
      have hemb_inj : Function.Injective emb := by
        intro a b h
        funext r
        have := congrFun h r.succ
        simpa [emb] using this
      have hset :
          Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = true ∧ P (tail b)) =
            (Finset.univ.filter P).image emb := by
        ext b
        simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.mem_image]
        constructor
        · rintro ⟨hb0, hP⟩
          refine ⟨tail b, hP, ?_⟩
          funext i
          refine Fin.cases ?_ ?_ i
          · simpa [emb] using hb0.symm
          · intro r; simp [emb, tail]
        · rintro ⟨b', hP, rfl⟩
          refine ⟨by simp [emb], ?_⟩
          have htail : tail (emb b') = b' := by funext r; simp [emb, tail]
          rw [htail]; exact hP
      rw [hset, Finset.prod_image (fun a _ b _ h => hemb_inj h)]
      refine Finset.prod_congr rfl fun b' _ => ?_
      have htail : tail (emb b') = b' := by funext r; simp [emb, tail]
      simp [w, emb, htail]
    have hprod_0_false :
        (∏ b ∈ Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = false), w b) = M0 := by
      have h := hprod_false (fun _ => True)
      simpa [hw0_prod] using h
    have hprod_0_true :
        (∏ b ∈ Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = true), w b) = M1 := by
      have h := hprod_true (fun _ => True)
      simpa [hw1_prod] using h
    have hw_prod : (∏ b : Fin (s + 1) → Bool, w b) = M := by
      have hpart :=
        Finset.prod_filter_mul_prod_filter_not (Finset.univ : Finset (Fin (s + 1) → Bool))
          (fun b => b 0 = false) w
      have hnot :
          (Finset.univ.filter (fun b : Fin (s + 1) → Bool => ¬ b 0 = false)) =
            Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = true) := by
        ext b; simp
      rw [hnot, hprod_0_false, hprod_0_true] at hpart
      rw [← hpart, hM_split]
    have hw_A : ∀ r : Fin (s + 1),
        (∏ b ∈ Finset.univ.filter (fun b : Fin (s + 1) → Bool => b r = false), w b) ∣ A r := by
      intro r
      refine Fin.cases ?_ ?_ r
      · rw [hprod_0_false]; exact hM0_dvd_A0
      · intro r'
        have hpart :=
          Finset.prod_filter_mul_prod_filter_not
            (Finset.univ.filter (fun b : Fin (s + 1) → Bool => b r'.succ = false))
            (fun b => b 0 = false) w
        have h1 :
            (Finset.univ.filter (fun b : Fin (s + 1) → Bool => b r'.succ = false)).filter
              (fun b => b 0 = false) =
            Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = false ∧ tail b r' = false) := by
          ext b; simp [tail, and_comm]
        have h2 :
            (Finset.univ.filter (fun b : Fin (s + 1) → Bool => b r'.succ = false)).filter
              (fun b => ¬ b 0 = false) =
            Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = true ∧ tail b r' = false) := by
          ext b; simp [tail, and_comm]
        rw [h1, h2, hprod_false (fun b' => b' r' = false),
          hprod_true (fun b' => b' r' = false)] at hpart
        rw [← hpart]
        have hd0 : (∏ b' ∈ Finset.univ.filter (fun b' : Fin s → Bool => b' r' = false), w0 b') ∣ M0 := by
          rw [← hw0_prod]
          exact Finset.prod_dvd_prod_of_subset _ _ w0 (Finset.filter_subset _ _)
        have hd1 : (∏ b' ∈ Finset.univ.filter (fun b' : Fin s → Bool => b' r' = false), w1 b') ∣ M1 := by
          rw [← hw1_prod]
          exact Finset.prod_dvd_prod_of_subset _ _ w1 (Finset.filter_subset _ _)
        exact (coprime_of_dvd_of_dvd hcop_M0_M1 hd0 hd1).mul_dvd_of_dvd_of_dvd (hw0_A r') (hw1_A r')
    have hw_B : ∀ r : Fin (s + 1),
        (∏ b ∈ Finset.univ.filter (fun b : Fin (s + 1) → Bool => b r = true), w b) ∣ B r := by
      intro r
      refine Fin.cases ?_ ?_ r
      · rw [hprod_0_true]; exact hM1_dvd_B0
      · intro r'
        have hpart :=
          Finset.prod_filter_mul_prod_filter_not
            (Finset.univ.filter (fun b : Fin (s + 1) → Bool => b r'.succ = true))
            (fun b => b 0 = false) w
        have h1 :
            (Finset.univ.filter (fun b : Fin (s + 1) → Bool => b r'.succ = true)).filter
              (fun b => b 0 = false) =
            Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = false ∧ tail b r' = true) := by
          ext b; simp [tail, and_comm]
        have h2 :
            (Finset.univ.filter (fun b : Fin (s + 1) → Bool => b r'.succ = true)).filter
              (fun b => ¬ b 0 = false) =
            Finset.univ.filter (fun b : Fin (s + 1) → Bool => b 0 = true ∧ tail b r' = true) := by
          ext b; simp [tail, and_comm]
        rw [h1, h2, hprod_false (fun b' => b' r' = true),
          hprod_true (fun b' => b' r' = true)] at hpart
        rw [← hpart]
        have hd0 : (∏ b' ∈ Finset.univ.filter (fun b' : Fin s → Bool => b' r' = true), w0 b') ∣ M0 := by
          rw [← hw0_prod]
          exact Finset.prod_dvd_prod_of_subset _ _ w0 (Finset.filter_subset _ _)
        have hd1 : (∏ b' ∈ Finset.univ.filter (fun b' : Fin s → Bool => b' r' = true), w1 b') ∣ M1 := by
          rw [← hw1_prod]
          exact Finset.prod_dvd_prod_of_subset _ _ w1 (Finset.filter_subset _ _)
        exact (coprime_of_dvd_of_dvd hcop_M0_M1 hd0 hd1).mul_dvd_of_dvd_of_dvd (hw0_B r') (hw1_B r')
    exact ⟨w, hw_pos, hw_cop, hw_prod, hw_A, hw_B⟩

/-- **General `s`-Tuple Brocard Cluster `2^s`-Way Hypercube Splitting Theorem**:
For any `s` Brocard solutions `(n r)! + 1 = (x r)^2` (`4 ≤ n r`) with base minimum `n r0 ≤ n r`,
there exist odd-factorizations `x r = 2 * A r + 1` and a `2^s`-way pairwise-coprime splitting
`w : (Fin s → Bool) → ℕ` of `(n r0)! / 4` such that for every ordered pair `(i, j)` (`i ≠ j`),
the ordered cut product `∏ b ∈ hypercubeOrderedCut s i j, w b` divides `Nat.gcd (A i + 1) (A j)`. -/
theorem brocard_s_tuple_hypercube_splitting {s : ℕ}
    (n x : Fin s → ℕ) (r0 : Fin s)
    (h4 : ∀ r, 4 ≤ n r) (hmin : ∀ r, n r0 ≤ n r)
    (hsol : ∀ r, (n r) ! + 1 = (x r) ^ 2) :
    ∃ (A : Fin s → ℕ) (w : (Fin s → Bool) → ℕ),
      (∀ r, 1 ≤ A r ∧ x r = 2 * A r + 1 ∧ 4 * A r * (A r + 1) = (n r) !) ∧
      (∀ b, 1 ≤ w b) ∧
      (∀ b c, b ≠ c → Nat.Coprime (w b) (w c)) ∧
      4 * (∏ b : Fin s → Bool, w b) = (n r0) ! ∧
      (∏ b : Fin s → Bool, w b) = (n r0) ! / 4 ∧
      (∀ r : Fin s,
        (∏ b ∈ Finset.univ.filter (fun b : Fin s → Bool => b r = false), w b) ∣ A r) ∧
      (∀ r : Fin s,
        (∏ b ∈ Finset.univ.filter (fun b : Fin s → Bool => b r = true), w b) ∣ A r + 1) ∧
      (∀ (i j : Fin s), i ≠ j →
        (∏ b ∈ hypercubeOrderedCut s i j, w b) ∣ Nat.gcd (A i + 1) (A j)) := by
  have hexA : ∀ r : Fin s, ∃ a : ℕ, 1 ≤ a ∧ x r = 2 * a + 1 ∧ 4 * a * (a + 1) = (n r) ! :=
    fun r => brocard_odd_factorization (h4 r) (hsol r)
  choose A hA using hexA
  let M : ℕ := A r0 * (A r0 + 1)
  have hM_pos : 1 ≤ M := by
    have h1 := (hA r0).1
    dsimp [M]
    nlinarith
  have hdvd : ∀ r : Fin s, M ∣ A r * (A r + 1) := by
    intro r
    have hfac_dvd : (n r0) ! ∣ (n r) ! := Nat.factorial_dvd_factorial (hmin r)
    rw [← (hA r0).2.2, ← (hA r).2.2] at hfac_dvd
    have h4mul : 4 * M ∣ 4 * (A r * (A r + 1)) := by
      simpa [M, Nat.mul_assoc] using hfac_dvd
    exact (Nat.mul_dvd_mul_iff_left (by decide : 0 < 4)).mp h4mul
  have hcop : ∀ r : Fin s, Nat.Coprime (A r) (A r + 1) := fun r => by simp
  obtain ⟨w, hw_pos, hw_cop, hw_prod, hw_A, hw_B⟩ :=
    coprime_hypercube_splitting hM_pos A (fun r => A r + 1) hcop hdvd
  have h4prod : 4 * (∏ b : Fin s → Bool, w b) = (n r0) ! := by
    rw [hw_prod]
    simpa [M, Nat.mul_assoc] using (hA r0).2.2
  have hdiv4 : (∏ b : Fin s → Bool, w b) = (n r0) ! / 4 := by
    rw [← h4prod]
    exact (Nat.mul_div_cancel_left _ (by decide : 0 < 4)).symm
  have hcut_dvd : ∀ (i j : Fin s), i ≠ j →
      (∏ b ∈ hypercubeOrderedCut s i j, w b) ∣ Nat.gcd (A i + 1) (A j) := by
    intro i j _
    apply Nat.dvd_gcd
    · have hsub : hypercubeOrderedCut s i j ⊆
          Finset.univ.filter (fun b : Fin s → Bool => b i = true) := by
        intro b hb
        simp only [hypercubeOrderedCut, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb.1
      exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ w hsub) (hw_B i)
    · have hsub : hypercubeOrderedCut s i j ⊆
          Finset.univ.filter (fun b : Fin s → Bool => b j = false) := by
        intro b hb
        simp only [hypercubeOrderedCut, Finset.mem_filter, Finset.mem_univ, true_and] at hb ⊢
        exact hb.2
      exact dvd_trans (Finset.prod_dvd_prod_of_subset _ _ w hsub) (hw_A j)
  exact ⟨A, w, hA, hw_pos, hw_cop, h4prod, hdiv4, hw_A, hw_B, hcut_dvd⟩

/-- **End-to-End `s`-Tuple Brocard Cluster Log-Height & Prime-Support Minimax Theorem**:
For any `s ≥ 2` Brocard solutions `(n r)! + 1 = (x r)^2` (`4 ≤ n r0 ≤ n r`), the `2^s`-way
pairwise-coprime splitting `w` of `(n r0)! / 4` admits:
1. An ordered pair `(i1, j1)` (`i1 ≠ j1`) whose cut product `W1 ∣ Nat.gcd (A i1 + 1) (A j1)`
   has logarithmic height at most `⌊s / 2⌋ * ⌈s / 2⌉ / (s * (s - 1)) * Real.log ((n r0)! / 4)`;
2. An ordered pair `(i2, j2)` (`i2 ≠ j2`) whose cut product `W2 ∣ Nat.gcd (A i2 + 1) (A j2)`
   has distinct prime-factor count `ω(W2) ≤ ⌊s / 2⌋ * ⌈s / 2⌉ / (s * (s - 1)) * ω((n r0)! / 4)`. -/
theorem brocard_s_tuple_cut_log_and_prime_minimax {s : ℕ} (hs : 2 ≤ s)
    (n x : Fin s → ℕ) (r0 : Fin s)
    (h4 : ∀ r, 4 ≤ n r) (hmin : ∀ r, n r0 ≤ n r)
    (hsol : ∀ r, (n r) ! + 1 = (x r) ^ 2) :
    ∃ (A : Fin s → ℕ) (w : (Fin s → Bool) → ℕ),
      (∀ r, 1 ≤ A r ∧ x r = 2 * A r + 1 ∧ 4 * A r * (A r + 1) = (n r) !) ∧
      (∀ b, 1 ≤ w b) ∧
      (∀ b c, b ≠ c → Nat.Coprime (w b) (w c)) ∧
      (∏ b : Fin s → Bool, w b) = (n r0) ! / 4 ∧
      (∃ i1 j1 : Fin s, i1 ≠ j1 ∧
        (∏ b ∈ hypercubeOrderedCut s i1 j1, w b) ∣ Nat.gcd (A i1 + 1) (A j1) ∧
        Real.log ((∏ b ∈ hypercubeOrderedCut s i1 j1, w b : ℕ) : ℝ) ≤
          (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) *
            Real.log (((n r0) ! / 4 : ℕ) : ℝ)) ∧
      (∃ i2 j2 : Fin s, i2 ≠ j2 ∧
        (∏ b ∈ hypercubeOrderedCut s i2 j2, w b) ∣ Nat.gcd (A i2 + 1) (A j2) ∧
        (((∏ b ∈ hypercubeOrderedCut s i2 j2, w b).primeFactors.card : ℕ) : ℝ) ≤
          (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) *
            ((((n r0) ! / 4).primeFactors.card : ℕ) : ℝ)) := by
  obtain ⟨A, w, hA, hw_pos, hw_cop, _, hdiv4, _, _, hcut_dvd⟩ :=
    brocard_s_tuple_hypercube_splitting n x r0 h4 hmin hsol
  -- Part 1: Log-height minimax cut
  let L_log : (Fin s → Bool) → ℝ := fun b => Real.log ((w b : ℕ) : ℝ)
  have hL_log_nonneg : ∀ b, 0 ≤ L_log b := by
    intro b
    have h1 : (1 : ℝ) ≤ ((w b : ℕ) : ℝ) := by exact_mod_cast hw_pos b
    exact Real.log_nonneg h1
  obtain ⟨i1, j1, hij1, hlog_le⟩ :=
    exists_hypercube_ordered_cut_le_minimax hs L_log hL_log_nonneg
  have hlog_prod : ∀ S : Finset (Fin s → Bool),
      Real.log ((∏ b ∈ S, w b : ℕ) : ℝ) = ∑ b ∈ S, L_log b := by
    intro S
    rw [Nat.cast_prod, Real.log_prod]
    intro b _
    have h1 : (1 : ℝ) ≤ ((w b : ℕ) : ℝ) := by exact_mod_cast hw_pos b
    linarith
  have hlog_cut :
      Real.log ((∏ b ∈ hypercubeOrderedCut s i1 j1, w b : ℕ) : ℝ) ≤
        (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) *
          Real.log (((n r0) ! / 4 : ℕ) : ℝ) := by
    rw [hlog_prod, ← hdiv4, hlog_prod]
    exact hlog_le
  -- Part 2: Prime-support count minimax cut
  let L_pf : (Fin s → Bool) → ℝ := fun b => (((w b).primeFactors.card : ℕ) : ℝ)
  have hL_pf_nonneg : ∀ b, 0 ≤ L_pf b := fun b => Nat.cast_nonneg _
  obtain ⟨i2, j2, hij2, hpf_le⟩ :=
    exists_hypercube_ordered_cut_le_minimax hs L_pf hL_pf_nonneg
  have hpf_prod : ∀ S : Finset (Fin s → Bool),
      (((∏ b ∈ S, w b).primeFactors.card : ℕ) : ℝ) = ∑ b ∈ S, L_pf b := by
    intro S
    rw [card_primeFactors_prod_of_pairwise_coprime S w (fun b _ => hw_pos b)
      (fun b _ c _ hne => hw_cop b c hne)]
    push_cast
    rfl
  have hpf_cut :
      (((∏ b ∈ hypercubeOrderedCut s i2 j2, w b).primeFactors.card : ℕ) : ℝ) ≤
        (((s / 2) * ((s + 1) / 2) : ℕ) : ℝ) / ((s * (s - 1) : ℕ) : ℝ) *
          ((((n r0) ! / 4).primeFactors.card : ℕ) : ℝ) := by
    rw [hpf_prod, ← hdiv4, hpf_prod]
    exact hpf_le
  exact ⟨A, w, hA, hw_pos, hw_cop, hdiv4,
    ⟨i1, j1, hij1, hcut_dvd i1 j1 hij1, hlog_cut⟩,
    ⟨i2, j2, hij2, hcut_dvd i2 j2 hij2, hpf_cut⟩⟩

end GeneralSTupleSplitting

/-! ### 10. Window-Prime Wilson-QR Decoupling, Boundary Wilson Locking, `β = 6` Filter & `β = 1` Local Obstructions -/

section WindowWilsonAndBeta1

/-- Elementary factorial product identity `∏ j ∈ Finset.range m, (j + 1) = m!`. -/
theorem prod_range_add_one_eq_fac (m : ℕ) :
    (∏ j ∈ Finset.range m, (j + 1)) = m ! := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.prod_range_succ, ih, Nat.factorial_succ, Nat.mul_comm]

/-- Modulo a prime `p`, the falling product `fallingProd (p - 1) (k - 1)` (`1 ≤ k ≤ p`)
equals `(-1)^(k - 1) * (k - 1)!` in `ZMod p`. -/
theorem wilson_fallingProd_zmod {p k : ℕ} [Fact (Nat.Prime p)]
    (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    ((fallingProd (p - 1) (k - 1) : ℕ) : ZMod p) =
      (-1 : ZMod p) ^ (k - 1) * (((k - 1) ! : ℕ) : ZMod p) := by
  rw [fallingProd, Nat.cast_prod]
  have hcast : ∀ j ∈ Finset.range (k - 1),
      ((p - 1 - j : ℕ) : ZMod p) = (-1 : ZMod p) * ((j + 1 : ℕ) : ZMod p) := by
    intro j hj
    have hj_lt : j < k - 1 := Finset.mem_range.mp hj
    have hadd : (p - 1 - j) + (j + 1) = p := by omega
    have hsum : ((p - 1 - j : ℕ) : ZMod p) + ((j + 1 : ℕ) : ZMod p) = 0 := by
      have h0 : (((p - 1 - j) + (j + 1) : ℕ) : ZMod p) = (p : ZMod p) := by rw [hadd]
      simpa [Nat.cast_add, ZMod.natCast_self] using h0
    calc
      ((p - 1 - j : ℕ) : ZMod p) = -((j + 1 : ℕ) : ZMod p) := eq_neg_of_add_eq_zero_left hsum
      _ = (-1 : ZMod p) * ((j + 1 : ℕ) : ZMod p) := by ring
  rw [Finset.prod_congr rfl hcast, Finset.prod_mul_distrib, Finset.prod_const,
    Finset.card_range, ← Nat.cast_prod, prod_range_add_one_eq_fac]

/-- **Wilson Shifted-Factorial Congruence**: for every prime `p` and `1 ≤ k ≤ p`,
`(k - 1)! * (p - k)! ≡ (-1)^k (mod p)` in `ZMod p`. -/
theorem wilson_shifted_factorial_zmod {p k : ℕ} [Fact (Nat.Prime p)]
    (hk1 : 1 ≤ k) (hkp : k ≤ p) :
    (((k - 1) ! : ℕ) : ZMod p) * (((p - k) ! : ℕ) : ZMod p) = (-1 : ZMod p) ^ k := by
  have hmul_nat : fallingProd (p - 1) (k - 1) * (p - k) ! = (p - 1) ! := by
    have h := fallingProd_mul_factorial (n := p - 1) (beta := k - 1) (by omega)
    have hsub : (p - 1) - (k - 1) = p - k := by omega
    rwa [hsub] at h
  have hmul_z :
      ((fallingProd (p - 1) (k - 1) : ℕ) : ZMod p) * (((p - k) ! : ℕ) : ZMod p) = -1 := by
    have hcast :
        (((fallingProd (p - 1) (k - 1) * (p - k) ! : ℕ)) : ZMod p) = (((p - 1) ! : ℕ) : ZMod p) := by
      rw [hmul_nat]
    rw [Nat.cast_mul, ZMod.wilsons_lemma p] at hcast
    exact hcast
  rw [wilson_fallingProd_zmod hk1 hkp] at hmul_z
  have hsq : (-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1) = 1 := by
    rw [← mul_pow]
    norm_num
  have hpow : (-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) = (-1 : ZMod p) ^ k := by
    have hk_eq : k = (k - 1) + 1 := by omega
    conv_rhs => rw [hk_eq, pow_succ]
  calc
    (((k - 1) ! : ℕ) : ZMod p) * (((p - k) ! : ℕ) : ZMod p)
        = ((-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) ^ (k - 1)) *
            ((((k - 1) ! : ℕ) : ZMod p) * (((p - k) ! : ℕ) : ZMod p)) := by rw [hsq, one_mul]
    _ = (-1 : ZMod p) ^ (k - 1) *
          (((-1 : ZMod p) ^ (k - 1) * (((k - 1) ! : ℕ) : ZMod p)) *
            (((p - k) ! : ℕ) : ZMod p)) := by ring
    _ = (-1 : ZMod p) ^ (k - 1) * (-1 : ZMod p) := by rw [hmul_z]
    _ = (-1 : ZMod p) ^ k := hpow

/-- **Window-Prime Wilson-QR Decoupling Theorem**:
Whenever a prime `p` lies at offset `k` (`1 ≤ k ≤ p`) above a Brocard solution `(p - k)! + 1 = y^2`,
Wilson's theorem decouples `p` completely from any upper Brocard solution `x` and forces:
1. `(k - 1)! * (y^2 - 1) = (-1)^k` in `ZMod p`;
2. `((k - 1)! + (-1)^k) * (k - 1)!` is a square (`IsSquare`) in `ZMod p`. -/
theorem brocard_window_prime_wilson_qr_decoupling {p k y : ℕ}
    (hp : Nat.Prime p) (hk1 : 1 ≤ k) (hkp : k ≤ p)
    (hy : (p - k) ! + 1 = y ^ 2) :
    (((k - 1) ! : ℕ) : ZMod p) * ((y : ZMod p) ^ 2 - 1) = (-1 : ZMod p) ^ k ∧
      IsSquare (((((k - 1) ! : ℕ) : ZMod p) + (-1 : ZMod p) ^ k) *
        (((k - 1) ! : ℕ) : ZMod p)) := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hfac_z : (((p - k) ! : ℕ) : ZMod p) = (y : ZMod p) ^ 2 - 1 := by
    have hcast : (((p - k) ! + 1 : ℕ) : ZMod p) = ((y ^ 2 : ℕ) : ZMod p) := by rw [hy]
    push_cast at hcast
    exact eq_sub_of_add_eq hcast
  have hcong : (((k - 1) ! : ℕ) : ZMod p) * ((y : ZMod p) ^ 2 - 1) = (-1 : ZMod p) ^ k := by
    rw [← hfac_z]
    exact wilson_shifted_factorial_zmod hk1 hkp
  refine ⟨hcong, ⟨(((k - 1) ! : ℕ) : ZMod p) * (y : ZMod p), ?_⟩⟩
  calc
    ((((k - 1) ! : ℕ) : ZMod p) + (-1 : ZMod p) ^ k) * (((k - 1) ! : ℕ) : ZMod p)
        = ((((k - 1) ! : ℕ) : ZMod p) +
            (((k - 1) ! : ℕ) : ZMod p) * ((y : ZMod p) ^ 2 - 1)) *
            (((k - 1) ! : ℕ) : ZMod p) := by rw [← hcong]
    _ = ((((k - 1) ! : ℕ) : ZMod p) * (y : ZMod p)) *
          ((((k - 1) ! : ℕ) : ZMod p) * (y : ZMod p)) := by ring

/-- **Boundary Wilson-Prime Locking Theorem**:
If `p` is prime and `(p - 1)! + 1 = y^2`, then `p^2 ∣ (p - 1)! + 1` (i.e., `p` is a Wilson prime). -/
theorem wilson_prime_of_brocard_pred_prime {p y : ℕ}
    (hp : Nat.Prime p) (hy : (p - 1) ! + 1 = y ^ 2) :
    p ^ 2 ∣ (p - 1) ! + 1 := by
  have : Fact (Nat.Prime p) := ⟨hp⟩
  have hz : (((p - 1) ! + 1 : ℕ) : ZMod p) = 0 := by
    push_cast
    rw [ZMod.wilsons_lemma p]
    ring
  have hdvd : p ∣ (p - 1) ! + 1 := (ZMod.natCast_eq_zero_iff _ p).mp hz
  rw [hy] at hdvd ⊢
  have hpy : p ∣ y := hp.dvd_of_dvd_pow hdvd
  exact pow_dvd_pow_of_dvd hpy 2

/-- Helper lemma: cancelling a non-zero square factor `c * c` inside `IsSquare` in `ZMod p`. -/
theorem isSquare_of_mul_sq_zmod {p : ℕ} [Fact (Nat.Prime p)] {a c : ZMod p}
    (hc : c ≠ 0) (hsq : IsSquare (c * c * a)) : IsSquare a := by
  rcases hsq with ⟨r, hr⟩
  refine ⟨r * c⁻¹, ?_⟩
  calc
    a = (c * c)⁻¹ * (c * c * a) := by
      rw [← mul_assoc, inv_mul_cancel₀ (mul_ne_zero hc hc), one_mul]
    _ = (c * c)⁻¹ * (r * r) := by rw [hr]
    _ = (r * c⁻¹) * (r * c⁻¹) := by rw [mul_inv]; ring

/-- **Concrete `β = 6` Five-Point Internal Wilson-QR Filter Theorem**:
For every `n ≥ 10` with `(n - 6)! + 1 = y^2`, the five internal window points
`{n - 4, n - 3, n - 2, n - 1, n}` satisfy exact quadratic-residue filters `{2, 2, 42, 138, 30}`
whenever prime, with the exact sharp Brown-solution exception `n = 11` at `k = 6`
(where `(11 - 6)! + 1 = 5! + 1 = 11^2` holds while `30 ≡ 8 (mod 11)` is a non-square). -/
theorem brocard_beta6_internal_five_point_qr {n y : ℕ}
    (hn : 10 ≤ n) (hy : (n - 6) ! + 1 = y ^ 2) :
    (Nat.Prime (n - 4) → IsSquare (2 : ZMod (n - 4))) ∧
    (Nat.Prime (n - 3) → IsSquare (2 : ZMod (n - 3))) ∧
    (Nat.Prime (n - 2) → IsSquare (42 : ZMod (n - 2))) ∧
    (Nat.Prime (n - 1) → IsSquare (138 : ZMod (n - 1))) ∧
    (Nat.Prime n → n = 11 ∨ IsSquare (30 : ZMod n)) := by
  refine ⟨?_, ?_, ?_, ?_, ?_⟩
  · intro hp
    have hy' : ((n - 4) - 2) ! + 1 = y ^ 2 := by
      have hsub : (n - 4) - 2 = n - 6 := by omega
      rwa [hsub]
    have hsq := (brocard_window_prime_wilson_qr_decoupling hp (by omega) (by omega) hy').2
    have hval : (((((2 - 1) ! : ℕ) : ZMod (n - 4)) + (-1 : ZMod (n - 4)) ^ 2) *
        (((2 - 1) ! : ℕ) : ZMod (n - 4))) = (2 : ZMod (n - 4)) := by
      norm_num [Nat.factorial]
    rwa [hval] at hsq
  · intro hp
    have hy' : ((n - 3) - 3) ! + 1 = y ^ 2 := by
      have hsub : (n - 3) - 3 = n - 6 := by omega
      rwa [hsub]
    have hsq := (brocard_window_prime_wilson_qr_decoupling hp (by omega) (by omega) hy').2
    have hval : (((((3 - 1) ! : ℕ) : ZMod (n - 3)) + (-1 : ZMod (n - 3)) ^ 3) *
        (((3 - 1) ! : ℕ) : ZMod (n - 3))) = (2 : ZMod (n - 3)) := by
      norm_num [Nat.factorial]
    rwa [hval] at hsq
  · intro hp
    have hy' : ((n - 2) - 4) ! + 1 = y ^ 2 := by
      have hsub : (n - 2) - 4 = n - 6 := by omega
      rwa [hsub]
    have hsq := (brocard_window_prime_wilson_qr_decoupling hp (by omega) (by omega) hy').2
    have hval : (((((4 - 1) ! : ℕ) : ZMod (n - 2)) + (-1 : ZMod (n - 2)) ^ 4) *
        (((4 - 1) ! : ℕ) : ZMod (n - 2))) = (42 : ZMod (n - 2)) := by
      norm_num [Nat.factorial]
    rwa [hval] at hsq
  · intro hp
    have : Fact (Nat.Prime (n - 1)) := ⟨hp⟩
    have hy' : ((n - 1) - 5) ! + 1 = y ^ 2 := by
      have hsub : (n - 1) - 5 = n - 6 := by omega
      rwa [hsub]
    have hsq := (brocard_window_prime_wilson_qr_decoupling hp (by omega) (by omega) hy').2
    have hval : (((((5 - 1) ! : ℕ) : ZMod (n - 1)) + (-1 : ZMod (n - 1)) ^ 5) *
        (((5 - 1) ! : ℕ) : ZMod (n - 1))) = (2 : ZMod (n - 1)) * 2 * 138 := by
      norm_num [Nat.factorial]
    rw [hval] at hsq
    have h2ne : (2 : ZMod (n - 1)) ≠ 0 := by
      intro h0
      have hdvd : n - 1 ∣ 2 := (ZMod.natCast_eq_zero_iff 2 (n - 1)).mp (by simpa using h0)
      have hle : n - 1 ≤ 2 := Nat.le_of_dvd (by decide) hdvd
      omega
    exact isSquare_of_mul_sq_zmod h2ne hsq
  · intro hp
    by_cases h11 : n = 11
    · exact Or.inl h11
    · right
      have : Fact (Nat.Prime n) := ⟨hp⟩
      have hsq := (brocard_window_prime_wilson_qr_decoupling hp (by omega) (by omega) hy).2
      have hval : (((((6 - 1) ! : ℕ) : ZMod n) + (-1 : ZMod n) ^ 6) *
          (((6 - 1) ! : ℕ) : ZMod n)) = (22 : ZMod n) * 22 * 30 := by
        norm_num [Nat.factorial]
      rw [hval] at hsq
      have h22ne : (22 : ZMod n) ≠ 0 := by
        intro h0
        have hdvd : n ∣ 22 := (ZMod.natCast_eq_zero_iff 22 n).mp (by simpa using h0)
        have hfac : (22 : ℕ) = 2 * 11 := by decide
        rw [hfac] at hdvd
        rcases hp.dvd_mul.mp hdvd with h2 | h11'
        · have hle : n ≤ 2 := Nat.le_of_dvd (by decide) h2
          omega
        · have hle : n ≤ 11 := Nat.le_of_dvd (by decide) h11'
          have hge : 11 ≤ n := by
            have := Nat.Prime.eq_one_or_self_of_dvd (by decide : Nat.Prime 11) n h11'
            rcases this with h1 | h11eq
            · omega
            · omega
          omega
      exact isSquare_of_mul_sq_zmod h22ne hsq

/-- Elementary factorial growth lemma: `m^2 ≤ m!` for all `m ≥ 4`. -/
theorem sq_le_factorial_of_ge_four {m : ℕ} (hm : 4 ≤ m) : m ^ 2 ≤ m ! := by
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 4 := ⟨m - 4, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' : (k + 4) ^ 2 ≤ (k + 4) ! := ih (by omega)
    set M := k + 4
    have hM4 : 4 ≤ M := by omega
    have h1 : M + 1 ≤ M ^ 2 := by nlinarith
    calc
      (M + 1) ^ 2 = (M + 1) * (M + 1) := by ring
      _ ≤ (M + 1) * M ^ 2 := Nat.mul_le_mul_left (M + 1) h1
      _ ≤ (M + 1) * M ! := Nat.mul_le_mul_left (M + 1) ih'
      _ = (M + 1) ! := (Nat.factorial_succ M).symm

/-- **`β = 1` Non-Square Index Obstruction**:
For every `n ≥ 5`, if `(n - 1)! + 1 = y^2` and `n! + 1 = x^2`, then `n` cannot be a perfect square. -/
theorem brocard_pair_beta1_not_square {n x y : ℕ}
    (hn : 5 ≤ n) (hy : (n - 1) ! + 1 = y ^ 2) (hx : n ! + 1 = x ^ 2) :
    ∀ t : ℕ, n ≠ t ^ 2 := by
  intro t ht
  have ht3 : 3 ≤ t := by
    by_contra hlt
    have : t ≤ 2 := by omega
    have : t ^ 2 ≤ 4 := by nlinarith
    omega
  have ht_le_nm1 : t ≤ n - 1 := by
    have : t + 1 ≤ t ^ 2 := by nlinarith
    omega
  have ht2_lt_y2 : t ^ 2 < y ^ 2 := by
    have hsq_le : t ^ 2 ≤ (n - 1) ^ 2 := Nat.pow_le_pow_left ht_le_nm1 2
    have hfac : (n - 1) ^ 2 ≤ (n - 1) ! := sq_le_factorial_of_ge_four (by omega)
    omega
  have ht_lt_y : t < y := by
    by_contra hnot
    have hle : y ≤ t := by omega
    have : y ^ 2 ≤ t ^ 2 := Nat.pow_le_pow_left hle 2
    omega
  have hfac_split : n ! = n * (n - 1) ! := by
    have h := fallingProd_mul_factorial (n := n) (beta := 1) (by omega)
    simpa [fallingProd] using h.symm
  have hx2_eq : (x : ℤ) ^ 2 = ((t : ℤ) * (y : ℤ)) ^ 2 - (t : ℤ) ^ 2 + 1 := by
    have h1 : (n ! : ℤ) = (n : ℤ) * ((n - 1) ! : ℤ) := by exact_mod_cast hfac_split
    have h2 : (n : ℤ) = (t : ℤ) ^ 2 := by exact_mod_cast ht
    have h3 : ((n - 1) ! : ℤ) + 1 = (y : ℤ) ^ 2 := by exact_mod_cast hy
    have h4 : (n ! : ℤ) + 1 = (x : ℤ) ^ 2 := by exact_mod_cast hx
    nlinarith
  have hx_lt_ty : (x : ℤ) < (t : ℤ) * (y : ℤ) := by
    have ht2_gt1 : (1 : ℤ) < (t : ℤ) ^ 2 := by
      have : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht3
      nlinarith
    have hx2_lt : (x : ℤ) ^ 2 < ((t : ℤ) * (y : ℤ)) ^ 2 := by linarith
    have hty_nonneg : (0 : ℤ) ≤ (t : ℤ) * (y : ℤ) :=
      mul_nonneg (Nat.cast_nonneg t) (Nat.cast_nonneg y)
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
    nlinarith
  have hx_le : (x : ℤ) ≤ (t : ℤ) * (y : ℤ) - 1 := by omega
  have hty_gt1 : (1 : ℤ) ≤ (t : ℤ) * (y : ℤ) := by
    have ht_z : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht3
    have hy_z : (4 : ℤ) ≤ (y : ℤ) := by omega
    nlinarith
  have hx2_le_sq : (x : ℤ) ^ 2 ≤ ((t : ℤ) * (y : ℤ) - 1) ^ 2 := by
    have hx0 : (0 : ℤ) ≤ (x : ℤ) := Nat.cast_nonneg x
    nlinarith
  have ht_z : (3 : ℤ) ≤ (t : ℤ) := by exact_mod_cast ht3
  have hty_lt : (t : ℤ) < (y : ℤ) := by exact_mod_cast ht_lt_y
  nlinarith

/-- **`β = 1` Degree-Deficiency Prime-Factor Bound**:
For any prime `p ∣ n` and any non-trivial norm-`+1` Pell unit `(U1, V1)` of `ℤ[√n]` (`2 ≤ U1`,
`U1^2 - n * V1^2 = 1`), we have `p ≤ U1 + 1`. -/
theorem brocard_beta1_unit_prime_factor_le {n p U1 V1 : ℕ}
    (hp : Nat.Prime p) (hpn : p ∣ n) (hU1 : 2 ≤ U1)
    (hunit : (U1 : ℤ) ^ 2 - (n : ℤ) * (V1 : ℤ) ^ 2 = 1) :
    p ≤ U1 + 1 := by
  have hprod_nat : (U1 - 1) * (U1 + 1) = n * V1 ^ 2 := by
    zify [show 1 ≤ U1 by omega]
    linarith
  have hdvd : p ∣ (U1 - 1) * (U1 + 1) := by
    rw [hprod_nat]
    exact dvd_mul_of_dvd_left hpn (V1 ^ 2)
  rcases hp.dvd_mul.mp hdvd with h1 | h2
  · have hle : p ≤ U1 - 1 := Nat.le_of_dvd (by omega) h1
    omega
  · exact Nat.le_of_dvd (by omega) h2

end WindowWilsonAndBeta1

end PadeLean

end
