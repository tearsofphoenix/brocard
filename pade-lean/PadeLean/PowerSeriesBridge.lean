import PadeLean.WeightedSiegel
import PadeLean.TaylorBounds
import PadeLean.LinearIndependence
import PadeLean.NagataIntegrality
import Mathlib.Analysis.Normed.Ring.InfiniteSum
import Mathlib.Analysis.SpecialFunctions.Pow.Real

namespace PadeLean

open Finset Polynomial

/-- `n`-th term `(coeff n F : ℝ) * x^n` of the real evaluation of `F : PowerSeries ℚ` at `x : ℝ`. -/
noncomputable def psTerm (F : PowerSeries ℚ) (x : ℝ) (n : ℕ) : ℝ :=
  ((PowerSeries.coeff n F : ℚ) : ℝ) * x ^ n

/-- Norm-summability of `F : PowerSeries ℚ` at `x : ℝ`. -/
def psSummable (F : PowerSeries ℚ) (x : ℝ) : Prop :=
  Summable fun n => ‖psTerm F x n‖

/-- Real evaluation `∑'_{n ≥ 0} (coeff n F : ℝ) * x^n` of `F : PowerSeries ℚ` at `x : ℝ`. -/
noncomputable def psEval (F : PowerSeries ℚ) (x : ℝ) : ℝ :=
  ∑' n, psTerm F x n

/-- Real evaluation `ω_B(x) = ∑'_{ℓ ≥ 0} b_ℓ x^ℓ` of `omegaSeries r B` at `x : ℝ`. -/
noncomputable def omegaReal (r B : ℕ) (x : ℝ) : ℝ :=
  psEval (omegaSeries r B) x

theorem psSummable_zero (x : ℝ) : psSummable 0 x := by
  unfold psSummable psTerm
  simp only [map_zero, Rat.cast_zero, zero_mul, norm_zero]
  exact summable_zero

theorem psEval_zero (x : ℝ) : psEval 0 x = 0 := by
  unfold psEval psTerm
  simp

theorem psSummable_one (x : ℝ) : psSummable 1 x := by
  unfold psSummable
  refine summable_of_ne_finset_zero (s := ({0} : Finset ℕ)) fun n hn => ?_
  have hn0 : n ≠ 0 := by simpa using hn
  unfold psTerm
  simp [PowerSeries.coeff_one, hn0]

theorem psEval_one (x : ℝ) : psEval 1 x = 1 := by
  unfold psEval
  rw [tsum_eq_single 0]
  · simp [psTerm]
  · intro n hn0
    unfold psTerm
    simp [PowerSeries.coeff_one, hn0]

theorem omegaReal_zero_B (r : ℕ) (x : ℝ) : omegaReal r 0 x = 1 := by
  unfold omegaReal omegaSeries
  exact psEval_one x

theorem psSummable_add {F G : PowerSeries ℚ} {x : ℝ}
    (hF : psSummable F x) (hG : psSummable G x) :
    psSummable (F + G) x := by
  refine (hF.add hG).of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hterm : psTerm (F + G) x n = psTerm F x n + psTerm G x n := by
    unfold psTerm
    rw [map_add, Rat.cast_add, add_mul]
  rw [hterm]
  exact norm_add_le _ _

theorem psEval_add {F G : PowerSeries ℚ} {x : ℝ}
    (hF : psSummable F x) (hG : psSummable G x) :
    psEval (F + G) x = psEval F x + psEval G x := by
  unfold psEval
  have hterm : (fun n => psTerm (F + G) x n) = fun n => psTerm F x n + psTerm G x n := by
    funext n
    unfold psTerm
    rw [map_add, Rat.cast_add, add_mul]
  rw [hterm]
  exact hF.of_norm.tsum_add hG.of_norm

theorem psSummable_sum {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℚ) (x : ℝ)
    (hF : ∀ i ∈ s, psSummable (F i) x) :
    psSummable (∑ i ∈ s, F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psSummable_zero x
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha]
      exact psSummable_add (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

theorem psEval_sum {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℚ) (x : ℝ)
    (hF : ∀ i ∈ s, psSummable (F i) x) :
    psEval (∑ i ∈ s, F i) x = ∑ i ∈ s, psEval (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psEval_zero x
  | @insert a s ha ih =>
      rw [Finset.sum_insert ha, Finset.sum_insert ha]
      have haS := hF a (Finset.mem_insert_self a s)
      have hsS : ∀ i ∈ s, psSummable (F i) x :=
        fun i hi => hF i (Finset.mem_insert_of_mem hi)
      rw [psEval_add haS (psSummable_sum s F x hsS), ih hsS]

theorem psTerm_antidiagonal_mul (F G : PowerSeries ℚ) (x : ℝ) (n : ℕ) :
    (∑ kl ∈ Finset.antidiagonal n, psTerm F x kl.1 * psTerm G x kl.2) =
      psTerm (F * G) x n := by
  unfold psTerm
  rw [PowerSeries.coeff_mul, Rat.cast_sum, Finset.sum_mul]
  refine Finset.sum_congr rfl fun kl hkl => ?_
  have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
  rw [Rat.cast_mul]
  calc (((PowerSeries.coeff kl.1 F : ℚ) : ℝ) * x ^ kl.1) *
        (((PowerSeries.coeff kl.2 G : ℚ) : ℝ) * x ^ kl.2)
      = ((PowerSeries.coeff kl.1 F : ℚ) : ℝ) * ((PowerSeries.coeff kl.2 G : ℚ) : ℝ) *
          (x ^ kl.1 * x ^ kl.2) := by ring
    _ = ((PowerSeries.coeff kl.1 F : ℚ) : ℝ) * ((PowerSeries.coeff kl.2 G : ℚ) : ℝ) *
          x ^ n := by rw [← pow_add, hsum]

theorem psSummable_mul {F G : PowerSeries ℚ} {x : ℝ}
    (hF : psSummable F x) (hG : psSummable G x) :
    psSummable (F * G) x := by
  unfold psSummable
  have h := summable_norm_sum_mul_antidiagonal_of_summable_norm hF hG
  simpa only [psTerm_antidiagonal_mul] using h

theorem psEval_mul {F G : PowerSeries ℚ} {x : ℝ}
    (hF : psSummable F x) (hG : psSummable G x) :
    psEval (F * G) x = psEval F x * psEval G x := by
  unfold psEval
  rw [tsum_mul_tsum_eq_tsum_sum_antidiagonal_of_summable_norm hF hG]
  congr 1
  funext n
  exact (psTerm_antidiagonal_mul F G x n).symm

theorem psSummable_pow {F : PowerSeries ℚ} {x : ℝ} (hF : psSummable F x) :
    ∀ k : ℕ, psSummable (F ^ k) x
  | 0 => by simpa using psSummable_one x
  | k + 1 => by
      rw [pow_succ]
      exact psSummable_mul (psSummable_pow hF k) hF

theorem psEval_pow {F : PowerSeries ℚ} {x : ℝ} (hF : psSummable F x) :
    ∀ k : ℕ, psEval (F ^ k) x = (psEval F x) ^ k
  | 0 => by simpa using psEval_one x
  | k + 1 => by
      rw [pow_succ, pow_succ, psEval_mul (psSummable_pow hF k) hF, psEval_pow hF k]

theorem psSummable_polyToPS (P : Polynomial ℚ) (x : ℝ) :
    psSummable (polyToPS P) x := by
  unfold psSummable
  refine summable_of_ne_finset_zero (s := range (P.natDegree + 1)) fun n hn => ?_
  have hgt : P.natDegree < n := by
    simp only [Finset.mem_range, not_lt] at hn
    omega
  unfold psTerm
  rw [coeff_polyToPS, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
  simp

theorem psEval_polyToPS_rat (P : Polynomial ℚ) (q : ℚ) :
    psEval (polyToPS P) (q : ℝ) = ((P.eval q : ℚ) : ℝ) := by
  unfold psEval
  rw [tsum_eq_sum (s := range (P.natDegree + 1))]
  · rw [Polynomial.eval_eq_sum_range, Rat.cast_sum]
    refine Finset.sum_congr rfl fun n _ => ?_
    unfold psTerm
    rw [coeff_polyToPS, Rat.cast_mul, Rat.cast_pow]
  · intro n hn
    have hgt : P.natDegree < n := by
      simp only [Finset.mem_range, not_lt] at hn
      omega
    unfold psTerm
    rw [coeff_polyToPS, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp

/-- Differential equation for `(factorSeries r j)^k` in `PowerSeries ℚ`:
`r * (1 - j X) * D((factorSeries r j)^k) = (k * j) * (factorSeries r j)^k`. -/
theorem factorSeries_pow_ode {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    ∀ k : ℕ,
      polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) *
          PowerSeries.derivative (factorSeries r j ^ k) =
        polyToPS (C ((k * j : ℕ) : ℚ)) * factorSeries r j ^ k
  | 0 => by simp
  | k + 1 => by
      rw [pow_succ]
      have hleib := Derivation.leibniz PowerSeries.derivative (factorSeries r j ^ k) (factorSeries r j)
      change PowerSeries.derivative (factorSeries r j ^ k * factorSeries r j) =
        factorSeries r j ^ k • PowerSeries.derivative (factorSeries r j) +
          factorSeries r j • PowerSeries.derivative (factorSeries r j ^ k) at hleib
      simp only [smul_eq_mul] at hleib
      rw [hleib, mul_add]
      have h1 :
          polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) *
              (factorSeries r j ^ k * PowerSeries.derivative (factorSeries r j)) =
            factorSeries r j ^ k *
              (polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) *
                PowerSeries.derivative (factorSeries r j)) := by ring
      have h2 :
          polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) *
              (factorSeries r j * PowerSeries.derivative (factorSeries r j ^ k)) =
            factorSeries r j *
              (polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) *
                PowerSeries.derivative (factorSeries r j ^ k)) := by ring
      rw [h1, h2, factorSeries_ode hr j, factorSeries_pow_ode hr j k]
      have hcast :
          polyToPS (C (((k + 1) * j : ℕ) : ℚ)) =
            polyToPS (C ((k * j : ℕ) : ℚ)) + polyToPS (C (j : ℚ)) := by
        rw [← map_add, ← C_add]
        congr 2
        push_cast
        ring
      rw [hcast]
      ring

/-- Exact formal power series identity `(1 - j X) * ((1 - j X)^{-1/r})^r = 1` in `PowerSeries ℚ`. -/
theorem denomFactor_mul_factorSeries_pow {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    polyToPS (1 - C (j : ℚ) * X) * (factorSeries r j) ^ r = 1 := by
  set L : PowerSeries ℚ := polyToPS (1 - C (j : ℚ) * X)
  set F : PowerSeries ℚ := factorSeries r j ^ r
  have hleib := Derivation.leibniz PowerSeries.derivative L F
  change PowerSeries.derivative (L * F) =
    L • PowerSeries.derivative F + F • PowerSeries.derivative L at hleib
  simp only [smul_eq_mul] at hleib
  have hDL : PowerSeries.derivative L = polyToPS (-C (j : ℚ)) := by
    dsimp [L]
    rw [derivative_polyToPS]
    simp
  have hprod_zero :
      polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) * PowerSeries.derivative (L * F) = 0 := by
    have hsplit :
        polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) = polyToPS (C (r : ℚ)) * L := by
      dsimp [L]
      rw [map_mul]
    rw [hleib, mul_add]
    have hterm1 :
        polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) * (L * PowerSeries.derivative F) =
          L * (polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) * PowerSeries.derivative F) := by ring
    rw [hterm1, factorSeries_pow_ode hr j r, hDL, hsplit]
    have hcj :
        polyToPS (C ((r * j : ℕ) : ℚ)) = polyToPS (C (r : ℚ)) * polyToPS (C (j : ℚ)) := by
      rw [← map_mul, ← C_mul]
      congr 2
      push_cast
      ring
    have hneg : polyToPS (-C (j : ℚ)) = -polyToPS (C (j : ℚ)) := map_neg polyToPS _
    rw [hcj, hneg]
    ring
  have hunit : IsUnit (polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X))) := by
    rw [PowerSeries.isUnit_iff_constantCoeff, ← PowerSeries.coeff_zero_eq_constantCoeff,
      coeff_polyToPS]
    simp only [mul_sub, mul_one, coeff_sub, coeff_C_mul, coeff_X_zero,
      mul_zero, sub_zero, coeff_C_zero]
    exact Ne.isUnit (Nat.cast_ne_zero.mpr (by omega : r ≠ 0))
  have hD_zero : PowerSeries.derivative (L * F) = 0 := by
    rw [← mul_zero (polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)))] at hprod_zero
    exact hunit.mul_right_inj.mp hprod_zero
  ext n
  cases n with
  | zero =>
      have h0L : PowerSeries.constantCoeff L = 1 := by
        rw [← PowerSeries.coeff_zero_eq_constantCoeff]
        dsimp [L]
        rw [coeff_polyToPS]
        simp
      have h0F : PowerSeries.constantCoeff F = 1 := by
        dsimp [F]
        rw [map_pow]
        have hf0 : PowerSeries.constantCoeff (factorSeries r j) = 1 := by
          rw [← PowerSeries.coeff_zero_eq_constantCoeff]
          simp [factorSeries]
        rw [hf0, one_pow]
      rw [PowerSeries.coeff_zero_eq_constantCoeff, map_mul, h0L, h0F, mul_one, map_one]
  | succ m =>
      have hm_eq := congr_arg (PowerSeries.coeff m) hD_zero
      rw [PowerSeries.coeff_derivative, map_zero] at hm_eq
      have hm_ne : ((m : ℚ) + 1) ≠ 0 := by positivity
      have hcoeff0 : PowerSeries.coeff (m + 1) (L * F) = 0 :=
        (mul_eq_zero.mp hm_eq).resolve_right hm_ne
      simp [hcoeff0]

theorem psSummable_factorSeries {r : ℕ} (hr : 1 ≤ r) (j : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hjx : (j : ℝ) * x < 1) :
    psSummable (factorSeries r j) x := by
  unfold psSummable
  have hgeom : Summable (fun n : ℕ => ((j : ℝ) * x) ^ n) :=
    summable_geometric_of_lt_one (by positivity) hjx
  refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  unfold psTerm factorSeries
  rw [PowerSeries.coeff_mk, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast, Real.norm_eq_abs]
  have hc0 : (0 : ℝ) ≤ (negInvBinom r n : ℝ) := by exact_mod_cast negInvBinom_nonneg hr n
  have hc1 : (negInvBinom r n : ℝ) ≤ 1 := by exact_mod_cast negInvBinom_le_one hr n
  have hterm_nonneg : 0 ≤ (negInvBinom r n : ℝ) * (j : ℝ) ^ n * x ^ n := by positivity
  rw [abs_of_nonneg hterm_nonneg, mul_assoc, ← mul_pow]
  exact mul_le_of_le_one_left (by positivity) hc1

theorem one_le_psEval_factorSeries {r : ℕ} (hr : 1 ≤ r) (j : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hjx : (j : ℝ) * x < 1) :
    1 ≤ psEval (factorSeries r j) x := by
  unfold psEval
  have hsum := (psSummable_factorSeries hr j hx0 hjx).of_norm
  have hle := hsum.sum_le_tsum ({0} : Finset ℕ) fun n _ => by
    unfold psTerm factorSeries
    rw [PowerSeries.coeff_mk, Rat.cast_mul, Rat.cast_pow, Rat.cast_natCast]
    have hc0 : (0 : ℝ) ≤ (negInvBinom r n : ℝ) := by exact_mod_cast negInvBinom_nonneg hr n
    positivity
  simpa [psTerm, factorSeries] using hle

theorem psSummable_omegaSeries {r : ℕ} (hr : 1 ≤ r) :
    ∀ (B : ℕ) {x : ℝ}, 0 ≤ x → (B : ℝ) * x < 1 → psSummable (omegaSeries r B) x
  | 0, _, _, _ => by simpa [omegaSeries] using psSummable_one _
  | B + 1, x, hx0, hBx => by
      have hB_lt : (B : ℝ) * x < 1 := by
        have hle : (B : ℝ) * x ≤ ((B + 1 : ℕ) : ℝ) * x := by
          push_cast; nlinarith
        exact lt_of_le_of_lt hle hBx
      rw [omegaSeries]
      exact psSummable_mul (psSummable_omegaSeries hr B hx0 hB_lt)
        (psSummable_factorSeries hr (B + 1) hx0 hBx)

theorem one_le_omegaReal {r : ℕ} (hr : 1 ≤ r) :
    ∀ (B : ℕ) {x : ℝ}, 0 ≤ x → (B : ℝ) * x < 1 → 1 ≤ omegaReal r B x
  | 0, x, _, _ => by rw [omegaReal_zero_B]
  | B + 1, x, hx0, hBx => by
      have hB_lt : (B : ℝ) * x < 1 := by
        have hle : (B : ℝ) * x ≤ ((B + 1 : ℕ) : ℝ) * x := by
          push_cast; nlinarith
        exact lt_of_le_of_lt hle hBx
      unfold omegaReal
      rw [omegaSeries, psEval_mul (psSummable_omegaSeries hr B hx0 hB_lt)
        (psSummable_factorSeries hr (B + 1) hx0 hBx)]
      have h1 := one_le_omegaReal hr B hx0 hB_lt
      have h2 := one_le_psEval_factorSeries hr (B + 1) hx0 hBx
      unfold omegaReal at h1
      nlinarith

theorem psEval_denomFactor (j : ℕ) (x : ℝ) :
    psEval (polyToPS (1 - C (j : ℚ) * X)) x = 1 - (j : ℝ) * x := by
  unfold psEval
  rw [tsum_eq_sum (s := range 2)]
  · simp [Finset.sum_range_succ, psTerm, coeff_polyToPS]; ring
  · intro n hn
    have hgt : (1 - C (j : ℚ) * X).natDegree < n := by
      simp only [Finset.mem_range, not_lt] at hn
      have hdeg : (1 - C (j : ℚ) * X).natDegree ≤ 1 := by
        refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
        · simp
        · refine (Polynomial.natDegree_mul_le).trans ?_; simp
      omega
    unfold psTerm
    rw [coeff_polyToPS, Polynomial.coeff_eq_zero_of_natDegree_lt hgt]
    simp

/-- Product-power law for `omegaReal r B x` on `[0, 1 / B)`:
`(∏_{j=1}^B (1 - j x)) * (omegaReal r B x)^r = 1`. -/
theorem omegaReal_pow_r_mul_prod {r : ℕ} (hr : 1 ≤ r) :
    ∀ (B : ℕ) {x : ℝ}, 0 ≤ x → (B : ℝ) * x < 1 →
      (∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) * x)) * (omegaReal r B x) ^ r = 1
  | 0, x, _, _ => by simp [omegaReal_zero_B]
  | B + 1, x, hx0, hBx => by
      have hB_lt : (B : ℝ) * x < 1 := by
        have hle : (B : ℝ) * x ≤ ((B + 1 : ℕ) : ℝ) * x := by
          push_cast; nlinarith
        exact lt_of_le_of_lt hle hBx
      have hih := omegaReal_pow_r_mul_prod hr B hx0 hB_lt
      have hfac_id := congr_arg (fun G => psEval G x) (denomFactor_mul_factorSeries_pow hr (B + 1))
      rw [psEval_one, psEval_mul (psSummable_polyToPS _ x)
        (psSummable_pow (psSummable_factorSeries hr (B + 1) hx0 hBx) r),
        psEval_denomFactor, psEval_pow (psSummable_factorSeries hr (B + 1) hx0 hBx) r] at hfac_id
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ B + 1)]
      unfold omegaReal
      rw [omegaSeries, psEval_mul (psSummable_omegaSeries hr B hx0 hB_lt)
        (psSummable_factorSeries hr (B + 1) hx0 hBx), mul_pow]
      unfold omegaReal at hih
      calc ((∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) * x)) * (1 - ((B + 1 : ℕ) : ℝ) * x)) *
            (psEval (omegaSeries r B) x ^ r * psEval (factorSeries r (B + 1)) x ^ r)
          = ((∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) * x)) * psEval (omegaSeries r B) x ^ r) *
              ((1 - ((B + 1 : ℕ) : ℝ) * x) * psEval (factorSeries r (B + 1)) x ^ r) := by ring
        _ = 1 * 1 := by rw [hih, hfac_id]
        _ = 1 := mul_one 1

/-- Explicit real fractional-power representation:
`omegaReal r B x = ∏_{j=1}^B (1 - j x)^{-1/r}` for `0 ≤ x` and `B * x < 1`. -/
theorem omegaReal_eq_prod_rpow {r : ℕ} (hr : 1 ≤ r) (B : ℕ) {x : ℝ}
    (hx0 : 0 ≤ x) (hBx : (B : ℝ) * x < 1) :
    omegaReal r B x = ∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ)) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr
  have hr_ne : (r : ℝ) ≠ 0 := ne_of_gt hr_pos
  have hprod_pos : 0 < ∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) * x) := by
    refine Finset.prod_pos fun j hj => ?_
    have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hjx : (j : ℝ) * x ≤ (B : ℝ) * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjB) hx0
    linarith
  have homega_pos : 0 < omegaReal r B x := lt_of_lt_of_le zero_lt_one (one_le_omegaReal hr B hx0 hBx)
  have hrhs_pos : 0 < ∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ)) := by
    refine Finset.prod_pos fun j hj => ?_
    have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
    have hjx : (j : ℝ) * x ≤ (B : ℝ) * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast hjB) hx0
    exact Real.rpow_pos_of_pos (by linarith) _
  have hpow_eq :
      (omegaReal r B x) ^ r =
        (∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ))) ^ r := by
    have hlhs := omegaReal_pow_r_mul_prod hr B hx0 hBx
    rw [← Finset.prod_pow]
    have hrhs_mul :
        (∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) * x)) *
            (∏ j ∈ Ico 1 (B + 1), ((1 - (j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ))) ^ r) = 1 := by
      rw [← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j hj => ?_
      have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
      have hjx : (j : ℝ) * x ≤ (B : ℝ) * x :=
        mul_le_mul_of_nonneg_right (by exact_mod_cast hjB) hx0
      have h1pos : 0 < 1 - (j : ℝ) * x := by linarith
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt h1pos)]
      have hexp : -(1 : ℝ) / (r : ℝ) * (r : ℝ) = -1 := by field_simp [hr_ne]
      rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt h1pos)]
    exact mul_left_cancel₀ (ne_of_gt hprod_pos) (hlhs.trans hrhs_mul.symm)
  exact pow_left_inj₀ (le_of_lt homega_pos) (le_of_lt hrhs_pos) (by omega : r ≠ 0) |>.mp hpow_eq

/-- Telescoping factorial identity:
`(∏_{j=1}^B (1 - j / n₀)) * n₀^B * (n₀ - 1 - B)! = (n₀ - 1)!` for `B < n₀`. -/
theorem prod_one_sub_div_factorial {n₀ : ℕ} :
    ∀ {B : ℕ}, B < n₀ →
      (∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) / (n₀ : ℝ))) *
          (n₀ : ℝ) ^ B * (Nat.factorial (n₀ - 1 - B) : ℝ) =
        (Nat.factorial (n₀ - 1) : ℝ)
  | 0, _ => by simp
  | B + 1, hBn => by
      have hB_lt : B < n₀ := by omega
      have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
      have hn₀_ne : (n₀ : ℝ) ≠ 0 := ne_of_gt hn₀_pos
      have ih := prod_one_sub_div_factorial hB_lt
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ B + 1), pow_succ]
      have hstep_fac : n₀ - 1 - B = (n₀ - 1 - (B + 1)) + 1 := by omega
      have hfac_cast :
          (Nat.factorial (n₀ - 1 - B) : ℝ) =
            ((n₀ - 1 - B : ℕ) : ℝ) * (Nat.factorial (n₀ - 1 - (B + 1)) : ℝ) := by
        conv_lhs => rw [hstep_fac, Nat.factorial_succ]
        push_cast
        have : ((n₀ - 1 - (B + 1) : ℕ) : ℝ) + 1 = ((n₀ - 1 - B : ℕ) : ℝ) := by
          exact_mod_cast hstep_fac.symm
        rw [this]
      have hlin : (1 - ((B + 1 : ℕ) : ℝ) / (n₀ : ℝ)) * (n₀ : ℝ) = ((n₀ - 1 - B : ℕ) : ℝ) := by
        field_simp [hn₀_ne]
        have hnat : (n₀ - 1 - B) + (B + 1) = n₀ := by omega
        have hreal : ((n₀ - 1 - B : ℕ) : ℝ) + ((B + 1 : ℕ) : ℝ) = (n₀ : ℝ) := by
          exact_mod_cast hnat
        linarith
      calc ((∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) / (n₀ : ℝ))) *
              (1 - ((B + 1 : ℕ) : ℝ) / (n₀ : ℝ))) *
            ((n₀ : ℝ) ^ B * (n₀ : ℝ)) * (Nat.factorial (n₀ - 1 - (B + 1)) : ℝ)
          = (∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) / (n₀ : ℝ))) * (n₀ : ℝ) ^ B *
              (((1 - ((B + 1 : ℕ) : ℝ) / (n₀ : ℝ)) * (n₀ : ℝ)) *
                (Nat.factorial (n₀ - 1 - (B + 1)) : ℝ)) := by ring
        _ = (∏ j ∈ Ico 1 (B + 1), (1 - (j : ℝ) / (n₀ : ℝ))) * (n₀ : ℝ) ^ B *
              (Nat.factorial (n₀ - 1 - B) : ℝ) := by rw [hlin, ← hfac_cast]
        _ = (Nat.factorial (n₀ - 1) : ℝ) := ih

/-- **Exact factorial ratio identity for `ω_i(1 / n₀)^r` (Lemma 2.3 algebraic bridge)**:
For `1 ≤ r` and `1 ≤ β ≤ n₀`,
`(omegaReal r (β - 1) (1 / n₀))^r = n₀^β * (n₀ - β)! / n₀!`. -/
theorem omegaReal_one_div_pow_r_eq_factorial_ratio {r β n₀ : ℕ}
    (hr : 1 ≤ r) (hβ1 : 1 ≤ β) (hβn : β ≤ n₀) :
    (omegaReal r (β - 1) (1 / (n₀ : ℝ))) ^ r =
      (n₀ : ℝ) ^ β * (Nat.factorial (n₀ - β) : ℝ) / (Nat.factorial n₀ : ℝ) := by
  have hn₀1 : 1 ≤ n₀ := by omega
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀1
  have hB_lt : β - 1 < n₀ := by omega
  have hBx : ((β - 1 : ℕ) : ℝ) * (1 / (n₀ : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one hn₀_pos]
    exact_mod_cast hB_lt
  have hprod_omega := omegaReal_pow_r_mul_prod hr (β - 1) (by positivity : (0 : ℝ) ≤ 1 / (n₀ : ℝ)) hBx
  have hprod_eq :
      (∏ j ∈ Ico 1 (β - 1 + 1), (1 - (j : ℝ) * (1 / (n₀ : ℝ)))) =
        ∏ j ∈ Ico 1 (β - 1 + 1), (1 - (j : ℝ) / (n₀ : ℝ)) := by
    refine Finset.prod_congr rfl fun j _ => by rw [mul_one_div]
  rw [hprod_eq] at hprod_omega
  have htel := prod_one_sub_div_factorial hB_lt
  have hn_fac : (n₀ : ℝ) * (Nat.factorial (n₀ - 1) : ℝ) = (Nat.factorial n₀ : ℝ) := by
    rcases n₀ with _ | m
    · omega
    · simp [Nat.factorial_succ]
  have hsub : n₀ - 1 - (β - 1) = n₀ - β := by omega
  rw [hsub] at htel
  have hpow_β : (n₀ : ℝ) * (n₀ : ℝ) ^ (β - 1) = (n₀ : ℝ) ^ β := by
    conv_rhs => rw [← Nat.sub_add_cancel hβ1, pow_succ]
    ring
  have hfac_pos : (0 : ℝ) < (Nat.factorial n₀ : ℝ) :=
    Nat.cast_pos.mpr (Nat.factorial_pos n₀)
  rw [eq_div_iff (ne_of_gt hfac_pos)]
  calc (omegaReal r (β - 1) (1 / (n₀ : ℝ))) ^ r * (Nat.factorial n₀ : ℝ)
      = (omegaReal r (β - 1) (1 / (n₀ : ℝ))) ^ r *
          ((n₀ : ℝ) * ((∏ j ∈ Ico 1 (β - 1 + 1), (1 - (j : ℝ) / (n₀ : ℝ))) *
            (n₀ : ℝ) ^ (β - 1) * (Nat.factorial (n₀ - β) : ℝ))) := by
        rw [htel, hn_fac]
    _ = ((∏ j ∈ Ico 1 (β - 1 + 1), (1 - (j : ℝ) / (n₀ : ℝ))) *
          (omegaReal r (β - 1) (1 / (n₀ : ℝ))) ^ r) *
          ((n₀ : ℝ) * (n₀ : ℝ) ^ (β - 1)) * (Nat.factorial (n₀ - β) : ℝ) := by ring
    _ = (n₀ : ℝ) ^ β * (Nat.factorial (n₀ - β) : ℝ) := by
        rw [hprod_omega, one_mul, hpow_β]

/-- Coefficient formula for iterated formal derivative in `PowerSeries ℚ`:
`coeff n (D^k f) = k! * binom(n + k, k) * coeff (n + k) f`. -/
theorem coeff_iterDeriv_ps :
    ∀ (k : ℕ) (f : PowerSeries ℚ) (n : ℕ),
      PowerSeries.coeff n ((PowerSeries.derivative^[k]) f) =
        (Nat.factorial k : ℚ) * (Nat.choose (n + k) k : ℚ) * PowerSeries.coeff (n + k) f
  | 0, f, n => by simp
  | k + 1, f, n => by
      rw [← iterDeriv_ps_succ, PowerSeries.coeff_derivative, coeff_iterDeriv_ps k f (n + 1)]
      have hchoose : (n + 1) * Nat.choose (n + 1 + k) k =
          (k + 1) * Nat.choose (n + (k + 1)) (k + 1) := by
        have h1 : n + 1 + k = n + k + 1 := by omega
        have h2 : n + (k + 1) = n + k + 1 := by omega
        rw [h1, h2]
        have hsub : n + k + 1 - k = n + 1 := by omega
        have := Nat.choose_succ_right_eq (n + k + 1) k
        rw [hsub] at this
        linarith
      have hchooseQ :
          ((n : ℚ) + 1) * (Nat.choose (n + 1 + k) k : ℚ) =
            ((k + 1 : ℕ) : ℚ) * (Nat.choose (n + (k + 1)) (k + 1) : ℚ) := by
        exact_mod_cast hchoose
      have hidx : n + 1 + k = n + (k + 1) := by omega
      have hrew :
          (Nat.factorial k : ℚ) * (Nat.choose (n + 1 + k) k : ℚ) *
              PowerSeries.coeff (n + 1 + k) f * ((n : ℚ) + 1) =
            (Nat.factorial k : ℚ) * (((n : ℚ) + 1) * (Nat.choose (n + 1 + k) k : ℚ)) *
              PowerSeries.coeff (n + 1 + k) f := by ring
      rw [hrew, hchooseQ, hidx, Nat.factorial_succ]
      push_cast
      ring

/-- **Proposition 2.4(4) — Unconditional real evaluation bound for the `k`-th alternate Padé remainder**:
Combines `lemma51_remainder_powerSeries` with exact `PowerSeries` Cauchy product convergence at `1 / n₀`
and `prop24_remainder_partial_sum_bound`. -/
theorem prop24_remainder_real_eval_bound
    {r M D O N_cal n₀ a m k q : ℕ}
    (hr : 1 ≤ r) (hM : 1 ≤ M) (hMN : 8 * M ≤ N_cal)
    (hn_low : N_cal ≤ n₀) (hn_high : n₀ < 2 * N_cal)
    (hk : k ≤ a + m) (hO : 3 * D ≤ O + 1) (hkO : k ≤ O + 1)
    (B : Fin q → ℕ) (hBM : ∀ s, B s ≤ M)
    (P : Fin q → Polynomial ℤ)
    (B₀ : ℚ) (hB₀ : 0 ≤ B₀)
    (hvanish : ∀ v : ℕ, v < O + 1 →
      PowerSeries.coeff v (∑ s : Fin q,
        polyToPS ((P s).map (Int.castRingHom ℚ)) * omegaSeries r (B s)) = 0)
    (hrCoeff : ∀ v : ℕ, O + 1 ≤ v →
      |PowerSeries.coeff v (∑ s : Fin q,
        polyToPS ((P s).map (Int.castRingHom ℚ)) * omegaSeries r (B s))| ≤
        B₀ * (2 * (M : ℚ)) ^ v) :
    |∑ s : Fin q,
      (((padeAngle (polyT r M) (polyTA (B s) M) (P s) k).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) *
        omegaReal r (B s) (1 / (n₀ : ℝ))| ≤
      ((2 * (2 * (r : ℚ) * (N_cal : ℚ)) ^ (a + m) * B₀ *
        ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (3 * D) : ℚ) : ℝ) := by
  have hn₀1 : 1 ≤ n₀ := by omega
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀1
  have hx0 : (0 : ℝ) ≤ 1 / (n₀ : ℝ) := by positivity
  have hcast_x : ((1 / (n₀ : ℚ) : ℚ) : ℝ) = 1 / (n₀ : ℝ) := by push_cast; rfl
  have hBs_lt : ∀ s : Fin q, ((B s : ℕ) : ℝ) * (1 / (n₀ : ℝ)) < 1 := by
    intro s
    rw [mul_one_div, div_lt_one hn₀_pos]
    have : B s < n₀ := by
      have := hBM s
      omega
    exact_mod_cast this
  set R₀ : PowerSeries ℚ :=
    ∑ s : Fin q, polyToPS ((P s).map (Int.castRingHom ℚ)) * omegaSeries r (B s)
  set G_k : PowerSeries ℚ :=
    ((1 : ℚ) / (Nat.factorial k : ℚ)) • ((PowerSeries.derivative^[k]) R₀)
  have hcoeff_Gk : ∀ n : ℕ,
      PowerSeries.coeff n G_k =
        (Nat.choose (n + k) k : ℚ) * PowerSeries.coeff (n + k) R₀ := by
    intro n
    change (1 / (Nat.factorial k : ℚ)) *
      PowerSeries.coeff n ((PowerSeries.derivative^[k]) R₀) = _
    rw [coeff_iterDeriv_ps]
    have hfac_ne : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
    field_simp [hfac_ne]
  have hGk_summable : psSummable G_k (1 / (n₀ : ℝ)) := by
    unfold psSummable
    have h4M_half : (4 * (M : ℝ)) / (n₀ : ℝ) ≤ (1 : ℝ) / 2 := by
      rw [div_le_div_iff₀ hn₀_pos (by norm_num : (0 : ℝ) < 2)]
      have h8 : (8 * (M : ℝ)) ≤ (n₀ : ℝ) := by exact_mod_cast (by omega : 8 * M ≤ n₀)
      linarith
    have hgeom : Summable (fun n : ℕ => ((n₀ : ℝ) ^ k * (B₀ : ℝ) * ((1 : ℝ) / 2) ^ k) * ((1 : ℝ) / 2) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    unfold psTerm
    rw [hcoeff_Gk n, Real.norm_eq_abs]
    by_cases hlow : n + k < O + 1
    · rw [hvanish (n + k) hlow]
      simp only [mul_zero, Rat.cast_zero, zero_mul, abs_zero]
      have hB₀R : (0 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀
      positivity
    · have hge : O + 1 ≤ n + k := by omega
      have hr_bound : |((PowerSeries.coeff (n + k) R₀ : ℚ) : ℝ)| ≤ (B₀ : ℝ) * (2 * (M : ℝ)) ^ (n + k) := by
        have hQ := hrCoeff (n + k) hge
        have hR : ((|PowerSeries.coeff (n + k) R₀| : ℚ) : ℝ) ≤ ((B₀ * (2 * (M : ℚ)) ^ (n + k) : ℚ) : ℝ) :=
          Rat.cast_le.mpr hQ
        simpa [Rat.cast_abs, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat, Rat.cast_natCast] using hR
      have hch_bound : |(Nat.choose (n + k) k : ℝ)| ≤ (2 : ℝ) ^ (n + k) := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast nat_choose_le_two_pow (n + k) k
      rw [Rat.cast_mul, Rat.cast_natCast, abs_mul, abs_mul,
        abs_of_nonneg (pow_nonneg hx0 n)]
      have hpow_n : (1 / (n₀ : ℝ)) ^ n = (n₀ : ℝ) ^ k / (n₀ : ℝ) ^ (n + k) := by
        rw [one_div_pow]
        field_simp [ne_of_gt hn₀_pos]
        rw [pow_add]
      have hB₀R : (0 : ℝ) ≤ (B₀ : ℝ) := by exact_mod_cast hB₀
      calc |(Nat.choose (n + k) k : ℝ)| * |((PowerSeries.coeff (n + k) R₀ : ℚ) : ℝ)| * (1 / (n₀ : ℝ)) ^ n
          ≤ (2 : ℝ) ^ (n + k) * ((B₀ : ℝ) * (2 * (M : ℝ)) ^ (n + k)) *
              ((n₀ : ℝ) ^ k / (n₀ : ℝ) ^ (n + k)) := by
            rw [hpow_n]
            refine mul_le_mul_of_nonneg_right
              (mul_le_mul hch_bound hr_bound (abs_nonneg _) (by positivity))
              (by positivity)
        _ = (n₀ : ℝ) ^ k * (B₀ : ℝ) * ((4 * (M : ℝ)) / (n₀ : ℝ)) ^ (n + k) := by
            rw [div_pow, ← mul_assoc, mul_comm ((2 : ℝ) ^ (n + k)) (B₀ : ℝ), mul_assoc (B₀ : ℝ),
              ← mul_pow]
            have h4 : (2 * (2 * (M : ℝ))) = 4 * (M : ℝ) := by ring
            rw [h4]
            field_simp [ne_of_gt hn₀_pos]
        _ ≤ (n₀ : ℝ) ^ k * (B₀ : ℝ) * ((1 : ℝ) / 2) ^ (n + k) := by
            refine mul_le_mul_of_nonneg_left
              (pow_le_pow_left₀ (by positivity) h4M_half (n + k)) (by positivity)
        _ = ((n₀ : ℝ) ^ k * (B₀ : ℝ) * ((1 : ℝ) / 2) ^ k) * ((1 : ℝ) / 2) ^ n := by
            rw [pow_add]; ring
  have hlhs_eval :
      psEval (∑ s : Fin q,
          polyToPS (padeAngle (polyT r M) (polyTA (B s) M) (P s) k) * omegaSeries r (B s))
        (1 / (n₀ : ℝ)) =
        ∑ s : Fin q,
          (((padeAngle (polyT r M) (polyTA (B s) M) (P s) k).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) *
            omegaReal r (B s) (1 / (n₀ : ℝ)) := by
    rw [psEval_sum]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [psEval_mul (psSummable_polyToPS _ _)
        (psSummable_omegaSeries hr (B s) hx0 (hBs_lt s)),
        ← hcast_x, psEval_polyToPS_rat, hcast_x]
      rfl
    · intro s _
      exact psSummable_mul (psSummable_polyToPS _ _)
        (psSummable_omegaSeries hr (B s) hx0 (hBs_lt s))
  have hrhs_ps :
      ((1 : ℚ) / (Nat.factorial k : ℚ)) •
          (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) ^ k *
            (PowerSeries.derivative^[k]) R₀) =
        polyToPS (((polyT r M).map (Int.castRingHom ℚ)) ^ k) * G_k := by
    dsimp [G_k]
    rw [map_pow, mul_smul_comm]
  have hrem_id := lemma51_remainder_powerSeries hr B hBM P k
  change ∑ s : Fin q,
      polyToPS (padeAngle (polyT r M) (polyTA (B s) M) (P s) k) * omegaSeries r (B s) =
    ((1 : ℚ) / (Nat.factorial k : ℚ)) •
      (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) ^ k *
        (PowerSeries.derivative^[k]) R₀) at hrem_id
  rw [hrhs_ps] at hrem_id
  have heval_eq :
      ∑ s : Fin q,
          (((padeAngle (polyT r M) (polyTA (B s) M) (P s) k).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) *
            omegaReal r (B s) (1 / (n₀ : ℝ)) =
        ((((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) ^ k : ℚ) : ℝ) *
          psEval G_k (1 / (n₀ : ℝ)) := by
    rw [← hlhs_eval, hrem_id,
      psEval_mul (psSummable_polyToPS _ _) hGk_summable,
      ← hcast_x, psEval_polyToPS_rat, Polynomial.eval_pow, hcast_x]
  rw [heval_eq]
  set Tval : ℚ := (((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))) ^ k
  set Bound : ℚ :=
    2 * (2 * (r : ℚ) * (N_cal : ℚ)) ^ (a + m) * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (3 * D)
  have hhasSum : HasSum (fun n => (Tval : ℝ) * psTerm G_k (1 / (n₀ : ℝ)) n)
      ((Tval : ℝ) * psEval G_k (1 / (n₀ : ℝ))) :=
    (hGk_summable.of_norm.hasSum).mul_left (Tval : ℝ)
  have hhasSum_abs :
      Filter.Tendsto
        (fun N_trunc : ℕ => |∑ n ∈ range N_trunc, (Tval : ℝ) * psTerm G_k (1 / (n₀ : ℝ)) n|)
        Filter.atTop
        (nhds |(Tval : ℝ) * psEval G_k (1 / (n₀ : ℝ))|) :=
    (continuous_abs.tendsto _).comp (hhasSum.tendsto_sum_nat)
  refine le_of_tendsto hhasSum_abs (Filter.Eventually.of_forall fun N_trunc => ?_)
  rw [← Finset.mul_sum]
  have hpartial_eq :
      ∑ n ∈ range N_trunc, psTerm G_k (1 / (n₀ : ℝ)) n =
        ((∑ v ∈ Ico (O + 1) (N_trunc + k),
          PowerSeries.coeff v R₀ * (Nat.choose v k : ℚ) * (1 / (n₀ : ℚ)) ^ (v - k) : ℚ) : ℝ) := by
    have hshift :
        ∑ n ∈ range N_trunc, psTerm G_k (1 / (n₀ : ℝ)) n =
          ((∑ v ∈ Ico k (N_trunc + k),
            PowerSeries.coeff v R₀ * (Nat.choose v k : ℚ) * (1 / (n₀ : ℚ)) ^ (v - k) : ℚ) : ℝ) := by
      rw [Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_right, Rat.cast_sum]
      refine Finset.sum_congr rfl fun n _ => ?_
      unfold psTerm
      rw [hcoeff_Gk n, add_comm k n, Nat.add_sub_cancel]
      push_cast
      ring
    rw [hshift]
    congr 1
    by_cases htop : O + 1 ≤ N_trunc + k
    · have hsplit := (Finset.sum_Ico_consecutive
        (f := fun v => PowerSeries.coeff v R₀ * (Nat.choose v k : ℚ) * (1 / (n₀ : ℚ)) ^ (v - k))
        hkO htop).symm
      rw [hsplit]
      have hzero :
          ∑ v ∈ Ico k (O + 1),
              PowerSeries.coeff v R₀ * (Nat.choose v k : ℚ) * (1 / (n₀ : ℚ)) ^ (v - k) = 0 := by
        refine Finset.sum_eq_zero fun v hv => ?_
        rw [hvanish v (Finset.mem_Ico.mp hv).2]
        ring
      rw [hzero, zero_add]
    · have hemp : Ico (O + 1) (N_trunc + k) = ∅ :=
        Finset.Ico_eq_empty (by omega : ¬ O + 1 < N_trunc + k)
      rw [hemp, Finset.sum_empty]
      refine Finset.sum_eq_zero fun v hv => ?_
      have hv_lt : v < O + 1 := by
        have := (Finset.mem_Ico.mp hv).2
        omega
      rw [hvanish v hv_lt]
      ring
  rw [hpartial_eq]
  have hQ_bound := prop24_remainder_partial_sum_bound hr hM hMN hn_low hn_high hk hO hkO
    (fun v => PowerSeries.coeff v R₀) B₀ hB₀ hrCoeff (L := N_trunc + k)
  rw [← Rat.cast_mul, ← Rat.cast_abs]
  exact Rat.cast_le.mpr hQ_bound

/-- Strict lower bound `∏_{i ∈ s} a_i < ∏_{i ∈ s} (a_i + 1)` for nonempty products of positive naturals. -/
theorem prod_lt_prod_succ {ι : Type*} [DecidableEq ι] (s : Finset ι) (hne : s.Nonempty)
    (a : ι → ℕ) (hpos : ∀ i ∈ s, 1 ≤ a i) :
    ∏ i ∈ s, a i < ∏ i ∈ s, (a i + 1) := by
  induction s using Finset.induction_on with
  | empty => exact absurd hne Finset.not_nonempty_empty
  | @insert x s hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      by_cases hs : s.Nonempty
      · have h1 := hpos x (Finset.mem_insert_self x s)
        have hih := ih hs (fun i hi => hpos i (Finset.mem_insert_of_mem hi))
        have hlt1 : a x * ∏ i ∈ s, a i < a x * ∏ i ∈ s, (a i + 1) :=
          Nat.mul_lt_mul_of_pos_left hih (by omega)
        have hle2 : a x * ∏ i ∈ s, (a i + 1) ≤ (a x + 1) * ∏ i ∈ s, (a i + 1) :=
          Nat.mul_le_mul_right _ (Nat.le_succ _)
        exact lt_of_lt_of_le hlt1 hle2
      · rw [Finset.not_nonempty_iff_eq_empty.mp hs]
        simp

theorem sum_range_D_add_one_add (D : ℕ) :
    ∑ t ∈ range (2 * D), (D + 1 + t) = 4 * D ^ 2 + D := by
  induction D with
  | zero => simp
  | succ d ih =>
      have hlen : 2 * (d + 1) = 2 * d + 2 := by omega
      have hshift :
          ∑ t ∈ range (2 * d + 2), (d + 1 + 1 + t) =
            (∑ t ∈ range (2 * d), (d + 1 + t)) + 2 * d + (d + 2 + 2 * d) + (d + 2 + (2 * d + 1)) := by
        rw [Finset.sum_range_succ, Finset.sum_range_succ]
        have h1 :
            ∑ t ∈ range (2 * d), (d + 1 + 1 + t) =
              (∑ t ∈ range (2 * d), (d + 1 + t)) + ∑ _t ∈ range (2 * d), 1 := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun t _ => by omega
        rw [h1]
        simp only [Finset.sum_const, Finset.card_range, smul_eq_mul, mul_one]
      rw [hlen, hshift, ih]
      ring

theorem sum_fin_prod_second_m4 (D : ℕ) :
    ∑ i : Fin 4 × Fin (D + 1), (i.2 : ℕ) = 2 * D ^ 2 + 2 * D := by
  rw [Fintype.sum_prod_type]
  simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, smul_eq_mul]
  have hsum_fin : ∀ n : ℕ, ∑ k : Fin (n + 1), (k : ℕ) = ∑ k ∈ range (n + 1), k := by
    intro n
    exact Fin.sum_univ_eq_sum_range (fun k => k) (n + 1)
  rw [hsum_fin D]
  have h2 : 4 * ∑ k ∈ range (D + 1), k = 2 * ((∑ k ∈ range (D + 1), k) * 2) := by ring
  rw [h2, Finset.sum_range_id_mul_two (D + 1)]
  simp only [add_tsub_cancel_right]
  ring

theorem coeff_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (n : ℕ) :
    (∑ k ∈ s, f k).coeff n = ∑ k ∈ s, (f k).coeff n := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih => rw [Finset.sum_insert ha, Finset.sum_insert ha, Polynomial.coeff_add, ih]

theorem coeff_sum_fin_C_mul_X_pow (D : ℕ) (c_fn : Fin (D + 1) → ℤ) (n : ℕ) :
    (∑ k : Fin (D + 1), C (c_fn k) * X ^ (k : ℕ)).coeff n =
      if hn : n < D + 1 then c_fn ⟨n, hn⟩ else 0 := by
  rw [coeff_finset_sum]
  simp only [Polynomial.coeff_C_mul, Polynomial.coeff_X_pow, mul_ite, mul_one, mul_zero]
  by_cases hn : n < D + 1
  · simp only [hn, ↓reduceDIte]
    rw [Finset.sum_eq_single ⟨n, hn⟩]
    · simp
    · intro k _ hk
      have hne : n ≠ (k : ℕ) := fun hval => hk (Fin.ext hval.symm)
      simp [hne]
    · intro hmem
      exact absurd (Finset.mem_univ _) hmem
  · simp only [hn, ↓reduceDIte]
    refine Finset.sum_eq_zero fun k _ => ?_
    have hne : n ≠ (k : ℕ) := by
      have hk := k.isLt
      omega
    simp [hne]

/-- **Lemma 3.2 (`lem:initial-pade`, `m = 4, ε₀ = 2, γ = 3, O = 3D`) — Complete Existential Theorem**:
Constructs the five integer Padé polynomials `P₀, P₁, P₂, P₃, P₄ ∈ ℤ[X]` of degree `≤ D` via
`siegel_weighted_box_pade` and `lemma32_P0_coeff_integral` for all `D ≥ 13`, proving both the
rational coefficient/remainder bound `B₀ = 4^M * r * (4 * r^6 * M)^D` and the exact paper bound
`B₀ ≤ 4^M * (2 * r^{13/2} * (2M))^D` in `ℝ`. -/
theorem lemma32_exists_initial_pade_m4
    {r M D : ℕ} (hr : 2 ≤ r) (hM : r ≤ M) (hD : 13 ≤ D)
    (β : Fin 4 → ℕ) (hβ_low : ∀ i, 2 ≤ β i) (hβ_high : ∀ i, β i ≤ M) :
    let B_full : Fin 5 → ℕ := Fin.cases 0 (fun i => β i - 1)
    let B₀ : ℚ := ((4 ^ M * r * (4 * r ^ 6 * M) ^ D : ℕ) : ℚ)
    ∃ P : Fin 5 → Polynomial ℤ,
      (∀ i : Fin 5, (P i).natDegree ≤ D) ∧
      (∃ i : Fin 4, P i.succ ≠ 0) ∧
      (∀ (i : Fin 5) (v : ℕ), |((P i).coeff v : ℚ)| ≤ B₀ * (2 * (M : ℚ)) ^ v) ∧
      (∀ v : ℕ, v < 3 * D + 1 →
        PowerSeries.coeff v
          (∑ i : Fin 5, polyToPS ((P i).map (Int.castRingHom ℚ)) * omegaSeries r (B_full i)) = 0) ∧
      (∀ v : ℕ, 3 * D + 1 ≤ v →
        |PowerSeries.coeff v
          (∑ i : Fin 5, polyToPS ((P i).map (Int.castRingHom ℚ)) * omegaSeries r (B_full i))| ≤
          B₀ * (2 * (M : ℚ)) ^ v) ∧
      (B₀ : ℝ) ≤ (4 : ℝ) ^ M * (2 * (r : ℝ) ^ ((13 : ℝ) / 2) * (2 * (M : ℝ))) ^ D := by
  classical
  intro B_full B₀
  have hr1 : 1 ≤ r := by omega
  -- Step 1: Extract nonnegative integer scaled Taylor coefficients `a_tay i ℓ = r^{2ℓ} b_{i,ℓ}`
  have hb_int_nat :
      ∀ (i : Fin 4) (ℓ : ℕ),
        ∃ a : ℕ, ((a : ℚ) = ((r ^ (2 * ℓ) : ℕ) : ℚ) * taylorCoeff r (β i - 1) ℓ) ∧
          a ≤ 2 ^ M * (r ^ 2) ^ ℓ * (2 * M) ^ ℓ := by
    intro i ℓ
    obtain ⟨z, hz⟩ := lemma31_taylor_denom_r_two_ell hr1 (β i - 1) ℓ
    have hz_nonneg : 0 ≤ z := by
      have hzQ : (0 : ℚ) ≤ (z : ℚ) := by
        rw [← hz]
        exact mul_nonneg (by positivity) (taylorCoeff_nonneg hr1 (β i - 1) ℓ)
      exact_mod_cast hzQ
    have htoNatZ : (z.toNat : ℤ) = z := Int.toNat_of_nonneg hz_nonneg
    have htoNatQ : (z.toNat : ℚ) = (z : ℚ) := by exact_mod_cast htoNatZ
    refine ⟨z.toNat, htoNatQ.trans hz.symm, ?_⟩
    have hub := (lemma31_taylor_upper_bound hr1 (hβ_low i) ℓ).2
    have hβM : β i ≤ M := hβ_high i
    have hub_M : taylorCoeff r (β i - 1) ℓ ≤ (2 : ℚ) ^ M * (2 * (M : ℚ)) ^ ℓ := by
      refine hub.trans (mul_le_mul ?_ ?_ (by positivity) (by positivity))
      · exact pow_le_pow_right₀ (by norm_num) hβM
      · exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast (Nat.mul_le_mul_left 2 hβM)) ℓ
    have hmulQ :
        (z.toNat : ℚ) ≤ (((2 ^ M * (r ^ 2) ^ ℓ * (2 * M) ^ ℓ : ℕ) : ℚ)) := by
      rw [htoNatQ.trans hz.symm]
      calc ((r ^ (2 * ℓ) : ℕ) : ℚ) * taylorCoeff r (β i - 1) ℓ
          ≤ ((r ^ (2 * ℓ) : ℕ) : ℚ) * ((2 : ℚ) ^ M * (2 * (M : ℚ)) ^ ℓ) :=
            mul_le_mul_of_nonneg_left hub_M (by positivity)
        _ = (((2 ^ M * (r ^ 2) ^ ℓ * (2 * M) ^ ℓ : ℕ) : ℚ)) := by
            push_cast
            rw [pow_mul]
            ring
    exact_mod_cast hmulQ
  choose a_tay ha_tay_eq ha_tay_le using hb_int_nat
  -- Step 2: Set up the `K = 2 * D` equations in `Fin 4 × Fin (D + 1)` for `siegel_weighted_box_pade`
  let K : ℕ := 2 * D
  let c : ℕ := 2 ^ M
  let R : ℕ := r ^ 2
  let W : ℕ := 2 * M
  let X₀ : ℕ := 8 * (D + 1) * c * r ^ (4 * D + 1) * W ^ D
  let A_mat : Fin K → Fin 4 × Fin (D + 1) → ℕ := fun t ik =>
    R ^ (ik.2 : ℕ) * a_tay ik.1 (D + 1 + (t : ℕ) - (ik.2 : ℕ))
  have hA_bound :
      ∀ (t : Fin K) (ik : Fin 4 × Fin (D + 1)),
        A_mat t ik ≤ c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ) - (ik.2 : ℕ)) := by
    intro t ik
    dsimp [A_mat, c, R, W]
    have hik : (ik.2 : ℕ) ≤ D + 1 + (t : ℕ) := by
      have := ik.2.isLt
      omega
    calc (r ^ 2) ^ (ik.2 : ℕ) * a_tay ik.1 (D + 1 + (t : ℕ) - (ik.2 : ℕ))
        ≤ (r ^ 2) ^ (ik.2 : ℕ) *
            (2 ^ M * (r ^ 2) ^ (D + 1 + (t : ℕ) - (ik.2 : ℕ)) *
              (2 * M) ^ (D + 1 + (t : ℕ) - (ik.2 : ℕ))) :=
          Nat.mul_le_mul_left _ (ha_tay_le ik.1 _)
      _ = 2 ^ M * ((r ^ 2) ^ (ik.2 : ℕ) * (r ^ 2) ^ (D + 1 + (t : ℕ) - (ik.2 : ℕ))) *
            (2 * M) ^ (D + 1 + (t : ℕ) - (ik.2 : ℕ)) := by ring
      _ = 2 ^ M * (r ^ 2) ^ (D + 1 + (t : ℕ)) * (2 * M) ^ (D + 1 + (t : ℕ) - (ik.2 : ℕ)) := by
          rw [← pow_add, Nat.add_sub_cancel' hik]
  have hX₀_pos : 1 ≤ X₀ := by
    dsimp [X₀, c, W]
    have h1 : 1 ≤ 8 * (D + 1) := by omega
    have h2 : 1 ≤ 2 ^ M := Nat.one_le_pow M 2 (by decide)
    have h3 : 1 ≤ r ^ (4 * D + 1) := Nat.one_le_pow _ r hr1
    have h4 : 1 ≤ (2 * M) ^ D := Nat.one_le_pow D (2 * M) (by omega)
    exact Nat.mul_pos (Nat.mul_pos (Nat.mul_pos h1 h2) h3) h4
  have hcount :
      ∏ t : Fin K, (4 * (D + 1) * c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)) * X₀ + 1) <
        ∏ ik : Fin 4 × Fin (D + 1), (X₀ * W ^ (ik.2 : ℕ) + 1) := by
    have hlhs_le :
        ∏ t : Fin K, (4 * (D + 1) * c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)) * X₀ + 1) ≤
          (8 * (D + 1) * c * X₀) ^ (2 * D) * R ^ (4 * D ^ 2 + D) * W ^ (4 * D ^ 2 + D) := by
      calc ∏ t : Fin K,
              (4 * (D + 1) * c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)) * X₀ + 1)
          ≤ ∏ t : Fin K,
              ((8 * (D + 1) * c * X₀) * (R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)))) := by
            refine Finset.prod_le_prod fun t _ => ?_
            have hterm_pos :
                1 ≤ 4 * (D + 1) * c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)) * X₀ := by
              have hc1 : 1 ≤ c := Nat.one_le_pow M 2 (by decide)
              have hR1 : 1 ≤ R ^ (D + 1 + (t : ℕ)) :=
                Nat.one_le_pow _ R (Nat.one_le_pow 2 r hr1)
              have hW1 : 1 ≤ W ^ (D + 1 + (t : ℕ)) :=
                Nat.one_le_pow _ W (by dsimp [W]; omega)
              exact Nat.mul_pos
                (Nat.mul_pos (Nat.mul_pos (Nat.mul_pos (by omega) hc1) hR1) hW1) hX₀_pos
            have h2mul :
                4 * (D + 1) * c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)) * X₀ +
                    4 * (D + 1) * c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)) * X₀ =
                  (8 * (D + 1) * c * X₀) * (R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ))) := by
              ring
            omega
        _ = (∏ _t : Fin K, (8 * (D + 1) * c * X₀)) *
              ((∏ t : Fin K, R ^ (D + 1 + (t : ℕ))) *
                (∏ t : Fin K, W ^ (D + 1 + (t : ℕ)))) := by
            rw [Finset.prod_mul_distrib]
            congr 1
            exact Finset.prod_mul_distrib
        _ = (8 * (D + 1) * c * X₀) ^ (2 * D) * R ^ (4 * D ^ 2 + D) * W ^ (4 * D ^ 2 + D) := by
            have hsum_K : ∑ t : Fin K, (D + 1 + (t : ℕ)) = 4 * D ^ 2 + D := by
              dsimp [K]
              rw [Fin.sum_univ_eq_sum_range (fun t => D + 1 + t) (2 * D)]
              exact sum_range_D_add_one_add D
            rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              Finset.prod_pow_eq_pow_sum, Finset.prod_pow_eq_pow_sum, hsum_K]
            dsimp [K]
            ring
    have hrhs_gt :
        X₀ ^ (4 * D + 4) * W ^ (2 * D ^ 2 + 2 * D) <
          ∏ ik : Fin 4 × Fin (D + 1), (X₀ * W ^ (ik.2 : ℕ) + 1) := by
      have hne : (Finset.univ : Finset (Fin 4 × Fin (D + 1))).Nonempty :=
        ⟨(⟨0, by decide⟩, ⟨0, Nat.succ_pos D⟩), Finset.mem_univ _⟩
      have hlt := prod_lt_prod_succ Finset.univ hne (fun ik : Fin 4 × Fin (D + 1) => X₀ * W ^ (ik.2 : ℕ))
        (fun ik _ => Nat.mul_pos hX₀_pos (Nat.one_le_pow _ W (by dsimp [W]; omega)))
      have hprod_eq :
          ∏ ik : Fin 4 × Fin (D + 1), (X₀ * W ^ (ik.2 : ℕ)) =
            X₀ ^ (4 * D + 4) * W ^ (2 * D ^ 2 + 2 * D) := by
        rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_prod,
          Fintype.card_fin, Fintype.card_fin, Finset.prod_pow_eq_pow_sum, sum_fin_prod_second_m4]
        have h4 : 4 * (D + 1) = 4 * D + 4 := by ring
        rw [h4]
      rwa [hprod_eq] at hlt
    have hmid_le :
        (8 * (D + 1) * c * X₀) ^ (2 * D) * R ^ (4 * D ^ 2 + D) * W ^ (4 * D ^ 2 + D) ≤
          X₀ ^ (4 * D + 4) * W ^ (2 * D ^ 2 + 2 * D) := by
      have hX_split : X₀ ^ (4 * D + 4) = X₀ ^ (2 * D) * X₀ ^ (2 * D) * X₀ ^ 4 := by
        have h44 : 4 * D + 4 = 2 * D + 2 * D + 4 := by omega
        rw [h44, pow_add, pow_add]
      have hX_2D :
          X₀ ^ (2 * D) =
            (8 * (D + 1) * c) ^ (2 * D) * R ^ (4 * D ^ 2 + D) * W ^ (2 * D ^ 2) := by
        dsimp [X₀, R]
        rw [mul_pow, mul_pow, ← pow_mul, ← pow_mul, ← pow_mul]
        have hr1_exp : (4 * D + 1) * (2 * D) = 2 * (4 * D ^ 2 + D) := by ring
        have hW_exp : D * (2 * D) = 2 * D ^ 2 := by ring
        rw [hr1_exp, hW_exp]
      have hW_le : W ^ (4 * D ^ 2 + D) ≤ W ^ (2 * D ^ 2) * W ^ (2 * D ^ 2 + 2 * D) := by
        rw [← pow_add]
        exact Nat.pow_le_pow_right (by dsimp [W]; omega) (by nlinarith)
      have hlhs_expand :
          (8 * (D + 1) * c * X₀) ^ (2 * D) * R ^ (4 * D ^ 2 + D) * W ^ (4 * D ^ 2 + D) =
            X₀ ^ (2 * D) * ((8 * (D + 1) * c) ^ (2 * D) * R ^ (4 * D ^ 2 + D)) *
              W ^ (4 * D ^ 2 + D) := by
        rw [mul_pow]; ring
      rw [hlhs_expand, hX_split]
      calc X₀ ^ (2 * D) * ((8 * (D + 1) * c) ^ (2 * D) * R ^ (4 * D ^ 2 + D)) *
              W ^ (4 * D ^ 2 + D)
          ≤ X₀ ^ (2 * D) * ((8 * (D + 1) * c) ^ (2 * D) * R ^ (4 * D ^ 2 + D)) *
              (W ^ (2 * D ^ 2) * W ^ (2 * D ^ 2 + 2 * D)) :=
            Nat.mul_le_mul_left _ hW_le
        _ = X₀ ^ (2 * D) * X₀ ^ (2 * D) * 1 * W ^ (2 * D ^ 2 + 2 * D) := by
            rw [hX_2D]; ring
        _ ≤ X₀ ^ (2 * D) * X₀ ^ (2 * D) * X₀ ^ 4 * W ^ (2 * D ^ 2 + 2 * D) := by
            have hX4 : 1 ≤ X₀ ^ 4 := Nat.one_le_pow 4 X₀ hX₀_pos
            exact Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ hX4)
    exact lt_of_le_of_lt (hlhs_le.trans hmid_le) hrhs_gt
  -- Step 3: Apply `siegel_weighted_box_pade`
  obtain ⟨pTilde_vec, hpTilde_ne, hpTilde_bound, hpTilde_vanish⟩ :=
    siegel_weighted_box_pade 4 D K c R W X₀ A_mat hA_bound hcount
  -- Step 4: Construct `P₁..P₄` via `p_{i,k} = r^{2D} pTilde_{i,k}` and `P₀` via `lemma32_P0_coeff_integral`
  let pTilde : Fin 4 → Fin (D + 1) → ℤ := fun i k => pTilde_vec (i, k)
  let b_tay : Fin 4 → ℕ → ℚ := fun i ℓ => taylorCoeff r (β i - 1) ℓ
  have hP0_int : ∀ v : Fin (D + 1),
      ∃ p0v : ℤ,
        (-∑ i : Fin 4, ∑ k : Fin (D + 1),
          if (k : ℕ) ≤ (v : ℕ) then
            (((r ^ (2 * D) : ℕ) : ℚ) * (pTilde i k : ℚ)) * b_tay i ((v : ℕ) - (k : ℕ))
          else 0) = (p0v : ℚ) :=
    fun v => lemma32_P0_coeff_integral hr1 (fun i => β i - 1) pTilde v
  choose p0_coeff hp0_coeff_symm using hP0_int
  have hp0_coeff : ∀ v : Fin (D + 1),
      (p0_coeff v : ℚ) =
        -∑ i : Fin 4, ∑ k : Fin (D + 1),
          if (k : ℕ) ≤ (v : ℕ) then
            (((r : ℤ) ^ (2 * D) * pTilde i k : ℤ) : ℚ) * b_tay i ((v : ℕ) - (k : ℕ))
          else 0 := by
    intro v
    rw [← hp0_coeff_symm v]
    congr 1
    refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun k _ => ?_
    split_ifs with hkv
    · push_cast; rfl
    · rfl
  let P_pos : Fin 4 → Polynomial ℤ := fun i =>
    ∑ k : Fin (D + 1), C ((r : ℤ) ^ (2 * D) * pTilde i k) * X ^ (k : ℕ)
  let P₀ : Polynomial ℤ :=
    ∑ v : Fin (D + 1), C (p0_coeff v) * X ^ (v : ℕ)
  let P : Fin 5 → Polynomial ℤ := Fin.cases P₀ P_pos
  have hP_deg : ∀ i : Fin 5, (P i).natDegree ≤ D := by
    intro i
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    have hnot : ¬ n < D + 1 := by omega
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp [P, P₀]
      rw [coeff_sum_fin_C_mul_X_pow]
      simp [hnot]
    · dsimp [P, P_pos]
      rw [coeff_sum_fin_C_mul_X_pow]
      simp [hnot]
  have hP_nonzero : ∃ i : Fin 4, P i.succ ≠ 0 := by
    by_contra hall0
    simp only [not_exists, not_ne_iff] at hall0
    apply hpTilde_ne
    funext ik
    have hcoeff0 := congr_arg (fun f => f.coeff (ik.2 : ℕ)) (hall0 ik.1)
    dsimp [P, P_pos] at hcoeff0
    rw [coeff_sum_fin_C_mul_X_pow] at hcoeff0
    simp only [ik.2.isLt, ↓reduceDIte] at hcoeff0
    have hr_ne : (r : ℤ) ^ (2 * D) ≠ 0 := pow_ne_zero _ (by omega)
    exact (mul_eq_zero.mp hcoeff0).resolve_left hr_ne
  -- Key bound: `4 * (D + 1) * 2^M * r^{2D} * X₀ ≤ 4^M * r * (4 * r^6 * M)^D` for `D ≥ 13`
  have hB₀_master :
      ((4 * (D + 1) * 2 ^ M * r ^ (2 * D) * X₀ : ℕ) : ℚ) ≤ B₀ := by
    have hnat :
        4 * (D + 1) * 2 ^ M * r ^ (2 * D) * X₀ ≤ 4 ^ M * r * (4 * r ^ 6 * M) ^ D := by
      dsimp [X₀, c, W]
      have h32 := lemma32_absorption_threshold_m4.2 D hD
      have hrew_lhs :
          4 * (D + 1) * 2 ^ M * r ^ (2 * D) *
              (8 * (D + 1) * 2 ^ M * r ^ (4 * D + 1) * (2 * M) ^ D) =
            (32 * (D + 1) ^ 2) * ((2 ^ M * 2 ^ M) * r * (r ^ (6 * D) * (2 * M) ^ D)) := by
        have hr_exp : r ^ (2 * D) * r ^ (4 * D + 1) = r * r ^ (6 * D) := by
          rw [← pow_add, ← pow_succ']
          congr 1
          omega
        calc 4 * (D + 1) * 2 ^ M * r ^ (2 * D) *
              (8 * (D + 1) * 2 ^ M * r ^ (4 * D + 1) * (2 * M) ^ D)
            = (32 * (D + 1) ^ 2) * ((2 ^ M * 2 ^ M) * (r ^ (2 * D) * r ^ (4 * D + 1)) * (2 * M) ^ D) := by
              ring
          _ = (32 * (D + 1) ^ 2) * ((2 ^ M * 2 ^ M) * r * (r ^ (6 * D) * (2 * M) ^ D)) := by
              rw [hr_exp]; ring
      have hrew_rhs :
          2 ^ D * ((2 ^ M * 2 ^ M) * r * (r ^ (6 * D) * (2 * M) ^ D)) =
            4 ^ M * r * (4 * r ^ 6 * M) ^ D := by
        have h4M : 2 ^ M * 2 ^ M = 4 ^ M := by rw [← mul_pow]; norm_num
        have h6D : r ^ (6 * D) = (r ^ 6) ^ D := pow_mul r 6 D
        rw [h4M, h6D]
        have hcomb : 2 ^ D * ((r ^ 6) ^ D * (2 * M) ^ D) = (4 * r ^ 6 * M) ^ D := by
          rw [← mul_pow, ← mul_pow]
          congr 1
          ring
        calc 2 ^ D * (4 ^ M * r * ((r ^ 6) ^ D * (2 * M) ^ D))
            = 4 ^ M * r * (2 ^ D * ((r ^ 6) ^ D * (2 * M) ^ D)) := by ring
          _ = 4 ^ M * r * (4 * r ^ 6 * M) ^ D := by rw [hcomb]
      rw [hrew_lhs, ← hrew_rhs]
      exact Nat.mul_le_mul_right _ h32
    dsimp [B₀]
    exact Nat.cast_le.mpr hnat
  have hr2D_X0_le_B0 : (((r ^ (2 * D) * X₀ : ℕ) : ℚ)) ≤ B₀ := by
    refine le_trans ?_ hB₀_master
    have h1 : 1 ≤ 4 * (D + 1) * 2 ^ M :=
      Nat.mul_pos (by omega) (Nat.one_le_pow M 2 (by decide))
    have hnat : r ^ (2 * D) * X₀ ≤ 4 * (D + 1) * 2 ^ M * r ^ (2 * D) * X₀ := by
      rw [mul_assoc (4 * (D + 1) * 2 ^ M)]
      exact Nat.le_mul_of_pos_left _ h1
    exact Nat.cast_le.mpr hnat
  have hpTilde_Q :
      ∀ (i : Fin 4) (k : Fin (D + 1)),
        |(((r : ℤ) ^ (2 * D) * pTilde i k : ℤ) : ℚ)| ≤
          (((r ^ (2 * D) * X₀ : ℕ) : ℚ)) * (2 * (M : ℚ)) ^ (k : ℕ) := by
    intro i k
    have hb := hpTilde_bound (i, k)
    dsimp only at hb
    rw [Int.cast_mul, abs_mul]
    have hr_abs : |(((r : ℤ) ^ (2 * D) : ℤ) : ℚ)| = ((r ^ (2 * D) : ℕ) : ℚ) := by
      push_cast
      exact abs_of_nonneg (by positivity)
    rw [hr_abs]
    have hbQ : |(pTilde i k : ℚ)| ≤ ((X₀ * W ^ (k : ℕ) : ℕ) : ℚ) := by
      exact_mod_cast hb
    calc ((r ^ (2 * D) : ℕ) : ℚ) * |(pTilde i k : ℚ)|
        ≤ ((r ^ (2 * D) : ℕ) : ℚ) * ((X₀ * W ^ (k : ℕ) : ℕ) : ℚ) :=
          mul_le_mul_of_nonneg_left hbQ (by positivity)
      _ = (((r ^ (2 * D) * X₀ : ℕ) : ℚ)) * (2 * (M : ℚ)) ^ (k : ℕ) := by
          dsimp [W]
          push_cast
          ring
  have hB₀_nonneg : (0 : ℚ) ≤ B₀ := by dsimp [B₀]; positivity
  have hterm_bound_aux :
      ∀ (v : ℕ) (i : Fin 4) (k : Fin (D + 1)),
        |if (k : ℕ) ≤ v then
            (((r : ℤ) ^ (2 * D) * pTilde i k : ℤ) : ℚ) * b_tay i (v - (k : ℕ))
          else 0| ≤
          (((2 ^ M * r ^ (2 * D) * X₀ : ℕ) : ℚ)) * (2 * (M : ℚ)) ^ v := by
    intro v i k
    split_ifs with hkv
    · rw [abs_mul]
      have hb_nonneg : 0 ≤ b_tay i (v - (k : ℕ)) := taylorCoeff_nonneg hr1 _ _
      have hb_ub : b_tay i (v - (k : ℕ)) ≤ (2 : ℚ) ^ M * (2 * (M : ℚ)) ^ (v - (k : ℕ)) := by
        refine (lemma31_taylor_upper_bound hr1 (hβ_low i) (v - (k : ℕ))).2.trans ?_
        exact mul_le_mul
          (pow_le_pow_right₀ (by norm_num) (hβ_high i))
          (pow_le_pow_left₀ (by positivity)
            (by exact_mod_cast Nat.mul_le_mul_left 2 (hβ_high i)) _)
          (by positivity) (by positivity)
      rw [abs_of_nonneg hb_nonneg]
      calc |(((r : ℤ) ^ (2 * D) * pTilde i k : ℤ) : ℚ)| * b_tay i (v - (k : ℕ))
          ≤ ((((r ^ (2 * D) * X₀ : ℕ) : ℚ)) * (2 * (M : ℚ)) ^ (k : ℕ)) *
              ((2 : ℚ) ^ M * (2 * (M : ℚ)) ^ (v - (k : ℕ))) :=
            mul_le_mul (hpTilde_Q i k) hb_ub hb_nonneg (by positivity)
        _ = (((2 ^ M * r ^ (2 * D) * X₀ : ℕ) : ℚ)) *
              ((2 * (M : ℚ)) ^ (k : ℕ) * (2 * (M : ℚ)) ^ (v - (k : ℕ))) := by
            push_cast; ring
        _ = (((2 ^ M * r ^ (2 * D) * X₀ : ℕ) : ℚ)) * (2 * (M : ℚ)) ^ v := by
            rw [← pow_add, Nat.add_sub_cancel' hkv]
    · simp only [abs_zero]
      positivity
  have hsum_bound_aux :
      ∀ v : ℕ,
        |∑ i : Fin 4, ∑ k : Fin (D + 1),
          if (k : ℕ) ≤ v then
            (((r : ℤ) ^ (2 * D) * pTilde i k : ℤ) : ℚ) * b_tay i (v - (k : ℕ))
          else 0| ≤ B₀ * (2 * (M : ℚ)) ^ v := by
    intro v
    calc |∑ i : Fin 4, ∑ k : Fin (D + 1),
            if (k : ℕ) ≤ v then
              (((r : ℤ) ^ (2 * D) * pTilde i k : ℤ) : ℚ) * b_tay i (v - (k : ℕ))
            else 0|
        ≤ ∑ i : Fin 4, ∑ k : Fin (D + 1),
            |if (k : ℕ) ≤ v then
              (((r : ℤ) ^ (2 * D) * pTilde i k : ℤ) : ℚ) * b_tay i (v - (k : ℕ))
            else 0| := by
          refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
          exact Finset.sum_le_sum fun i _ => Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _i : Fin 4, ∑ _k : Fin (D + 1),
            (((2 ^ M * r ^ (2 * D) * X₀ : ℕ) : ℚ)) * (2 * (M : ℚ)) ^ v :=
          Finset.sum_le_sum fun i _ => Finset.sum_le_sum fun k _ => hterm_bound_aux v i k
      _ ≤ B₀ * (2 * (M : ℚ)) ^ v := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          have hcoef_le :
              (4 : ℚ) * ((D + 1 : ℕ) : ℚ) * (((2 ^ M * r ^ (2 * D) * X₀ : ℕ) : ℚ)) ≤ B₀ := by
            refine le_trans ?_ hB₀_master
            have hnat :
                4 * (D + 1) * (2 ^ M * r ^ (2 * D) * X₀) =
                  4 * (D + 1) * 2 ^ M * r ^ (2 * D) * X₀ := by ring
            have hQ :
                (4 : ℚ) * ((D + 1 : ℕ) : ℚ) * (((2 ^ M * r ^ (2 * D) * X₀ : ℕ) : ℚ)) =
                  ((4 * (D + 1) * 2 ^ M * r ^ (2 * D) * X₀ : ℕ) : ℚ) := by
              push_cast; ring
            rw [hQ]
          rw [← mul_assoc, ← mul_assoc]
          exact mul_le_mul_of_nonneg_right hcoef_le (by positivity)
  have hP_coeff_bound :
      ∀ (i : Fin 5) (v : ℕ), |((P i).coeff v : ℚ)| ≤ B₀ * (2 * (M : ℚ)) ^ v := by
    intro i v
    refine Fin.cases ?_ (fun j => ?_) i
    · dsimp [P, P₀]
      rw [coeff_sum_fin_C_mul_X_pow]
      split_ifs with hv
      · rw [hp0_coeff ⟨v, hv⟩, abs_neg]
        exact hsum_bound_aux v
      · simp only [Int.cast_zero, abs_zero]
        positivity
    · dsimp [P, P_pos]
      rw [coeff_sum_fin_C_mul_X_pow]
      split_ifs with hv
      · exact (hpTilde_Q j ⟨v, hv⟩).trans
          (mul_le_mul_of_nonneg_right hr2D_X0_le_B0 (by positivity))
      · simp only [Int.cast_zero, abs_zero]
        positivity
  -- Remainder expansion formula for `R_full = ∑_{i=0}^4 P_i(X) ω_i(X)`
  set R_full : PowerSeries ℚ :=
    ∑ i : Fin 5, polyToPS ((P i).map (Int.castRingHom ℚ)) * omegaSeries r (B_full i)
  have hcoeff_R_full :
      ∀ v : ℕ,
        PowerSeries.coeff v R_full =
          ((P₀.coeff v : ℤ) : ℚ) +
            ∑ i : Fin 4, ∑ k : Fin (D + 1),
              if (k : ℕ) ≤ v then
                (((r : ℤ) ^ (2 * D) * pTilde i k : ℤ) : ℚ) * b_tay i (v - (k : ℕ))
              else 0 := by
    intro v
    dsimp [R_full]
    rw [map_sum, Fin.sum_univ_succ]
    have h0_term :
        PowerSeries.coeff v (polyToPS ((P 0).map (Int.castRingHom ℚ)) * omegaSeries r (B_full 0)) =
          ((P₀.coeff v : ℤ) : ℚ) := by
      dsimp [P, B_full, omegaSeries]
      rw [mul_one, coeff_polyToPS, Polynomial.coeff_map, apply_intCastRingHom]
    rw [h0_term]
    congr 1
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [P, P_pos, B_full]
    rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
    have hlhs_simp :
        ∀ k ∈ range (v + 1),
          PowerSeries.coeff k (polyToPS ((∑ m : Fin (D + 1),
              C ((r : ℤ) ^ (2 * D) * pTilde i m) * X ^ (m : ℕ)).map (Int.castRingHom ℚ))) *
            PowerSeries.coeff (v - k) (omegaSeries r (β i - 1)) =
          if hk : k < D + 1 then
            (((r : ℤ) ^ (2 * D) * pTilde i ⟨k, hk⟩ : ℤ) : ℚ) * b_tay i (v - k)
          else 0 := by
      intro k _
      rw [coeff_polyToPS, Polynomial.coeff_map, apply_intCastRingHom, coeff_sum_fin_C_mul_X_pow]
      split_ifs with hk
      · rfl
      · simp
    rw [Finset.sum_congr rfl hlhs_simp]
    let f_nat : ℕ → ℚ := fun m =>
      if hm : m < D + 1 then
        if m ≤ v then
          (((r : ℤ) ^ (2 * D) * pTilde i ⟨m, hm⟩ : ℤ) : ℚ) * b_tay i (v - m)
        else 0
      else 0
    have hrhs_eq :
        (∑ m : Fin (D + 1),
          if (m : ℕ) ≤ v then
            (((r : ℤ) ^ (2 * D) * pTilde i m : ℤ) : ℚ) * b_tay i (v - (m : ℕ))
          else 0) =
        ∑ m ∈ range (D + 1), f_nat m := by
      rw [← Fin.sum_univ_eq_sum_range f_nat (D + 1)]
      refine Finset.sum_congr rfl fun m _ => ?_
      simp only [f_nat, m.isLt, ↓reduceDIte]
    rw [hrhs_eq]
    by_cases hvD : v ≤ D
    · refine (Finset.sum_congr rfl fun k hk => ?_).trans
        (Finset.sum_subset (Finset.range_mono (by omega : v + 1 ≤ D + 1)) fun k _ hk_not => ?_)
      · have hkv : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp [f_nat]
        split_ifs <;> rfl
      · have hnot_le : ¬ k ≤ v := by
          simp only [Finset.mem_range, not_lt] at hk_not
          omega
        dsimp [f_nat]; split_ifs <;> rfl
    · symm
      refine (Finset.sum_subset (Finset.range_mono (by omega : D + 1 ≤ v + 1)) fun k _ hk_not => ?_).trans
        (Finset.sum_congr rfl fun k hk => ?_)
      · have hnot_lt : ¬ k < D + 1 := by simpa [Finset.mem_range] using hk_not
        simp only [f_nat, hnot_lt, ↓reduceDIte]
      · have hkv : k ≤ v := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
        dsimp [f_nat]
        split_ifs <;> rfl
  have hvanish :
      ∀ v : ℕ, v < 3 * D + 1 → PowerSeries.coeff v R_full = 0 := by
    intro v hv
    rw [hcoeff_R_full v]
    by_cases hvD : v < D + 1
    · dsimp [P₀]
      rw [coeff_sum_fin_C_mul_X_pow]
      simp only [hvD, ↓reduceDIte]
      rw [hp0_coeff ⟨v, hvD⟩]
      simp
    · have hP0_zero : P₀.coeff v = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP_deg 0) (by omega))
      rw [hP0_zero, Int.cast_zero, zero_add]
      let t_idx : Fin K := ⟨v - (D + 1), by dsimp [K]; omega⟩
      have ht_eq : D + 1 + (t_idx : ℕ) = v := by dsimp [t_idx]; omega
      have hlin0 := hpTilde_vanish t_idx
      have hscale :
          ((r : ℚ) ^ (2 * v)) *
            (∑ i : Fin 4, ∑ k : Fin (D + 1),
              if (k : ℕ) ≤ v then
                (((r : ℤ) ^ (2 * D) * pTilde i k : ℤ) : ℚ) * b_tay i (v - (k : ℕ))
              else 0) = 0 := by
        have hlinQ :
            (((r : ℤ) ^ (2 * D) : ℤ) : ℚ) *
              (∑ ik : Fin 4 × Fin (D + 1), (A_mat t_idx ik : ℚ) * (pTilde_vec ik : ℚ)) = 0 := by
          have hzQ : (∑ ik : Fin 4 × Fin (D + 1), (A_mat t_idx ik : ℚ) * (pTilde_vec ik : ℚ)) = 0 := by
            exact_mod_cast hlin0
          rw [hzQ, mul_zero]
        rw [← hlinQ, Fintype.sum_prod_type, Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun i _ => ?_
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hkv : (k : ℕ) ≤ v := by
          have := k.isLt
          omega
        simp only [hkv, ↓reduceIte]
        dsimp [A_mat, R, pTilde, b_tay]
        rw [ht_eq]
        have ha_eq := ha_tay_eq i (v - (k : ℕ))
        push_cast at ha_eq ⊢
        rw [ha_eq]
        have hexp : (r : ℚ) ^ (2 * v) = ((r : ℚ) ^ 2) ^ (k : ℕ) * (r : ℚ) ^ (2 * (v - (k : ℕ))) := by
          rw [← pow_mul, ← pow_add]
          congr 1
          omega
        rw [hexp]
        ring
      have hr2v_ne : (r : ℚ) ^ (2 * v) ≠ 0 := pow_ne_zero _ (Nat.cast_ne_zero.mpr (by omega))
      exact (mul_eq_zero.mp hscale).resolve_left hr2v_ne
  have hrCoeff_bound :
      ∀ v : ℕ, 3 * D + 1 ≤ v → |PowerSeries.coeff v R_full| ≤ B₀ * (2 * (M : ℚ)) ^ v := by
    intro v hv
    rw [hcoeff_R_full v]
    have hP0_zero : P₀.coeff v = 0 :=
      Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt (hP_deg 0) (by omega))
    rw [hP0_zero, Int.cast_zero, zero_add]
    exact hsum_bound_aux v
  have hB₀_paper :
      (B₀ : ℝ) ≤ (4 : ℝ) ^ M * (2 * (r : ℝ) ^ ((13 : ℝ) / 2) * (2 * (M : ℝ))) ^ D := by
    dsimp [B₀]
    push_cast
    have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
    have hr1_R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
    have hr_pow_le : (r : ℝ) * ((r : ℝ) ^ 6) ^ D ≤ ((r : ℝ) ^ ((13 : ℝ) / 2)) ^ D := by
      have hlhs_pow : (r : ℝ) * ((r : ℝ) ^ 6) ^ D = (r : ℝ) ^ (((6 * D + 1 : ℕ) : ℝ)) := by
        rw [Real.rpow_natCast, ← pow_mul, ← pow_succ']
      have hrhs_pow : (((r : ℝ) ^ ((13 : ℝ) / 2)) ^ D) = (r : ℝ) ^ (((13 : ℝ) / 2) * (D : ℝ)) := by
        rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hr_pos)]
      rw [hlhs_pow, hrhs_pow]
      refine Real.rpow_le_rpow_of_exponent_le hr1_R ?_
      push_cast
      have hD2 : (2 : ℝ) ≤ (D : ℝ) := by exact_mod_cast (by omega : 2 ≤ D)
      linarith
    calc (4 : ℝ) ^ M * (r : ℝ) * (4 * (r : ℝ) ^ 6 * (M : ℝ)) ^ D
        = (4 : ℝ) ^ M * ((r : ℝ) * ((r : ℝ) ^ 6) ^ D) * (4 * (M : ℝ)) ^ D := by
          rw [mul_comm (4 : ℝ) ((r : ℝ) ^ 6), mul_assoc ((r : ℝ) ^ 6), mul_pow]
          ring
      _ ≤ (4 : ℝ) ^ M * (((r : ℝ) ^ ((13 : ℝ) / 2)) ^ D) * (4 * (M : ℝ)) ^ D := by
          refine mul_le_mul_of_nonneg_right
            (mul_le_mul_of_nonneg_left hr_pow_le (by positivity))
            (by positivity)
      _ = (4 : ℝ) ^ M * (2 * (r : ℝ) ^ ((13 : ℝ) / 2) * (2 * (M : ℝ))) ^ D := by
          rw [mul_assoc ((4 : ℝ) ^ M), ← mul_pow]
          congr 2
          ring
  exact ⟨P, hP_deg, hP_nonzero, hP_coeff_bound, hvanish, hrCoeff_bound, hB₀_paper⟩

end PadeLean
