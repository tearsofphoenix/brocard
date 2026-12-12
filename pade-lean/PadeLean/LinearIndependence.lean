import PadeLean.TaylorBounds
import PadeLean.TransitionMatrix
import Mathlib.RingTheory.PowerSeries.Derivative
import Mathlib.RingTheory.PowerSeries.Inverse
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.Tactic

namespace PadeLean

open Finset Polynomial

@[simp]
theorem apply_intCastRingHom (z : ℤ) : (Int.castRingHom ℚ) z = (z : ℚ) := rfl

/-- `(1 - j X) ∈ ℤ[X]`. -/
noncomputable def denomFactor (j : ℕ) : Polynomial ℤ :=
  1 - C (j : ℤ) * X

/-- `∏_{j=a}^{b-1} (1 - j X) ∈ ℤ[X]`. -/
noncomputable def denomProd (a b : ℕ) : Polynomial ℤ :=
  ∏ j ∈ Ico a b, denomFactor j

/-- `T(X) = r * ∏_{j=1}^M (1 - j X) ∈ ℤ[X]`. -/
noncomputable def polyT (r M : ℕ) : Polynomial ℤ :=
  C (r : ℤ) * denomProd 1 (M + 1)

/-- Single summand `j * ∏_{1 ≤ t ≤ M, t ≠ j} (1 - t X) ∈ ℤ[X]` of `T(X) A_i(X)`. -/
noncomputable def singleTA (j M : ℕ) : Polynomial ℤ :=
  C (j : ℤ) * (denomProd 1 j * denomProd (j + 1) (M + 1))

/-- `T(X) A_B(X) = ∑_{j=1}^B j * ∏_{1 ≤ t ≤ M, t ≠ j} (1 - t X) ∈ ℤ[X]` (`B = β_i - 1 ≤ M`). -/
noncomputable def polyTA (B M : ℕ) : Polynomial ℤ :=
  ∑ j ∈ Ico 1 (B + 1), singleTA j M

@[simp]
theorem polyTA_zero (M : ℕ) : polyTA 0 M = 0 := by
  simp [polyTA]

theorem polyTA_succ (B M : ℕ) :
    polyTA (B + 1) M = polyTA B M + singleTA (B + 1) M := by
  unfold polyTA
  exact Finset.sum_Ico_succ_top (by omega : 1 ≤ B + 1) (fun j => singleTA j M)

theorem denomFactor_mul_compl {j M : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    denomFactor j * (denomProd 1 j * denomProd (j + 1) (M + 1)) = denomProd 1 (M + 1) := by
  have h1 : denomProd 1 j * denomFactor j = denomProd 1 (j + 1) := by
    unfold denomProd
    exact (Finset.prod_Ico_succ_top hj1 denomFactor).symm
  have h2 : denomProd 1 (j + 1) * denomProd (j + 1) (M + 1) = denomProd 1 (M + 1) := by
    unfold denomProd
    exact Finset.prod_Ico_consecutive denomFactor (by omega : 1 ≤ j + 1) (by omega : j + 1 ≤ M + 1)
  calc denomFactor j * (denomProd 1 j * denomProd (j + 1) (M + 1))
      = (denomProd 1 j * denomFactor j) * denomProd (j + 1) (M + 1) := by ring
    _ = denomProd 1 (M + 1) := by rw [h1, h2]

theorem natDegree_denomFactor_le (j : ℕ) : (denomFactor j).natDegree ≤ 1 := by
  unfold denomFactor
  refine (Polynomial.natDegree_sub_le _ _).trans (max_le ?_ ?_)
  · simp
  · refine (Polynomial.natDegree_mul_le).trans ?_
    simp

theorem natDegree_denomProd_le (a b : ℕ) : (denomProd a b).natDegree ≤ b - a := by
  by_cases hab : a ≤ b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction k with
    | zero => simp [denomProd]
    | succ k ih =>
        have hstep : denomProd a (a + (k + 1)) = denomProd a (a + k) * denomFactor (a + k) := by
          unfold denomProd
          have htop : a + (k + 1) = (a + k) + 1 := by omega
          rw [htop, Finset.prod_Ico_succ_top (by omega : a ≤ a + k)]
        rw [hstep]
        refine (Polynomial.natDegree_mul_le).trans ?_
        have hd := natDegree_denomFactor_le (a + k)
        omega
  · have hEmpty : Ico a b = ∅ := Finset.Ico_eq_empty (by omega : ¬ a < b)
    simp [denomProd, hEmpty]

theorem natDegree_polyT_le (r M : ℕ) : (polyT r M).natDegree ≤ M := by
  unfold polyT
  refine (Polynomial.natDegree_mul_le).trans ?_
  have hd := natDegree_denomProd_le 1 (M + 1)
  simp only [Polynomial.natDegree_C, zero_add]
  omega

theorem natDegree_singleTA_le {j M : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    (singleTA j M).natDegree ≤ M - 1 := by
  unfold singleTA
  refine (Polynomial.natDegree_mul_le).trans ?_
  simp only [Polynomial.natDegree_C, zero_add]
  refine (Polynomial.natDegree_mul_le).trans ?_
  have h1 := natDegree_denomProd_le 1 j
  have h2 := natDegree_denomProd_le (j + 1) (M + 1)
  omega

theorem natDegree_polyTA_le {B M : ℕ} (hBM : B ≤ M) : (polyTA B M).natDegree ≤ M - 1 := by
  induction B with
  | zero => simp [polyTA]
  | succ B ih =>
      rw [polyTA_succ]
      refine (Polynomial.natDegree_add_le _ _).trans (max_le (ih (by omega)) ?_)
      exact natDegree_singleTA_le (by omega) hBM

/-- Ring homomorphism embedding `Polynomial ℚ` into `PowerSeries ℚ`. -/
noncomputable def polyToPS : Polynomial ℚ →+* PowerSeries ℚ :=
  Polynomial.coeToPowerSeries.ringHom

theorem coeff_polyToPS (p : Polynomial ℚ) (n : ℕ) :
    PowerSeries.coeff n (polyToPS p) = p.coeff n := by
  simp [polyToPS]

theorem polyToPS_injective : Function.Injective polyToPS := by
  intro p q hpq
  ext n
  simpa [coeff_polyToPS] using congr_arg (PowerSeries.coeff n) hpq

theorem derivative_polyToPS (p : Polynomial ℚ) :
    PowerSeries.derivative (polyToPS p) = polyToPS (Polynomial.derivative p) := by
  ext n
  simp [PowerSeries.coeff_derivative, coeff_polyToPS, Polynomial.coeff_derivative]

theorem polyToPS_X : polyToPS X = PowerSeries.X := by
  ext n
  simp [coeff_polyToPS, Polynomial.coeff_X, PowerSeries.coeff_X, eq_comm]

theorem polyToPS_C (c : ℚ) : polyToPS (C c) = PowerSeries.C c := by
  ext n
  cases n <;> simp [coeff_polyToPS, Polynomial.coeff_C]

theorem isUnit_factorSeries (r j : ℕ) : IsUnit (factorSeries r j) := by
  rw [PowerSeries.isUnit_iff_constantCoeff]
  have h0 : PowerSeries.constantCoeff (factorSeries r j) = 1 := by
    rw [← PowerSeries.coeff_zero_eq_constantCoeff]
    simp [factorSeries]
  rw [h0]
  exact isUnit_one

theorem isUnit_omegaSeries (r : ℕ) : ∀ B : ℕ, IsUnit (omegaSeries r B)
  | 0 => by simp [omegaSeries]
  | B + 1 => by
      rw [omegaSeries]
      exact (isUnit_omegaSeries r B).mul (isUnit_factorSeries r (B + 1))

/-- Differential equation of `factorSeries r j`:
`r * (1 - j X) * D((1 - j X)^{-1/r}) = j * (1 - j X)^{-1/r}` in `PowerSeries ℚ`. -/
theorem factorSeries_ode {r : ℕ} (hr : 1 ≤ r) (j : ℕ) :
    polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) * PowerSeries.derivative (factorSeries r j) =
      polyToPS (C (j : ℚ)) * factorSeries r j := by
  have hpoly :
      polyToPS (C (r : ℚ) * (1 - C (j : ℚ) * X)) * PowerSeries.derivative (factorSeries r j) =
        PowerSeries.C (r : ℚ) *
          (PowerSeries.derivative (factorSeries r j) -
            PowerSeries.C (j : ℚ) *
              (PowerSeries.X * PowerSeries.derivative (factorSeries r j))) := by
    simp only [map_mul, map_sub, map_one, polyToPS_C, polyToPS_X]
    ring
  rw [hpoly, polyToPS_C]
  have hr0 : (r : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  ext n
  cases n with
  | zero =>
      simp only [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_zero_X_mul, mul_zero,
        sub_zero, PowerSeries.coeff_derivative]
      simp only [factorSeries, PowerSeries.coeff_mk, Nat.cast_zero, zero_add, mul_one,
        pow_zero, negInvBinom_zero]
      rw [negInvBinom_succ hr 0]
      simp only [negInvBinom_zero, Nat.cast_zero, zero_mul, zero_add, one_mul, pow_one]
      field_simp [hr0]
  | succ m =>
      simp only [PowerSeries.coeff_C_mul, map_sub, PowerSeries.coeff_succ_X_mul,
        PowerSeries.coeff_derivative]
      simp only [factorSeries, PowerSeries.coeff_mk]
      have hm2 : ((m + 1 : ℕ) : ℚ) + 1 ≠ 0 := by positivity
      rw [negInvBinom_succ hr (m + 1)]
      push_cast
      field_simp [hr0, hm2]
      ring

/-- Differential equation of `omegaSeries r B` (`B ≤ M`):
`T(X) * D(ω_B(X)) = (T A_B)(X) * ω_B(X)` in `PowerSeries ℚ`. -/
theorem polyT_mul_derivative_omegaSeries {r : ℕ} (hr : 1 ≤ r) (M : ℕ) :
    ∀ {B : ℕ}, B ≤ M →
      polyToPS ((polyT r M).map (Int.castRingHom ℚ)) * PowerSeries.derivative (omegaSeries r B) =
        polyToPS ((polyTA B M).map (Int.castRingHom ℚ)) * omegaSeries r B
  | 0, _ => by
      simp [omegaSeries, polyTA_zero]
  | B + 1, hBM => by
      have ih := polyT_mul_derivative_omegaSeries hr M (by omega : B ≤ M)
      rw [omegaSeries, Derivation.leibniz PowerSeries.derivative, mul_add]
      simp only [smul_eq_mul]
      have hterm1 :
          polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
              (omegaSeries r B * PowerSeries.derivative (factorSeries r (B + 1))) =
            polyToPS ((singleTA (B + 1) M).map (Int.castRingHom ℚ)) *
              (omegaSeries r B * factorSeries r (B + 1)) := by
        have hT_split :
            polyT r M =
              (C (r : ℤ) * denomFactor (B + 1)) *
                (denomProd 1 (B + 1) * denomProd (B + 2) (M + 1)) := by
          unfold polyT
          rw [← denomFactor_mul_compl (by omega : 1 ≤ B + 1) hBM]
          ring
        have hT_ps :
            polyToPS ((polyT r M).map (Int.castRingHom ℚ)) =
              polyToPS (C (r : ℚ) * (1 - C ((B + 1 : ℕ) : ℚ) * X)) *
                polyToPS ((denomProd 1 (B + 1) * denomProd (B + 2) (M + 1)).map (Int.castRingHom ℚ)) := by
          rw [hT_split]
          simp [denomFactor, map_mul, map_sub]
        have hS_ps :
            polyToPS ((singleTA (B + 1) M).map (Int.castRingHom ℚ)) =
              polyToPS (C ((B + 1 : ℕ) : ℚ)) *
                polyToPS ((denomProd 1 (B + 1) * denomProd (B + 2) (M + 1)).map (Int.castRingHom ℚ)) := by
          unfold singleTA
          simp [map_mul]
        calc polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
              (omegaSeries r B * PowerSeries.derivative (factorSeries r (B + 1)))
            = omegaSeries r B *
                polyToPS ((denomProd 1 (B + 1) * denomProd (B + 2) (M + 1)).map (Int.castRingHom ℚ)) *
                (polyToPS (C (r : ℚ) * (1 - C ((B + 1 : ℕ) : ℚ) * X)) *
                  PowerSeries.derivative (factorSeries r (B + 1))) := by
              rw [hT_ps]
              ring
          _ = omegaSeries r B *
                polyToPS ((denomProd 1 (B + 1) * denomProd (B + 2) (M + 1)).map (Int.castRingHom ℚ)) *
                (polyToPS (C ((B + 1 : ℕ) : ℚ)) * factorSeries r (B + 1)) := by
              rw [factorSeries_ode hr (B + 1)]
          _ = polyToPS ((singleTA (B + 1) M).map (Int.castRingHom ℚ)) *
                (omegaSeries r B * factorSeries r (B + 1)) := by
              rw [hS_ps]
              ring
      have hterm2 :
          polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
              (factorSeries r (B + 1) * PowerSeries.derivative (omegaSeries r B)) =
            polyToPS ((polyTA B M).map (Int.castRingHom ℚ)) *
              (omegaSeries r B * factorSeries r (B + 1)) := by
        calc polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
              (factorSeries r (B + 1) * PowerSeries.derivative (omegaSeries r B))
            = (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
                PowerSeries.derivative (omegaSeries r B)) * factorSeries r (B + 1) := by ring
          _ = (polyToPS ((polyTA B M).map (Int.castRingHom ℚ)) * omegaSeries r B) *
                factorSeries r (B + 1) := by rw [ih]
          _ = polyToPS ((polyTA B M).map (Int.castRingHom ℚ)) *
                (omegaSeries r B * factorSeries r (B + 1)) := by ring
      rw [hterm1, hterm2, polyTA_succ, Polynomial.map_add, map_add]
      ring

theorem X_sub_C_mul_derivative_pow_mul (α : ℚ) :
    ∀ (a : ℕ) (f : Polynomial ℚ),
      (X - C α) * derivative ((X - C α) ^ a * f) =
        (X - C α) ^ a * (C (a : ℚ) * f + (X - C α) * derivative f)
  | 0, f => by simp
  | a + 1, f => by
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C,
        sub_zero, mul_one, pow_succ]
      push_cast
      ring

theorem eval_denomProd_one_div_ne_zero {M : ℕ} (_hM : 1 ≤ M) :
    ((denomProd 1 M).map (Int.castRingHom ℚ)).eval (1 / (M : ℚ)) ≠ 0 := by
  unfold denomProd
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hjlt : j < M := (Finset.mem_Ico.mp hj).2
  have hjQ : (j : ℚ) < (M : ℚ) := Nat.cast_lt.mpr hjlt
  have hM0 : (0 : ℚ) < (M : ℚ) := Nat.cast_pos.mpr (by omega)
  simp only [denomFactor, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, apply_intCastRingHom, Int.cast_natCast,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  intro h0
  have : (j : ℚ) = (M : ℚ) := by
    field_simp [ne_of_gt hM0] at h0
    linarith
  linarith

theorem eval_polyTA_sub_one_div {B₀ M : ℕ} (hBM : B₀ < M) :
    (((polyTA M M).map (Int.castRingHom ℚ)) -
      ((polyTA B₀ M).map (Int.castRingHom ℚ))).eval (1 / (M : ℚ)) =
      (M : ℚ) * ((denomProd 1 M).map (Int.castRingHom ℚ)).eval (1 / (M : ℚ)) := by
  have hsplit :
      polyTA M M = polyTA B₀ M + ∑ j ∈ Ico (B₀ + 1) (M + 1), singleTA j M := by
    unfold polyTA
    exact (Finset.sum_Ico_consecutive (fun j => singleTA j M)
      (by omega : 1 ≤ B₀ + 1) (by omega : B₀ + 1 ≤ M + 1)).symm
  have hdiff : polyTA M M - polyTA B₀ M = ∑ j ∈ Ico (B₀ + 1) (M + 1), singleTA j M := by
    rw [hsplit, add_sub_cancel_left]
  rw [← Polynomial.map_sub, hdiff, Finset.sum_Ico_succ_top (by omega : B₀ + 1 ≤ M)]
  rw [Polynomial.map_add, Polynomial.eval_add, Polynomial.map_sum, poly_eval_sum]
  have hlow_zero :
      ∑ j ∈ Ico (B₀ + 1) M, ((singleTA j M).map (Int.castRingHom ℚ)).eval (1 / (M : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hjlt : j < M := (Finset.mem_Ico.mp hj).2
    have hM_mem : M ∈ Ico (j + 1) (M + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    unfold singleTA denomProd
    simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
      Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
    have hfac0 :
        ∏ x ∈ Ico (j + 1) (M + 1),
          ((denomFactor x).map (Int.castRingHom ℚ)).eval (1 / (M : ℚ)) = 0 := by
      refine Finset.prod_eq_zero hM_mem ?_
      have hM0 : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
      simp [denomFactor, hM0]
    rw [hfac0, mul_zero, mul_zero]
  rw [hlow_zero, zero_add]
  unfold singleTA
  have hEmpty : denomProd (M + 1) (M + 1) = 1 := by simp [denomProd]
  rw [hEmpty, mul_one]
  simp [Polynomial.map_mul, Polynomial.eval_mul]

/-- Core `Finset ℕ` induction for **Lemma 4.1 (`lem:lin-indep`)**:
for `r ≥ 2`, the formal power series `ω_B(X) = ∏_{j=1}^B (1 - j X)^{-1/r}` (`B ∈ ℕ`) are
linearly independent over `ℚ[X]`. -/
theorem linear_independent_omegaSeries_finset {r : ℕ} (hr : 2 ≤ r) :
    ∀ (n : ℕ) (s : Finset ℕ) (U : ℕ → Polynomial ℚ),
      s.card = n →
      ∑ B ∈ s, polyToPS (U B) * omegaSeries r B = 0 →
      ∀ B ∈ s, U B = 0 := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro s U hcard hsum
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hs : s = ∅ := Finset.card_eq_zero.mp hcard
        subst hs
        intro B hB
        simp at hB
      · by_cases hex_zero : ∃ B₀ ∈ s, U B₀ = 0
        · obtain ⟨B₀, hB₀_mem, hUB₀⟩ := hex_zero
          let s' := s.erase B₀
          have hcard' : s'.card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem hB₀_mem
          have hsum' : ∑ B ∈ s', polyToPS (U B) * omegaSeries r B = 0 := by
            have hnot : B₀ ∉ s' := by simp [s']
            rw [← Finset.insert_erase hB₀_mem] at hsum
            rw [Finset.sum_insert hnot, hUB₀, map_zero, zero_mul, zero_add] at hsum
            exact hsum
          have hih := ih s'.card hcard' s' U rfl hsum'
          intro B hB
          by_cases hBB₀ : B = B₀
          · subst hBB₀; exact hUB₀
          · exact hih B (Finset.mem_erase.mpr ⟨hBB₀, hB⟩)
        · simp only [not_exists, not_and] at hex_zero
          have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
          by_cases hn1 : n = 1
          · obtain ⟨B, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hn1)
            rw [Finset.sum_singleton] at hsum
            obtain ⟨u_unit, hu_eq⟩ := isUnit_omegaSeries r B
            rw [← hu_eq] at hsum
            have hU0_ps : polyToPS (U B) = 0 := by
              have := congr_arg (· * (↑u_unit⁻¹ : PowerSeries ℚ)) hsum
              simpa [mul_assoc] using this
            have hUB0 : U B = 0 := polyToPS_injective (by simpa using hU0_ps)
            exact False.elim (hex_zero B (Finset.mem_singleton_self B) hUB0)
          · have hn2 : 2 ≤ s.card := by omega
            let M := s.max' hs_ne
            have hM_mem : M ∈ s := Finset.max'_mem s hs_ne
            have hle_M : ∀ B ∈ s, B ≤ M := fun B hB => Finset.le_max' s B hB
            let s' := s.erase M
            have hcard' : s'.card = n - 1 := by
              rw [Finset.card_erase_of_mem hM_mem, hcard]
            have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨B₀, hB₀_s'⟩ := hs'_ne
            have hB₀_ne : B₀ ≠ M := (Finset.mem_erase.mp hB₀_s').1
            have hB₀_mem : B₀ ∈ s := (Finset.mem_erase.mp hB₀_s').2
            have hB₀_lt : B₀ < M := lt_of_le_of_ne (hle_M B₀ hB₀_mem) hB₀_ne
            have hM1 : 1 ≤ M := by omega
            have hr1 : 1 ≤ r := by omega
            let TQ : Polynomial ℚ := (polyT r M).map (Int.castRingHom ℚ)
            let TAQ : ℕ → Polynomial ℚ := fun B => (polyTA B M).map (Int.castRingHom ℚ)
            let DU : ℕ → Polynomial ℚ := fun B => TQ * derivative (U B) + TAQ B * U B
            have hderiv_sum : ∑ B ∈ s, polyToPS (DU B) * omegaSeries r B = 0 := by
              have hd := congr_arg (fun f => polyToPS TQ * PowerSeries.derivative f) hsum
              simp only [map_zero, mul_zero, map_sum, Finset.mul_sum] at hd
              rw [← hd]
              refine Finset.sum_congr rfl fun B hB => ?_
              rw [Derivation.leibniz PowerSeries.derivative, derivative_polyToPS]
              simp only [smul_eq_mul]
              calc polyToPS (TQ * derivative (U B) + TAQ B * U B) * omegaSeries r B
                  = polyToPS TQ * polyToPS (derivative (U B)) * omegaSeries r B +
                      polyToPS (U B) * (polyToPS (TAQ B) * omegaSeries r B) := by
                    simp [map_add, map_mul]
                    ring
                _ = polyToPS TQ * polyToPS (derivative (U B)) * omegaSeries r B +
                      polyToPS (U B) * (polyToPS TQ * PowerSeries.derivative (omegaSeries r B)) := by
                    rw [← polyT_mul_derivative_omegaSeries hr1 M (hle_M B hB)]
                _ = polyToPS TQ * (polyToPS (U B) * PowerSeries.derivative (omegaSeries r B) +
                      omegaSeries r B * polyToPS (derivative (U B))) := by
                    ring
            let V : ℕ → Polynomial ℚ := fun B => DU M * U B - U M * DU B
            have hV_sum : ∑ B ∈ s, polyToPS (V B) * omegaSeries r B = 0 := by
              have hcomb :
                  polyToPS (DU M) * (∑ B ∈ s, polyToPS (U B) * omegaSeries r B) -
                    polyToPS (U M) * (∑ B ∈ s, polyToPS (DU B) * omegaSeries r B) = 0 := by
                rw [hsum, hderiv_sum, mul_zero, mul_zero, sub_self]
              rw [← hcomb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun B _ => ?_
              simp [V, map_sub, map_mul]
              ring
            have hVM : V M = 0 := by simp [V]; ring
            have hV_s' : ∑ B ∈ s', polyToPS (V B) * omegaSeries r B = 0 := by
              have hnot : M ∉ s' := by simp [s']
              rw [← Finset.insert_erase hM_mem] at hV_sum
              rw [Finset.sum_insert hnot, hVM, map_zero, zero_mul, zero_add] at hV_sum
              exact hV_sum
            have hV_zero := ih s'.card (by omega) s' V rfl hV_s'
            have hVB₀ : V B₀ = 0 := hV_zero B₀ hB₀_s'
            have hode :
                TQ * (U M * derivative (U B₀) - derivative (U M) * U B₀) =
                  U M * U B₀ * (TAQ M - TAQ B₀) := by
              have h0 : DU M * U B₀ - U M * DU B₀ = 0 := hVB₀
              dsimp [DU] at h0
              linear_combination -h0
            let α : ℚ := 1 / (M : ℚ)
            have hM_ne_Q : (M : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            let QM : Polynomial ℚ := (denomProd 1 M).map (Int.castRingHom ℚ)
            have hTQ_fac : TQ = C (-(r : ℚ) * (M : ℚ)) * QM * (X - C α) := by
              have hT_top : polyT r M = C (r : ℤ) * (denomProd 1 M * denomFactor M) := by
                unfold polyT denomProd
                rw [Finset.prod_Ico_succ_top hM1]
              have hlin :
                  ((denomFactor M).map (Int.castRingHom ℚ)) = C (-(M : ℚ)) * (X - C α) := by
                simp only [denomFactor, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
                  Polynomial.map_C, Polynomial.map_X, apply_intCastRingHom, Int.cast_natCast, α]
                have hcancelM : C (-(M : ℚ)) * C (1 / (M : ℚ)) = -1 := by
                  rw [← C_mul]
                  have : -(M : ℚ) * (1 / (M : ℚ)) = -1 := by field_simp [hM_ne_Q]
                  rw [this, C_neg, C_1]
                calc (1 : Polynomial ℚ) - C (M : ℚ) * X
                    = - (C (-(M : ℚ)) * C (1 / (M : ℚ))) + C (-(M : ℚ)) * X := by
                      rw [hcancelM, neg_neg, C_neg]
                      ring
                  _ = C (-(M : ℚ)) * (X - C (1 / (M : ℚ))) := by ring
              dsimp [TQ, QM]
              rw [hT_top, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
                apply_intCastRingHom, Int.cast_natCast, hlin]
              simp only [C_mul, C_neg]
              ring
            have hUM_ne : U M ≠ 0 := hex_zero M hM_mem
            have hUB₀_ne : U B₀ ≠ 0 := hex_zero B₀ hB₀_mem
            set a := (U M).rootMultiplicity α with ha_def
            set b := (U B₀).rootMultiplicity α with hb_def
            obtain ⟨f, hf⟩ := Polynomial.pow_rootMultiplicity_dvd (U M) α
            obtain ⟨g, hg⟩ := Polynomial.pow_rootMultiplicity_dvd (U B₀) α
            have hf_ne : f.eval α ≠ 0 := by
              intro hf0
              obtain ⟨f1, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hf0
              have hdvd1 : (X - C α) ^ (a + 1) ∣ U M := ⟨f1, by rw [hf, pow_succ]; ring⟩
              rw [ha_def] at hdvd1
              exact (Polynomial.pow_rootMultiplicity_not_dvd hUM_ne α) hdvd1
            have hg_ne : g.eval α ≠ 0 := by
              intro hg0
              obtain ⟨g1, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hg0
              have hdvd1 : (X - C α) ^ (b + 1) ∣ U B₀ := ⟨g1, by rw [hg, pow_succ]; ring⟩
              rw [hb_def] at hdvd1
              exact (Polynomial.pow_rootMultiplicity_not_dvd hUB₀_ne α) hdvd1
            have hwron :
                (X - C α) * (U M * derivative (U B₀) - derivative (U M) * U B₀) =
                  (X - C α) ^ (a + b) *
                    (C ((b : ℚ) - (a : ℚ)) * (f * g) +
                      (X - C α) * (f * derivative g - derivative f * g)) := by
              have hdf := X_sub_C_mul_derivative_pow_mul α a f
              have hdg := X_sub_C_mul_derivative_pow_mul α b g
              calc (X - C α) * (U M * derivative (U B₀) - derivative (U M) * U B₀)
                  = U M * ((X - C α) * derivative ((X - C α) ^ b * g)) -
                      ((X - C α) * derivative ((X - C α) ^ a * f)) * U B₀ := by
                    rw [hf, hg]
                    ring
                _ = ((X - C α) ^ a * f) *
                      ((X - C α) ^ b * (C (b : ℚ) * g + (X - C α) * derivative g)) -
                    ((X - C α) ^ a * (C (a : ℚ) * f + (X - C α) * derivative f)) *
                      ((X - C α) ^ b * g) := by
                    rw [hdf, hdg, hf, hg]
                _ = (X - C α) ^ (a + b) *
                      (C ((b : ℚ) - (a : ℚ)) * (f * g) +
                        (X - C α) * (f * derivative g - derivative f * g)) := by
                    rw [pow_add, map_sub]
                    ring
            have hfactored :
                (X - C α) ^ (a + b) *
                  (C (-(r : ℚ) * (M : ℚ)) * QM *
                    (C ((b : ℚ) - (a : ℚ)) * (f * g) +
                      (X - C α) * (f * derivative g - derivative f * g))) =
                (X - C α) ^ (a + b) * (f * g * (TAQ M - TAQ B₀)) := by
              calc (X - C α) ^ (a + b) *
                    (C (-(r : ℚ) * (M : ℚ)) * QM *
                      (C ((b : ℚ) - (a : ℚ)) * (f * g) +
                        (X - C α) * (f * derivative g - derivative f * g)))
                  = C (-(r : ℚ) * (M : ℚ)) * QM *
                      ((X - C α) * (U M * derivative (U B₀) - derivative (U M) * U B₀)) := by
                    rw [hwron]
                    ring
                _ = TQ * (U M * derivative (U B₀) - derivative (U M) * U B₀) := by
                    rw [hTQ_fac]
                    ring
                _ = U M * U B₀ * (TAQ M - TAQ B₀) := hode
                _ = (X - C α) ^ (a + b) * (f * g * (TAQ M - TAQ B₀)) := by
                    rw [hf, hg, pow_add]
                    ring
            have hcancel := mul_left_cancel₀
              (pow_ne_zero (a + b) (Polynomial.X_sub_C_ne_zero α)) hfactored
            have heval := congr_arg (Polynomial.eval α) hcancel
            have hTA_eval : (TAQ M - TAQ B₀).eval α = (M : ℚ) * QM.eval α :=
              eval_polyTA_sub_one_div hB₀_lt
            simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
              Polynomial.eval_C, Polynomial.eval_X, sub_self, zero_mul, add_zero, hTA_eval] at heval
            have hQM_ne : QM.eval α ≠ 0 := eval_denomProd_one_div_ne_zero hM1
            have hprod_ne : (M : ℚ) * QM.eval α * f.eval α * g.eval α ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero hM_ne_Q hQM_ne) hf_ne) hg_ne
            have hrelQ :
                (((a : ℤ) - (b : ℤ)) * (r : ℤ) : ℚ) *
                  ((M : ℚ) * QM.eval α * f.eval α * g.eval α) =
                1 * ((M : ℚ) * QM.eval α * f.eval α * g.eval α) := by
              push_cast
              linarith
            have h1Q : (((a : ℤ) - (b : ℤ)) * (r : ℤ) : ℚ) = 1 :=
              mul_right_cancel₀ hprod_ne hrelQ
            have h1Z : ((a : ℤ) - (b : ℤ)) * (r : ℤ) = 1 := by
              exact_mod_cast h1Q
            have hr2Z : (2 : ℤ) ≤ (r : ℤ) := by exact_mod_cast hr
            by_cases hd : (a : ℤ) - (b : ℤ) ≤ 0
            · nlinarith
            · have hd1 : (1 : ℤ) ≤ (a : ℤ) - (b : ℤ) := by omega
              nlinarith

/-- **Lemma 4.1 (`lem:lin-indep`) — Linear independence of `ω_{i_1}, ..., ω_{i_q}` over `ℚ[X]`**:
For `r ≥ 2` and any injective tuple `B : Fin q → ℕ` (in particular any strictly increasing
`β_0 < β_1 < ... < β_m` with `B s = β_{i_s} - 1`),
`∑_s U_s(X) ω_{B(s)}(X) = 0` in `PowerSeries ℚ` implies `U_s = 0` for all `s`. -/
theorem linear_independent_omegaSeries {r q : ℕ} (hr : 2 ≤ r)
    (B : Fin q → ℕ) (hB : Function.Injective B)
    (U : Fin q → Polynomial ℚ)
    (hsum : ∑ s : Fin q, polyToPS (U s) * omegaSeries r (B s) = 0) :
    ∀ s : Fin q, U s = 0 := by
  classical
  let s_img : Finset ℕ := Finset.univ.image B
  let U_ext : ℕ → Polynomial ℚ := fun b =>
    if h : ∃ s : Fin q, B s = b then U (Classical.choose h) else 0
  have hU_ext : ∀ s : Fin q, U_ext (B s) = U s := by
    intro s
    have hex : ∃ s' : Fin q, B s' = B s := ⟨s, rfl⟩
    simp only [U_ext, hex, ↓reduceDIte]
    exact congr_arg U (hB (Classical.choose_spec hex))
  have himg_sum : ∑ b ∈ s_img, polyToPS (U_ext b) * omegaSeries r b = 0 := by
    rw [Finset.sum_image (fun s1 _ s2 _ h12 => hB h12)]
    rw [← hsum]
    refine Finset.sum_congr rfl fun s _ => by rw [hU_ext s]
  have hall := linear_independent_omegaSeries_finset hr s_img.card s_img U_ext rfl himg_sum
  intro s
  have hmem : B s ∈ s_img := Finset.mem_image_of_mem B (Finset.mem_univ s)
  rw [← hU_ext s]
  exact hall (B s) hmem

end PadeLean
