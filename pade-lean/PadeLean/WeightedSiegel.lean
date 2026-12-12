import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Data.Fintype.BigOperators
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace PadeLean

open Finset

/-- Asymmetric weighted-box Siegel pigeonhole principle (Lemma 3.2 combinatorial core). -/
theorem siegel_weighted_box {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : κ → ι → ℕ) (b : ι → ℕ) (C : κ → ℕ)
    (hC : ∀ v, ∑ i, A v i * b i ≤ C v)
    (hcount : ∏ v, (C v + 1) < ∏ i, (b i + 1)) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ (∀ i, |x i| ≤ (b i : ℤ)) ∧
      ∀ v, ∑ i, (A v i : ℤ) * x i = 0 := by
  classical
  let evalMap : (∀ i : ι, Fin (b i + 1)) → (∀ v : κ, Fin (C v + 1)) :=
    fun p v =>
      ⟨∑ i, A v i * (p i : ℕ),
        Nat.lt_succ_of_le <|
          (Finset.sum_le_sum fun i _ =>
            Nat.mul_le_mul_left (A v i) (Nat.lt_succ_iff.mp (p i).isLt)).trans (hC v)⟩
  have hcard : Fintype.card (∀ v : κ, Fin (C v + 1)) < Fintype.card (∀ i : ι, Fin (b i + 1)) := by
    simpa [Fintype.card_pi, Fintype.card_fin] using hcount
  obtain ⟨p, q, hpq, heval⟩ := Fintype.exists_ne_map_eq_of_card_lt evalMap hcard
  refine ⟨fun i => ((p i : ℕ) : ℤ) - ((q i : ℕ) : ℤ), ?_, ?_, ?_⟩
  · intro hx0
    apply hpq
    funext i
    have hi : ((p i : ℕ) : ℤ) - ((q i : ℕ) : ℤ) = 0 := congr_fun hx0 i
    have hnat : (p i : ℕ) = (q i : ℕ) := by omega
    exact Fin.ext hnat
  · intro i
    dsimp only
    have hp : (p i : ℕ) ≤ b i := Nat.lt_succ_iff.mp (p i).isLt
    have hq : (q i : ℕ) ≤ b i := Nat.lt_succ_iff.mp (q i).isLt
    rw [abs_le]
    omega
  · intro v
    have hv : (evalMap p v : ℕ) = (evalMap q v : ℕ) :=
      congr_arg Fin.val (congr_fun heval v)
    dsimp [evalMap] at hv
    have hvZ : ∑ i, (A v i : ℤ) * ((p i : ℕ) : ℤ) = ∑ i, (A v i : ℤ) * ((q i : ℕ) : ℤ) := by
      exact_mod_cast hv
    simp only [mul_sub, Finset.sum_sub_distrib, hvZ, sub_self]

/-- Specialization of `siegel_weighted_box` to the initial Padé linear system (Lemma 3.2). -/
theorem siegel_weighted_box_pade (m D K c R W X₀ : ℕ)
    (A : Fin K → Fin m × Fin (D + 1) → ℕ)
    (hA : ∀ t i, A t i ≤ c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ) - (i.2 : ℕ)))
    (hcount : ∏ t : Fin K, (m * (D + 1) * c * R ^ (D + 1 + (t : ℕ)) *
          W ^ (D + 1 + (t : ℕ)) * X₀ + 1) <
        ∏ i : Fin m × Fin (D + 1), (X₀ * W ^ (i.2 : ℕ) + 1)) :
    ∃ x : Fin m × Fin (D + 1) → ℤ, x ≠ 0 ∧
      (∀ i, |x i| ≤ ((X₀ * W ^ (i.2 : ℕ) : ℕ) : ℤ)) ∧
      ∀ t, ∑ i, (A t i : ℤ) * x i = 0 := by
  refine siegel_weighted_box A
    (fun i => X₀ * W ^ (i.2 : ℕ))
    (fun t => m * (D + 1) * c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)) * X₀)
    (fun t => ?_) hcount
  calc ∑ i : Fin m × Fin (D + 1), A t i * (X₀ * W ^ (i.2 : ℕ))
      ≤ ∑ i : Fin m × Fin (D + 1),
          (c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ) - (i.2 : ℕ))) *
            (X₀ * W ^ (i.2 : ℕ)) := by
        refine Finset.sum_le_sum fun i _ => Nat.mul_le_mul_right _ (hA t i)
    _ = ∑ i : Fin m × Fin (D + 1),
          (c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)) * X₀) := by
        refine Finset.sum_congr rfl fun i _ => ?_
        have hi2 : (i.2 : ℕ) ≤ D + 1 + (t : ℕ) := by
          have := i.2.isLt
          omega
        calc (c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ) - (i.2 : ℕ))) *
              (X₀ * W ^ (i.2 : ℕ))
            = c * R ^ (D + 1 + (t : ℕ)) *
                (W ^ (D + 1 + (t : ℕ) - (i.2 : ℕ)) * W ^ (i.2 : ℕ)) * X₀ := by ring
          _ = c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)) * X₀ := by
              rw [← pow_add, Nat.sub_add_cancel hi2]
    _ = m * (D + 1) * c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ)) * X₀ := by
        simp [Fintype.card_prod, Fintype.card_fin]
        ring

/-- Weighted-box exponent saving inequality in Lemma 3.2:
`(O(O+1) - D(D+1))/2 - (m/2) D(D+1) ≤ ((γ^2 - (m+1))/2) D^2 - (ε₀/2) D`. -/
theorem weighted_exponent_bound (m D O : ℕ) (ε₀ : ℝ)
    (hγ : 0 ≤ (m : ℝ) + 1 - ε₀)
    (hO : (O : ℝ) ≤ ((m : ℝ) + 1 - ε₀) * D) :
    ((O : ℝ) * (O + 1) - (D : ℝ) * (D + 1)) / 2 - (m : ℝ) / 2 * ((D : ℝ) * (D + 1)) ≤
      (((m : ℝ) + 1 - ε₀) ^ 2 - ((m : ℝ) + 1)) / 2 * (D : ℝ) ^ 2 - ε₀ / 2 * D := by
  have hO_nonneg : (0 : ℝ) ≤ (O : ℝ) := Nat.cast_nonneg O
  have hD_nonneg : (0 : ℝ) ≤ (D : ℝ) := Nat.cast_nonneg D
  have hγD : 0 ≤ ((m : ℝ) + 1 - ε₀) * (D : ℝ) := mul_nonneg hγ hD_nonneg
  have hO_sq : (O : ℝ) ^ 2 ≤ (((m : ℝ) + 1 - ε₀) * (D : ℝ)) ^ 2 := by
    nlinarith
  nlinarith

end PadeLean
