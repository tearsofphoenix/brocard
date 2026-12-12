import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace PadeLean

open Finset

/-- Nonvanishing + denominator clearance lower bound on a `q × q` nonsingular rational system
applied to positive integer coordinates `p s ≥ 1` (Proposition 2.2). -/
theorem support_restricted_lower_bound {q : ℕ} (hq : 0 < q)
    (P : Matrix (Fin q) (Fin q) ℚ) (hdet : P.det ≠ 0)
    (Z : ℕ) (hZ : 0 < Z) (hint : ∀ s j, ∃ z : ℤ, (Z : ℚ) * P s j = z)
    (p : Fin q → ℕ) (hp : ∀ s, 1 ≤ p s) :
    ∃ j, (1 : ℚ) / Z ≤ |∑ s, P s j * (p s : ℚ)| := by
  have hex : ∃ j, ∑ s, P s j * (p s : ℚ) ≠ 0 := by
    by_contra hzero
    simp only [not_exists, not_ne_iff] at hzero
    let v : Fin q → ℚ := fun s => (p s : ℚ)
    have hmul : P.transpose.mulVec v = 0 := by
      ext j
      simp [Matrix.mulVec, dotProduct, Matrix.transpose_apply, v, hzero j]
    have hadj : (P.transpose.adjugate * P.transpose).mulVec v = 0 := by
      rw [← Matrix.mulVec_mulVec, hmul, Matrix.mulVec_zero]
    rw [Matrix.adjugate_mul] at hadj
    let s₀ : Fin q := ⟨0, hq⟩
    have hs₀ := congr_fun hadj s₀
    simp only [Matrix.mulVec, dotProduct, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
      mul_ite, mul_one, mul_zero, ite_mul, zero_mul, Finset.sum_ite_eq, Finset.mem_univ,
      ↓reduceIte, Matrix.det_transpose, Pi.zero_apply] at hs₀
    have hv₀ : v s₀ ≠ 0 := by
      dsimp [v]
      exact Nat.cast_ne_zero.mpr (Nat.pos_iff_ne_zero.mp (lt_of_lt_of_le Nat.zero_lt_one (hp s₀)))
    exact mul_ne_zero hdet hv₀ hs₀
  obtain ⟨j, hj⟩ := hex
  choose z hz using fun s => hint s j
  let N : ℤ := ∑ s, z s * (p s : ℤ)
  have hNQ : (N : ℚ) = (Z : ℚ) * ∑ s, P s j * (p s : ℚ) := by
    push_cast [N]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hz s, mul_assoc]
  have hZ_pos : (0 : ℚ) < (Z : ℚ) := Nat.cast_pos.mpr hZ
  have hN_ne : N ≠ 0 := by
    intro hN0
    have hN0Q : (N : ℚ) = 0 := by exact_mod_cast hN0
    rw [hNQ] at hN0Q
    exact mul_ne_zero (ne_of_gt hZ_pos) hj hN0Q
  have hN_abs : (1 : ℚ) ≤ |(N : ℚ)| := by
    have : (1 : ℤ) ≤ |N| := Int.one_le_abs hN_ne
    exact_mod_cast this
  rw [hNQ, abs_mul, abs_of_pos hZ_pos] at hN_abs
  exact ⟨j, (div_le_iff₀ hZ_pos).mpr (by linarith)⟩

open Classical in
/-- Support-restricted repulsion inequality chain (Proposition 2.2 from Proposition 2.4):
`1 / Z ≤ m * x * B * ρ + x * E` without assuming `0 ∈ S`. -/
theorem support_restricted_chain {q : ℕ} (hq : 0 < q)
    (P : Matrix (Fin q) (Fin q) ℚ) (hdet : P.det ≠ 0)
    (Z : ℕ) (hZ : 0 < Z) (hint : ∀ s j, ∃ z : ℤ, (Z : ℚ) * P s j = z)
    (p : Fin q → ℕ) (hp : ∀ s, 1 ≤ p s)
    (ω : Fin q → ℝ) (x : ℝ) (hx : 0 < x) (m : ℕ) (ρ B E : ℝ)
    (hexact : (univ.filter (fun s => ω s ≠ (p s : ℝ) / x)).card ≤ m)
    (hρ : ∀ s, |ω s - (p s : ℝ) / x| ≤ ρ)
    (hB : ∀ s j, |((P s j : ℚ) : ℝ)| ≤ B)
    (hE : ∀ j, |∑ s, ((P s j : ℚ) : ℝ) * ω s| ≤ E) :
    (1 : ℝ) / Z ≤ m * x * B * ρ + x * E := by
  obtain ⟨j, hj⟩ := support_restricted_lower_bound hq P hdet Z hZ hint p hp
  have hjR : (1 : ℝ) / (Z : ℝ) ≤ |∑ s, ((P s j : ℚ) : ℝ) * (p s : ℝ)| := by
    have hcast : (((1 : ℚ) / (Z : ℚ) : ℚ) : ℝ) ≤ ((|∑ s, P s j * (p s : ℚ)| : ℚ) : ℝ) := by
      exact_mod_cast hj
    push_cast at hcast
    exact hcast
  have hx_ne : x ≠ 0 := ne_of_gt hx
  have hid : ∑ s, ((P s j : ℚ) : ℝ) * (p s : ℝ) =
      x * (∑ s, ((P s j : ℚ) : ℝ) * ω s) -
      x * (∑ s, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)) := by
    rw [Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp [hx_ne]
    ring
  let S_err := univ.filter (fun s : Fin q => ω s ≠ (p s : ℝ) / x)
  have hfilter : ∑ s, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x) =
      ∑ s ∈ S_err, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x) := by
    symm
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs => ?_
    simp only [S_err, Finset.mem_filter, Finset.mem_univ, true_and, not_not] at hs
    simp [hs]
  let s₀ : Fin q := ⟨0, hq⟩
  have hB_nonneg : 0 ≤ B := (abs_nonneg _).trans (hB s₀ j)
  have hρ_nonneg : 0 ≤ ρ := (abs_nonneg _).trans (hρ s₀)
  have herr_bound :
      |∑ s ∈ S_err, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)| ≤ (m : ℝ) * (B * ρ) := by
    calc |∑ s ∈ S_err, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)|
        ≤ ∑ s ∈ S_err, |((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ = ∑ s ∈ S_err, |((P s j : ℚ) : ℝ)| * |ω s - (p s : ℝ) / x| := by
          refine Finset.sum_congr rfl fun s _ => abs_mul _ _
      _ ≤ ∑ _s ∈ S_err, B * ρ := by
          refine Finset.sum_le_sum fun s _ =>
            mul_le_mul (hB s j) (hρ s) (abs_nonneg _) hB_nonneg
      _ = (S_err.card : ℝ) * (B * ρ) := by simp
      _ ≤ (m : ℝ) * (B * ρ) := by
          exact mul_le_mul_of_nonneg_right (by exact_mod_cast hexact) (mul_nonneg hB_nonneg hρ_nonneg)
  have htri : |∑ s, ((P s j : ℚ) : ℝ) * (p s : ℝ)| ≤ (m : ℝ) * x * B * ρ + x * E := by
    rw [hid, hfilter]
    calc |x * (∑ s, ((P s j : ℚ) : ℝ) * ω s) -
            x * (∑ s ∈ S_err, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x))|
        ≤ |x * (∑ s, ((P s j : ℚ) : ℝ) * ω s)| +
            |x * (∑ s ∈ S_err, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x))| := abs_sub _ _
      _ = x * |∑ s, ((P s j : ℚ) : ℝ) * ω s| +
            x * |∑ s ∈ S_err, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)| := by
          rw [abs_mul, abs_mul, abs_of_pos hx]
      _ ≤ x * E + x * ((m : ℝ) * (B * ρ)) := by
          gcongr
          exact hE j
      _ = (m : ℝ) * x * B * ρ + x * E := by ring
  exact hjR.trans htri

end PadeLean
