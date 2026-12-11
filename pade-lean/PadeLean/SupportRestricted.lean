import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.LinearAlgebra.Matrix.ToLinearEquiv
import Mathlib.Basic.Real.Basic

/-!
# Support-restricted contradiction chain
(`paper_draft.tex`, proof of Proposition 2.2 `prop:repulsion` from Proposition 2.4, L375–393)

This file isolates the algebraic step that lets the paper use a `q × q` system on the support
`S = {i : Pᵢ ≢ 0}` with possibly `q < m + 1`, instead of a full `(m+1) × (m+1)` system as in
BPZ 2023. That step is what releases the constraint `ε₀ < 1`.

Everything is indexed by `s : Fin q`, i.e. by the elements `i_s` of `S`; the paper's
`p_{s,j}` is `P s j`, `p_{i_s}` is `p s`, and `ω_{i_s}(1/n₀)` is `ω s`.

* `support_restricted_lower_bound`: `det P ≠ 0`, `Z·P` integral and `p ∈ ℕ^q` with every
  `p s ≥ 1`, so some column satisfies `|∑ₛ P s j · p s| ≥ 1/Z` (L382–386). The point is that
  `p_S ≠ 0` for **every** non-empty `S`, because all coordinates of `p` are positive.
* `support_restricted_chain`: combined with the exact identity (L388) and the triangle
  inequality, `1/Z ≤ m·x·B·ρ + x·E` (L390–392). Coordinates with `ω s = p s / x` (the paper's
  `i_s = 0`, where `ω₀ = 1 = p₀/x`) contribute nothing, so only at most `m` terms count.

STATUS: fully proved (no `sorry`), on top of Mathlib.
-/

namespace PadeLean

open Finset Matrix

/-- **Non-vanishing of some linear form on the support** (L382–386).
Property (1) of Prop. 2.4 gives `det P ≠ 0`; property (2) gives `Z·P s j ∈ ℤ`; and
`p_{i_s} ≥ 1` holds for every `i_s` (`p₀ = x`, `pᵢ = n₀^{βᵢ/r} xᵢ`). -/
theorem support_restricted_lower_bound {q : ℕ} (hq : 0 < q)
    (P : Matrix (Fin q) (Fin q) ℚ) (hdet : P.det ≠ 0)
    (Z : ℕ) (hZ : 0 < Z) (hint : ∀ s j, ∃ z : ℤ, (Z : ℚ) * P s j = z)
    (p : Fin q → ℕ) (hp : ∀ s, 1 ≤ p s) :
    ∃ j, (1 : ℚ) / Z ≤ |∑ s, P s j * (p s : ℚ)| := by
  classical
  choose z hz using hint
  set v : Fin q → ℚ := fun s => (p s : ℚ) with hvdef
  have hv : v ≠ 0 := by
    intro h
    have h0 := congrFun h ⟨0, hq⟩
    have := hp ⟨0, hq⟩
    simp only [hvdef, Pi.zero_apply, Nat.cast_eq_zero] at h0
    omega
  have hvP : v ᵥ* P ≠ 0 := fun h => hdet (Matrix.exists_vecMul_eq_zero_iff.mp ⟨v, hv, h⟩)
  obtain ⟨j, hj⟩ : ∃ j, (v ᵥ* P) j ≠ 0 := by
    by_contra h
    push Not at h
    exact hvP (funext h)
  refine ⟨j, ?_⟩
  have hsum : (v ᵥ* P) j = ∑ s, P s j * (p s : ℚ) := by
    simp only [Matrix.vecMul, dotProduct, hvdef, mul_comm]
  rw [hsum] at hj
  have hZpos : (0 : ℚ) < Z := by exact_mod_cast hZ
  have hint' : (Z : ℚ) * ∑ s, P s j * (p s : ℚ) = ((∑ s, z s j * (p s : ℤ) : ℤ) : ℚ) := by
    rw [Finset.mul_sum]
    push_cast
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hz s j]
    ring
  have hne : (∑ s, z s j * (p s : ℤ)) ≠ 0 := by
    intro h0
    apply hj
    have h00 : (Z : ℚ) * ∑ s, P s j * (p s : ℚ) = 0 := by rw [hint', h0]; simp
    rcases mul_eq_zero.mp h00 with h | h
    · exact absurd h hZpos.ne'
    · exact h
  have h1 : (1 : ℚ) ≤ |(Z : ℚ) * ∑ s, P s j * (p s : ℚ)| := by
    rw [hint']
    have : (1 : ℤ) ≤ |∑ s, z s j * (p s : ℤ)| := Int.one_le_abs hne
    exact_mod_cast this
  rw [abs_mul, abs_of_pos hZpos] at h1
  rw [div_le_iff₀ hZpos]
  linarith

open Classical in
/-- **The full contradiction chain on the support** (L382–393).
Hypotheses, with the paper's names:
* `hρ`: `|ω_{i_s}(1/n₀) − p_{i_s}/x| ≤ ρ` (definition of `ρ`, Lemma 2.3);
* `hexact`: at most `m` indices `s` have `ω s ≠ p s / x` (only `i_s = 0` is exact);
* `hB`: `|p_{s,j}| ≤ u·U^D =: B` (property (3) of Prop. 2.4);
* `hE`: `|∑ₛ p_{s,j}·ω_{i_s}(1/n₀)| ≤ w·W^{-D} =: E` (property (4) of Prop. 2.4).
Conclusion: `1/Z ≤ m·x·B·ρ + x·E`. With `Z ≤ c·C^D` (property (2)) this is the displayed
inequality `1/(cC^D) ≤ m x u U^D ρ + x w W^{-D}` of L392. -/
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
  have hjR : (1 : ℝ) / Z ≤ |∑ s, ((P s j : ℚ) : ℝ) * (p s : ℝ)| := by
    have := (Rat.cast_le (K := ℝ)).mpr hj
    push_cast at this
    exact this
  have hB0 : 0 ≤ B := le_trans (abs_nonneg _) (hB ⟨0, hq⟩ ⟨0, hq⟩)
  have hρ0 : 0 ≤ ρ := le_trans (abs_nonneg _) (hρ ⟨0, hq⟩)
  have hid : ∑ s, ((P s j : ℚ) : ℝ) * (p s : ℝ) =
      x * ∑ s, ((P s j : ℚ) : ℝ) * ω s -
        x * ∑ s, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x) := by
    rw [← mul_sub, ← Finset.sum_sub_distrib, Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    field_simp
    ring
  have hdev : |∑ s, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)| ≤ m * (B * ρ) := by
    calc |∑ s, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)|
        ≤ ∑ s, |((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s, (if ω s ≠ (p s : ℝ) / x then B * ρ else 0) := by
          refine Finset.sum_le_sum fun s _ => ?_
          split_ifs with h
          · rw [abs_mul]
            exact mul_le_mul (hB s j) (hρ s) (abs_nonneg _) hB0
          · push Not at h
            rw [h, sub_self, mul_zero, abs_zero]
      _ = (univ.filter (fun s => ω s ≠ (p s : ℝ) / x)).card * (B * ρ) := by
          rw [← Finset.sum_filter, Finset.sum_const, nsmul_eq_mul]
      _ ≤ m * (B * ρ) := by
          apply mul_le_mul_of_nonneg_right _ (mul_nonneg hB0 hρ0)
          exact_mod_cast hexact
  calc (1 : ℝ) / Z ≤ |∑ s, ((P s j : ℚ) : ℝ) * (p s : ℝ)| := hjR
    _ = |x * ∑ s, ((P s j : ℚ) : ℝ) * ω s -
          x * ∑ s, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)| := by rw [hid]
    _ ≤ |x * ∑ s, ((P s j : ℚ) : ℝ) * ω s| +
          |x * ∑ s, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)| := abs_sub _ _
    _ = x * |∑ s, ((P s j : ℚ) : ℝ) * ω s| +
          x * |∑ s, ((P s j : ℚ) : ℝ) * (ω s - (p s : ℝ) / x)| := by
        rw [abs_mul, abs_mul, abs_of_pos hx]
    _ ≤ x * E + x * (m * (B * ρ)) :=
        add_le_add (mul_le_mul_of_nonneg_left (hE j) hx.le)
          (mul_le_mul_of_nonneg_left hdev hx.le)
    _ = m * x * B * ρ + x * E := by ring

end PadeLean
