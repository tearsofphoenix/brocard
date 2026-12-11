import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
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

STATUS: statements only. Every proof is `sorry`.
-/

namespace PadeLean

open Finset

/-- **Non-vanishing of some linear form on the support** (L382–386).
Property (1) of Prop. 2.4 gives `det P ≠ 0`; property (2) gives `Z·P s j ∈ ℤ`; and
`p_{i_s} ≥ 1` holds for every `i_s` (`p₀ = x`, `pᵢ = n₀^{βᵢ/r} xᵢ`). -/
theorem support_restricted_lower_bound {q : ℕ} (hq : 0 < q)
    (P : Matrix (Fin q) (Fin q) ℚ) (hdet : P.det ≠ 0)
    (Z : ℕ) (hZ : 0 < Z) (hint : ∀ s j, ∃ z : ℤ, (Z : ℚ) * P s j = z)
    (p : Fin q → ℕ) (hp : ∀ s, 1 ≤ p s) :
    ∃ j, (1 : ℚ) / Z ≤ |∑ s, P s j * (p s : ℚ)| := by
  sorry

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
  sorry

end PadeLean
