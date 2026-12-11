import Mathlib.LinearAlgebra.Matrix.Determinant.Basic
import Mathlib.Basic.Real.Basic

/-!
# Weighted-box Siegel lemma (`paper_draft.tex`, Lemma 3.2 `lem:initial-pade`, L462–535)

This file contains the purely combinatorial part of Lemma 3.2: the pigeonhole argument
with a **coordinate-dependent box** `[0, b i]`, which is where the paper departs from the
uniform cube of BPZ 2023 (Lemma 4.4).

* `siegel_weighted_box`: the abstract pigeonhole lemma (any finite system, any box).
* `siegel_weighted_box_pade`: the specialisation used in the paper. Unknowns are indexed by
  `(i, k) ∈ Fin m × Fin (D+1)`, the box is `[0, X₀·Wᵏ]` with `W = 2𝓜`, and equation `v = D+1+t`
  has coefficients bounded by `c·Rᵛ·W^(v-k)`. The weights cancel (`W^(v-k)·Wᵏ = Wᵛ`), so each
  equation's image lies in `[0, m(D+1)·c·Rᵛ·Wᵛ·X₀]`, independent of `k`.
* `weighted_exponent_bound`: the exponent inequality
  `S_𝒪 − (m/2)·D(D+1) ≤ α·ε₀·D² − (ε₀/2)·D` with `α = (γ² − (m+1))/(2ε₀)` (L509–511).

STATUS: statements only. Every proof is `sorry`, to be filled in once the statements
have been checked against the paper.
-/

namespace PadeLean

open Finset

/-- **Pigeonhole Siegel lemma with a coordinate-dependent box.**
A homogeneous system with non-negative integer coefficients `A v i` has a non-zero integer
solution `x` with `|x i| ≤ b i`, as soon as the number of points of the box `∏ᵢ [0, b i]`
exceeds the number of possible values of the system on that box.
(Paper: the counting step in the proof of Lemma 3.2.) -/
theorem siegel_weighted_box {ι κ : Type*} [Fintype ι] [Fintype κ] [DecidableEq ι]
    (A : κ → ι → ℕ) (b : ι → ℕ) (C : κ → ℕ)
    (hC : ∀ v, ∑ i, A v i * b i ≤ C v)
    (hcount : ∏ v, (C v + 1) < ∏ i, (b i + 1)) :
    ∃ x : ι → ℤ, x ≠ 0 ∧ (∀ i, |x i| ≤ (b i : ℤ)) ∧
      ∀ v, ∑ i, (A v i : ℤ) * x i = 0 := by
  sorry

/-- **Lemma 3.2, combinatorial core, in the paper's indexing.**
* unknowns `p̃_{i,k}`, `(i, k) ∈ Fin m × Fin (D+1)` (the paper's `1 ≤ i ≤ m` is shifted to `Fin m`);
* `K = 𝒪 − D` equations, equation `t : Fin K` is the paper's `v = D + 1 + t`;
* `hA`: `0 ≤ r^{2v} b_{i,v-k} ≤ r^{2v}·2^𝓜·(2𝓜)^{v-k}`, i.e. `c = 2^𝓜`, `R = r²`, `W = 2𝓜` (L486);
* box `[0, X₀·Wᵏ]` (L489), taking `X₀` to be a natural number;
* `hcount`: the pigeonhole inequality, with `C_v = m(D+1)·c·Rᵛ·Wᵛ·X₀` (L494–498). -/
theorem siegel_weighted_box_pade (m D K c R W X₀ : ℕ)
    (A : Fin K → Fin m × Fin (D + 1) → ℕ)
    (hA : ∀ t i, A t i ≤ c * R ^ (D + 1 + (t : ℕ)) * W ^ (D + 1 + (t : ℕ) - (i.2 : ℕ)))
    (hcount : ∏ t : Fin K, (m * (D + 1) * c * R ^ (D + 1 + (t : ℕ)) *
          W ^ (D + 1 + (t : ℕ)) * X₀ + 1) <
        ∏ i : Fin m × Fin (D + 1), (X₀ * W ^ (i.2 : ℕ) + 1)) :
    ∃ x : Fin m × Fin (D + 1) → ℤ, x ≠ 0 ∧
      (∀ i, |x i| ≤ ((X₀ * W ^ (i.2 : ℕ) : ℕ) : ℤ)) ∧
      ∀ t, ∑ i, (A t i : ℤ) * x i = 0 := by
  sorry

/-- **Exponent inequality of Lemma 3.2** (L509–511). With `γ = m + 1 − ε₀ ≥ 0`,
`𝒪 ≤ γ·D` and `S_𝒪 = (𝒪(𝒪+1) − D(D+1))/2`, the excess exponent of `2𝓜` is at most
`α·ε₀·D² − (ε₀/2)·D`, where `α·ε₀ = (γ² − (m+1))/2`. -/
theorem weighted_exponent_bound (m D O : ℕ) (ε₀ : ℝ)
    (hγ : 0 ≤ (m : ℝ) + 1 - ε₀)
    (hO : (O : ℝ) ≤ ((m : ℝ) + 1 - ε₀) * D) :
    ((O : ℝ) * (O + 1) - (D : ℝ) * (D + 1)) / 2 - (m : ℝ) / 2 * ((D : ℝ) * (D + 1)) ≤
      (((m : ℝ) + 1 - ε₀) ^ 2 - ((m : ℝ) + 1)) / 2 * (D : ℝ) ^ 2 - ε₀ / 2 * D := by
  sorry

end PadeLean
