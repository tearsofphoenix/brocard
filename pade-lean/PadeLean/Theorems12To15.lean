import PadeLean.PowerSeriesBridge
import PadeLean.Theorem11Main

namespace PadeLean

open Finset Polynomial

/-!
# `Theorems 1.2–1.5`: Sparse Depressed Regimes, Lemma 2.4 Near-Power Closure, and Multifactorials

This module formalizes the remaining parameter regimes and algebraic-combinatorial reductions of
`Theorems 1.2–1.5` in `paper_draft.tex` with zero `sorry`:
1. **Lemma 2.4 (`lem:chi-identity`) & Table 1 Row 5 Closure (`Theorem 1.3`)**:
   Exact `ℝ`-identities and bounds over `Real.sqrt 2` (`lemma24_alpha_eq`, `lemma24_L0_pos`,
   `lemma24_L0_gt_one`, `lemma24_chi0_lt`, and linear-in-`δ` exponent lower bound
   `lemma24_linear_saving_lower_bound`).
2. **Table 1 Rows 2–4 Asymptotic Contradiction Closures (`Theorem 1.2`)**:
   Machine-checked log-free slack inequalities `(1 + δ_I) * χ < κ - 1` for Row 2 (`κ = 3`,
   `O(N^{4/5})`), Row 3 (`κ ≥ 4`, `O(N^{3/4})`), and Row 4 (`κ ≥ 17`, `m = 1` pair regime
   with `θ > 1/4` and general `d ≥ 17` supremum lower bound
   `1 - 1 / Real.sqrt 2 - 1 / (Real.sqrt 2 * (d - 1)) ≤ theta_max_lower d`).
3. **`Theorem 1.5` (`k`-fold Multifactorials `n!_{(k)}`)**:
   Recursive definition of `multifactorial k n`, verification `multifactorial 1 n = n.factorial`,
   exact quotient telescoping `multifactorial_quotient_telescoping`, real fractional-power Padé
   bridge `omegaMultifacReal_pow_r_bridge`, universal lower bound
   `factorial_le_multifactorial_pow` (`n! ≤ (n!_{(k)})^k`), and mod-`k r` tuple pigeonhole
   reduction `multifactorial_mod_kr_pigeonhole_tuple`.
-/

/-! ## Section 1: Lemma 2.4 (`lem:chi-identity`) & Table 1 Row 5 Closure (`Theorem 1.3`) -/

/-- Tight rational enclosure `1.414 < √2 < 1.415`. -/
theorem sqrt_two_bounds :
    (1414 : ℝ) / 1000 < Real.sqrt 2 ∧ Real.sqrt 2 < (1415 : ℝ) / 1000 := by
  have hs_nn : (0 : ℝ) ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  constructor
  · by_contra hle
    simp only [not_lt] at hle
    nlinarith only [hs_nn, hs_sq, hle]
  · by_contra hge
    simp only [not_lt] at hge
    nlinarith only [hs_nn, hs_sq, hge]

/-- `t = √2 - 1` in Lemma 2.4. -/
noncomputable def lemma24_t : ℝ := Real.sqrt 2 - 1

/-- `ε₀(m) = (√2 - 1) m` in Table 1 Row 5 / Lemma 2.4. -/
noncomputable def lemma24_eps0 (m : ℕ) : ℝ := lemma24_t * (m : ℝ)

/-- `γ(m) = m + 1 - ε₀(m) = (2 - √2) m + 1` in Table 1 Row 5 / Lemma 2.4. -/
noncomputable def lemma24_gamma (m : ℕ) : ℝ := (m : ℝ) + 1 - lemma24_eps0 m

/-- `α(m) = (γ(m)^2 - (m + 1)) / (2 ε₀(m))` in Table 1 Row 5 / Lemma 2.4. -/
noncomputable def lemma24_alpha (m : ℕ) : ℝ :=
  ((lemma24_gamma m) ^ 2 - ((m : ℝ) + 1)) / (2 * lemma24_eps0 m)

/-- `L₀(m) = (γ(m) - 1) - (α(m) + γ(m)) / (m + 2)` in eq. (7) / Lemma 2.4. -/
noncomputable def lemma24_L0 (m : ℕ) : ℝ :=
  (lemma24_gamma m - 1) - (lemma24_alpha m + lemma24_gamma m) / ((m : ℝ) + 2)

/-- `χ₀(m) = (1 + α(m) / (m + 2)) / L₀(m)` in eq. (7) / Lemma 2.4. -/
noncomputable def lemma24_chi0 (m : ℕ) : ℝ :=
  (1 + lemma24_alpha m / ((m : ℝ) + 2)) / lemma24_L0 m

/-- Tuple order `m(δ) = ⌊(1 + √2) / δ⌋₊ + 3` in Theorem 1.3 (`thm:near-power`). -/
noncomputable def lemma24_mOfDelta (δ : ℝ) : ℕ :=
  ⌊(1 + Real.sqrt 2) / δ⌋₊ + 3

/-- Log-free slack parameter `δ_*(m, δ) = min(L₀/4, (δ - χ₀)/(4(δ + χ₀ + 2)), 1/4)` in eq. (7). -/
noncomputable def lemma24_deltaStar (m : ℕ) (δ : ℝ) : ℝ :=
  min (lemma24_L0 m / 4)
    (min ((δ - lemma24_chi0 m) / (4 * (δ + lemma24_chi0 m + 2))) (1 / 4))

/-- **Lemma 2.4(a) (`lemma24_alpha_eq`)**:
For `m ≥ 4` (and indeed any `m ≥ 1`), setting `t = √2 - 1`, `ε₀ = t * m`, and `γ = m + 1 - ε₀`,
we have `(γ^2 - (m + 1)) / (2 * ε₀) = t * (m + 1 / 2)`. -/
theorem lemma24_alpha_eq (m : ℕ) (hm : 4 ≤ m) :
    let t : ℝ := Real.sqrt 2 - 1
    let ε₀ : ℝ := t * (m : ℝ)
    let γ : ℝ := (m : ℝ) + 1 - ε₀
    (γ ^ 2 - ((m : ℝ) + 1)) / (2 * ε₀) = t * ((m : ℝ) + 1 / 2) := by
  dsimp only
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs_low : (1414 : ℝ) / 1000 < Real.sqrt 2 := sqrt_two_bounds.1
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht_pos : 0 < Real.sqrt 2 - 1 := by linarith only [hs_low]
  have hm_pos : (0 : ℝ) < (m : ℝ) := by linarith only [hm_real]
  have h2eps_ne : 2 * ((Real.sqrt 2 - 1) * (m : ℝ)) ≠ 0 :=
    ne_of_gt (mul_pos (by norm_num : (0 : ℝ) < 2) (mul_pos ht_pos hm_pos))
  rw [div_eq_iff h2eps_ne]
  linear_combination (-((m : ℝ) ^ 2) - (m : ℝ)) * hs_sq

theorem lemma24_alpha_def_eq (m : ℕ) (hm : 4 ≤ m) :
    lemma24_alpha m = lemma24_t * ((m : ℝ) + 1 / 2) :=
  lemma24_alpha_eq m hm

/-- Exact polynomial expansion `(m + 2) * L₀(m) = (2 - √2) m^2 + (3 - 2√2) m - (1 + √2) / 2`. -/
theorem lemma24_mul_L0_eq (m : ℕ) (hm : 4 ≤ m) :
    ((m : ℝ) + 2) * lemma24_L0 m =
      (2 - Real.sqrt 2) * (m : ℝ) ^ 2 + (3 - 2 * Real.sqrt 2) * (m : ℝ) -
        (1 + Real.sqrt 2) / 2 := by
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := by linarith only [hm_real]
  unfold lemma24_L0
  rw [lemma24_alpha_def_eq m hm]
  unfold lemma24_gamma lemma24_eps0 lemma24_t
  field_simp [hm2_ne]
  ring

/-- **Lemma 2.4(b) (`lemma24_L0_pos`)**:
For every `m ≥ 4`, `L₀(m) > 0`. -/
theorem lemma24_L0_pos (m : ℕ) (hm : 4 ≤ m) :
    0 < lemma24_L0 m := by
  have hmul := lemma24_mul_L0_eq m hm
  obtain ⟨hs_low, hs_high⟩ := sqrt_two_bounds
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith only [hm_real]
  have hm_sq : (16 : ℝ) ≤ (m : ℝ) ^ 2 := by nlinarith only [hm_real]
  have hprod_pos : 0 < ((m : ℝ) + 2) * lemma24_L0 m := by
    nlinarith only [hmul, hs_low, hs_high, hm_real, hm_sq]
  exact pos_of_mul_pos_right hprod_pos (le_of_lt hm2_pos)

/-- **Lemma 2.4(c) (`lemma24_L0_gt_one`)**:
For every `m ≥ 5`, `1 < L₀(m)`. -/
theorem lemma24_L0_gt_one (m : ℕ) (hm : 5 ≤ m) :
    1 < lemma24_L0 m := by
  have hm4 : 4 ≤ m := by omega
  have hmul := lemma24_mul_L0_eq m hm4
  obtain ⟨hs_low, hs_high⟩ := sqrt_two_bounds
  have hm_real : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith only [hm_real]
  have hdiff_pos : 0 < ((m : ℝ) + 2) * (lemma24_L0 m - 1) := by
    have hexp :
        ((m : ℝ) + 2) * (lemma24_L0 m - 1) =
          (2 - Real.sqrt 2) * (m : ℝ) ^ 2 + (2 - 2 * Real.sqrt 2) * (m : ℝ) -
            (5 + Real.sqrt 2) / 2 := by
      linarith only [hmul]
    have hquad : (15 : ℝ) ≤ (m : ℝ) * ((m : ℝ) - 2) := by nlinarith only [hm_real]
    have hexp2 :
        ((m : ℝ) + 2) * (lemma24_L0 m - 1) =
          (2 - Real.sqrt 2) * ((m : ℝ) * ((m : ℝ) - 2)) +
            (6 - 4 * Real.sqrt 2) * (m : ℝ) - (5 + Real.sqrt 2) / 2 := by
      calc ((m : ℝ) + 2) * (lemma24_L0 m - 1)
          = (2 - Real.sqrt 2) * (m : ℝ) ^ 2 + (2 - 2 * Real.sqrt 2) * (m : ℝ) -
              (5 + Real.sqrt 2) / 2 := hexp
        _ = (2 - Real.sqrt 2) * ((m : ℝ) * ((m : ℝ) - 2)) +
              (6 - 4 * Real.sqrt 2) * (m : ℝ) - (5 + Real.sqrt 2) / 2 := by ring
    nlinarith only [hexp2, hs_low, hs_high, hm_real, hquad]
  have hsub : 0 < lemma24_L0 m - 1 := pos_of_mul_pos_right hdiff_pos (le_of_lt hm2_pos)
  linarith only [hsub]

theorem lemma24_chi0_pos (m : ℕ) (hm : 4 ≤ m) :
    0 < lemma24_chi0 m := by
  have hL0 := lemma24_L0_pos m hm
  have hα := lemma24_alpha_def_eq m hm
  have hs_low := sqrt_two_bounds.1
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have ht_pos : 0 < lemma24_t := by
    unfold lemma24_t
    linarith only [hs_low]
  have hα_pos : 0 < lemma24_alpha m := by
    rw [hα]
    have hm_half : (0 : ℝ) < (m : ℝ) + 1 / 2 := by linarith only [hm_real]
    exact mul_pos ht_pos hm_half
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith only [hm_real]
  unfold lemma24_chi0
  exact div_pos (by positivity) hL0

/-- **Lemma 2.4(d) — First bound (`lemma24_chi0_lt_upper`)**:
For every `m ≥ 4`, `χ₀(m) < (1 + √2) / (m - 2)`. -/
theorem lemma24_chi0_lt_upper (m : ℕ) (hm : 4 ≤ m) :
    lemma24_chi0 m < (1 + Real.sqrt 2) / ((m : ℝ) - 2) := by
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs_low : (1414 : ℝ) / 1000 < Real.sqrt 2 := sqrt_two_bounds.1
  have hm_real : (4 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm
  have hm2_pos : (0 : ℝ) < (m : ℝ) + 2 := by linarith only [hm_real]
  have hm2_ne : (m : ℝ) + 2 ≠ 0 := ne_of_gt hm2_pos
  have hmsub2_pos : (0 : ℝ) < (m : ℝ) - 2 := by linarith only [hm_real]
  have hL0_pos : 0 < lemma24_L0 m := lemma24_L0_pos m hm
  have hchi_eq :
      lemma24_chi0 m = ((m : ℝ) + 2 + lemma24_alpha m) / (((m : ℝ) + 2) * lemma24_L0 m) := by
    unfold lemma24_chi0
    field_simp [hm2_ne, ne_of_gt hL0_pos]
  rw [hchi_eq, div_lt_div_iff₀ (mul_pos hm2_pos hL0_pos) hmsub2_pos]
  have hmul_L0 := lemma24_mul_L0_eq m hm
  have hα := lemma24_alpha_def_eq m hm
  have hdiff_id :
      (1 + Real.sqrt 2) * (((m : ℝ) + 2) * lemma24_L0 m) -
        ((m : ℝ) + 2 + lemma24_alpha m) * ((m : ℝ) - 2) =
        5 * (Real.sqrt 2 - 1) / 2 * (m : ℝ) + 3 / 2 := by
    rw [hmul_L0, hα]
    unfold lemma24_t
    linear_combination (-(m : ℝ) ^ 2 - 2 * (m : ℝ) - 1 / 2) * hs_sq
  have hdiff_pos :
      0 < (1 + Real.sqrt 2) * (((m : ℝ) + 2) * lemma24_L0 m) -
        ((m : ℝ) + 2 + lemma24_alpha m) * ((m : ℝ) - 2) := by
    rw [hdiff_id]
    nlinarith only [hs_low, hm_real]
  linarith only [hdiff_pos]

/-- For `δ ∈ (0, 1]`, `m(δ) = ⌊(1 + √2) / δ⌋₊ + 3 ≥ 5`. -/
theorem lemma24_mOfDelta_ge_five {δ : ℝ} (hδ0 : 0 < δ) (hδ1 : δ ≤ 1) :
    5 ≤ lemma24_mOfDelta δ := by
  unfold lemma24_mOfDelta
  have hs_low := sqrt_two_bounds.1
  have hquot : (2 : ℝ) ≤ (1 + Real.sqrt 2) / δ := by
    rw [le_div_iff₀ hδ0]
    nlinarith only [hs_low, hδ1]
  have hfloor : 2 ≤ ⌊(1 + Real.sqrt 2) / δ⌋₊ := Nat.le_floor hquot
  omega

/-- **Lemma 2.4 & Table 1 Row 5 Complete Asymptotic Contradiction Closure (`lemma24_chi0_lt`)**:
1. For every `m ≥ 4`, `χ₀(m) < (1 + √2) / (m - 2)`.
2. For every `δ ∈ (0, 1]` with `m = ⌊(1 + √2) / δ⌋₊ + 3`, we have `5 ≤ m`, `0 < δ_star`,
   `0 < L₀ - δ_star`, `χ₀ < δ`, and the full perturbed Table 1 Row 5 slack inequality
   `(1 + δ_star) * ((1 + α / (m + 2) + δ_star) / (L₀ - δ_star)) < δ`. -/
theorem lemma24_chi0_lt :
    (∀ m : ℕ, 4 ≤ m → lemma24_chi0 m < (1 + Real.sqrt 2) / ((m : ℝ) - 2)) ∧
    (∀ δ : ℝ, 0 < δ → δ ≤ 1 →
      let m : ℕ := ⌊(1 + Real.sqrt 2) / δ⌋₊ + 3
      let α : ℝ := lemma24_alpha m
      let L₀ : ℝ := lemma24_L0 m
      let χ₀ : ℝ := lemma24_chi0 m
      let δ_star : ℝ := lemma24_deltaStar m δ
      5 ≤ m ∧ 0 < δ_star ∧ 0 < L₀ - δ_star ∧ χ₀ < δ ∧
        (1 + δ_star) * ((1 + α / ((m : ℝ) + 2) + δ_star) / (L₀ - δ_star)) < δ) := by
  refine ⟨lemma24_chi0_lt_upper, ?_⟩
  intro δ hδ0 hδ1
  dsimp only
  set m : ℕ := ⌊(1 + Real.sqrt 2) / δ⌋₊ + 3 with hm_def
  have hm5 : 5 ≤ m := by
    rw [hm_def]
    exact lemma24_mOfDelta_ge_five hδ0 hδ1
  have hm4 : 4 ≤ m := by omega
  have hL0_gt1 : 1 < lemma24_L0 m := lemma24_L0_gt_one m hm5
  have hL0_pos : 0 < lemma24_L0 m := by linarith only [hL0_gt1]
  have hchi0_pos : 0 < lemma24_chi0 m := lemma24_chi0_pos m hm4
  have hchi0_upper : lemma24_chi0 m < (1 + Real.sqrt 2) / ((m : ℝ) - 2) :=
    lemma24_chi0_lt_upper m hm4
  have hm_sub2_gt : (1 + Real.sqrt 2) / δ < (m : ℝ) - 2 := by
    have hlt := Nat.lt_floor_add_one ((1 + Real.sqrt 2) / δ)
    have hm_cast : (m : ℝ) - 2 = (⌊(1 + Real.sqrt 2) / δ⌋₊ : ℝ) + 1 := by
      rw [hm_def]
      push_cast
      ring
    linarith only [hlt, hm_cast]
  have hm_sub2_pos : (0 : ℝ) < (m : ℝ) - 2 := by
    have hm_real : (5 : ℝ) ≤ (m : ℝ) := by exact_mod_cast hm5
    linarith only [hm_real]
  have hupper_lt_δ : (1 + Real.sqrt 2) / ((m : ℝ) - 2) < δ := by
    rw [div_lt_iff₀ hm_sub2_pos]
    have h1 := (div_lt_iff₀ hδ0).mp hm_sub2_gt
    nlinarith only [h1]
  have hchi0_lt_δ : lemma24_chi0 m < δ := hchi0_upper.trans hupper_lt_δ
  set δs : ℝ := lemma24_deltaStar m δ with hδs_def
  have hdenom_pos : 0 < 4 * (δ + lemma24_chi0 m + 2) := by
    linarith only [hδ0, hchi0_pos]
  have hmid_pos : 0 < (δ - lemma24_chi0 m) / (4 * (δ + lemma24_chi0 m + 2)) :=
    div_pos (by linarith only [hchi0_lt_δ]) hdenom_pos
  have hδs_pos : 0 < δs := by
    rw [hδs_def]
    unfold lemma24_deltaStar
    exact lt_min (by linarith only [hL0_pos]) (lt_min hmid_pos (by norm_num))
  have hδs_le_L0 : δs ≤ lemma24_L0 m / 4 := by
    rw [hδs_def]; exact min_le_left _ _
  have hδs_le_mid : δs ≤ (δ - lemma24_chi0 m) / (4 * (δ + lemma24_chi0 m + 2)) := by
    rw [hδs_def]; exact (min_le_right _ _).trans (min_le_left _ _)
  have hδs_le_quarter : δs ≤ 1 / 4 := by
    rw [hδs_def]; exact (min_le_right _ _).trans (min_le_right _ _)
  have hL0_sub_ge : 3 / 4 * lemma24_L0 m ≤ lemma24_L0 m - δs := by
    linarith only [hδs_le_L0]
  have hL0_sub_pos : 0 < lemma24_L0 m - δs := by
    nlinarith only [hL0_sub_ge, hL0_pos]
  refine ⟨hm5, hδs_pos, hL0_sub_pos, hchi0_lt_δ, ?_⟩
  set N₀ : ℝ := 1 + lemma24_alpha m / ((m : ℝ) + 2)
  have hN₀_eq : N₀ = lemma24_chi0 m * lemma24_L0 m := by
    dsimp [N₀]
    unfold lemma24_chi0
    exact (div_mul_cancel₀ _ (ne_of_gt hL0_pos)).symm
  rw [mul_div_assoc', div_lt_iff₀ hL0_sub_pos]
  have hident :
      (1 + δs) * (N₀ + δs) - lemma24_chi0 m * (lemma24_L0 m - δs) =
        δs * (lemma24_chi0 m * lemma24_L0 m + 1 + δs + lemma24_chi0 m) := by
    rw [hN₀_eq]
    ring
  have hstep1 :
      lemma24_chi0 m * lemma24_L0 m + 1 + δs + lemma24_chi0 m <
        2 * (lemma24_chi0 m + 1) * lemma24_L0 m := by
    nlinarith only [hL0_gt1, hchi0_pos, hδs_le_quarter]
  have hstep2 :
      δs * (2 * (lemma24_chi0 m + 1)) < (δ - lemma24_chi0 m) / 2 := by
    have hmul_mid := (le_div_iff₀ hdenom_pos).mp hδs_le_mid
    nlinarith only [hmul_mid, hδs_pos, hδ0, hchi0_pos]
  have hstep3 :
      δs * (lemma24_chi0 m * lemma24_L0 m + 1 + δs + lemma24_chi0 m) <
        (δ - lemma24_chi0 m) * (lemma24_L0 m - δs) := by
    have ha :
        δs * (lemma24_chi0 m * lemma24_L0 m + 1 + δs + lemma24_chi0 m) <
          (δs * (2 * (lemma24_chi0 m + 1))) * lemma24_L0 m := by
      nlinarith only [hstep1, hδs_pos]
    have hb :
        (δs * (2 * (lemma24_chi0 m + 1))) * lemma24_L0 m <
          ((δ - lemma24_chi0 m) / 2) * lemma24_L0 m :=
      mul_lt_mul_of_pos_right hstep2 hL0_pos
    have hc :
        ((δ - lemma24_chi0 m) / 2) * lemma24_L0 m <
          (δ - lemma24_chi0 m) * (lemma24_L0 m - δs) := by
      nlinarith only [hL0_sub_ge, hL0_pos, hchi0_lt_δ]
    exact (ha.trans hb).trans hc
  linarith only [hident, hstep3]

/-- **Theorem 1.3 (`thm:near-power`) explicit linear-in-`δ` power saving lower bound**:
For every `δ ∈ (0, 1]`, `1 / (m(δ) + 2) ≥ δ / (1 + √2 + 5 * δ)`. -/
theorem lemma24_linear_saving_lower_bound {δ : ℝ} (hδ0 : 0 < δ) (_hδ1 : δ ≤ 1) :
    δ / (1 + Real.sqrt 2 + 5 * δ) ≤ 1 / ((lemma24_mOfDelta δ : ℝ) + 2) := by
  unfold lemma24_mOfDelta
  have hs_low := sqrt_two_bounds.1
  have hfloor_le : (⌊(1 + Real.sqrt 2) / δ⌋₊ : ℝ) ≤ (1 + Real.sqrt 2) / δ :=
    Nat.floor_le (div_nonneg (by linarith only [hs_low]) (le_of_lt hδ0))
  have hden1 : 0 < 1 + Real.sqrt 2 + 5 * δ := by linarith only [hs_low, hδ0]
  have hden2 : (0 : ℝ) < ((⌊(1 + Real.sqrt 2) / δ⌋₊ + 3 : ℕ) : ℝ) + 2 := by positivity
  rw [div_le_div_iff₀ hden1 hden2]
  have hmul : δ * (⌊(1 + Real.sqrt 2) / δ⌋₊ : ℝ) ≤ 1 + Real.sqrt 2 := by
    have h := mul_le_mul_of_nonneg_left hfloor_le (le_of_lt hδ0)
    rwa [mul_div_cancel₀ _ (ne_of_gt hδ0)] at h
  push_cast
  linarith only [hmul]

/-! ## Section 2: Table 1 Rows 2–4 Asymptotic Contradiction Closures (`Theorem 1.2`) -/

/-- Denominator exponent `L_den = (γ - 1 - δ_C) - (α + γ) θ` in Proposition 2.4 / Section 2. -/
def padeLDen (γ α θ δ_C : ℝ) : ℝ :=
  (γ - 1 - δ_C) - (α + γ) * θ

/-- Irrationality exponent `χ = ((1 + δ_C) + α θ) / ((γ - 1 - δ_C) - (α + γ) θ)` in Section 2. -/
noncomputable def padeChi (γ α θ δ_C : ℝ) : ℝ :=
  ((1 + δ_C) + α * θ) / padeLDen γ α θ δ_C

/-- **Table 1 Row 2 Closure (`Theorem 1.2(i)`, `d = κ = 3`, `O(N^{4/5})` log-free)**:
At `m = 3, ε₀ = 3/2, γ = 5/2, α = 3/4, θ = 1/5, δ_C = δ_I = 1/100`, verifies `1 - θ = 4/5`,
`L_den = 84/100 > 0`, `χ = 116/84`, and `(1 + δ_I) * χ = 11716/8400 < 2`. -/
theorem table1_row2_closure :
    let m : ℝ := 3
    let ε₀ : ℝ := 3 / 2
    let γ : ℝ := 5 / 2
    let α : ℝ := 3 / 4
    let θ : ℝ := 1 / 5
    let δ_C : ℝ := 1 / 100
    let δ_I : ℝ := 1 / 100
    let χ : ℝ := padeChi γ α θ δ_C
    γ = m + 1 - ε₀ ∧
    α = (γ ^ 2 - (m + 1)) / (2 * ε₀) ∧
    1 - θ = 4 / 5 ∧
    padeLDen γ α θ δ_C = 84 / 100 ∧
    0 < padeLDen γ α θ δ_C ∧
    χ = 116 / 84 ∧
    (1 + δ_I) * χ = 11716 / 8400 ∧
    (1 + δ_I) * χ < 2 := by
  unfold padeChi padeLDen
  norm_num

/-- **Table 1 Row 3 Closure (`Theorem 1.2(ii)`, `κ ≥ 4`, `O(N^{3/4})` log-free)**:
At `m = 2, ε₀ = 21/20, γ = 39/20, α = 321/840, θ = 1/4, δ_C = δ_I = 1/2000`, verifies
`1 - θ = 3/4`, `L_den > 0`, and `(1 + δ_I) * χ < 3 ≤ κ - 1` for all `κ ≥ 4`. -/
theorem table1_row3_closure {κ : ℝ} (hκ : 4 ≤ κ) :
    let m : ℝ := 2
    let ε₀ : ℝ := 21 / 20
    let γ : ℝ := 39 / 20
    let α : ℝ := 321 / 840
    let θ : ℝ := 1 / 4
    let δ_C : ℝ := 1 / 2000
    let δ_I : ℝ := 1 / 2000
    let χ : ℝ := padeChi γ α θ δ_C
    γ = m + 1 - ε₀ ∧
    α = (γ ^ 2 - (m + 1)) / (2 * ε₀) ∧
    1 - θ = 3 / 4 ∧
    0 < padeLDen γ α θ δ_C ∧
    (1 + δ_I) * χ < 3 ∧
    (1 + δ_I) * χ < κ - 1 := by
  have hlt3 :
      (1 + (1 : ℝ) / 2000) * padeChi (39 / 20) (321 / 840) (1 / 4) (1 / 2000) < 3 := by
    unfold padeChi padeLDen
    norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, hlt3, by linarith only [hlt3, hκ]⟩
  unfold padeLDen
  norm_num

/-- **Table 1 Row 4 Explicit `d = 17` Closure (`Theorem 1.2(iii)`, `m = 1` pair regime)**:
At `m = 1, γ = 29/20 ∈ (√2, 2), α = 41/440, θ = 2501/10000 > 1/4, δ_1 = 1/20000`,
verifies `1 / 4 < θ`, `L_den > 0`, and `(1 + δ_1) * χ < 16 ≤ κ - 1` for all `κ ≥ 17`. -/
theorem table1_row4_d17_closure {κ : ℝ} (hκ : 17 ≤ κ) :
    let γ : ℝ := 29 / 20
    let α : ℝ := 41 / 440
    let θ : ℝ := 2501 / 10000
    let δ_1 : ℝ := 1 / 20000
    let χ : ℝ := padeChi γ α θ δ_1
    Real.sqrt 2 < γ ∧ γ < 2 ∧
    α = (γ ^ 2 - 2) / (2 * (2 - γ)) ∧
    (1 : ℝ) / 4 < θ ∧
    0 < padeLDen γ α θ δ_1 ∧
    (1 + δ_1) * χ < 16 ∧
    (1 + δ_1) * χ < κ - 1 := by
  have hs_high := sqrt_two_bounds.2
  have hγ_gt : Real.sqrt 2 < (29 : ℝ) / 20 := by linarith only [hs_high]
  have hlt16 :
      (1 + (1 : ℝ) / 20000) * padeChi (29 / 20) (41 / 440) (2501 / 10000) (1 / 20000) < 16 := by
    unfold padeChi padeLDen
    norm_num
  refine ⟨hγ_gt, by norm_num, by norm_num, by norm_num, ?_, hlt16, by linarith only [hlt16, hκ]⟩
  unfold padeLDen
  norm_num

/-- Integrand `((d - 1)(γ - 1) - 1) / (d α(γ) + (d - 1) γ)` of `θ_max(1, d)` in Theorem 1.2(iii). -/
noncomputable def thetaMaxIntegrand (d γ : ℝ) : ℝ :=
  ((d - 1) * (γ - 1) - 1) / (d * ((γ ^ 2 - 2) / (2 * (2 - γ))) + (d - 1) * γ)

/-- Supremum `θ_max(1, d) = sup_{γ ∈ (√2, 2)} ((d - 1)(γ - 1) - 1) / (d α(γ) + (d - 1) γ)`
in Theorem 1.2(iii). -/
noncomputable def theta_max_lower (d : ℝ) : ℝ :=
  sSup (thetaMaxIntegrand d '' Set.Ioo (Real.sqrt 2) 2)

theorem bddAbove_thetaMaxIntegrand {d : ℝ} (hd : 3 ≤ d) :
    BddAbove (thetaMaxIntegrand d '' Set.Ioo (Real.sqrt 2) 2) := by
  refine ⟨1, ?_⟩
  rintro y ⟨γ, ⟨hγ_low, hγ_high⟩, rfl⟩
  unfold thetaMaxIntegrand
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs_nn : 0 ≤ Real.sqrt 2 := Real.sqrt_nonneg 2
  have hγ_sq : 2 < γ ^ 2 := by nlinarith only [hs_sq, hs_nn, hγ_low]
  have h2γ : 0 < 2 - γ := by linarith only [hγ_high]
  have hα_pos : 0 < (γ ^ 2 - 2) / (2 * (2 - γ)) :=
    div_pos (by linarith only [hγ_sq]) (by linarith only [h2γ])
  have hγ_pos : 0 < γ := by linarith only [hs_nn, hγ_low]
  have hd_pos : 0 < d := by linarith only [hd]
  have hd1_pos : 0 < d - 1 := by linarith only [hd]
  have hden_pos : 0 < d * ((γ ^ 2 - 2) / (2 * (2 - γ))) + (d - 1) * γ :=
    add_pos (mul_pos hd_pos hα_pos) (mul_pos hd1_pos hγ_pos)
  rw [div_le_one hden_pos]
  have hdα_nn : 0 ≤ d * ((γ ^ 2 - 2) / (2 * (2 - γ))) := le_of_lt (mul_pos hd_pos hα_pos)
  nlinarith only [hd1_pos, hdα_nn]

theorem thetaMax_cross_identity (d s ε : ℝ) (hs : s ^ 2 = 2) (hε : d * ε = 1) :
    ((d - 1) * (s + ε - 1) - 1) * (s * (d - 1)) * (2 * (2 - (s + ε))) -
      ((d - 1) * (s - 1) - 1) *
        (d * ((s + ε) ^ 2 - 2) + (d - 1) * (s + ε) * (2 * (2 - (s + ε)))) =
      s - 1 + (s + 2) * ε := by
  linear_combination
    (-d * (2 * d * ε + d * s - d - 2 * ε - s)) * hs +
      (2 * s + (s + 2) * ε - (d * ε + 1) * (s + 1)) * hε

/-- **Theorem 1.2(iii) General `d ≥ 17` Supremum Lower Bound (`table1_row4_theta_max_lower_bound`)**:
For every `d ≥ 17` (in fact every `d ≥ 3`), evaluating `thetaMaxIntegrand d` at the interior
witness `γ = √2 + 1 / d ∈ (√2, 2)` yields
`1 - 1 / √2 - 1 / (√2 * (d - 1)) ≤ theta_max_lower d` (with strict inequality). -/
theorem table1_row4_theta_max_lower_bound {d : ℝ} (hd : 17 ≤ d) :
    1 - 1 / Real.sqrt 2 - 1 / (Real.sqrt 2 * (d - 1)) ≤ theta_max_lower d := by
  have hd3 : 3 ≤ d := by linarith only [hd]
  obtain ⟨hs_low, hs_high⟩ := sqrt_two_bounds
  have hs_sq : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs_pos : 0 < Real.sqrt 2 := by linarith only [hs_low]
  have hd_pos : 0 < d := by linarith only [hd]
  have hd1_pos : 0 < d - 1 := by linarith only [hd]
  let ε : ℝ := 1 / d
  have hε_pos : 0 < ε := one_div_pos.mpr hd_pos
  have hε_mul : d * ε = 1 := mul_one_div_cancel (ne_of_gt hd_pos)
  have hε_small : ε ≤ 1 / 17 := by
    change 1 / d ≤ 1 / 17
    rw [one_div_le_one_div hd_pos (by norm_num : (0 : ℝ) < 17)]
    exact hd
  let γ : ℝ := Real.sqrt 2 + ε
  have hγ_low : Real.sqrt 2 < γ := by
    change Real.sqrt 2 < Real.sqrt 2 + ε
    linarith only [hε_pos]
  have hγ_high : γ < 2 := by
    change Real.sqrt 2 + ε < 2
    linarith only [hs_high, hε_small]
  have hγ_mem : γ ∈ Set.Ioo (Real.sqrt 2) 2 := ⟨hγ_low, hγ_high⟩
  have hle_sup : thetaMaxIntegrand d γ ≤ theta_max_lower d :=
    le_csSup (bddAbove_thetaMaxIntegrand hd3) ⟨γ, hγ_mem, rfl⟩
  refine le_trans ?_ hle_sup
  unfold thetaMaxIntegrand
  have h2γ_pos : 0 < 2 - γ := by linarith only [hγ_high]
  have hγ_sq : 2 < γ ^ 2 := by nlinarith only [hs_sq, hs_low, hγ_low]
  have hα_pos : 0 < (γ ^ 2 - 2) / (2 * (2 - γ)) :=
    div_pos (by linarith only [hγ_sq]) (by linarith only [h2γ_pos])
  have hγ_pos : 0 < γ := by linarith only [hs_pos, hγ_low]
  have hden_pos : 0 < d * ((γ ^ 2 - 2) / (2 * (2 - γ))) + (d - 1) * γ :=
    add_pos (mul_pos hd_pos hα_pos) (mul_pos hd1_pos hγ_pos)
  have hlhs_eq :
      1 - 1 / Real.sqrt 2 - 1 / (Real.sqrt 2 * (d - 1)) =
        ((d - 1) * (Real.sqrt 2 - 1) - 1) / (Real.sqrt 2 * (d - 1)) := by
    field_simp [ne_of_gt hs_pos, ne_of_gt hd1_pos]
  rw [hlhs_eq]
  have hs_d1_pos : 0 < Real.sqrt 2 * (d - 1) := mul_pos hs_pos hd1_pos
  rw [div_le_div_iff₀ hs_d1_pos hden_pos]
  have h2_2γ_pos : 0 < 2 * (2 - γ) := by linarith only [h2γ_pos]
  suffices hcross :
      0 ≤ (((d - 1) * (γ - 1) - 1) * (Real.sqrt 2 * (d - 1)) -
            ((d - 1) * (Real.sqrt 2 - 1) - 1) *
              (d * ((γ ^ 2 - 2) / (2 * (2 - γ))) + (d - 1) * γ)) * (2 * (2 - γ)) by
    have hdiff_nn :
        0 ≤ ((d - 1) * (γ - 1) - 1) * (Real.sqrt 2 * (d - 1)) -
          ((d - 1) * (Real.sqrt 2 - 1) - 1) *
            (d * ((γ ^ 2 - 2) / (2 * (2 - γ))) + (d - 1) * γ) :=
      nonneg_of_mul_nonneg_left hcross h2_2γ_pos
    linarith only [hdiff_nn]
  have hsimp :
      (((d - 1) * (γ - 1) - 1) * (Real.sqrt 2 * (d - 1)) -
          ((d - 1) * (Real.sqrt 2 - 1) - 1) *
            (d * ((γ ^ 2 - 2) / (2 * (2 - γ))) + (d - 1) * γ)) * (2 * (2 - γ)) =
        Real.sqrt 2 - 1 + (Real.sqrt 2 + 2) * ε := by
    have hdiv_cancel :
        (d * ((γ ^ 2 - 2) / (2 * (2 - γ))) + (d - 1) * γ) * (2 * (2 - γ)) =
          d * (γ ^ 2 - 2) + (d - 1) * γ * (2 * (2 - γ)) := by
      field_simp [ne_of_gt h2_2γ_pos]
    calc (((d - 1) * (γ - 1) - 1) * (Real.sqrt 2 * (d - 1)) -
            ((d - 1) * (Real.sqrt 2 - 1) - 1) *
              (d * ((γ ^ 2 - 2) / (2 * (2 - γ))) + (d - 1) * γ)) * (2 * (2 - γ))
        = ((d - 1) * (γ - 1) - 1) * (Real.sqrt 2 * (d - 1)) * (2 * (2 - γ)) -
            ((d - 1) * (Real.sqrt 2 - 1) - 1) *
              ((d * ((γ ^ 2 - 2) / (2 * (2 - γ))) + (d - 1) * γ) * (2 * (2 - γ))) := by ring
      _ = ((d - 1) * (γ - 1) - 1) * (Real.sqrt 2 * (d - 1)) * (2 * (2 - γ)) -
            ((d - 1) * (Real.sqrt 2 - 1) - 1) *
              (d * (γ ^ 2 - 2) + (d - 1) * γ * (2 * (2 - γ))) := by rw [hdiv_cancel]
      _ = Real.sqrt 2 - 1 + (Real.sqrt 2 + 2) * ε :=
            thetaMax_cross_identity d (Real.sqrt 2) ε hs_sq hε_mul
  rw [hsimp]
  nlinarith only [hs_low, hε_pos]

/-- Explicit `θ_max(1, 17) > 2501 / 10000 > 1 / 4` and `θ_max(1, 18) > 2525 / 10000`. -/
theorem table1_row4_theta_max_d17_d18 :
    (2501 : ℝ) / 10000 < theta_max_lower 17 ∧
    (2525 : ℝ) / 10000 < theta_max_lower 18 := by
  have hs_high := sqrt_two_bounds.2
  have hmem : ((29 : ℝ) / 20) ∈ Set.Ioo (Real.sqrt 2) 2 :=
    ⟨by linarith only [hs_high], by norm_num⟩
  constructor
  · refine lt_of_lt_of_le ?_ (le_csSup (bddAbove_thetaMaxIntegrand (by norm_num)) ⟨29 / 20, hmem, rfl⟩)
    unfold thetaMaxIntegrand
    norm_num
  · refine lt_of_lt_of_le ?_ (le_csSup (bddAbove_thetaMaxIntegrand (by norm_num)) ⟨29 / 20, hmem, rfl⟩)
    unfold thetaMaxIntegrand
    norm_num

/-! ## Section 3: `Theorem 1.5` (`k`-fold Multifactorials `n!_{(k)}`) -/

/-- `k`-fold multifactorial `n!_{(k)} = ∏_{0 ≤ j < n/k} (n - j k)`:
for `k ≥ 1`, satisfies `if n = 0 then 1 else if n ≤ k then n else n * multifactorial k (n - k)`. -/
def multifactorial (k n : ℕ) : ℕ :=
  if k = 0 then (if n = 0 then 1 else n)
  else if n = 0 then 1
  else if n ≤ k then n
  else n * multifactorial k (n - k)
termination_by n
decreasing_by omega

/-- Defining recursion equation of `multifactorial k n` for `1 ≤ k`. -/
theorem multifactorial_eq {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    multifactorial k n =
      if n = 0 then 1 else if n ≤ k then n else n * multifactorial k (n - k) := by
  conv_lhs => unfold multifactorial
  have hk0 : k ≠ 0 := by omega
  simp [hk0]

@[simp]
theorem multifactorial_zero (k : ℕ) : multifactorial k 0 = 1 := by
  conv_lhs => unfold multifactorial
  simp

theorem multifactorial_of_pos_le {k n : ℕ} (hn : 1 ≤ n) (hnk : n ≤ k) :
    multifactorial k n = n := by
  have hk : 1 ≤ k := le_trans hn hnk
  rw [multifactorial_eq hk n]
  have hn0 : n ≠ 0 := by omega
  simp [hn0, hnk]

theorem multifactorial_of_gt {k n : ℕ} (hk : 1 ≤ k) (hkn : k < n) :
    multifactorial k n = n * multifactorial k (n - k) := by
  rw [multifactorial_eq hk n]
  have hn0 : n ≠ 0 := by omega
  have hnot_le : ¬ (n ≤ k) := by omega
  simp [hn0, hnot_le]

theorem multifactorial_pos (k n : ℕ) : 1 ≤ multifactorial k n := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      unfold multifactorial
      split_ifs with hk0 hn0 _ hnk
      · omega
      · omega
      · omega
      · omega
      · have hsub : n - k < n := by omega
        exact Nat.mul_pos (by omega) (ih (n - k) hsub)

/-- **`multifactorial 1 n = n!`**: `1`-fold multifactorial coincides with `Nat.factorial`. -/
theorem multifactorial_one_eq_factorial : ∀ n : ℕ, multifactorial 1 n = n.factorial
  | 0 => by simp
  | 1 => by
      rw [multifactorial_of_pos_le (by omega) (by omega)]
      simp
  | n + 2 => by
      rw [multifactorial_of_gt (by omega) (by omega : 1 < n + 2)]
      have hsub : n + 2 - 1 = n + 1 := by omega
      rw [hsub, multifactorial_one_eq_factorial (n + 1), ← Nat.factorial_succ]

/-- **Theorem 1.5 — Exact Multifactorial Quotient Telescoping (`multifactorial_quotient_telescoping`)**:
For `1 ≤ k` and `k * b < n`,
`multifactorial k n = (∏ j ∈ Finset.range b, (n - k * j)) * multifactorial k (n - k * b)`. -/
theorem multifactorial_quotient_telescoping {k n : ℕ} (hk : 1 ≤ k) :
    ∀ {b : ℕ}, k * b < n →
      multifactorial k n = (∏ j ∈ Finset.range b, (n - k * j)) * multifactorial k (n - k * b)
  | 0, _ => by simp
  | b + 1, hlt => by
      have hkb_lt : k * b < n := by
        have hstep : k * b < k * (b + 1) := by
          rw [Nat.mul_succ]
          omega
        exact lt_trans hstep hlt
      have ih := multifactorial_quotient_telescoping hk hkb_lt
      have hrem_gt : k < n - k * b := by
        rw [Nat.mul_succ] at hlt
        omega
      have hstep_mf :
          multifactorial k (n - k * b) =
            (n - k * b) * multifactorial k (n - k * (b + 1)) := by
        rw [multifactorial_of_gt hk hrem_gt]
        have hsub_eq : n - k * b - k = n - k * (b + 1) := by
          rw [Nat.mul_succ]
          omega
        rw [hsub_eq]
      rw [ih, hstep_mf, Finset.prod_range_succ, mul_assoc]

/-- Multifactorial Padé fractional-power function
`ω_b^{(k)}(x) = ∏_{j=1}^{b-1} (1 - k j x)^{-1/r}` on `ℝ`. -/
noncomputable def omegaMultifacReal (r k beta : ℕ) (x : ℝ) : ℝ :=
  ∏ j ∈ Finset.Ico 1 beta, (1 - (k * j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ))

/-- At `k = 1` and `beta = B + 1`, `omegaMultifacReal` coincides with `omegaReal` on `[0, 1/B)`. -/
theorem omegaMultifacReal_one_eq_omegaReal {r B : ℕ} (hr : 1 ≤ r) {x : ℝ}
    (hx0 : 0 ≤ x) (hBx : (B : ℝ) * x < 1) :
    omegaMultifacReal r 1 (B + 1) x = omegaReal r B x := by
  rw [omegaReal_eq_prod_rpow hr B hx0 hBx]
  unfold omegaMultifacReal
  refine Finset.prod_congr rfl fun j _ => ?_
  simp

/-- **Theorem 1.5 — Exact Multifactorial Real Power-Series Bridge (`omegaMultifacReal_pow_r_bridge`)**:
For `1 ≤ r`, `1 ≤ k`, and `k * b < n₀`,
`(omegaMultifacReal r k b (1 / (n₀ : ℝ))) ^ r =
  (n₀ : ℝ) ^ b * (multifactorial k (n₀ - k * b) : ℝ) / (multifactorial k n₀ : ℝ)`. -/
theorem omegaMultifacReal_pow_r_bridge {r k b n₀ : ℕ}
    (hr : 1 ≤ r) (hk : 1 ≤ k) (hkb : k * b < n₀) :
    (omegaMultifacReal r k b (1 / (n₀ : ℝ))) ^ r =
      (n₀ : ℝ) ^ b * (multifactorial k (n₀ - k * b) : ℝ) / (multifactorial k n₀ : ℝ) := by
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr (by omega)
  have hn₀_ne : (n₀ : ℝ) ≠ 0 := ne_of_gt hn₀_pos
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hmf_pos : (0 : ℝ) < (multifactorial k n₀ : ℝ) :=
    Nat.cast_pos.mpr (multifactorial_pos k n₀)
  rcases b with _ | b'
  · unfold omegaMultifacReal
    have hEmpty : Finset.Ico 1 0 = ∅ := rfl
    rw [hEmpty, Finset.prod_empty, one_pow, pow_zero, one_mul, Nat.mul_zero, Nat.sub_zero,
      div_self (ne_of_gt hmf_pos)]
  · have htel := multifactorial_quotient_telescoping hk hkb
    have htel_real :
        (multifactorial k n₀ : ℝ) =
          (∏ j ∈ Finset.range (b' + 1), ((n₀ - k * j : ℕ) : ℝ)) *
            (multifactorial k (n₀ - k * (b' + 1)) : ℝ) := by
      exact_mod_cast htel
    have hrange_split :
        (∏ j ∈ Finset.range (b' + 1), ((n₀ - k * j : ℕ) : ℝ)) =
          (n₀ : ℝ) ^ (b' + 1) *
            ∏ j ∈ Finset.Ico 1 (b' + 1), (1 - (k * j : ℝ) * (1 / (n₀ : ℝ))) := by
      have h0_split :
          (∏ j ∈ Finset.range (b' + 1), ((n₀ - k * j : ℕ) : ℝ)) =
            (n₀ : ℝ) * ∏ j ∈ Finset.Ico 1 (b' + 1), ((n₀ - k * j : ℕ) : ℝ) := by
        have hEq : Finset.range (b' + 1) = insert 0 (Finset.Ico 1 (b' + 1)) := by
          ext j
          simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
          omega
        rw [hEq, Finset.prod_insert (by simp)]
        simp
      rw [h0_split, pow_succ']
      have htail :
          (∏ j ∈ Finset.Ico 1 (b' + 1), ((n₀ - k * j : ℕ) : ℝ)) =
            (n₀ : ℝ) ^ b' *
              ∏ j ∈ Finset.Ico 1 (b' + 1), (1 - (k * j : ℝ) * (1 / (n₀ : ℝ))) := by
        have hn_prod : (n₀ : ℝ) ^ b' = ∏ _j ∈ Finset.Ico 1 (b' + 1), (n₀ : ℝ) := by simp
        rw [hn_prod, ← Finset.prod_mul_distrib]
        refine Finset.prod_congr rfl fun j hj => ?_
        have hj_lt : j < b' + 1 := (Finset.mem_Ico.mp hj).2
        have hkj_le : k * j ≤ n₀ := by
          have : k * j ≤ k * (b' + 1) := Nat.mul_le_mul_left k (le_of_lt hj_lt)
          omega
        rw [Nat.cast_sub hkj_le, Nat.cast_mul]
        field_simp [hn₀_ne]
      rw [htail, mul_assoc]
    have hlhs_inv :
        (∏ j ∈ Finset.Ico 1 (b' + 1), (1 - (k * j : ℝ) * (1 / (n₀ : ℝ)))) *
          (omegaMultifacReal r k (b' + 1) (1 / (n₀ : ℝ))) ^ r = 1 := by
      unfold omegaMultifacReal
      rw [← Finset.prod_pow, ← Finset.prod_mul_distrib]
      refine Finset.prod_eq_one fun j hj => ?_
      have hj_lt : j < b' + 1 := (Finset.mem_Ico.mp hj).2
      have hkj_lt : k * j < n₀ := by
        have : k * j < k * (b' + 1) := Nat.mul_lt_mul_of_pos_left hj_lt hk
        exact lt_trans this hkb
      have hkj_real : (k : ℝ) * (j : ℝ) < (n₀ : ℝ) := by exact_mod_cast hkj_lt
      have hfac_pos : 0 < 1 - (k : ℝ) * (j : ℝ) * (1 / (n₀ : ℝ)) := by
        have hdiv : ((k : ℝ) * (j : ℝ)) / (n₀ : ℝ) < 1 := (div_lt_one hn₀_pos).mpr hkj_real
        linarith only [hdiv, mul_one_div ((k : ℝ) * (j : ℝ)) (n₀ : ℝ)]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hfac_pos)]
      have hexp : -(1 : ℝ) / (r : ℝ) * (r : ℝ) = -1 := by field_simp [hr_ne]
      rw [hexp, Real.rpow_neg_one, mul_inv_cancel₀ (ne_of_gt hfac_pos)]
    rw [eq_div_iff (ne_of_gt hmf_pos), htel_real, hrange_split]
    calc (omegaMultifacReal r k (b' + 1) (1 / (n₀ : ℝ))) ^ r *
            ((n₀ : ℝ) ^ (b' + 1) *
              (∏ j ∈ Finset.Ico 1 (b' + 1), (1 - (k * j : ℝ) * (1 / (n₀ : ℝ)))) *
              (multifactorial k (n₀ - k * (b' + 1)) : ℝ))
        = ((∏ j ∈ Finset.Ico 1 (b' + 1), (1 - (k * j : ℝ) * (1 / (n₀ : ℝ)))) *
            (omegaMultifacReal r k (b' + 1) (1 / (n₀ : ℝ))) ^ r) *
            ((n₀ : ℝ) ^ (b' + 1) * (multifactorial k (n₀ - k * (b' + 1)) : ℝ)) := by ring
      _ = (n₀ : ℝ) ^ (b' + 1) * (multifactorial k (n₀ - k * (b' + 1)) : ℝ) := by
          rw [hlhs_inv, one_mul]

/-- Elementary upper bound `n! ≤ n^n` for all `n : ℕ`. -/
theorem factorial_le_self_pow : ∀ n : ℕ, n.factorial ≤ n ^ n
  | 0 => by simp
  | n + 1 => by
      rw [Nat.factorial_succ, pow_succ']
      refine Nat.mul_le_mul_left (n + 1) ?_
      exact (factorial_le_self_pow n).trans (Nat.pow_le_pow_left (Nat.le_succ n) n)

/-- Partial factorial product `n! = (∏_{j < k} (n - j)) * (n - k)!` for `k ≤ n`. -/
theorem factorial_eq_prod_sub_mul_factorial {n : ℕ} :
    ∀ {k : ℕ}, k ≤ n → n.factorial = (∏ j ∈ Finset.range k, (n - j)) * (n - k).factorial
  | 0, _ => by simp
  | k + 1, hkn => by
      have hk_le : k ≤ n := by omega
      rw [factorial_eq_prod_sub_mul_factorial hk_le, Finset.prod_range_succ, mul_assoc]
      congr 1
      have hstep : n - k = (n - (k + 1)) + 1 := by omega
      conv_lhs => rw [hstep, Nat.factorial_succ]
      rw [← hstep]

/-- **Theorem 1.5 — Universal Multifactorial Lower Bound (`factorial_le_multifactorial_pow`)**:
For every `k ≥ 1` and `n ≥ 1` (and indeed `n = 0`), `n! ≤ (n!_{(k)})^k`. -/
theorem factorial_le_multifactorial_pow_all {k : ℕ} (hk : 1 ≤ k) (n : ℕ) :
    n.factorial ≤ (multifactorial k n) ^ k := by
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · simp
      · by_cases hnk : n ≤ k
        · rw [multifactorial_of_pos_le hn_pos hnk]
          exact (factorial_le_self_pow n).trans (Nat.pow_le_pow_right hn_pos hnk)
        · have hkn : k < n := by omega
          rw [multifactorial_of_gt hk hkn, mul_pow,
            factorial_eq_prod_sub_mul_factorial (le_of_lt hkn)]
          have hprod_le : (∏ j ∈ Finset.range k, (n - j)) ≤ n ^ k := by
            have hconst : n ^ k = ∏ _j ∈ Finset.range k, n := by simp
            rw [hconst]
            exact Finset.prod_le_prod (fun j _ => Nat.sub_le n j)
          have hsub_lt : n - k < n := by omega
          exact Nat.mul_le_mul hprod_le (ih (n - k) hsub_lt)

theorem factorial_le_multifactorial_pow {k n : ℕ} (hk : 1 ≤ k) (_hn : 1 ≤ n) :
    (n.factorial : ℕ) ≤ (multifactorial k n) ^ k :=
  factorial_le_multifactorial_pow_all hk n

/-- **Theorem 1.5 — Mod-`k r` Tuple Pigeonhole Reduction (`multifactorial_mod_kr_pigeonhole_tuple`)**:
Any strictly increasing `(m * (k * r) + 1)`-tuple of diameter `≤ M` contains an `(m + 1)`-subtuple
in a single residue class modulo `k * r`, producing reduced shifts `b_1 < ... < b_m` with
`r ∣ b_i`, `r ≤ b_i ≤ M / k`, and differences `t_top - t_{i} = k * b_i`. -/
theorem multifactorial_mod_kr_pigeonhole_tuple {m k r M : ℕ} (hk : 1 ≤ k) (hr : 1 ≤ r)
    (t : Fin (m * (k * r) + 1) → ℕ) (ht : StrictMono t)
    (hdiam : t ⟨m * (k * r), Nat.lt_succ_self _⟩ - t ⟨0, Nat.succ_pos _⟩ ≤ M) :
    ∃ idx : Fin (m + 1) → Fin (m * (k * r) + 1),
      StrictMono idx ∧
      ∃ b : Fin m → ℕ,
        StrictMono b ∧
        ∀ i : Fin m,
          t (idx ⟨m, Nat.lt_succ_self m⟩) - t (idx ⟨m - 1 - (i : ℕ), by omega⟩) = k * b i ∧
          r ∣ b i ∧ r ≤ b i ∧ b i ≤ M / k := by
  have hkr : 1 ≤ k * r := Nat.mul_pos hk hr
  obtain ⟨idx, hidx_mono, hβ_props, hβ_mono⟩ := prop21_mod_r_pigeonhole_tuple hkr t ht hdiam
  let β : Fin m → ℕ := fun i =>
    t (idx ⟨m, Nat.lt_succ_self m⟩) - t (idx ⟨m - 1 - (i : ℕ), by omega⟩)
  let b : Fin m → ℕ := fun i => β i / k
  have hb_eq : ∀ i : Fin m, β i = k * b i := by
    intro i
    obtain ⟨⟨q, hq⟩, _, _⟩ := hβ_props i
    dsimp [b, β] at *
    have hmul : k * r * q = k * (r * q) := by ring
    rw [hq, hmul, Nat.mul_div_right _ hk]
  refine ⟨idx, hidx_mono, b, ?_, ?_⟩
  · intro i1 i2 hi
    have hlt : β i1 < β i2 := hβ_mono hi
    rw [hb_eq i1, hb_eq i2] at hlt
    exact (Nat.mul_lt_mul_left hk).mp hlt
  · intro i
    obtain ⟨⟨q, hq⟩, hkr_le, hle_M⟩ := hβ_props i
    have hbi_eq : b i = r * q := by
      dsimp [b, β] at *
      have hmul : k * r * q = k * (r * q) := by ring
      rw [hq, hmul, Nat.mul_div_right _ hk]
    have hq_pos : 1 ≤ q := by
      rcases q with _ | q'
      · exfalso
        dsimp at hq hkr_le
        omega
      · omega
    refine ⟨hb_eq i, ⟨q, hbi_eq⟩, ?_, ?_⟩
    · rw [hbi_eq]
      exact Nat.le_mul_of_pos_right r hq_pos
    · exact Nat.div_le_div_right hle_M

/-- Formal power-series rescaling homomorphism `(psRescale c F)(X) = F(c X)` on `PowerSeries ℚ`. -/
noncomputable def psRescale (c : ℚ) : PowerSeries ℚ →+* PowerSeries ℚ where
  toFun F := PowerSeries.mk fun n => c ^ n * PowerSeries.coeff n F
  map_zero' := by ext n; simp
  map_one' := by
    ext n
    cases n <;> simp [PowerSeries.coeff_one]
  map_add' F G := by
    ext n
    simp [mul_add]
  map_mul' F G := by
    ext n
    simp only [PowerSeries.coeff_mk, PowerSeries.coeff_mul, Finset.mul_sum]
    refine Finset.sum_congr rfl fun kl hkl => ?_
    have hsum : kl.1 + kl.2 = n := Finset.mem_antidiagonal.mp hkl
    rw [← hsum, pow_add]
    ring

theorem psRescale_comp (c₁ c₂ : ℚ) (F : PowerSeries ℚ) :
    psRescale c₁ (psRescale c₂ F) = psRescale (c₁ * c₂) F := by
  ext n
  simp only [psRescale, RingHom.coe_mk, MonoidHom.coe_mk, OneHom.coe_mk,
    PowerSeries.coeff_mk, mul_pow]
  ring

theorem psRescale_one (F : PowerSeries ℚ) : psRescale 1 F = F := by
  ext n
  simp [psRescale]

theorem psRescale_polyToPS (c : ℚ) (P : Polynomial ℚ) :
    psRescale c (polyToPS P) = polyToPS (P.comp (C c * X)) := by
  ext n
  have hcomp_coeff :
      (P.comp (C c * X)).coeff n = c ^ n * P.coeff n := by
    induction P using Polynomial.induction_on' with
    | add p q ihp ihq =>
        rw [Polynomial.add_comp, coeff_add, coeff_add, ihp, ihq, mul_add]
    | monomial m a =>
        rw [← C_mul_X_pow_eq_monomial, Polynomial.mul_comp, Polynomial.C_comp,
          Polynomial.pow_comp, Polynomial.X_comp, mul_pow, ← C_pow, ← mul_assoc, ← C_mul,
          coeff_C_mul, coeff_C_mul, coeff_X_pow]
        split_ifs with hnm
        · subst hnm; ring
        · ring
  simp [psRescale, coeff_polyToPS, hcomp_coeff]

/-- Multifactorial formal power series `ω_B^{(k)}(X) = ω_B(k X) = ∏_{j=1}^B (1 - k j X)^{-1/r}`
in `PowerSeries ℚ`. -/
noncomputable def omegaMultifacSeries (r k B : ℕ) : PowerSeries ℚ :=
  psRescale (k : ℚ) (omegaSeries r B)

/-- **Theorem 1.5 Step (3) — `ℚ[X]`-Linear Independence of Multifactorial Padé Series**:
For `r ≥ 2`, `k ≥ 1`, and any injective tuple `B : Fin q → ℕ`, the multifactorial formal power
series `ω_{B(s)}^{(k)}(X)` are linearly independent over `ℚ[X]`. -/
theorem linear_independent_omegaMultifacSeries {r k q : ℕ} (hr : 2 ≤ r) (hk : 1 ≤ k)
    (B : Fin q → ℕ) (hB : Function.Injective B)
    (U : Fin q → Polynomial ℚ)
    (hsum : ∑ s : Fin q, polyToPS (U s) * omegaMultifacSeries r k (B s) = 0) :
    ∀ s : Fin q, U s = 0 := by
  have hk_ne : (k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hinv : ((1 : ℚ) / (k : ℚ)) * (k : ℚ) = 1 := one_div_mul_cancel hk_ne
  have hres := congr_arg (psRescale ((1 : ℚ) / (k : ℚ))) hsum
  rw [map_zero, map_sum] at hres
  have hsum_unscaled :
      ∑ s : Fin q, polyToPS ((U s).comp (C ((1 : ℚ) / (k : ℚ)) * X)) * omegaSeries r (B s) = 0 := by
    rw [← hres]
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold omegaMultifacSeries
    rw [map_mul, psRescale_polyToPS, psRescale_comp, hinv, psRescale_one]
  have hcomp_zero := linear_independent_omegaSeries hr B hB
    (fun s => (U s).comp (C ((1 : ℚ) / (k : ℚ)) * X)) hsum_unscaled
  intro s
  have hs0 := congr_arg (fun P : Polynomial ℚ => P.comp (C (k : ℚ) * X)) (hcomp_zero s)
  rw [Polynomial.zero_comp, Polynomial.comp_assoc] at hs0
  have hlin_id : (C ((1 : ℚ) / (k : ℚ)) * X).comp (C (k : ℚ) * X) = X := by
    rw [Polynomial.mul_comp, Polynomial.C_comp, Polynomial.X_comp, ← mul_assoc, ← C_mul,
      hinv, C_1, one_mul]
  rw [hlin_id, Polynomial.comp_X] at hs0
  exact hs0

end PadeLean
