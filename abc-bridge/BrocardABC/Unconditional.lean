module

public import PadeLean.OverholtAbc
public import OAI.NumberTheory.ABC.Main
public import OAI.NumberTheory.ABC.Effective.Main

/-!
# Brocard's equation from OpenAI's Lean `abc` theorem

`PadeLean.OverholtAbc` proves Overholt's 1993 implication
`ABC → Set.Finite {n | ∃ x, n ! + 1 = x ^ 2}` with the `abc` hypothesis taken as an
explicit `Prop`. This file discharges that hypothesis with the theorems proved in
OpenAI's `openai/math` repository (commit `25d68c0`, Lean `v4.34.1`, Mathlib `d13f23b`):

* `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` (classical `abc`), and
* `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` (effective `abc` with the explicit
  multiplier `cutoff δ`).

The mathematics of those two theorems belongs to the OpenAI manuscripts *The abc
conjecture* and *Effective abc and exceptional hypersurfaces for higher sums* (December 2026),
which had not been peer reviewed when this file was written. This file is only glue: what
it adds is checked here, and the trust it places in the OpenAI proofs is the trust in
their Lean code, recorded by `#print axioms` in `BrocardABC/Axioms.lean`.

## Main results
* `BrocardABC.strongABC_of_oai : PadeLean.StrongABC` and `BrocardABC.abc_of_oai : PadeLean.ABC`.
* `BrocardABC.brocard_finite : Set.Finite {n | ∃ x, n ! + 1 = x ^ 2}` (no hypotheses).
* `BrocardABC.brocard_finite_int`: the same with `x : ℤ`.
* `BrocardABC.brocard_factorial_le`: every solution with `n ≥ 4` has
  `n ! ≤ 4 * cutoff 1 ^ 2 * 256 ^ n`.
* `BrocardABC.brocard_le_explicit`: every solution has
  `n ≤ 4 * 2 ^ 2 ^ (2 ^ 9600000 * 3) + 4610`, that is `n ≤ 4 * heightThreshold (1 / 3) + 4610`
  (`brocard_le_explicit_eta`, `heightThreshold_one_third`).
-/

@[expose] public section

namespace BrocardABC

open scoped Nat
open PadeLean
open OAI.NumberTheory.ABC.Effective (cutoff heightThreshold eta digitCount wittLength
  explicit_abc_bound)

/-! ### 1. Matching the two `abc` interfaces -/

/-- The repository's radical is OpenAI's radical. -/
theorem rad_eq_radical (m : ℕ) : rad m = OAI.NumberTheory.ABC.radical m := rfl

/-- If `a + b = c` with `a` and `b` coprime, then `{a, b, c}` is pairwise coprime,
which is the coprimality hypothesis of OpenAI's statement. -/
theorem pairwise_coprime_of_add {a b c : ℕ} (habc : a + b = c) (hcop : Nat.Coprime a b) :
    ({a, b, c} : Set ℕ).Pairwise Nat.Coprime := by
  obtain ⟨hac, hbc⟩ := coprime_add_triple habc hcop
  intro x hx y hy hxy
  simp only [Set.mem_insert_iff, Set.mem_singleton_iff] at hx hy
  rcases hx with rfl | rfl | rfl <;> rcases hy with rfl | rfl | rfl
  all_goals
    first
    | exact absurd rfl hxy
    | assumption
    | exact hcop.symm
    | exact hac.symm
    | exact hbc.symm

/-- OpenAI's classical `abc` theorem gives the repository's `StrongABC`. -/
theorem strongABC_of_oai : StrongABC := by
  intro ε hε
  obtain ⟨K, hK⟩ := OAI.NumberTheory.ABC.abc.variants.lt_constant_mul ε hε
  refine ⟨max K 1, lt_of_lt_of_le one_pos (le_max_right K 1), ?_⟩
  intro a b c ha hb habc hcop
  have hlt := hK a b c (by omega) (by omega) (by omega) (pairwise_coprime_of_add habc hcop) habc
  have hpow : (0 : ℝ) ≤ (rad (a * b * c) : ℝ) ^ (1 + ε) :=
    Real.rpow_nonneg (Nat.cast_nonneg _) _
  calc (c : ℝ) ≤ K * (rad (a * b * c) : ℝ) ^ (1 + ε) := hlt.le
    _ ≤ max K 1 * (rad (a * b * c) : ℝ) ^ (1 + ε) :=
      mul_le_mul_of_nonneg_right (le_max_left K 1) hpow

/-- OpenAI's classical `abc` theorem gives the weak `ABC` used by Overholt. -/
theorem abc_of_oai : ABC := strongABC_imp_ABC strongABC_of_oai

/-! ### 2. Finiteness -/

/-- **Brocard's equation `n! + 1 = x²` has only finitely many solutions.**
No hypotheses: Overholt's implication applied to OpenAI's `abc` theorem. -/
theorem brocard_finite : Set.Finite {n | ∃ x, n ! + 1 = x ^ 2} :=
  overholt_abc_brocard_finite abc_of_oai

/-- Integer-solution form of `brocard_finite`. -/
theorem brocard_finite_int : Set.Finite {n : ℕ | ∃ x : ℤ, (n ! : ℤ) + 1 = x ^ 2} :=
  overholt_abc_brocard_finite_int abc_of_oai

/-! ### 3. An explicit bound from effective `abc` -/

theorem cutoff_pos (δ : ℝ) : 0 < cutoff δ := by
  unfold cutoff
  positivity

/-- Weak `abc` with the explicit constant `C = cutoff 1` and exponent `A = 2`. -/
theorem abc_explicit_one {a b c : ℕ} (ha : 1 ≤ a) (hb : 1 ≤ b) (habc : a + b = c)
    (hcop : Nat.Coprime a b) :
    (c : ℝ) ≤ (cutoff 1 : ℝ) * (rad (a * b * c) : ℝ) ^ (2 : ℝ) := by
  have h := explicit_abc_bound 1 one_pos a b c (by omega) (by omega) habc hcop
  rw [one_add_one_eq_two] at h
  exact h

/-- Every Brocard solution with `n ≥ 4` satisfies `n ! ≤ 4 * cutoff 1 ^ 2 * 256 ^ n`. -/
theorem brocard_factorial_le {n x : ℕ} (hn : 4 ≤ n) (hx : n ! + 1 = x ^ 2) :
    n ! ≤ 4 * cutoff 1 ^ 2 * 256 ^ n := by
  have h := overholt_factorial_upper_bound (C := (cutoff 1 : ℝ)) (A := 2)
    (Nat.cast_pos.mpr (cutoff_pos 1)) two_pos
    (fun a b c ha hb habc hcop => abc_explicit_one ha hb habc hcop) hn hx
  have h256 : ((16 : ℝ) ^ (2 : ℝ)) = 256 := by
    rw [Real.rpow_two]
    norm_num
  rw [h256] at h
  exact_mod_cast h

/-- `512 ^ (n - 512) ≤ n !` for `n ≥ 512`. -/
theorem pow_le_factorial_of_le {n : ℕ} (hn : 512 ≤ n) : 512 ^ (n - 512) ≤ n ! := by
  have h := factorial_mul_pow_le_factorial_add 512 (n - 512)
  rw [Nat.add_sub_cancel' hn] at h
  exact le_trans (Nat.le_mul_of_pos_left _ (Nat.factorial_pos 512)) h

/-- **Explicit bound.** Every solution of `n! + 1 = x²` satisfies
`n ≤ 4 * heightThreshold (eta 1) + 4610`. -/
theorem brocard_le_explicit_eta {n x : ℕ} (hx : n ! + 1 = x ^ 2) :
    n ≤ 4 * heightThreshold (eta 1) + 4610 := by
  set H := heightThreshold (eta 1) with hH
  by_cases hn : n < 512
  · omega
  rw [not_lt] at hn
  have hup : n ! ≤ 4 * cutoff 1 ^ 2 * 256 ^ n := brocard_factorial_le (by omega) hx
  have hcut : cutoff 1 = 3 ^ H := rfl
  have hlow := pow_le_factorial_of_le hn
  -- Compare powers of two: `2^(9(n-512)) ≤ 2^(2 + 4H + 8n)`.
  have h9 : (3 ^ H) ^ 2 ≤ (2 ^ 4) ^ H := by
    rw [← pow_mul, mul_comm, pow_mul]
    exact Nat.pow_le_pow_left (by norm_num) H
  have key : 2 ^ (9 * (n - 512)) ≤ 2 ^ (2 + 4 * H + 8 * n) := by
    calc 2 ^ (9 * (n - 512)) = 512 ^ (n - 512) := by
          rw [pow_mul]; norm_num
      _ ≤ n ! := hlow
      _ ≤ 4 * cutoff 1 ^ 2 * 256 ^ n := hup
      _ = 2 ^ 2 * (3 ^ H) ^ 2 * (2 ^ 8) ^ n := by rw [hcut]; norm_num
      _ ≤ 2 ^ 2 * (2 ^ 4) ^ H * (2 ^ 8) ^ n :=
        Nat.mul_le_mul_right _ (Nat.mul_le_mul_left _ h9)
      _ = 2 ^ (2 + 4 * H + 8 * n) := by rw [← pow_mul, ← pow_mul, ← pow_add, ← pow_add]
  have := (Nat.pow_le_pow_iff_right (by norm_num : 1 < 2)).mp key
  omega

theorem eta_one : eta 1 = 1 / 3 := by
  unfold eta
  norm_num

/-! The tower constants are rewritten symbolically: closing any of these goals by `rfl` would
ask the kernel to evaluate `2 ^ 2 ^ 9600000`, which it refuses to do. -/

theorem wittLength_one_third : wittLength (1 / 3) = 2 ^ 192000 := by
  have h : ⌈(64000 : ℝ) / (1 / 3)⌉₊ = 192000 := by norm_num
  unfold wittLength
  rw [h]

theorem digitCount_one_third : digitCount (1 / 3) = 2 ^ 2 ^ 9600000 := by
  unfold digitCount
  rw [wittLength_one_third, ← pow_mul, show (192000 : ℕ) * 50 = 9600000 by norm_num]

/-- `heightThreshold (1 / 3) = 2 ^ 2 ^ (2 ^ 9600000 * 3)`. -/
theorem heightThreshold_one_third :
    heightThreshold (1 / 3) = 2 ^ 2 ^ (2 ^ 9600000 * 3) := by
  unfold heightThreshold
  rw [digitCount_one_third, ← pow_mul]

/-- **Explicit bound.** Every solution of `n! + 1 = x²` satisfies
`n ≤ 4 * 2 ^ 2 ^ (2 ^ 9600000 * 3) + 4610`. -/
theorem brocard_le_explicit {n x : ℕ} (hx : n ! + 1 = x ^ 2) :
    n ≤ 4 * 2 ^ 2 ^ (2 ^ 9600000 * 3) + 4610 := by
  have h := brocard_le_explicit_eta hx
  rwa [eta_one, heightThreshold_one_third] at h

end BrocardABC
