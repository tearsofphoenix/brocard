module

public import Mathlib.Data.Nat.Factorization.Basic
public import Mathlib.Data.Nat.Prime.Factorial
public import Mathlib.Analysis.SpecialFunctions.Pow.Real
public import Mathlib.NumberTheory.Bertrand
public import Mathlib.Tactic

/-!
# Overholt (1993): Weak `abc` Implies Finiteness of Brocard's Equation

Lean 4 formalization of M. Overholt, *"The Diophantine equation `n! + 1 = m^2`"*,
*Bull. London Math. Soc.* **25** (1993), 104:
assuming the weak form of the `abc` conjecture (`ABC : Prop`), Brocard's Diophantine
equation `n! + 1 = x^2` has only finitely many solutions.

## Main Definitions & Results
* `PadeLean.rad`: the squarefree radical `rad(m) = ∏_{p ∈ m.primeFactors} p` (`rad 0 = 1`).
* `PadeLean.ABC`: explicit `Prop` definition of the weak `abc` conjecture
  (`∃ C A > 0, c ≤ C * rad(abc)^A` for coprime positive triples `a + b = c`).
* `PadeLean.StrongABC`: explicit `Prop` definition of the standard Masser–Oesterlé
  `abc` conjecture (`∀ ε > 0, ∃ C > 0, c ≤ C * rad(abc)^{1 + ε}`).
* `PadeLean.strongABC_imp_ABC`: `StrongABC → ABC`.
* `PadeLean.primorial_le_four_pow`: Erdős's elementary primorial bound
  `(∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ 4 ^ n`.
* `PadeLean.overholt_abc_brocard_finite`: `ABC → Set.Finite {n | ∃ x, n ! + 1 = x ^ 2}`.
* `PadeLean.strong_abc_brocard_finite`: `StrongABC → Set.Finite {n | ∃ x, n ! + 1 = x ^ 2}`.
* `PadeLean.overholt_abc_brocard_finite_int`:
  `ABC → Set.Finite {n : ℕ | ∃ x : ℤ, (n ! : ℤ) + 1 = x ^ 2}`.
-/

@[expose] public section

namespace PadeLean

open scoped Nat

/-! ### 1. Squarefree Radical (`rad`) -/

/-- The radical `rad(m) = ∏_{p ∣ m, p prime} p` of a natural number `m` (`rad 0 = 1`). -/
def rad (m : ℕ) : ℕ :=
  ∏ p ∈ m.primeFactors, p

/-- Every radical is at least `1`. -/
theorem one_le_rad (m : ℕ) : 1 ≤ rad m :=
  Finset.one_le_prod fun _ hp => (Nat.mem_primeFactors.mp hp).1.one_le

/-- If every prime factor of `m` is at most `n`, then `m.primeFactors` is contained
in `(Finset.range (n + 1)).filter Nat.Prime`. -/
theorem primeFactors_subset_range_filter_prime {m n : ℕ}
    (hprime : ∀ p ∈ m.primeFactors, p ≤ n) :
    m.primeFactors ⊆ (Finset.range (n + 1)).filter Nat.Prime := by
  intro p hp
  rw [Finset.mem_filter, Finset.mem_range]
  exact ⟨Nat.lt_succ_of_le (hprime p hp), (Nat.mem_primeFactors.mp hp).1⟩

/-- If every prime factor of `m` is at most `n`, then `rad m` is bounded by the primorial
up to `n`. -/
theorem rad_le_primorial_of_primeFactors_le {m n : ℕ}
    (hprime : ∀ p ∈ m.primeFactors, p ≤ n) :
    rad m ≤ ∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p :=
  Finset.prod_le_prod_of_subset_of_one_le
    (primeFactors_subset_range_filter_prime hprime)
    (fun _ hp _ => (Finset.mem_filter.mp hp).2.one_le)

/-! ### 2. Weak `ABC` (Overholt 1993) and Standard `StrongABC` (Masser–Oesterlé) -/

/-- Weak form of the `abc` conjecture (Overholt 1993 / weak Szpiro–`abc`):
there exist real constants `C > 0` and `A > 0` such that for all positive integers
`a, b, c` with `a + b = c` and `Nat.Coprime a b`, `c ≤ C * rad(a * b * c)^A`. -/
def ABC : Prop :=
  ∃ (C A : ℝ), 0 < C ∧ 0 < A ∧
    ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ A

/-- Standard Masser–Oesterlé `abc` conjecture: for every `ε > 0`, there exists `C > 0`
such that `c ≤ C * rad(a * b * c)^{1 + ε}` for all coprime positive integer triples `a + b = c`. -/
def StrongABC : Prop :=
  ∀ ε : ℝ, 0 < ε →
    ∃ C : ℝ, 0 < C ∧
      ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
        (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ (1 + ε)

/-- The standard Masser–Oesterlé `abc` conjecture implies Overholt's weak `abc` conjecture
(specializing `ε = 1`, `A = 2`). -/
theorem strongABC_imp_ABC : StrongABC → ABC := by
  intro hStrong
  obtain ⟨C, hC, hbound⟩ := hStrong 1 zero_lt_one
  refine ⟨C, 2, hC, by norm_num, fun a b c ha hb habc hcop => ?_⟩
  have h1 : (1 : ℝ) + 1 = 2 := by norm_num
  simpa [h1] using hbound a b c ha hb habc hcop

/-- If `a + b = c` and `Nat.Coprime a b`, then `(a, c)` and `(b, c)` are also coprime. -/
theorem coprime_add_triple {a b c : ℕ} (habc : a + b = c) (hcop : Nat.Coprime a b) :
    Nat.Coprime a c ∧ Nat.Coprime b c := by
  subst habc
  constructor
  · rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    refine Nat.dvd_gcd (Nat.gcd_dvd_left a (a + b)) ?_
    have hdvd_a : Nat.gcd a (a + b) ∣ a := Nat.gcd_dvd_left a (a + b)
    have hdvd_ab : Nat.gcd a (a + b) ∣ a + b := Nat.gcd_dvd_right a (a + b)
    exact (Nat.dvd_add_right hdvd_a).mp hdvd_ab
  · rw [Nat.coprime_iff_gcd_eq_one]
    apply Nat.eq_one_of_dvd_one
    rw [← hcop.gcd_eq_one]
    refine Nat.dvd_gcd ?_ (Nat.gcd_dvd_left b (a + b))
    have hdvd_b : Nat.gcd b (a + b) ∣ b := Nat.gcd_dvd_left b (a + b)
    have hdvd_ab : Nat.gcd b (a + b) ∣ b + a := by
      simpa [Nat.add_comm] using Nat.gcd_dvd_right b (a + b)
    exact (Nat.dvd_add_right hdvd_b).mp hdvd_ab

/-- For `a + b = c`, `Nat.Coprime a b` is equivalent to full pairwise coprimality of `(a, b, c)`. -/
theorem coprime_iff_pairwise_coprime_of_add {a b c : ℕ} (habc : a + b = c) :
    Nat.Coprime a b ↔ Nat.Coprime a b ∧ Nat.Coprime a c ∧ Nat.Coprime b c :=
  ⟨fun h => ⟨h, coprime_add_triple habc h⟩, fun h => h.1⟩

/-! ### 3. Erdős's Elementary Primorial Bound (`primorial_le_four_pow`) -/

/-- If `S` is a finite set of primes each dividing `K`, then their product divides `K`. -/
theorem prod_primes_dvd_of_forall_dvd (S : Finset ℕ) (K : ℕ)
    (hS : ∀ p ∈ S, p.Prime ∧ p ∣ K) :
    (∏ p ∈ S, p) ∣ K := by
  induction S using Finset.induction_on with
  | empty => simp
  | @insert p S' hp_not_mem ih =>
    rw [Finset.prod_insert hp_not_mem]
    have hp : p.Prime ∧ p ∣ K := hS p (Finset.mem_insert_self p S')
    have hS' : ∀ q ∈ S', q.Prime ∧ q ∣ K :=
      fun q hq => hS q (Finset.mem_insert_of_mem hq)
    have hcop : Nat.Coprime p (∏ q ∈ S', q) := by
      refine Nat.Coprime.prod_right fun q hq => ?_
      have hne : p ≠ q := fun heq => hp_not_mem (heq ▸ hq)
      exact (Nat.coprime_primes hp.1 (hS' q hq).1).mpr hne
    exact hcop.mul_dvd_of_dvd_of_dvd hp.2 (ih hS')

/-- Central odd binomial coefficient bound: `Nat.choose (2 * m + 1) m ≤ 4 ^ m`. -/
theorem choose_two_mul_add_one_le_four_pow (m : ℕ) :
    Nat.choose (2 * m + 1) m ≤ 4 ^ m := by
  have hsub : ({m, m + 1} : Finset ℕ) ⊆ Finset.range (2 * m + 2) := by
    intro k hk
    simp only [Finset.mem_insert, Finset.mem_singleton] at hk
    rw [Finset.mem_range]
    omega
  have hsum_le :
      ∑ k ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) k ≤
        ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k :=
    Finset.sum_le_sum_of_subset hsub
  have hpair :
      ∑ k ∈ ({m, m + 1} : Finset ℕ), Nat.choose (2 * m + 1) k =
        Nat.choose (2 * m + 1) m + Nat.choose (2 * m + 1) (m + 1) := by
    rw [Finset.sum_pair (by omega)]
  have hsymm : Nat.choose (2 * m + 1) (m + 1) = Nat.choose (2 * m + 1) m := by
    have hadd : 2 * m + 1 = m + (m + 1) := by omega
    simpa [hadd] using (Nat.choose_symm_add (a := m) (b := m + 1)).symm
  have htot :
      ∑ k ∈ Finset.range (2 * m + 2), Nat.choose (2 * m + 1) k = 2 ^ (2 * m + 1) :=
    Nat.sum_range_choose (2 * m + 1)
  have hpow : 2 ^ (2 * m + 1) = 2 * 4 ^ m := by
    calc
      2 ^ (2 * m + 1) = 2 * 2 ^ (2 * m) := by ring
      _ = 2 * (2 ^ 2) ^ m := by rw [pow_mul]
      _ = 2 * 4 ^ m := by norm_num
  rw [hpair, hsymm, htot, hpow] at hsum_le
  omega

/-- Erdős's elementary primorial bound: the product of all primes `p ≤ n` is at most `4 ^ n`. -/
theorem primorial_le_four_pow (n : ℕ) :
    (∏ p ∈ (Finset.range (n + 1)).filter Nat.Prime, p) ≤ 4 ^ n := by
  -- `refine` rather than `induction … with | ind …`: the alternative's name differs between
  -- Mathlib revisions, and this file is also compiled by `abc-bridge/` (Mathlib `d13f23b`).
  refine Nat.strong_induction_on n ?_
  · intro n ih
    match n with
    | 0 => decide
    | 1 => decide
    | 2 => decide
    | n' + 3 =>
      set k := n' + 3
      rcases Nat.even_or_odd k with ⟨m, hm⟩ | ⟨m, hm⟩
      · -- Even case `k = m + m ≥ 4`: `k` is composite, so primorial reduces to `k - 1`.
        have hk_not_prime : ¬ Nat.Prime k := by
          intro hk_prime
          rcases hk_prime.eq_two_or_odd' with h2 | hodd
          · omega
          · rcases hodd with ⟨t, ht⟩
            omega
        have hfilter :
            (Finset.range (k + 1)).filter Nat.Prime =
              (Finset.range k).filter Nat.Prime := by
          ext p
          simp only [Finset.mem_filter, Finset.mem_range]
          constructor
          · rintro ⟨hp, hpr⟩
            refine ⟨?_, hpr⟩
            by_contra hge
            have hpk : p = k := by omega
            exact hk_not_prime (hpk ▸ hpr)
          · rintro ⟨hp, hpr⟩
            exact ⟨by omega, hpr⟩
        have hk_pred : Finset.range k = Finset.range ((n' + 2) + 1) := rfl
        rw [hfilter, hk_pred]
        calc
          (∏ p ∈ (Finset.range ((n' + 2) + 1)).filter Nat.Prime, p) ≤ 4 ^ (n' + 2) :=
            ih (n' + 2) (by omega)
          _ ≤ 4 ^ k := Nat.pow_le_pow_right (by norm_num) (by omega)
      · -- Odd case `k = 2 * m + 1` with `m ≥ 1`: split primes at `m + 1`.
        have _hm_pos : 1 ≤ m := by omega
        let S_low : Finset ℕ := (Finset.range (m + 2)).filter Nat.Prime
        let S_high : Finset ℕ := (Finset.Ico (m + 2) (2 * m + 2)).filter Nat.Prime
        have hdisj : Disjoint S_low S_high := by
          rw [Finset.disjoint_left]
          intro p hp_low hp_high
          have h1 : p < m + 2 := Finset.mem_range.mp (Finset.mem_filter.mp hp_low).1
          have h2 : m + 2 ≤ p := (Finset.mem_Ico.mp (Finset.mem_filter.mp hp_high).1).1
          omega
        have hunion :
            (Finset.range (2 * m + 2)).filter Nat.Prime = S_low ∪ S_high := by
          ext p
          simp only [S_low, S_high, Finset.mem_union, Finset.mem_filter, Finset.mem_range,
            Finset.mem_Ico]
          constructor
          · rintro ⟨hlt, hpr⟩
            by_cases hle : p < m + 2
            · exact Or.inl ⟨hle, hpr⟩
            · exact Or.inr ⟨⟨by omega, hlt⟩, hpr⟩
          · rintro (⟨hlt, hpr⟩ | ⟨⟨_, hlt⟩, hpr⟩)
            · exact ⟨by omega, hpr⟩
            · exact ⟨hlt, hpr⟩
        have hk_succ : k + 1 = 2 * m + 2 := by omega
        rw [hk_succ, hunion, Finset.prod_union hdisj]
        have hlow_le : (∏ p ∈ S_low, p) ≤ 4 ^ (m + 1) := by
          simpa [S_low] using ih (m + 1) (by omega)
        have hhigh_dvd : (∏ p ∈ S_high, p) ∣ Nat.choose (2 * m + 1) m := by
          refine prod_primes_dvd_of_forall_dvd S_high (Nat.choose (2 * m + 1) m) ?_
          intro p hp
          have hp_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp hp).1
          have hp_prime : Nat.Prime p := (Finset.mem_filter.mp hp).2
          refine ⟨hp_prime, ?_⟩
          have hdvd_top : p ∣ (2 * m + 1) ! :=
            (Nat.Prime.dvd_factorial hp_prime).mpr (by omega)
          have hnot_m : ¬ (p ∣ m !) := by
            rw [Nat.Prime.dvd_factorial hp_prime]
            omega
          have hnot_m1 : ¬ (p ∣ (m + 1) !) := by
            rw [Nat.Prime.dvd_factorial hp_prime]
            omega
          have hcop_m : Nat.Coprime p (m !) :=
            (hp_prime.coprime_iff_not_dvd).mpr hnot_m
          have hcop_m1 : Nat.Coprime p ((m + 1) !) :=
            (hp_prime.coprime_iff_not_dvd).mpr hnot_m1
          have hcop_prod : Nat.Coprime p (m ! * (m + 1) !) :=
            hcop_m.mul_right hcop_m1
          have hchoose_id :
              Nat.choose (2 * m + 1) m * (m ! * (m + 1) !) = (2 * m + 1) ! := by
            have h := Nat.choose_mul_factorial_mul_factorial (n := 2 * m + 1) (k := m) (by omega)
            have hsub : 2 * m + 1 - m = m + 1 := by omega
            rw [hsub, Nat.mul_assoc] at h
            exact h
          rw [← hchoose_id, Nat.mul_comm] at hdvd_top
          exact hcop_prod.dvd_of_dvd_mul_left hdvd_top
        have hchoose_pos : 0 < Nat.choose (2 * m + 1) m :=
          Nat.choose_pos (by omega)
        have hhigh_le : (∏ p ∈ S_high, p) ≤ 4 ^ m :=
          le_trans (Nat.le_of_dvd hchoose_pos hhigh_dvd)
            (choose_two_mul_add_one_le_four_pow m)
        calc
          (∏ p ∈ S_low, p) * (∏ p ∈ S_high, p) ≤ 4 ^ (m + 1) * 4 ^ m :=
            Nat.mul_le_mul hlow_le hhigh_le
          _ = 4 ^ (2 * m + 1) := by
            rw [← pow_add]
            congr 1
            omega
          _ = 4 ^ k := by rw [hm]

/-! ### 4. Overholt's Factored-Triple Reduction & Super-Exponential Factorial Domination -/

/-- For `n ≥ 4`, any solution `n! + 1 = x^2` has `x = 2 * u + 1` with `u ≥ 1` and
`4 * u * (u + 1) = n!`. -/
theorem brocard_odd_factorization {n x : ℕ} (hn : 4 ≤ n) (hx : n ! + 1 = x ^ 2) :
    ∃ u : ℕ, 1 ≤ u ∧ x = 2 * u + 1 ∧ 4 * u * (u + 1) = n ! := by
  have h4_dvd : 4 ∣ n ! :=
    dvd_trans (show 4 ∣ (4 !) by decide) (Nat.factorial_dvd_factorial hn)
  have hx_odd : x % 2 = 1 := by
    by_contra h_not_odd
    let q : ℕ := x / 2
    have hx_eq : x = 2 * q := by omega
    have hsq : x ^ 2 = 4 * q ^ 2 := by
      rw [hx_eq]
      ring
    have h4_sq : 4 ∣ x ^ 2 := ⟨q ^ 2, hsq⟩
    rw [← hx] at h4_sq
    have h4_one : 4 ∣ 1 := (Nat.dvd_add_right h4_dvd).mp h4_sq
    omega
  let u : ℕ := x / 2
  have hx_u : x = 2 * u + 1 := by omega
  have hfac : 4 * u * (u + 1) = n ! := by
    have hsq : (2 * u + 1) ^ 2 = 4 * u * (u + 1) + 1 := by ring
    rw [hx_u, hsq] at hx
    omega
  have hu1 : 1 ≤ u := by
    have h24 : 24 ≤ n ! := by
      calc
        24 = (4 !) := by decide
        _ ≤ n ! := Nat.factorial_le hn
    by_contra hu0
    have h0 : u = 0 := by omega
    rw [h0] at hfac
    omega
  exact ⟨u, hu1, hx_u, hfac⟩

/-- Under `4 * u * (u + 1) = n!` with `1 ≤ u`, the radical `rad (u * 1 * (u + 1))`
is at most `4 ^ n`. -/
theorem rad_brocard_triple_le_four_pow {n u : ℕ} (hfac : 4 * u * (u + 1) = n !) :
    rad (u * 1 * (u + 1)) ≤ 4 ^ n := by
  have hprime_le : ∀ p ∈ (u * 1 * (u + 1)).primeFactors, p ≤ n := by
    intro p hp
    rcases Nat.mem_primeFactors.mp hp with ⟨hp_prime, hp_dvd, _⟩
    rw [Nat.mul_one] at hp_dvd
    have hdvd_fac : p ∣ n ! := by
      refine dvd_trans hp_dvd ⟨4, ?_⟩
      linarith
    exact (Nat.Prime.dvd_factorial hp_prime).mp hdvd_fac
  exact le_trans (rad_le_primorial_of_primeFactors_le hprime_le) (primorial_le_four_pow n)

/-- Under the weak `abc` bound with constants `(C, A)` (`C > 0, A > 0`), any Brocard solution
`n! + 1 = x^2` with `n ≥ 4` satisfies `(n! : ℝ) ≤ 4 * C^2 * ((16 : ℝ)^A)^n`. -/
theorem overholt_factorial_upper_bound {C A : ℝ} (hC : 0 < C) (hA : 0 < A)
    (hABC : ∀ a b c : ℕ, 1 ≤ a → 1 ≤ b → a + b = c → Nat.Coprime a b →
      (c : ℝ) ≤ C * (rad (a * b * c) : ℝ) ^ A)
    {n x : ℕ} (hn : 4 ≤ n) (hx : n ! + 1 = x ^ 2) :
    (n ! : ℝ) ≤ 4 * C ^ 2 * ((16 : ℝ) ^ A) ^ n := by
  obtain ⟨u, hu1, _, hfac⟩ := brocard_odd_factorization hn hx
  have habc_u : ((u + 1 : ℕ) : ℝ) ≤ C * (rad (u * 1 * (u + 1)) : ℝ) ^ A :=
    hABC u 1 (u + 1) hu1 (le_refl 1) rfl (Nat.coprime_one_right u)
  have hrad_le : (rad (u * 1 * (u + 1)) : ℝ) ≤ ((4 ^ n : ℕ) : ℝ) := by
    exact_mod_cast rad_brocard_triple_le_four_pow hfac
  have hrpow_le : (rad (u * 1 * (u + 1)) : ℝ) ^ A ≤ ((4 ^ n : ℕ) : ℝ) ^ A :=
    Real.rpow_le_rpow (Nat.cast_nonneg _) hrad_le (le_of_lt hA)
  have hfour_pow : ((4 ^ n : ℕ) : ℝ) ^ A = ((4 : ℝ) ^ A) ^ n := by
    push_cast
    rw [← Real.rpow_natCast (4 : ℝ) n,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast]
  have hu1_le : ((u + 1 : ℕ) : ℝ) ≤ C * ((4 : ℝ) ^ A) ^ n := by
    calc
      ((u + 1 : ℕ) : ℝ) ≤ C * (rad (u * 1 * (u + 1)) : ℝ) ^ A := habc_u
      _ ≤ C * ((4 ^ n : ℕ) : ℝ) ^ A := mul_le_mul_of_nonneg_left hrpow_le (le_of_lt hC)
      _ = C * ((4 : ℝ) ^ A) ^ n := by rw [hfour_pow]
  have hfac_real : (n ! : ℝ) = 4 * (u : ℝ) * ((u + 1 : ℕ) : ℝ) := by
    exact_mod_cast hfac.symm
  have hu_le_u1 : (u : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := by
    push_cast
    linarith
  have hu1_nonneg : (0 : ℝ) ≤ ((u + 1 : ℕ) : ℝ) := Nat.cast_nonneg _
  have hfac_le_sq : (n ! : ℝ) ≤ 4 * ((u + 1 : ℕ) : ℝ) ^ 2 := by
    rw [hfac_real]
    nlinarith
  have hsq_le : ((u + 1 : ℕ) : ℝ) ^ 2 ≤ (C * ((4 : ℝ) ^ A) ^ n) ^ 2 :=
    pow_le_pow_left₀ hu1_nonneg hu1_le 2
  have h16 : (((4 : ℝ) ^ A) ^ 2) = (16 : ℝ) ^ A := by
    rw [← Real.rpow_natCast ((4 : ℝ) ^ A) 2,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), mul_comm,
      Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 4), Real.rpow_natCast]
    norm_num
  calc
    (n ! : ℝ) ≤ 4 * ((u + 1 : ℕ) : ℝ) ^ 2 := hfac_le_sq
    _ ≤ 4 * (C * ((4 : ℝ) ^ A) ^ n) ^ 2 := by linarith
    _ = 4 * C ^ 2 * (((4 : ℝ) ^ A) ^ 2) ^ n := by ring
    _ = 4 * C ^ 2 * ((16 : ℝ) ^ A) ^ n := by rw [h16]

/-- Elementary factorial lower bound `(M + k)! ≥ M! * M^k`. -/
theorem factorial_mul_pow_le_factorial_add (M k : ℕ) :
    M ! * M ^ k ≤ (M + k) ! := by
  induction k with
  | zero => simp
  | succ k ih =>
    rw [← Nat.add_assoc, Nat.factorial_succ, pow_succ]
    calc
      M ! * (M ^ k * M) = M * (M ! * M ^ k) := by ring
      _ ≤ (M + k + 1) * (M + k) ! := Nat.mul_le_mul (by omega) ih

/-- Super-exponential domination of `n!` over any exponential `K * B^n` (`K > 0`, `B ≥ 1`). -/
theorem exp_lt_factorial_eventually (K B : ℝ) (hK : 0 < K) (hB : 1 ≤ B) :
    ∃ N_max : ℕ, ∀ n : ℕ, N_max ≤ n → K * B ^ n < (n ! : ℝ) := by
  have hB_pos : 0 < B := lt_of_lt_of_le zero_lt_one hB
  let M : ℕ := Nat.ceil B + 1
  have hBM : B + 1 ≤ (M : ℝ) := by
    dsimp [M]
    push_cast
    linarith [Nat.le_ceil B]
  let k₀ : ℕ := Nat.ceil (B * (K * B ^ M)) + 1
  refine ⟨M + k₀, fun n hn => ?_⟩
  let k : ℕ := n - M
  have hnk : n = M + k := by omega
  have hk_ge : k₀ ≤ k := by omega
  have hk_gt : B * (K * B ^ M) < (k : ℝ) := by
    have hk₀_le : (k₀ : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk_ge
    have hceil : B * (K * B ^ M) ≤ (Nat.ceil (B * (K * B ^ M)) : ℝ) := Nat.le_ceil _
    have hk₀_eq : (k₀ : ℝ) = (Nat.ceil (B * (K * B ^ M)) : ℝ) + 1 := by
      dsimp [k₀]
      push_cast
      rfl
    linarith
  have hdiv_gt : K * B ^ M < (k : ℝ) * (1 / B) := by
    have h1 : K * B ^ M = (B * (K * B ^ M)) * (1 / B) := by
      field_simp [ne_of_gt hB_pos]
    rw [h1]
    exact mul_lt_mul_of_pos_right hk_gt (one_div_pos.mpr hB_pos)
  have hbernoulli : 1 + (k : ℝ) * (1 / B) ≤ (1 + 1 / B) ^ k := by
    have h_ge : (-2 : ℝ) ≤ 1 / B := by
      have : (0 : ℝ) ≤ 1 / B := le_of_lt (one_div_pos.mpr hB_pos)
      linarith
    exact one_add_mul_le_pow h_ge k
  have hratio_ge : 1 + 1 / B ≤ (M : ℝ) / B := by
    rw [le_div_iff₀ hB_pos]
    have h1 : (1 + 1 / B) * B = B + 1 := by
      field_simp [ne_of_gt hB_pos]
    linarith
  have hpow_ratio : (1 + 1 / B) ^ k ≤ ((M : ℝ) / B) ^ k := by
    have hnonneg : 0 ≤ 1 + 1 / B := by positivity
    exact pow_le_pow_left₀ hnonneg hratio_ge k
  have hlt_ratio : K * B ^ M < (M : ℝ) ^ k / B ^ k := by
    rw [← div_pow]
    calc
      K * B ^ M < 1 + (k : ℝ) * (1 / B) := by linarith
      _ ≤ (1 + 1 / B) ^ k := hbernoulli
      _ ≤ ((M : ℝ) / B) ^ k := hpow_ratio
  have hBk_pos : 0 < B ^ k := pow_pos hB_pos k
  have hlt_Mk : K * B ^ (M + k) < (M : ℝ) ^ k := by
    have hmul : (K * B ^ M) * B ^ k < ((M : ℝ) ^ k / B ^ k) * B ^ k :=
      mul_lt_mul_of_pos_right hlt_ratio hBk_pos
    have hleft : (K * B ^ M) * B ^ k = K * B ^ (M + k) := by
      rw [pow_add]
      ring
    have hright : ((M : ℝ) ^ k / B ^ k) * B ^ k = (M : ℝ) ^ k :=
      div_mul_cancel₀ _ (ne_of_gt hBk_pos)
    linarith
  have hMfact_ge_one : (1 : ℝ) ≤ (M ! : ℝ) := by
    exact_mod_cast Nat.factorial_pos M
  have hMk_nonneg : (0 : ℝ) ≤ (M : ℝ) ^ k := by positivity
  have hMk_le_prod : (M : ℝ) ^ k ≤ (M ! : ℝ) * (M : ℝ) ^ k := by
    nlinarith
  have hprod_le_fac : (M ! : ℝ) * (M : ℝ) ^ k ≤ ((M + k) ! : ℝ) := by
    exact_mod_cast factorial_mul_pow_le_factorial_add M k
  rw [hnk]
  linarith

/-! ### 5. Main Finiteness Theorems (Overholt 1993) -/

/-- **Overholt (1993)**: Under the weak form of the `abc` conjecture (`ABC`),
Brocard's equation `n! + 1 = x^2` has only finitely many solutions. -/
theorem overholt_abc_brocard_finite :
    ABC → Set.Finite {n | ∃ x, n ! + 1 = x ^ 2} := by
  intro hABC
  obtain ⟨C, A, hC, hA, hbound⟩ := hABC
  let K : ℝ := 4 * C ^ 2
  let B : ℝ := (16 : ℝ) ^ A
  have hK : 0 < K := by positivity
  have hB : 1 ≤ B := by
    have h1 : (1 : ℝ) = (1 : ℝ) ^ A := (Real.one_rpow A).symm
    rw [h1]
    exact Real.rpow_le_rpow zero_le_one (by norm_num : (1 : ℝ) ≤ 16) (le_of_lt hA)
  obtain ⟨N₀, hN₀⟩ := exp_lt_factorial_eventually K B hK hB
  let N_max : ℕ := max 3 N₀
  refine (Set.finite_le_nat N_max).subset ?_
  intro n ⟨x, hx⟩
  change n ≤ N_max
  by_contra hgt
  have hn4 : 4 ≤ n := by omega
  have hnN₀ : N₀ ≤ n := by omega
  have hupper : (n ! : ℝ) ≤ K * B ^ n :=
    overholt_factorial_upper_bound hC hA hbound hn4 hx
  have hlower : K * B ^ n < (n ! : ℝ) := hN₀ n hnN₀
  linarith

/-- Corollary under the standard Masser–Oesterlé `abc` conjecture (`StrongABC`). -/
theorem strong_abc_brocard_finite :
    StrongABC → Set.Finite {n | ∃ x, n ! + 1 = x ^ 2} :=
  fun hStrong => overholt_abc_brocard_finite (strongABC_imp_ABC hStrong)

/-- Integer-solution variant `{n : ℕ | ∃ x : ℤ, (n! : ℤ) + 1 = x^2}`. -/
theorem overholt_abc_brocard_finite_int :
    ABC → Set.Finite {n : ℕ | ∃ x : ℤ, (n ! : ℤ) + 1 = x ^ 2} := by
  intro hABC
  refine (overholt_abc_brocard_finite hABC).subset ?_
  intro n ⟨x, hx⟩
  refine ⟨x.natAbs, ?_⟩
  have hsq : ((x.natAbs ^ 2 : ℕ) : ℤ) = x ^ 2 := by
    rw [Nat.cast_pow, Int.natAbs_sq]
  have heq_int : ((n ! + 1 : ℕ) : ℤ) = ((x.natAbs ^ 2 : ℕ) : ℤ) := by
    rw [hsq]
    simpa using hx
  exact_mod_cast heq_int

end PadeLean

end
