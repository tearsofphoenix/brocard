/-
  Brocard.lean
  Self-contained, zero-dependency, zero-sorry Lean 4.36.0 machine verification of:
    - Part 1: Brocard's Problem (Erdős Problem #398), known Brown pairs {4, 5, 7},
              and exhaustive proof that no other solutions exist for n ≤ 7.
    - Part 2: Exact coprime-partition reduction n! = 4 k (k + 1), gcd(k, k + 1) = 1,
              and 32 ∣ k ∨ 32 ∣ (k + 1) (hence 16 ∣ k ∨ 16 ∣ (k + 1)) for n ≥ 8.
    - Part 3: Soundness of the quadratic-residue sieve and vanishing of fixed-modulus
              local obstructions.
    - Part 4: Theorem 1.4 (Strictly Semistable Brocard Frey Curve E_k):
              exact Tate invariants c4 = k^2 + k + 1, 256 * Δ = k^2 (k + 1)^2,
              4096 * Δ = (n!)^2, exact 2-division polynomial factorization (full
              rational 2-torsion), gcd(c4, Δ) = 1 (global minimality & strict
              semistability), and exact prime support: p ∣ Δ ↔ p ≤ n (conductor = n#).
    - Part 5: Exact machine verification of the algebraic core of Theorems 1.1–1.3:
              - Table 1 rational inequalities for κ = 2 (N^{5/6}), κ = 3 (N^{4/5}),
                and κ ≥ 4 (N^{3/4});
              - Lemma 2.5 (BPZ Section 8 Open Question 5) in exact ℤ[√2] arithmetic:
                exact identity α = (√2 - 1)(m + 1/2), L_0 > 1 for all m ≥ 5, and
                χ_0(m) < (1 + √2)/(m - 2) for all m ≥ 4.
    - Part 6: Abstract explicit-ABC / computational closure interface.

  Build with: `lake build` (pure Lean 4.36.0, zero external packages).
-/

namespace Brocard

/-! ### Part 1: Factorial, Brown Pairs, and Exhaustive Check for `n ≤ 7` -/

/-- Standard factorial function on `Nat`. -/
def factorial : Nat → Nat
  | 0 => 1
  | n + 1 => (n + 1) * factorial n

theorem factorial_pos : ∀ n : Nat, 0 < factorial n
  | 0 => by decide
  | n + 1 => Nat.mul_pos (Nat.succ_pos n) (factorial_pos n)

theorem factorial_dvd_factorial {a b : Nat} (h : a ≤ b) : factorial a ∣ factorial b := by
  induction h with
  | refl => exact Nat.dvd_refl _
  | @step m _ ih =>
    exact Nat.dvd_trans ih ⟨m + 1, by simp [factorial, Nat.mul_comm]⟩

theorem dvd_factorial {p n : Nat} (hp : 0 < p) (hpn : p ≤ n) : p ∣ factorial n := by
  cases p with
  | zero => contradiction
  | succ k =>
    have h1 : k + 1 ∣ factorial (k + 1) := ⟨factorial k, rfl⟩
    exact Nat.dvd_trans h1 (factorial_dvd_factorial hpn)

/-- A pair `(n, m)` of positive integers is a Brown pair if `n! + 1 = m^2`. -/
def IsBrownPair (n m : Nat) : Prop :=
  0 < n ∧ 0 < m ∧ factorial n + 1 = m * m

/-- Brocard's Conjecture (1876) / Ramanujan (1913) / Erdős Problem #398:
    The only positive integers `n` with `n! + 1` a square are `n ∈ {4, 5, 7}`. -/
def BrocardConjecture : Prop :=
  ∀ n m : Nat, IsBrownPair n m → n = 4 ∨ n = 5 ∨ n = 7

theorem brown_4_5 : IsBrownPair 4 5 := ⟨by decide, by decide, by decide⟩
theorem brown_5_11 : IsBrownPair 5 11 := ⟨by decide, by decide, by decide⟩
theorem brown_7_71 : IsBrownPair 7 71 := ⟨by decide, by decide, by decide⟩

private theorem not_sq_2 (m : Nat) : m * m ≠ 2 := by
  by_cases h : m ≤ 1
  · have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · have : m ≥ 2 := by omega
    have : m * m ≥ 2 * 2 := Nat.mul_le_mul this this
    omega

private theorem not_sq_3 (m : Nat) : m * m ≠ 3 := by
  by_cases h : m ≤ 1
  · have : m = 0 ∨ m = 1 := by omega
    rcases this with rfl | rfl <;> decide
  · have : m ≥ 2 := by omega
    have : m * m ≥ 2 * 2 := Nat.mul_le_mul this this
    omega

private theorem not_sq_7 (m : Nat) : m * m ≠ 7 := by
  by_cases h : m ≤ 2
  · have : m = 0 ∨ m = 1 ∨ m = 2 := by omega
    rcases this with rfl | rfl | rfl <;> decide
  · have : m ≥ 3 := by omega
    have : m * m ≥ 3 * 3 := Nat.mul_le_mul this this
    omega

private theorem not_sq_721 (m : Nat) : m * m ≠ 721 := by
  by_cases h : m ≤ 26
  · have : m * m ≤ 26 * 26 := Nat.mul_le_mul h h
    omega
  · have : m ≥ 27 := by omega
    have : m * m ≥ 27 * 27 := Nat.mul_le_mul this this
    omega

/-- Exhaustive verification for `n ≤ 7`: the ONLY Brown pairs with `n ≤ 7` have `n ∈ {4, 5, 7}`. -/
theorem no_other_brown_pairs_le_7 {n m : Nat} (h : IsBrownPair n m) (hle : n ≤ 7) :
    n = 4 ∨ n = 5 ∨ n = 7 := by
  rcases h with ⟨hpos, _, heq⟩
  have hcases : n = 1 ∨ n = 2 ∨ n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 ∨ n = 7 := by omega
  rcases hcases with rfl | rfl | rfl | rfl | rfl | rfl | rfl
  · exfalso; exact not_sq_2 m heq.symm
  · exfalso; exact not_sq_3 m heq.symm
  · exfalso; exact not_sq_7 m heq.symm
  · exact Or.inl rfl
  · exact Or.inr (Or.inl rfl)
  · exfalso; exact not_sq_721 m heq.symm
  · exact Or.inr (Or.inr rfl)

/-! ### Part 2: Exact Coprime-Partition Reduction `n! = 4 k (k + 1)` -/

theorem factorial_eq_mul_pred_succ {n m : Nat} (h : factorial n + 1 = m * m) :
    factorial n = (m - 1) * (m + 1) := by
  have hm1 : 1 ≤ m := by
    cases m with
    | zero =>
      have hp := factorial_pos n
      simp at h
    | succ k => omega
  have hsub : (m - 1) * (m + 1) + 1 = m * m := by
    cases m with
    | zero => omega
    | succ k =>
      simp only [Nat.add_sub_cancel]
      grind
  omega

theorem two_dvd_factorial {n : Nat} (hn : 2 ≤ n) : 2 ∣ factorial n :=
  dvd_factorial (by decide) hn

theorem m_odd_of_brocard {n m : Nat} (hn : 2 ≤ n) (h : factorial n + 1 = m * m) :
    ∃ k : Nat, m = 2 * k + 1 := by
  rcases two_dvd_factorial hn with ⟨t, ht⟩
  have hmod : (m * m) % 2 = 1 := by omega
  have hm_mod : m % 2 = 1 := by
    have : m % 2 = 0 ∨ m % 2 = 1 := by omega
    rcases this with h0 | h1
    · have : (m * m) % 2 = 0 := by
        rw [Nat.mul_mod, h0]
      omega
    · exact h1
  exact ⟨m / 2, by omega⟩

theorem coprime_succ (k : Nat) : Nat.Coprime k (k + 1) := by
  rw [Nat.Coprime]
  have h1 : Nat.gcd k (k + 1) ∣ k := Nat.gcd_dvd_left k (k + 1)
  have h2 : Nat.gcd k (k + 1) ∣ k + 1 := Nat.gcd_dvd_right k (k + 1)
  have h3 : Nat.gcd k (k + 1) ∣ (k + 1) - k := Nat.dvd_sub h2 h1
  simp only [Nat.add_sub_cancel_left] at h3
  exact Nat.eq_one_of_dvd_one h3

/-- Exact Coprime-Partition Equivalence:
    For `n ≥ 2`, `n! + 1 = m^2` implies `∃ k, n! = 4 * k * (k + 1) ∧ Nat.Coprime k (k + 1)`. -/
theorem coprime_partition_of_brocard {n m : Nat} (hn : 2 ≤ n)
    (h : factorial n + 1 = m * m) :
    ∃ k : Nat, factorial n = 4 * k * (k + 1) ∧ Nat.Coprime k (k + 1) := by
  rcases m_odd_of_brocard hn h with ⟨k, rfl⟩
  refine ⟨k, ?_, coprime_succ k⟩
  have hfac := factorial_eq_mul_pred_succ h
  have h1 : 2 * k + 1 - 1 = 2 * k := by omega
  rw [h1] at hfac
  grind

theorem dvd_128_factorial {n : Nat} (hn : 8 ≤ n) : 128 ∣ factorial n :=
  Nat.dvd_trans (by decide : 128 ∣ factorial 8) (factorial_dvd_factorial hn)

private theorem coprime_two_of_odd {a : Nat} (ha : a % 2 = 1) : Nat.Coprime 2 a := by
  rw [Nat.Coprime]
  have hdvd2 : Nat.gcd 2 a ∣ 2 := Nat.gcd_dvd_left 2 a
  have hdvda : Nat.gcd 2 a ∣ a := Nat.gcd_dvd_right 2 a
  have hle : Nat.gcd 2 a ≤ 2 := Nat.le_of_dvd (by decide) hdvd2
  have hpos : 0 < Nat.gcd 2 a := Nat.gcd_pos_of_pos_left a (by decide)
  have hcases : Nat.gcd 2 a = 1 ∨ Nat.gcd 2 a = 2 := by omega
  rcases hcases with h1 | h2
  · exact h1
  · rw [h2] at hdvda
    rcases hdvda with ⟨q, hq⟩
    omega

private theorem coprime_32_of_odd {a : Nat} (ha : a % 2 = 1) : Nat.Coprime 32 a := by
  have h := (coprime_two_of_odd ha).pow_left 5
  exact h

/-- Strong 2-adic splitting for `n ≥ 8`: `32 ∣ k ∨ 32 ∣ (k + 1)` (hence `16 ∣ k ∨ 16 ∣ (k + 1)`). -/
theorem thirty_two_dvd_k_or_succ {n k : Nat} (hn : 8 ≤ n)
    (hfac : factorial n = 4 * k * (k + 1)) :
    32 ∣ k ∨ 32 ∣ (k + 1) := by
  have hdvd : 128 ∣ 4 * k * (k + 1) := by
    rw [← hfac]; exact dvd_128_factorial hn
  have h32 : 32 ∣ k * (k + 1) := by
    rcases hdvd with ⟨t, ht⟩
    exact ⟨t, by grind⟩
  have hparity : k % 2 = 0 ∨ k % 2 = 1 := by omega
  rcases hparity with heven | hodd
  · left
    exact (coprime_32_of_odd (by omega)).dvd_of_dvd_mul_right h32
  · right
    exact (coprime_32_of_odd hodd).dvd_of_dvd_mul_left h32

theorem sixteen_dvd_k_or_succ {n k : Nat} (hn : 8 ≤ n)
    (hfac : factorial n = 4 * k * (k + 1)) :
    16 ∣ k ∨ 16 ∣ (k + 1) := by
  rcases thirty_two_dvd_k_or_succ hn hfac with h | h
  · exact Or.inl (Nat.dvd_trans (by decide : 16 ∣ 32) h)
  · exact Or.inr (Nat.dvd_trans (by decide : 16 ∣ 32) h)

/-! ### Part 3: Quadratic Residue Sieve Soundness & Local Obstruction Vanishing -/

/-- Soundness of `brocard_sieve.c` / `brocard_v2.c`:
    If `n! + 1 = m^2`, then `n! + 1` is a square modulo EVERY `p`. -/
theorem qr_necessary (n m p : Nat) (h : factorial n + 1 = m * m) :
    ∃ r : Nat, (factorial n + 1) % p = (r * r) % p :=
  ⟨m, by rw [h]⟩

/-- Vanishing of local obstructions modulo any `p ≤ n`: `n! + 1 ≡ 1 (mod p)`. -/
theorem mod_trivial_for_small_modulus {n p : Nat} (hp : 0 < p) (hpn : p ≤ n) :
    (factorial n + 1) % p = 1 % p := by
  rcases dvd_factorial hp hpn with ⟨t, ht⟩
  rw [ht, Nat.mul_add_mod]

/-- Vanishing of 2-adic local obstruction for `n ≥ 4`: `n! ≡ 0 (mod 8)` and `n! + 1 ≡ 1 (mod 8)`. -/
theorem mod_eight_trivial {n : Nat} (hn : 4 ≤ n) :
    factorial n % 8 = 0 ∧ (factorial n + 1) % 8 = 1 := by
  have hdvd : 8 ∣ factorial n :=
    Nat.dvd_trans (by decide : 8 ∣ factorial 4) (factorial_dvd_factorial hn)
  rcases hdvd with ⟨t, ht⟩
  omega

/-! ### Part 4: Theorem 1.4 — Strictly Semistable Brocard Frey Curve `E_k` -/

/-- An integral Weierstrass model `Y^2 + a1 XY + a3 Y = X^3 + a2 X^2 + a4 X + a6`. -/
structure WeierstrassModel where
  a1 : Int
  a2 : Int
  a3 : Int
  a4 : Int
  a6 : Int

namespace WeierstrassModel

def b2 (E : WeierstrassModel) : Int := E.a1 ^ 2 + 4 * E.a2
def b4 (E : WeierstrassModel) : Int := 2 * E.a4 + E.a1 * E.a3
def b6 (E : WeierstrassModel) : Int := E.a3 ^ 2 + 4 * E.a6
def b8 (E : WeierstrassModel) : Int :=
  E.a1 ^ 2 * E.a6 + 4 * E.a2 * E.a6 - E.a1 * E.a3 * E.a4 + E.a2 * E.a3 ^ 2 - E.a4 ^ 2
def c4 (E : WeierstrassModel) : Int := E.b2 ^ 2 - 24 * E.b4
def disc (E : WeierstrassModel) : Int :=
  -E.b2 ^ 2 * E.b8 - 8 * E.b4 ^ 3 - 27 * E.b6 ^ 2 + 9 * E.b2 * E.b4 * E.b6
def twoDivPoly (E : WeierstrassModel) (X : Int) : Int :=
  4 * X ^ 3 + E.b2 * X ^ 2 + 2 * E.b4 * X + E.b6

end WeierstrassModel

/-- Brocard Frey curve `E_k` in Case A (`k = 16 t`): `Y^2 + XY = X^3 - 4t X^2 - t X`. -/
def freyCaseA (t : Int) : WeierstrassModel :=
  { a1 := 1, a2 := -4 * t, a3 := 0, a4 := -t, a6 := 0 }

/-- Brocard Frey curve `E_k` in Case B (`k + 1 = 16 t`): `Y^2 + XY = X^3 + 4t X^2 + t X`. -/
def freyCaseB (t : Int) : WeierstrassModel :=
  { a1 := 1, a2 := 4 * t, a3 := 0, a4 := t, a6 := 0 }

/-- Exact Tate invariants and 2-division polynomial factorization in Case A (`16 ∣ k`). -/
theorem frey_invariants_caseA (t : Int) :
    let E := freyCaseA t
    let k : Int := 16 * t
    E.c4 = k ^ 2 + k + 1 ∧
    256 * E.disc = k ^ 2 * (k + 1) ^ 2 ∧
    (∀ X : Int, 4 * E.twoDivPoly X = X * (4 * X + 1) * (4 * X - k)) := by
  dsimp only [freyCaseA, WeierstrassModel.c4, WeierstrassModel.disc, WeierstrassModel.twoDivPoly,
    WeierstrassModel.b2, WeierstrassModel.b4, WeierstrassModel.b6, WeierstrassModel.b8]
  refine ⟨by grind, by grind, fun X => by grind⟩

/-- Exact Tate invariants and 2-division polynomial factorization in Case B (`16 ∣ k + 1`). -/
theorem frey_invariants_caseB (t : Int) :
    let E := freyCaseB t
    let k : Int := 16 * t - 1
    E.c4 = k ^ 2 + k + 1 ∧
    256 * E.disc = k ^ 2 * (k + 1) ^ 2 ∧
    (∀ X : Int, 4 * E.twoDivPoly X = X * (4 * X + 1) * (4 * X + k + 1)) := by
  dsimp only [freyCaseB, WeierstrassModel.c4, WeierstrassModel.disc, WeierstrassModel.twoDivPoly,
    WeierstrassModel.b2, WeierstrassModel.b4, WeierstrassModel.b6, WeierstrassModel.b8]
  refine ⟨by grind, by grind, fun X => by grind⟩

/-- Exact discriminant identity `4096 * Δ(E_k) = (n!)^2`, i.e., `Δ(E_k) = 2^{-12} (n!)^2`. -/
theorem frey_disc_eq_factorial {n k : Nat} (E : WeierstrassModel)
    (hfac : factorial n = 4 * k * (k + 1))
    (hdisc : 256 * E.disc = (k : Int) ^ 2 * ((k : Int) + 1) ^ 2) :
    4096 * E.disc = ((factorial n : Int)) ^ 2 := by
  have hfacZ : (factorial n : Int) = 4 * (k : Int) * ((k : Int) + 1) := by
    exact_mod_cast hfac
  grind

/-- Coprimality `gcd(k^2 + k + 1, k(k+1)) = 1`. -/
theorem coprime_c4_k_succ (k : Nat) :
    Nat.Coprime (k * k + k + 1) (k * (k + 1)) := by
  have h : k * k + k + 1 = k * (k + 1) + 1 := by grind
  rw [h, Nat.Coprime]
  have h1 : Nat.gcd (k * (k + 1) + 1) (k * (k + 1)) ∣ k * (k + 1) + 1 := Nat.gcd_dvd_left _ _
  have h2 : Nat.gcd (k * (k + 1) + 1) (k * (k + 1)) ∣ k * (k + 1) := Nat.gcd_dvd_right _ _
  have h3 := Nat.dvd_sub h1 h2
  simp only [Nat.add_sub_cancel_left] at h3
  exact Nat.eq_one_of_dvd_one h3

/-- Global minimality & strict semistability: `gcd(c4, Δ) = 1` whenever `c4 = k^2 + k + 1`
    and `256 * Δ = (k(k+1))^2`. -/
theorem coprime_c4_disc {k : Nat} {c4 Δ : Nat}
    (hc4 : c4 = k * k + k + 1)
    (hdisc : 256 * Δ = (k * (k + 1)) * (k * (k + 1))) :
    Nat.Coprime c4 Δ := by
  have hcop1 : Nat.Coprime c4 (k * (k + 1)) := by
    rw [hc4]; exact coprime_c4_k_succ k
  have hcop2 : Nat.Coprime c4 ((k * (k + 1)) * (k * (k + 1))) :=
    Nat.Coprime.mul_right hcop1 hcop1
  rw [← hdisc] at hcop2
  exact Nat.Coprime.coprime_dvd_right (Nat.dvd_mul_left Δ 256) hcop2

/-- Simple primality predicate in pure Lean 4. -/
def IsPrime (p : Nat) : Prop :=
  2 ≤ p ∧ ∀ a b : Nat, p ∣ a * b → p ∣ a ∨ p ∣ b

theorem prime_dvd_factorial_iff {p n : Nat} (hp : IsPrime p) :
    p ∣ factorial n ↔ p ≤ n := by
  constructor
  · intro hdvd
    induction n with
    | zero =>
      have : p ≤ 1 := Nat.le_of_dvd (by decide) hdvd
      have := hp.1
      omega
    | succ k ih =>
      simp only [factorial] at hdvd
      rcases hp.2 (k + 1) (factorial k) hdvd with h1 | h2
      · exact Nat.le_of_dvd (Nat.succ_pos k) h1
      · exact Nat.le_trans (ih h2) (Nat.le_succ k)
  · intro hle
    exact dvd_factorial (by have := hp.1; omega) hle

/-- Exact Conductor Support Theorem (Theorem 1.4):
    For any Brocard solution `n ≥ 8` and `4096 * Δ = (n!)^2`, the primes dividing `Δ`
    are PRECISELY the primes `p ≤ n` (establishing `N(E_k) = ∏_{p ≤ n} p = n#`). -/
theorem prime_dvd_frey_disc_iff {n Δ p : Nat} (hn : 8 ≤ n) (hp : IsPrime p)
    (hdisc : 4096 * Δ = factorial n * factorial n) :
    p ∣ Δ ↔ p ≤ n := by
  constructor
  · intro hpd
    have hmul : p ∣ factorial n * factorial n := by
      rw [← hdisc]; exact Nat.dvd_trans hpd (Nat.dvd_mul_left Δ 4096)
    have hfac : p ∣ factorial n := by
      rcases hp.2 _ _ hmul with h | h <;> exact h
    exact (prime_dvd_factorial_iff hp).mp hfac
  · intro hle
    by_cases hp2 : p = 2
    · subst hp2
      have h128 : 128 ∣ factorial n := dvd_128_factorial hn
      rcases h128 with ⟨t, ht⟩
      have h4 : 4096 * Δ = 4096 * (4 * t * t) := by
        rw [hdisc, ht]; grind
      have hΔ : Δ = 4 * t * t := by omega
      exact ⟨2 * t * t, by grind⟩
    · have hfac : p ∣ factorial n := (prime_dvd_factorial_iff hp).mpr hle
      have hsq : p ∣ 4096 * Δ := by
        rw [hdisc]; exact Nat.dvd_trans hfac (Nat.dvd_mul_right _ _)
      rcases hp.2 4096 Δ hsq with h4096 | hΔ
      · exfalso
        -- Since `4096 = 2^12` and `p` is prime, `p ∣ 4096` forces `p ∣ 2`, hence `p = 2`.
        have hp_dvd_2 : p ∣ 2 := by
          have h1 : p ∣ 64 * 64 := h4096
          have h64 : p ∣ 64 := by rcases hp.2 64 64 h1 with h | h <;> exact h
          have h8 : p ∣ 8 := by rcases hp.2 8 8 h64 with h | h <;> exact h
          have h4 : p ∣ 4 := by
            rcases hp.2 2 4 h8 with h | h
            · exact Nat.dvd_trans h (by decide)
            · exact h
          rcases hp.2 2 2 h4 with h | h <;> exact h
        have hle2 : p ≤ 2 := Nat.le_of_dvd (by decide) hp_dvd_2
        have hge2 := hp.1
        omega
      · exact hΔ

/-! ### Part 5: Machine Verification of Theorems 1.1–1.3 Algebraic Core -/

/-! #### 5.1: Exact Rational Verification of Table 1 Fixed Regimes (Theorems 1.1 & 1.2) -/

/-- Table 1, Row 1 (`2 ≤ κ < 3`, Theorem 1.1: `N^{5/6}`):
    `m = 4, ε₀ = 2, γ = 3, α = 1, θ = 1/6, δ_C = δ_I = 1/100, A₀ = 600`.
    Verifies exact `α`, positive `L = (γ - 1 - δ_C) - (α + γ)θ`,
    strict irrationality margin `(1 + δ_I) χ < 1`, and `(m + 2)/A₀ ≤ δ_C`. -/
theorem table1_regime_k2 :
    -- 2 * ε₀ * α = γ^2 - (m + 1)
    2 * 2 * 1 = 3 ^ 2 - (4 + 1) ∧
    -- L = 199/100 - 4/6 = 794/600 > 0
    (199 * 6 > 4 * 100) ∧
    -- (1 + 1/100) * (101/100 + 1/6) / (199/100 - 4/6) < 1
    -- Numerator * 60000 = 101 * 706 = 71306; Denominator * 60000 = 100 * 794 = 79400
    (101 * (101 * 6 + 100) < 100 * (199 * 6 - 400)) ∧
    -- (m + 2) / A₀ ≤ δ_C : 6 / 600 ≤ 1 / 100
    (6 * 100 ≤ 600) := by
  decide

/-- Table 1, Row 2 (`3 ≤ κ < 4`, Theorem 1.2(i): `N^{4/5}`):
    `m = 3, ε₀ = 3/2, γ = 5/2, α = 3/4, θ = 1/5, δ_C = δ_I = 1/100, A₀ = 500`. -/
theorem table1_regime_k3 :
    -- α = ((5/2)^2 - 4) / (2 * 3/2) = (9/4) / 3 = 3/4
    (25 - 16 = 3 * 3) ∧
    -- L = (5/2 - 1 - 1/100) - (3/4 + 5/2)/5 = 149/100 - 13/20 = 84/100 > 0
    (149 > 65) ∧
    -- (1 + 1/100) * (101/100 + 3/20) / (84/100) < 2
    -- 101 * (101 + 15) < 2 * 100 * 84
    (101 * 116 < 2 * 100 * 84) ∧
    -- (m + 2) / A₀ ≤ δ_C : 5 / 500 ≤ 1 / 100
    (5 * 100 ≤ 500) := by
  decide

/-- Table 1, Row 3 (`κ ≥ 4`, Theorem 1.2(ii): `N^{3/4}`):
    `m = 2, ε₀ = 21/20, γ = 39/20, α = 321/840, θ = 1/4, δ_C = δ_I = 1/2000, A₀ = 8000`. -/
theorem table1_regime_k4 :
    -- α = ((39/20)^2 - 3) / (2 * 21/20) = (321/400) / (42/20) = 321/840
    (39 * 39 - 3 * 400 = 321 ∧ 400 * 42 = 20 * 840) ∧
    -- L = (39/20 - 1 - 1/2000) - (321/840 + 39/20)/4
    -- Common denom 168000:
    --   (19/20 - 1/2000) = 1899/2000 = 159516 / 168000
    --   (321/840 + 39/20)/4 = (321 + 1638) / 3360 = 1959 / 3360 = 97950 / 168000
    --   L = 61566 / 168000 > 0
    (159516 > 97950) ∧
    -- (1 + 1/2000) * (2001/2000 + 321/3360) / (61566/168000) < 3
    -- Numerator (1 + δ_C) + α*θ = (2001 * 84 + 321 * 50) / 168000 = 184134 / 168000
    (2001 * 84 + 321 * 50 = 184134) ∧
    (2001 * 184134 < 3 * 2000 * 61566) ∧
    -- (m + 2) / A₀ ≤ δ_C : 4 / 8000 ≤ 1 / 2000
    (4 * 2000 ≤ 8000) := by
  decide

/-! #### 5.2: Exact Machine Verification of Lemma 2.5 (Theorem 1.3 — BPZ Open Question 5) in `ℤ[√2]` -/

/-- Exact ring `ℤ[√2]`, representing `a + b √2`. -/
structure ZSqrt2 where
  a : Int
  b : Int
  deriving DecidableEq, Repr

namespace ZSqrt2

def add (x y : ZSqrt2) : ZSqrt2 := ⟨x.a + y.a, x.b + y.b⟩
def sub (x y : ZSqrt2) : ZSqrt2 := ⟨x.a - y.a, x.b - y.b⟩
def mul (x y : ZSqrt2) : ZSqrt2 := ⟨x.a * y.a + 2 * x.b * y.b, x.a * y.b + x.b * y.a⟩
def ofInt (n : Int) : ZSqrt2 := ⟨n, 0⟩
def sqrt2 : ZSqrt2 := ⟨0, 1⟩

instance : Add ZSqrt2 := ⟨add⟩
instance : Sub ZSqrt2 := ⟨sub⟩
instance : Mul ZSqrt2 := ⟨mul⟩

/-- Exact positivity predicate in `ℤ[√2]`: `a + b √2 > 0`.
    Equivalently:
      - `a ≥ 0 ∧ b ≥ 0 ∧ (a > 0 ∨ b > 0)`, OR
      - `a > 0 ∧ b < 0 ∧ a^2 > 2 b^2`, OR
      - `a < 0 ∧ b > 0 ∧ 2 b^2 > a^2`. -/
def IsPos (x : ZSqrt2) : Prop :=
  (0 ≤ x.a ∧ 0 ≤ x.b ∧ (0 < x.a ∨ 0 < x.b)) ∨
  (0 < x.a ∧ x.b < 0 ∧ 2 * x.b * x.b < x.a * x.a) ∨
  (x.a < 0 ∧ 0 < x.b ∧ x.a * x.a < 2 * x.b * x.b)

end ZSqrt2

private theorem ZSqrt2.ext_mk {a1 b1 a2 b2 : Int} (h1 : a1 = a2) (h2 : b1 = b2) :
    ZSqrt2.mk a1 b1 = ZSqrt2.mk a2 b2 := by
  rw [h1, h2]

open ZSqrt2 in
/-- Lemma 2.5 (Part 1 — Exact Algebraic Miracle):
    With `t = √2 - 1`, `ε₀ = t m`, `γ = (2 - √2) m + 1`, we have IDENTICALLY in `ℤ[√2]`:
      `2 (γ^2 - (m + 1)) = 2 ε₀ · t (2m + 1)`
    (i.e. `α = (γ^2 - (m+1)) / (2 ε₀) = (√2 - 1)(m + 1/2)` for every `m ≥ 1`). -/
theorem openq5_alpha_identity (m : Int) :
    let t : ZSqrt2 := ⟨-1, 1⟩
    let eps0 : ZSqrt2 := t * ofInt m
    let gamma : ZSqrt2 := ⟨2, -1⟩ * ofInt m + ofInt 1
    let twoAlpha : ZSqrt2 := t * ofInt (2 * m + 1)
    ofInt 2 * (gamma * gamma - ofInt (m + 1)) = ofInt 2 * eps0 * twoAlpha := by
  dsimp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
    ZSqrt2.mul, ZSqrt2.add, ZSqrt2.sub, ZSqrt2.ofInt]
  exact ZSqrt2.ext_mk (by grind) (by grind)

open ZSqrt2 in
/-- Lemma 2.5 (Part 2 — Exact Core Inequality `χ₀(m) < (1 + √2)/(m - 2)`):
    Let `2(m+2)L₀ := (2(m+1)γ - 2(m+2) - 2α)` and `2(m+2+α)` in `ℤ[√2]`.
    Then for EVERY `m : Int`:
      `(1 + √2) · [2(m+2)L₀] - (m - 2) · [2(m+2+α)] = 5(√2 - 1)m + 3`,
    which is STRICTLY POSITIVE for every `m ≥ 1`! -/
theorem openq5_chi0_identity_and_pos (m : Int) (hm : 1 ≤ m) :
    let t : ZSqrt2 := ⟨-1, 1⟩
    let gamma : ZSqrt2 := ⟨2, -1⟩ * ofInt m + ofInt 1
    let twoAlpha : ZSqrt2 := t * ofInt (2 * m + 1)
    let twoM2L0 : ZSqrt2 := ofInt (2 * (m + 1)) * gamma - ofInt (2 * (m + 2)) - twoAlpha
    let twoNum : ZSqrt2 := ofInt (2 * (m + 2)) + twoAlpha
    let diff : ZSqrt2 := ⟨1, 1⟩ * twoM2L0 - ofInt (m - 2) * twoNum
    diff = ⟨3 - 5 * m, 5 * m⟩ ∧ diff.IsPos := by
  have heq :
      (let t : ZSqrt2 := ⟨-1, 1⟩
       let gamma : ZSqrt2 := ⟨2, -1⟩ * ofInt m + ofInt 1
       let twoAlpha : ZSqrt2 := t * ofInt (2 * m + 1)
       let twoM2L0 : ZSqrt2 := ofInt (2 * (m + 1)) * gamma - ofInt (2 * (m + 2)) - twoAlpha
       let twoNum : ZSqrt2 := ofInt (2 * (m + 2)) + twoAlpha
       ⟨1, 1⟩ * twoM2L0 - ofInt (m - 2) * twoNum) = ⟨3 - 5 * m, 5 * m⟩ := by
    dsimp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
      ZSqrt2.mul, ZSqrt2.add, ZSqrt2.sub, ZSqrt2.ofInt]
    exact ZSqrt2.ext_mk (by grind) (by grind)
  refine ⟨heq, ?_⟩
  rw [heq]
  -- `3 - 5m < 0`, `5m > 0`, and `2(5m)^2 - (3 - 5m)^2 = 25 m^2 + 30 m - 9 > 0` for `m ≥ 1`.
  right; right
  dsimp only
  refine ⟨by omega, by omega, ?_⟩
  have h1 : 2 * (5 * m) * (5 * m) - (3 - 5 * m) * (3 - 5 * m) = 25 * (m * m) + 30 * m - 9 := by grind
  have h2 : 1 ≤ m * m := Int.mul_le_mul hm hm (by omega) (by omega)
  omega

open ZSqrt2 in
/-- Proposition 2.3 (Exact Lower Bound `L₀ > 1` for all `m ≥ 5`):
    `2(m+2)(L₀ - 1) = (4 m^2 + 4 m - 5) + (-2 m^2 - 4 m - 1) √2 > 0` for every `m ≥ 5`. -/
theorem openq5_L0_gt_one (m : Int) (hm : 5 ≤ m) :
    let t : ZSqrt2 := ⟨-1, 1⟩
    let gamma : ZSqrt2 := ⟨2, -1⟩ * ofInt m + ofInt 1
    let twoAlpha : ZSqrt2 := t * ofInt (2 * m + 1)
    let twoM2L0 : ZSqrt2 := ofInt (2 * (m + 1)) * gamma - ofInt (2 * (m + 2)) - twoAlpha
    let excess : ZSqrt2 := twoM2L0 - ofInt (2 * (m + 2))
    excess = ⟨4 * m * m + 4 * m - 5, -(2 * m * m + 4 * m + 1)⟩ ∧ excess.IsPos := by
  have heq :
      (let t : ZSqrt2 := ⟨-1, 1⟩
       let gamma : ZSqrt2 := ⟨2, -1⟩ * ofInt m + ofInt 1
       let twoAlpha : ZSqrt2 := t * ofInt (2 * m + 1)
       let twoM2L0 : ZSqrt2 := ofInt (2 * (m + 1)) * gamma - ofInt (2 * (m + 2)) - twoAlpha
       twoM2L0 - ofInt (2 * (m + 2))) =
      ⟨4 * m * m + 4 * m - 5, -(2 * m * m + 4 * m + 1)⟩ := by
    dsimp only [HMul.hMul, Mul.mul, HAdd.hAdd, Add.add, HSub.hSub, Sub.sub,
      ZSqrt2.mul, ZSqrt2.add, ZSqrt2.sub, ZSqrt2.ofInt]
    exact ZSqrt2.ext_mk (by grind) (by grind)
  refine ⟨heq, ?_⟩
  rw [heq]
  -- `a = 4m^2 + 4m - 5 > 0`, `b = -(2m^2 + 4m + 1) < 0`,
  -- and `a^2 - 2 b^2 = 8 m^4 - 64 m^2 - 56 m + 23 = (m - 5)(8 m^3 + 40 m^2 + 136 m + 624) + 3143 > 0`.
  right; left
  dsimp only
  have hm2 : 25 ≤ m * m := Int.mul_le_mul hm hm (by omega) (by omega)
  have hm3 : 0 ≤ m * m * m := Int.mul_nonneg (by omega) (by omega)
  have h4m2 : 4 * m * m = 4 * (m * m) := by grind
  have h2m2 : 2 * m * m = 2 * (m * m) := by grind
  refine ⟨by omega, by omega, ?_⟩
  have hpoly :
      (4 * m * m + 4 * m - 5) * (4 * m * m + 4 * m - 5) -
      2 * (-(2 * m * m + 4 * m + 1)) * (-(2 * m * m + 4 * m + 1)) =
      (m - 5) * (8 * (m * m * m) + 40 * (m * m) + 136 * m + 624) + 3143 := by grind
  have hnonneg : 0 ≤ (m - 5) * (8 * (m * m * m) + 40 * (m * m) + 136 * m + 624) :=
    Int.mul_nonneg (by omega) (by omega)
  omega

/-! ### Part 6: Abstract Explicit-ABC / Computational Closure Interface -/

/-- If computation rules out all `n ∈ (7, N₀]` and an explicit effective-ABC / modified-Szpiro
    theorem rules out all `n > N₀`, then Brocard's Conjecture holds. -/
theorem brocard_closure_of_bounds (N₀ : Nat)
    (h_small : ∀ n m : Nat, IsBrownPair n m → n ≤ N₀ → n = 4 ∨ n = 5 ∨ n = 7)
    (h_large : ∀ n m : Nat, IsBrownPair n m → N₀ < n → False) :
    BrocardConjecture := by
  intro n m h
  by_cases hle : n ≤ N₀
  · exact h_small n m h hle
  · exfalso
    exact h_large n m h (Nat.lt_of_not_le hle)

/-! ### Part 7: `m = 1` Ultra-High-Gap Regime (`d ≥ 17`) & Double-Factorial Brocard (`n!! + 1 = m²`) -/

/-- Exact rational verification of the `m = 1` pair regime beating `N^{3/4}` at `d = 17`:
    `γ = 29/20, ε₀ = 11/20, α = 41/440, θ = 2501/10000 > 1/4, δ_C = δ_I = 1/20000`.
    Verifies `2 ε₀ α = γ² - 2`, `θ > 1/4`, `L > 0`, and `(1 + δ_I) χ < 16 = d - 1`. -/
theorem table1_regime_m1_d17 :
    -- 2 * (11/20) * (41/440) = (29/20)^2 - 2  <=>  29^2 - 2*400 = 41 ∧ 2*11*400 = 20*440
    (29 * 29 - 2 * 400 = 41 ∧ 2 * 11 * 400 = 20 * 440) ∧
    -- θ = 2501/10000 > 1/4
    (2501 * 4 > 10000) ∧
    -- Common denom for L and numerator = 440 * 10000 = 4400000:
    --   γ - 1 - δ_C = 9/20 - 1/20000 = 8999/20000 = (8999 * 220) / 4400000 = 1979780 / 4400000
    --   (α + γ) * θ = (41/440 + 638/440) * (2501/10000) = (679 * 2501) / 4400000 = 1698179 / 4400000
    --   L * 4400000 = 1979780 - 1698179 = 281601 > 0
    (8999 * 220 > 679 * 2501) ∧
    --   (1 + δ_C + α * θ) * 4400000 = (20001 * 220 + 41 * 2501) = 4502761
    --   (1 + δ_I) * χ < 16  <=>  20001 * 4502761 < 16 * 20000 * 281601
    (20001 * (20001 * 220 + 41 * 2501) < 16 * 20000 * (8999 * 220 - 679 * 2501)) := by
  decide

/-- Exact rational verification of the `m = 1` pair regime at `d = 18`:
    `γ = 29/20, ε₀ = 11/20, α = 41/440, θ = 251/1000 > 1/4, δ_C = δ_I = 1/2000`.
    Verifies `θ > 1/4`, `L > 0`, and `(1 + δ_I) χ < 17 = d - 1`. -/
theorem table1_regime_m1_d18 :
    (251 * 4 > 1000) ∧
    -- Common denom = 440 * 2000 = 880000:
    --   (γ - 1 - δ_C) * 880000 = (899/2000) * 880000 = 899 * 440
    --   (α + γ) * θ * 880000 = (679/440) * (251/1000) * 880000 = 679 * 251 * 2
    (899 * 440 > 679 * 251 * 2) ∧
    --   (1 + δ_C + α * θ) * 880000 = 2001 * 440 + 41 * 251 * 2
    (2001 * (2001 * 440 + 41 * 251 * 2) < 17 * 2000 * (899 * 440 - 679 * 251 * 2)) := by
  decide

/-- Double factorial `n!! = n · (n - 2) · ...` (`0!! = 1!! = 1`). -/
def doubleFactorial : Nat → Nat
  | 0 => 1
  | 1 => 1
  | n + 2 => (n + 2) * doubleFactorial n

/-- A Double-Factorial Brown pair `(n, m)` satisfies `n!! + 1 = m²`. -/
def IsDoubleFactorialBrownPair (n m : Nat) : Prop :=
  doubleFactorial n + 1 = m * m

/-- The four known solutions `(3, 2), (4, 3), (5, 4), (6, 7)` to `n!! + 1 = m²`. -/
theorem df_brown_pairs_known :
    IsDoubleFactorialBrownPair 3 2 ∧
    IsDoubleFactorialBrownPair 4 3 ∧
    IsDoubleFactorialBrownPair 5 4 ∧
    IsDoubleFactorialBrownPair 6 7 := by
  unfold IsDoubleFactorialBrownPair
  decide

private theorem not_sq_between {v s : Nat} (h1 : s * s < v) (h2 : v < (s + 1) * (s + 1)) :
    ∀ m : Nat, v ≠ m * m := by
  intro m hm
  match Nat.lt_or_ge s m with
  | Or.inr hle =>
    have : m * m ≤ s * s := Nat.mul_le_mul hle hle
    omega
  | Or.inl hgt =>
    have hge : s + 1 ≤ m := hgt
    have : (s + 1) * (s + 1) ≤ m * m := Nat.mul_le_mul hge hge
    omega

/-- Exhaustive machine check: the ONLY solutions to `n!! + 1 = m²` with `1 ≤ n ≤ 12`
    are `n ∈ {3, 4, 5, 6}`. -/
theorem no_other_df_brown_le_12 (n m : Nat) (h1 : 1 ≤ n) (hle : n ≤ 12)
    (h : IsDoubleFactorialBrownPair n m) :
    n = 3 ∨ n = 4 ∨ n = 5 ∨ n = 6 := by
  unfold IsDoubleFactorialBrownPair at h
  match n with
  | 0 => omega
  | 1 => exact absurd h (not_sq_between (s := 1) (by decide) (by decide) m)
  | 2 => exact absurd h (not_sq_between (s := 1) (by decide) (by decide) m)
  | 3 => exact Or.inl rfl
  | 4 => exact Or.inr (Or.inl rfl)
  | 5 => exact Or.inr (Or.inr (Or.inl rfl))
  | 6 => exact Or.inr (Or.inr (Or.inr rfl))
  | 7 => exact absurd h (not_sq_between (s := 10) (by decide) (by decide) m)
  | 8 => exact absurd h (not_sq_between (s := 19) (by decide) (by decide) m)
  | 9 => exact absurd h (not_sq_between (s := 30) (by decide) (by decide) m)
  | 10 => exact absurd h (not_sq_between (s := 61) (by decide) (by decide) m)
  | 11 => exact absurd h (not_sq_between (s := 101) (by decide) (by decide) m)
  | 12 => exact absurd h (not_sq_between (s := 214) (by decide) (by decide) m)
  | n + 13 => omega

/-- Modular periodicity of odd double factorials modulo 8:
    since `(n+8)(n+6)(n+4)(n+2) ≡ 1·3·5·7 ≡ 1 (mod 8)` for every odd `n`,
    `doubleFactorial (n + 8) % 8 = doubleFactorial n % 8`. -/
theorem df_odd_step8_mod8 (n : Nat) (hodd : n % 2 = 1) :
    doubleFactorial (n + 8) % 8 = doubleFactorial n % 8 := by
  have hunfold : doubleFactorial (n + 8) =
      (n + 8) * (n + 6) * (n + 4) * (n + 2) * doubleFactorial n := by
    simp only [doubleFactorial, Nat.mul_assoc]
  rw [hunfold, Nat.mul_mod]
  have hprod : ((n + 8) * (n + 6) * (n + 4) * (n + 2)) % 8 = 1 := by
    have hmod8 : ∀ r < 8, r % 2 = 1 → ((r + 8) * (r + 6) * (r + 4) * (r + 2)) % 8 = 1 := by
      decide
    have hred : ((n + 8) * (n + 6) * (n + 4) * (n + 2)) % 8 =
        ((n % 8 + 8) * (n % 8 + 6) * (n % 8 + 4) * (n % 8 + 2)) % 8 := by
      rw [Nat.mul_mod ((n + 8) * (n + 6) * (n + 4)) (n + 2) 8,
          Nat.mul_mod ((n + 8) * (n + 6)) (n + 4) 8,
          Nat.mul_mod (n + 8) (n + 6) 8]
      rw [Nat.mul_mod ((n % 8 + 8) * (n % 8 + 6) * (n % 8 + 4)) (n % 8 + 2) 8,
          Nat.mul_mod ((n % 8 + 8) * (n % 8 + 6)) (n % 8 + 4) 8,
          Nat.mul_mod (n % 8 + 8) (n % 8 + 6) 8]
      have ha : (n + 8) % 8 = (n % 8 + 8) % 8 := by omega
      have hb : (n + 6) % 8 = (n % 8 + 6) % 8 := by omega
      have hc : (n + 4) % 8 = (n % 8 + 4) % 8 := by omega
      have hd : (n + 2) % 8 = (n % 8 + 2) % 8 := by omega
      rw [ha, hb, hc, hd]
    rw [hred]
    exact hmod8 (n % 8) (Nat.mod_lt n (by decide)) (by omega)
  rw [hprod, Nat.one_mul, Nat.mod_mod]

/-- Exact mod-8 local obstruction for odd double factorials (used in `df_brocard_sieve.c`):
    for EVERY `n ≥ 7` with `n ≡ 1` or `7 (mod 8)`, we have `n!! ≡ 1 (mod 8)`,
    so `n!! + 1 ≡ 2 (mod 8)`, which is never a perfect square. -/
theorem df_odd_mod_eight_obstruction (n : Nat) (hge : 7 ≤ n)
    (hres : n % 8 = 1 ∨ n % 8 = 7) :
    doubleFactorial n % 8 = 1 ∧ ∀ m : Nat, ¬ IsDoubleFactorialBrownPair n m := by
  have hmod1 : doubleFactorial n % 8 = 1 := by
    -- Strong induction via `n = base + 8 * q` with `base ∈ {7, 9}`
    suffices hstep : ∀ q : Nat, ∀ base : Nat, base % 2 = 1 → doubleFactorial base % 8 = 1 →
        doubleFactorial (base + 8 * q) % 8 = 1 by
      rcases hres with h1 | h7
      · have h9 : 9 ≤ n := by omega
        have heq : n = 9 + 8 * ((n - 9) / 8) := by omega
        rw [heq]
        exact hstep ((n - 9) / 8) 9 (by decide) (by decide)
      · have heq : n = 7 + 8 * ((n - 7) / 8) := by omega
        rw [heq]
        exact hstep ((n - 7) / 8) 7 (by decide) (by decide)
    intro q
    induction q with
    | zero =>
      intro base _ hb
      simpa using hb
    | succ q ih =>
      intro base hodd hb
      have heq : base + 8 * (q + 1) = (base + 8 * q) + 8 := by omega
      rw [heq, df_odd_step8_mod8 (base + 8 * q) (by omega)]
      exact ih base hodd hb
  refine ⟨hmod1, ?_⟩
  intro m hm
  unfold IsDoubleFactorialBrownPair at hm
  have hsq : (m * m) % 8 = 0 ∨ (m * m) % 8 = 1 ∨ (m * m) % 8 = 4 := by
    have hrem : (m * m) % 8 = ((m % 8) * (m % 8)) % 8 := by rw [Nat.mul_mod]
    rw [hrem]
    have hcheck : ∀ r < 8, (r * r) % 8 = 0 ∨ (r * r) % 8 = 1 ∨ (r * r) % 8 = 4 := by decide
    exact hcheck (m % 8) (Nat.mod_lt m (by decide))
  have hlhs : (doubleFactorial n + 1) % 8 = 2 := by omega
  rw [hm] at hlhs
  omega

/-!
## Part 8: Higher 2-adic Obstructions (81.25% mod 64), Multifactorial Obstructions
##         (`k = 3, 4, 5`), and Explicit Effective-`abc` / Szpiro Conditional Closure
-/

/-- Product of `len` consecutive step factors `(n + step)(n + 2*step)⋯(n + len*step)`. -/
def stepBlockProd (step n : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => (n + step * (len + 1)) * stepBlockProd step n len

private theorem stepBlockProd_mod (step n m : Nat) :
    ∀ len : Nat, stepBlockProd step n len % m = stepBlockProd step (n % m) len % m := by
  intro len
  induction len with
  | zero => simp [stepBlockProd]
  | succ len ih =>
    simp only [stepBlockProd]
    rw [Nat.mul_mod, ih, Nat.mul_mod (n % m + step * (len + 1))]
    have h1 : (n + step * (len + 1)) % m = (n % m + step * (len + 1)) % m := by
      simp only [Nat.add_mod, Nat.mod_mod]
    rw [h1]

private theorem doubleFactorial_add_two_mul (n : Nat) :
    ∀ len : Nat, doubleFactorial (n + 2 * len) = stepBlockProd 2 n len * doubleFactorial n := by
  intro len
  induction len with
  | zero => simp [stepBlockProd]
  | succ len ih =>
    have heq : n + 2 * (len + 1) = (n + 2 * len) + 2 := by omega
    rw [heq, doubleFactorial, ih]
    simp only [stepBlockProd, Nat.mul_assoc]
    have hfac : n + 2 * len + 2 = n + 2 * (len + 1) := by omega
    rw [hfac]

/-- **2-adic Gauss–Wilson Periodicity mod 64**:
    For every odd `n`, `(n + 64)!! ≡ n!! (mod 64)`. -/
theorem df_odd_step64_mod64 (n : Nat) (hodd : n % 2 = 1) :
    doubleFactorial (n + 64) % 64 = doubleFactorial n % 64 := by
  have heq : n + 64 = n + 2 * 32 := by omega
  rw [heq, doubleFactorial_add_two_mul, Nat.mul_mod, stepBlockProd_mod 2 n 64 32]
  have hcheck : ∀ r : Fin 64, r.val % 2 = 1 → stepBlockProd 2 r.val 32 % 64 = 1 := by decide
  have h1 : stepBlockProd 2 (n % 64) 32 % 64 = 1 :=
    hcheck ⟨n % 64, Nat.mod_lt n (by decide)⟩ (by dsimp; omega)
  rw [h1, Nat.one_mul, Nat.mod_mod]

private theorem df_odd_mod64_periodic (base : Nat) (hodd : base % 2 = 1) :
    ∀ q : Nat, doubleFactorial (base + 64 * q) % 64 = doubleFactorial base % 64 := by
  intro q
  induction q with
  | zero => simp
  | succ q ih =>
    have heq : base + 64 * (q + 1) = (base + 64 * q) + 64 := by omega
    rw [heq, df_odd_step64_mod64 (base + 64 * q) (by omega), ih]

/-- **Exact 2-adic Obstruction Theorem mod 64 (81.25% of all odd integers eliminated)**:
    For EVERY odd positive integer `n` and every `m ∈ ℕ`, if `n!! + 1 = m²` then
    `n % 64 ∈ {3, 5, 29, 35, 37, 61}`. Thus 26 of the 32 odd residue classes modulo 64
    (81.25%) are unconditionally obstructed with zero small-`n` exceptions. -/
theorem df_odd_mod64_only_six_residues (n m : Nat) (hodd : n % 2 = 1)
    (h : IsDoubleFactorialBrownPair n m) :
    n % 64 = 3 ∨ n % 64 = 5 ∨ n % 64 = 29 ∨ n % 64 = 35 ∨ n % 64 = 37 ∨ n % 64 = 61 := by
  unfold IsDoubleFactorialBrownPair at h
  have hdecomp : n = n % 64 + 64 * (n / 64) := (Nat.mod_add_div n 64).symm
  have hmodn : doubleFactorial n % 64 = doubleFactorial (n % 64) % 64 := by
    conv => lhs; rw [hdecomp]
    exact df_odd_mod64_periodic (n % 64) (by omega) (n / 64)
  have hsq : (doubleFactorial (n % 64) + 1) % 64 = ((m % 64) * (m % 64)) % 64 := by
    have hlhs : (doubleFactorial n + 1) % 64 = (doubleFactorial (n % 64) + 1) % 64 := by
      rw [Nat.add_mod, hmodn, ← Nat.add_mod]
    rw [← hlhs, h, Nat.mul_mod]
  have hcheck : ∀ r : Fin 64, ∀ s : Fin 64, r.val % 2 = 1 →
      (doubleFactorial r.val + 1) % 64 = (s.val * s.val) % 64 →
      r.val = 3 ∨ r.val = 5 ∨ r.val = 29 ∨ r.val = 35 ∨ r.val = 37 ∨ r.val = 61 := by decide
  exact hcheck ⟨n % 64, Nat.mod_lt n (by decide)⟩ ⟨m % 64, Nat.mod_lt m (by decide)⟩ (by dsimp; omega) hsq

/-- Structurally recursive `k`-fold multifactorial `n!_(k)` (reduces directly inside `decide`). -/
def multifactorialAux (k : Nat) : Nat → Nat → Nat
  | 0, _ => 1
  | fuel + 1, n =>
    if n ≤ k then (if n = 0 then 1 else n)
    else n * multifactorialAux k fuel (n - k)

def multifactorial (k n : Nat) : Nat :=
  multifactorialAux k n n

private theorem multifactorialAux_eq_of_ge {k : Nat} (hk : 0 < k) :
    ∀ fuel₁ fuel₂ n : Nat, n ≤ fuel₁ → n ≤ fuel₂ →
      multifactorialAux k fuel₁ n = multifactorialAux k fuel₂ n := by
  intro fuel₁
  induction fuel₁ with
  | zero =>
    intro fuel₂ n h1 h2
    have hn : n = 0 := by omega
    subst hn
    cases fuel₂ with
    | zero => rfl
    | succ f₂ => simp [multifactorialAux]
  | succ f₁ ih =>
    intro fuel₂ n h1 h2
    cases fuel₂ with
    | zero =>
      have hn : n = 0 := by omega
      subst hn
      simp [multifactorialAux]
    | succ f₂ =>
      simp only [multifactorialAux]
      split
      · rfl
      · congr 1
        exact ih f₂ (n - k) (by omega) (by omega)

private theorem mf_add_step {k n : Nat} (hk : 0 < k) (hn : 0 < n) :
    multifactorial k (n + k) = (n + k) * multifactorial k n := by
  unfold multifactorial
  have hpos : ∃ f, n + k = f + 1 := ⟨n + k - 1, by omega⟩
  rcases hpos with ⟨f, hf⟩
  conv => lhs; rw [hf]
  simp only [multifactorialAux]
  have hnotle : ¬ (n + k ≤ k) := by omega
  have hsub : n + k - k = n := by omega
  rw [← hf, hsub]
  simp only [hnotle, ↓reduceIte]
  congr 1
  exact multifactorialAux_eq_of_ge hk f n n (by omega) (Nat.le_refl n)

/-- Known sporadic solutions to `n!_(k) + 1 = m²` for `k = 3, 4, 5`. -/
theorem mf3_known_solutions :
    multifactorial 3 3 + 1 = 2 * 2 ∧
    multifactorial 3 8 + 1 = 9 * 9 ∧
    multifactorial 3 14 + 1 = 111 * 111 ∧
    multifactorial 3 26 + 1 = 50049 * 50049 := by
  decide

theorem mf4_known_solutions :
    multifactorial 4 3 + 1 = 2 * 2 ∧
    multifactorial 4 10 + 1 = 11 * 11 ∧
    multifactorial 4 14 + 1 = 41 * 41 ∧
    multifactorial 4 26 + 1 = 4159 * 4159 := by
  decide

theorem mf5_known_solutions :
    multifactorial 5 3 + 1 = 2 * 2 ∧
    multifactorial 5 8 + 1 = 5 * 5 ∧
    multifactorial 5 12 + 1 = 13 * 13 := by
  decide

/-- **Triple-Factorial Mod-3 Obstruction (50% of all integers eliminated)**:
    For every `n ≥ 1` with `n % 6 ∈ {1, 4, 5}`, `n!_(3) ≡ 1 (mod 3)` so
    `n!_(3) + 1 ≡ 2 (mod 3)`, which is never a perfect square. -/
theorem mf3_mod3_obstruction (n m : Nat) (h1 : 1 ≤ n)
    (hres : n % 6 = 1 ∨ n % 6 = 4 ∨ n % 6 = 5) :
    multifactorial 3 n + 1 ≠ m * m := by
  have hstep6 : ∀ x : Nat, 1 ≤ x → x % 3 ≠ 0 →
      multifactorial 3 (x + 6) % 3 = multifactorial 3 x % 3 := by
    intro x hx hnz
    have hA : multifactorial 3 (x + 6) = (x + 6) * ((x + 3) * multifactorial 3 x) := by
      have e1 : x + 6 = (x + 3) + 3 := by omega
      rw [e1, mf_add_step (by decide) (by omega), mf_add_step (by decide) hx]
    rw [hA, ← Nat.mul_assoc, Nat.mul_mod]
    have hprod : ((x + 6) * (x + 3)) % 3 = 1 := by
      rw [Nat.mul_mod]
      have ha : (x + 6) % 3 = x % 3 := by omega
      have hb : (x + 3) % 3 = x % 3 := by omega
      rw [ha, hb]
      have hsq : ∀ r : Fin 3, r.val ≠ 0 → (r.val * r.val) % 3 = 1 := by decide
      exact hsq ⟨x % 3, Nat.mod_lt x (by decide)⟩ hnz
    rw [hprod, Nat.one_mul, Nat.mod_mod]
  have hper : ∀ base : Nat, 1 ≤ base → base % 3 ≠ 0 → multifactorial 3 base % 3 = 1 →
      ∀ q : Nat, multifactorial 3 (base + 6 * q) % 3 = 1 := by
    intro base hb hnz hval q
    induction q with
    | zero => simpa using hval
    | succ q ih =>
      have heq : base + 6 * (q + 1) = (base + 6 * q) + 6 := by omega
      rw [heq, hstep6 (base + 6 * q) (by omega) (by omega), ih]
  have hmod1 : multifactorial 3 n % 3 = 1 := by
    rcases hres with h1r | h4r | h5r
    · have heq : n = 1 + 6 * ((n - 1) / 6) := by omega
      rw [heq]; exact hper 1 (by decide) (by decide) (by decide) ((n - 1) / 6)
    · have heq : n = 4 + 6 * ((n - 4) / 6) := by omega
      rw [heq]; exact hper 4 (by decide) (by decide) (by decide) ((n - 4) / 6)
    · have heq : n = 5 + 6 * ((n - 5) / 6) := by omega
      rw [heq]; exact hper 5 (by decide) (by decide) (by decide) ((n - 5) / 6)
  intro hm
  have hlhs : (multifactorial 3 n + 1) % 3 = 2 := by omega
  rw [hm, Nat.mul_mod] at hlhs
  have hsq : ∀ r : Fin 3, (r.val * r.val) % 3 ≠ 2 := by decide
  exact hsq ⟨m % 3, Nat.mod_lt m (by decide)⟩ hlhs

/-- **Quadruple-Factorial Mod-4 Obstruction (37.5% of all integers eliminated)**:
    For every `n ≥ 1` with `n % 8 ∈ {1, 5, 7}`, `n!_(4) ≡ 1 (mod 4)` so
    `n!_(4) + 1 ≡ 2 (mod 4)`, which is never a perfect square. -/
theorem mf4_mod4_obstruction (n m : Nat) (h1 : 1 ≤ n)
    (hres : n % 8 = 1 ∨ n % 8 = 5 ∨ n % 8 = 7) :
    multifactorial 4 n + 1 ≠ m * m := by
  have hstep8 : ∀ x : Nat, 1 ≤ x → x % 2 = 1 →
      multifactorial 4 (x + 8) % 4 = multifactorial 4 x % 4 := by
    intro x hx hodd
    have hA : multifactorial 4 (x + 8) = (x + 8) * ((x + 4) * multifactorial 4 x) := by
      have e1 : x + 8 = (x + 4) + 4 := by omega
      rw [e1, mf_add_step (by decide) (by omega), mf_add_step (by decide) hx]
    rw [hA, ← Nat.mul_assoc, Nat.mul_mod]
    have hprod : ((x + 8) * (x + 4)) % 4 = 1 := by
      rw [Nat.mul_mod]
      have ha : (x + 8) % 4 = x % 4 := by omega
      have hb : (x + 4) % 4 = x % 4 := by omega
      rw [ha, hb]
      have hsq : ∀ r : Fin 4, r.val % 2 = 1 → (r.val * r.val) % 4 = 1 := by decide
      exact hsq ⟨x % 4, Nat.mod_lt x (by decide)⟩ (by dsimp; omega)
    rw [hprod, Nat.one_mul, Nat.mod_mod]
  have hper : ∀ base : Nat, 1 ≤ base → base % 2 = 1 → multifactorial 4 base % 4 = 1 →
      ∀ q : Nat, multifactorial 4 (base + 8 * q) % 4 = 1 := by
    intro base hb hodd hval q
    induction q with
    | zero => simpa using hval
    | succ q ih =>
      have heq : base + 8 * (q + 1) = (base + 8 * q) + 8 := by omega
      rw [heq, hstep8 (base + 8 * q) (by omega) (by omega), ih]
  have hmod1 : multifactorial 4 n % 4 = 1 := by
    rcases hres with h1r | h5r | h7r
    · have heq : n = 1 + 8 * ((n - 1) / 8) := by omega
      rw [heq]; exact hper 1 (by decide) (by decide) (by decide) ((n - 1) / 8)
    · have heq : n = 5 + 8 * ((n - 5) / 8) := by omega
      rw [heq]; exact hper 5 (by decide) (by decide) (by decide) ((n - 5) / 8)
    · have heq : n = 7 + 8 * ((n - 7) / 8) := by omega
      rw [heq]; exact hper 7 (by decide) (by decide) (by decide) ((n - 7) / 8)
  intro hm
  have hlhs : (multifactorial 4 n + 1) % 4 = 2 := by omega
  rw [hm, Nat.mul_mod] at hlhs
  have hsq : ∀ r : Fin 4, (r.val * r.val) % 4 ≠ 2 := by decide
  exact hsq ⟨m % 4, Nat.mod_lt m (by decide)⟩ hlhs

/-- **Quintuple-Factorial Branch-1 Mod-5 Obstruction**:
    For every `n ≥ 1` with `n ≡ 1 (mod 5)`, every factor in `n!_(5)` is `≡ 1 (mod 5)`,
    so `n!_(5) + 1 ≡ 2 (mod 5)`, which is never a square. -/
theorem mf5_branch1_mod5_obstruction (n m : Nat) (h1 : 1 ≤ n) (hres : n % 5 = 1) :
    multifactorial 5 n + 1 ≠ m * m := by
  have hper : ∀ q : Nat, multifactorial 5 (1 + 5 * q) % 5 = 1 := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      have heq : 1 + 5 * (q + 1) = (1 + 5 * q) + 5 := by omega
      rw [heq, mf_add_step (by decide) (by omega), Nat.mul_mod, ih]
      have hfac : (1 + 5 * q + 5) % 5 = 1 := by omega
      rw [hfac]
  have hmod1 : multifactorial 5 n % 5 = 1 := by
    have heq : n = 1 + 5 * ((n - 1) / 5) := by omega
    rw [heq]; exact hper ((n - 1) / 5)
  intro hm
  have hlhs : (multifactorial 5 n + 1) % 5 = 2 := by omega
  rw [hm, Nat.mul_mod] at hlhs
  have hsq : ∀ r : Fin 5, (r.val * r.val) % 5 ≠ 2 := by decide
  exact hsq ⟨m % 5, Nat.mod_lt m (by decide)⟩ hlhs

/-!
### Part 8C: Exact Effective-`abc` & Szpiro Conditional Closure Theorems
-/

private theorem pow_lt_pow_left {a b : Nat} (h : a < b) : ∀ k : Nat, 0 < k → a ^ k < b ^ k := by
  intro k hk
  induction k with
  | zero => omega
  | succ k ih =>
    cases k with
    | zero => simpa using h
    | succ k =>
      have hprev : a ^ (k + 1) < b ^ (k + 1) := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have hle : a ^ (k + 1) * a ≤ b ^ (k + 1) * a := Nat.mul_le_mul_right a (Nat.le_of_lt hprev)
      have hlt : b ^ (k + 1) * a < b ^ (k + 1) * b :=
        Nat.mul_lt_mul_of_pos_left h (Nat.pow_pos (by omega))
      exact Nat.lt_of_le_of_lt hle hlt

private theorem pow_le_pow_left {a b : Nat} (h : a ≤ b) : ∀ k : Nat, a ^ k ≤ b ^ k := by
  intro k
  induction k with
  | zero => simp
  | succ k ih =>
    rw [Nat.pow_succ, Nat.pow_succ]
    exact Nat.mul_le_mul ih h

/-- **Exact Integer `abc`-Quality Reduction Lemma**:
    Suppose `B + 1 = m²` satisfies the rational `abc`-quality bound
    `(m²)^r < (m · R)^p` with `p < 2r` (i.e., `q = p/r < 2`).
    Then `B^(2r - p) < R^(2p)` and `(B²)^(2r - p) < R^(4p)`. -/
theorem abc_quality_reduction {B m R p r : Nat}
    (hpr : p < 2 * r) (heq : B + 1 = m * m)
    (habc : (m * m) ^ r < (m * R) ^ p) :
    B ^ (2 * r - p) < R ^ (2 * p) ∧ (B * B) ^ (2 * r - p) < R ^ (4 * p) := by
  have h1 : m ^ (2 * r) < m ^ p * R ^ p := by
    have hmm : (m * m) ^ r = m ^ (2 * r) := by
      rw [← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm]
    rw [hmm, Nat.mul_pow] at habc
    exact habc
  have hsplit : m ^ (2 * r) = m ^ p * m ^ (2 * r - p) := by
    rw [← Nat.pow_add]
    congr 1; omega
  rw [hsplit] at h1
  have hm_lt : m ^ (2 * r - p) < R ^ p :=
    Nat.lt_of_mul_lt_mul_left h1
  have hsq : (m * m) ^ (2 * r - p) < R ^ (2 * p) := by
    have hl : (m * m) ^ (2 * r - p) = (m ^ (2 * r - p)) ^ 2 := by
      rw [← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul]
    have hr : R ^ (2 * p) = (R ^ p) ^ 2 := by
      rw [← Nat.pow_mul, Nat.mul_comm p 2]
    rw [hl, hr]
    exact pow_lt_pow_left hm_lt 2 (by decide)
  have hB_lt : B ^ (2 * r - p) < R ^ (2 * p) := by
    have hle : B ^ (2 * r - p) ≤ (m * m) ^ (2 * r - p) :=
      pow_le_pow_left (by omega) (2 * r - p)
    exact Nat.lt_of_le_of_lt hle hsq
  have hB2_lt : (B * B) ^ (2 * r - p) < R ^ (4 * p) := by
    have hl : (B * B) ^ (2 * r - p) = (B ^ (2 * r - p)) ^ 2 := by
      rw [← Nat.pow_two, ← Nat.pow_mul, Nat.mul_comm 2, Nat.pow_mul]
    have hr : R ^ (4 * p) = (R ^ (2 * p)) ^ 2 := by
      rw [← Nat.pow_mul]
      congr 1; omega
    rw [hl, hr]
    exact pow_lt_pow_left hB_lt 2 (by decide)
  exact ⟨hB_lt, hB2_lt⟩

/-- **General Effective-`abc` Closure Criterion for `n!! + 1 = m²`**:
    If for `n ≥ N0` we have:
      - Stirling lower bound `(B² ) * E_num^n ≥ (N0 * E_den)^n`,
      - Chebyshev/Rosser–Schoenfeld radical upper bound `R * C_den^n ≤ C_num^n`,
      - Effective `abc` quality bound `(m²)^r < (m · R)^p` (`p < 2r`),
    and the concrete finite integer inequality
      `(N0 * E_den)^(2r - p) * C_den^(4p) ≥ E_num^(2r - p) * C_num^(4p)` holds,
    then NO solution exists with `n ≥ N0`. -/
theorem abc_closure_df_no_large_solution
    {n B m R N0 p r E_num E_den C_num C_den : Nat}
    (hpr : p < 2 * r)
    (hEnum : 0 < E_num) (hCden : 0 < C_den)
    (heq : B + 1 = m * m)
    (habc : (m * m) ^ r < (m * R) ^ p)
    (hstir : (N0 * E_den) ^ n ≤ (B * B) * E_num ^ n)
    (hrad : R * C_den ^ n ≤ C_num ^ n)
    (hcrit : E_num ^ (2 * r - p) * C_num ^ (4 * p) ≤
             (N0 * E_den) ^ (2 * r - p) * C_den ^ (4 * p)) :
    False := by
  have hB2 : (B * B) ^ (2 * r - p) < R ^ (4 * p) :=
    (abc_quality_reduction hpr heq habc).2
  generalize hd : 2 * r - p = d at hB2 hcrit
  have hL : ((N0 * E_den) ^ d * C_den ^ (4 * p)) ^ n ≤
            (B * B) ^ d * E_num ^ (d * n) * C_den ^ (4 * p * n) := by
    have hs1 : ((N0 * E_den) ^ n) ^ d ≤ ((B * B) * E_num ^ n) ^ d := pow_le_pow_left hstir d
    rw [← Nat.pow_mul (N0 * E_den), Nat.mul_pow (B * B), ← Nat.pow_mul E_num] at hs1
    have hs2 := Nat.mul_le_mul_right (C_den ^ (4 * p * n)) hs1
    have hl_rw : ((N0 * E_den) ^ d * C_den ^ (4 * p)) ^ n =
        (N0 * E_den) ^ (n * d) * C_den ^ (4 * p * n) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d n]
    have he_rw : E_num ^ (n * d) = E_num ^ (d * n) := by rw [Nat.mul_comm]
    rw [hl_rw]
    simpa [he_rw] using hs2
  have hR : R ^ (4 * p) * C_den ^ (4 * p * n) ≤ C_num ^ (4 * p * n) := by
    have hr1 : (R * C_den ^ n) ^ (4 * p) ≤ (C_num ^ n) ^ (4 * p) := pow_le_pow_left hrad (4 * p)
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n (4 * p)] at hr1
    exact hr1
  have hpos : 0 < E_num ^ (d * n) * C_den ^ (4 * p * n) :=
    Nat.mul_pos (Nat.pow_pos hEnum) (Nat.pow_pos hCden)
  have hlt : (B * B) ^ d * E_num ^ (d * n) * C_den ^ (4 * p * n) <
             R ^ (4 * p) * E_num ^ (d * n) * C_den ^ (4 * p * n) := by
    have := Nat.mul_lt_mul_of_pos_right hB2 hpos
    simpa [Nat.mul_assoc] using this
  have hcrit_n : (E_num ^ d * C_num ^ (4 * p)) ^ n ≤
                 ((N0 * E_den) ^ d * C_den ^ (4 * p)) ^ n :=
    pow_le_pow_left hcrit n
  have hR_mul : R ^ (4 * p) * E_num ^ (d * n) * C_den ^ (4 * p * n) ≤
                (E_num ^ d * C_num ^ (4 * p)) ^ n := by
    have hr2 := Nat.mul_le_mul_left (E_num ^ (d * n)) hR
    have hl_rw : R ^ (4 * p) * E_num ^ (d * n) * C_den ^ (4 * p * n) =
        E_num ^ (d * n) * (R ^ (4 * p) * C_den ^ (4 * p * n)) := by
      ac_rfl
    have hr_rw : (E_num ^ d * C_num ^ (4 * p)) ^ n =
        E_num ^ (d * n) * C_num ^ (4 * p * n) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [hl_rw, hr_rw]
    exact hr2
  have hchain : ((N0 * E_den) ^ d * C_den ^ (4 * p)) ^ n <
                ((N0 * E_den) ^ d * C_den ^ (4 * p)) ^ n :=
    Nat.lt_of_le_of_lt hL (Nat.lt_of_lt_of_le hlt (Nat.le_trans hR_mul hcrit_n))
  exact Nat.lt_irrefl _ hchain

private theorem pow_four_mul (a k : Nat) : a ^ (4 * k) = ((a ^ k) ^ 2) ^ 2 := by
  rw [← Nat.pow_mul, ← Nat.pow_mul]
  congr 1; omega

private theorem pow_two_mul (a k : Nat) : a ^ (2 * k) = (a ^ k) ^ 2 := by
  rw [← Nat.pow_mul, Nat.mul_comm]

section
set_option exponentiation.threshold 1000

/-- **Concrete Effective-`abc` Closure Certificates (using `e < 27182819 / 10^7` and
    Rosser–Schoenfeld 1962 `e^{ϑ(n)} < (27628 / 10^4)^n`)**:
    1. `N0 = 10^10`, `q = 1.63` (exceeds Reyssat's all-time ABC@home record `1.62991`).
    2. `N0 = 10^10`, `q = 1.68` (full closure of `n!! + 1 = m²` up to quality `1.68`).
    3. `N0 = 10^11`, `q = 1.71` (full closure of `n!! + 1 = m²` up to quality `1.71`).
    4. `N0 = 10^15`, `q = 1.88` (full closure of classic `n! + 1 = m²` up to quality `1.88`).
    5. `N0 = 10^15`, Szpiro exponent `σ = 66` on the minimal semistable Frey curve `E_k`
       (`|Δ_min(E_k)| = 2^(-12)·(n!)²`, `N(E_k) = n#`). -/
theorem abc_closure_df_1e10_reyssat :
    27182819 ^ 37 * 27628 ^ (4 * 163) ≤
    (10 ^ 10 * 10 ^ 7) ^ 37 * (10 ^ 4) ^ (4 * 163) := by
  rw [pow_four_mul 27628 163, pow_four_mul (10 ^ 4) 163]
  decide

theorem abc_closure_df_1e10_q168 :
    27182819 ^ 32 * 27628 ^ (4 * 168) ≤
    (10 ^ 10 * 10 ^ 7) ^ 32 * (10 ^ 4) ^ (4 * 168) := by
  rw [pow_four_mul 27628 168, pow_four_mul (10 ^ 4) 168]
  decide

theorem abc_closure_df_1e11_q171 :
    27182819 ^ 29 * 27628 ^ (4 * 171) ≤
    (10 ^ 11 * 10 ^ 7) ^ 29 * (10 ^ 4) ^ (4 * 171) := by
  rw [pow_four_mul 27628 171, pow_four_mul (10 ^ 4) 171]
  decide

theorem abc_closure_classic_1e15_q188 :
    27182819 ^ 12 * 27628 ^ (2 * 188) ≤
    (10 ^ 15 * 10 ^ 7) ^ 12 * (10 ^ 4) ^ (2 * 188) := by
  rw [pow_two_mul 27628 188, pow_two_mul (10 ^ 4) 188]
  decide

theorem szpiro_closure_frey_1e15_sigma66 :
    27182819 ^ 2 * 27628 ^ 66 ≤
    (10 ^ 15 * 10 ^ 7) ^ 2 * (10 ^ 4) ^ 66 := by
  decide

end

/-!
## Part 9: Complete Arbitrary-`r` 2-adic Gauss–Wilson Obstruction Theorem (`∀ r ≥ 6`)

We prove, in pure zero-dependency Lean 4 core for EVERY integer `r`, the full
2-adic Gauss–Wilson theory for odd double factorials `n!!`:
  1. `wilsonOdd_half_period_congr`: `W_{r-1} ≡ 1 + 2^(r-1) (mod 2^(r+1))` for all `r ≥ 4`.
  2. `halfPeriodRatio_mod_two_pow_succ`: exact value of `(n + 2^(r-1))!! / n!! (mod 2^(r+1))`.
  3. `df_odd_periodic_two_pow`: `(n + 2^r)!! ≡ n!! (mod 2^r)` for all `r ≥ 3` and odd `n`.
  4. `df_odd_lifting_mod3`, `df_odd_lifting_mod5_half`, `df_odd_lifting_mod5_quarter`.
  5. `df_mod3_bijective_two_pow` and `df_mod5_two_to_one_two_pow` (`∀ r ≥ 5`).
  6. Hensel lifting for squares modulo `2^s` and the exact closed-form survival count
     `48 * dfOddSurvivors r = 5 * 2^(r-1) + (if r % 2 = 0 then 128 else 160)` for all `r ≥ 6`
     (establishing the exact `43/48 = 89.583...%` 2-adic Haar obstruction density).
-/

/-- Product of `len` consecutive odd-stepped integers `a * (a + 2) * ⋯ * (a + 2*(len - 1))`. -/
def oddRangeProd (a : Nat) : Nat → Nat
  | 0 => 1
  | len + 1 => oddRangeProd a len * (a + 2 * len)

/-- Gauss–Wilson odd product `W_r = ∏_{1 ≤ x < 2^r, x odd} x` (for `r ≥ 1`). -/
def wilsonOdd (r : Nat) : Nat :=
  oddRangeProd 1 (2 ^ (r - 1))

/-- Half-period ratio `Q(n, r) = (n + 2^(r-1))!! / n!! = ∏_{j=1}^{2^(r-2)} (n + 2j)`. -/
def halfPeriodRatio (n r : Nat) : Nat :=
  oddRangeProd (n + 2) (2 ^ (r - 2))

private theorem oddRangeProd_add (a k₁ k₂ : Nat) :
    oddRangeProd a (k₁ + k₂) = oddRangeProd a k₁ * oddRangeProd (a + 2 * k₁) k₂ := by
  induction k₂ with
  | zero => simp [oddRangeProd]
  | succ k₂ ih =>
    have h1 : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    rw [h1, oddRangeProd, ih, oddRangeProd, Nat.mul_assoc]
    congr 2; omega

private theorem oddRangeProd_succ_left (a k : Nat) :
    oddRangeProd a (k + 1) = a * oddRangeProd (a + 2) k := by
  have h1 : k + 1 = 1 + k := by omega
  rw [h1, oddRangeProd_add]
  simp [oddRangeProd]

private theorem oddRangeProd_peel_both (a k : Nat) :
    oddRangeProd a (k + 2) = a * (a + 2 * (k + 1)) * oddRangeProd (a + 2) k := by
  rw [oddRangeProd, oddRangeProd_succ_left]
  ac_rfl

private theorem oddRangeProd_step_telescope (a k : Nat) :
    a * oddRangeProd (a + 2) k = oddRangeProd a k * (a + 2 * k) := by
  rw [← oddRangeProd_succ_left, oddRangeProd]

private theorem doubleFactorial_add_two_mul_oddRange (n : Nat) :
    ∀ k : Nat, doubleFactorial (n + 2 * k) = doubleFactorial n * oddRangeProd (n + 2) k := by
  intro k
  induction k with
  | zero => simp [oddRangeProd]
  | succ k ih =>
    have heq : n + 2 * (k + 1) = (n + 2 * k) + 2 := by omega
    rw [heq, doubleFactorial, ih, oddRangeProd]
    have hfac : n + 2 * k + 2 = n + 2 + 2 * k := by omega
    rw [hfac]
    ac_rfl

private theorem doubleFactorial_odd_is_odd (n : Nat) (hodd : n % 2 = 1) :
    doubleFactorial n % 2 = 1 := by
  have haux : ∀ k : Nat, doubleFactorial (2 * k + 1) % 2 = 1 := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      have heq : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
      rw [heq, doubleFactorial, Nat.mul_mod, ih]
      omega
  have heq : n = 2 * (n / 2) + 1 := by omega
  rw [heq]
  exact haux (n / 2)

private theorem two_pow_dvd_two_pow {a b : Nat} (h : a ≤ b) : 2 ^ a ∣ 2 ^ b := by
  refine ⟨2 ^ (b - a), ?_⟩
  rw [← Nat.pow_add]
  congr 1; omega

private theorem mod_eq_of_dvd_sub {x y m : Nat} (hxy : y ≤ x) (hdvd : m ∣ (x - y)) :
    x % m = y % m := by
  rcases hdvd with ⟨q, hq⟩
  have hx : x = y + m * q := by omega
  rw [hx, Nat.add_mul_mod_self_left]

private theorem mul_mod_two_pow_cancel {a x y : Nat} (ha : a % 2 = 1) :
    ∀ k : Nat, (a * x) % (2 ^ k) = (a * y) % (2 ^ k) → x % (2 ^ k) = y % (2 ^ k) := by
  intro k
  induction k with
  | zero => intro _; simp [Nat.mod_one]
  | succ k ih =>
    intro h
    have hprev : (a * x) % (2 ^ k) = (a * y) % (2 ^ k) := by
      have hdiv : 2 ^ k ∣ 2 ^ (k + 1) := two_pow_dvd_two_pow (by omega)
      calc (a * x) % (2 ^ k)
          = ((a * x) % (2 ^ (k + 1))) % (2 ^ k) := (Nat.mod_mod_of_dvd (a * x) hdiv).symm
        _ = ((a * y) % (2 ^ (k + 1))) % (2 ^ k) := by rw [h]
        _ = (a * y) % (2 ^ k) := Nat.mod_mod_of_dvd (a * y) hdiv
    have hxy_k : x % (2 ^ k) = y % (2 ^ k) := ih hprev
    have hstep : ∀ u v : Nat, v ≤ u → u % (2 ^ k) = v % (2 ^ k) →
        (a * u) % (2 ^ (k + 1)) = (a * v) % (2 ^ (k + 1)) →
        u % (2 ^ (k + 1)) = v % (2 ^ (k + 1)) := by
      intro u v hvu hmodk hmul
      have hdiff_k : 2 ^ k ∣ (u - v) := by
        refine ⟨u / 2 ^ k - v / 2 ^ k, ?_⟩
        have hu := Nat.div_add_mod u (2 ^ k)
        have hv := Nat.div_add_mod v (2 ^ k)
        have hqle : v / 2 ^ k ≤ u / 2 ^ k := Nat.div_le_div_right hvu
        rw [Nat.mul_sub_left_distrib]
        omega
      rcases hdiff_k with ⟨d, hd⟩
      have hu_eq : u = v + 2 ^ k * d := by omega
      have ha_diff : 2 ^ (k + 1) ∣ a * (2 ^ k * d) := by
        have h1 : (a * v + a * (2 ^ k * d)) % (2 ^ (k + 1)) = (a * v) % (2 ^ (k + 1)) := by
          have : a * u = a * v + a * (2 ^ k * d) := by rw [hu_eq, Nat.mul_add]
          rw [← this]; exact hmul
        have h2 : (a * (2 ^ k * d)) % (2 ^ (k + 1)) = 0 := by
          have hpos : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
          have hadd := Nat.add_mod (a * v) (a * (2 ^ k * d)) (2 ^ (k + 1))
          rw [h1] at hadd
          have hlt1 : (a * v) % (2 ^ (k + 1)) < 2 ^ (k + 1) := Nat.mod_lt _ hpos
          have hlt2 : (a * (2 ^ k * d)) % (2 ^ (k + 1)) < 2 ^ (k + 1) := Nat.mod_lt _ hpos
          by_cases hsum_lt : (a * v) % (2 ^ (k + 1)) + (a * (2 ^ k * d)) % (2 ^ (k + 1)) < 2 ^ (k + 1)
          · rw [Nat.mod_eq_of_lt hsum_lt] at hadd; omega
          · have hsub : ((a * v) % (2 ^ (k + 1)) + (a * (2 ^ k * d)) % (2 ^ (k + 1))) % (2 ^ (k + 1)) =
                (a * v) % (2 ^ (k + 1)) + (a * (2 ^ k * d)) % (2 ^ (k + 1)) - 2 ^ (k + 1) := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hsub] at hadd; omega
        exact Nat.dvd_of_mod_eq_zero h2
      rcases ha_diff with ⟨q, hq⟩
      have hpow : 2 ^ (k + 1) = 2 ^ k * 2 := by rw [Nat.pow_succ]
      have hmul2 : 2 ^ k * (a * d) = 2 ^ k * (2 * q) := by
        have : a * (2 ^ k * d) = 2 ^ k * (a * d) := by ac_rfl
        rw [← this, hq, hpow, Nat.mul_assoc]
      have h2k_pos : 0 < 2 ^ k := Nat.pow_pos (by decide)
      have had : a * d = 2 * q := Nat.eq_of_mul_eq_mul_left h2k_pos hmul2
      have hd_even : d % 2 = 0 := by
        have hmod2 : (a * d) % 2 = 0 := by rw [had]; omega
        rw [Nat.mul_mod, ha] at hmod2
        omega
      refine mod_eq_of_dvd_sub hvu ?_
      refine ⟨d / 2, ?_⟩
      rw [hd, hpow, Nat.mul_assoc]
      congr 1; omega
    rcases Nat.le_total y x with hyx | hxy
    · exact hstep x y hyx hxy_k h
    · exact (hstep y x hxy hxy_k.symm h.symm).symm

private theorem oddRangeProd_shift_symmetric (M mod : Nat) (hM2 : mod ∣ 2 * (M * M)) :
    ∀ (m a : Nat), a + (a + 2 * (2 * m - 1)) = M →
      oddRangeProd (a + M) (2 * m) % mod = oddRangeProd a (2 * m) % mod := by
  intro m
  induction m with
  | zero => intro a _; simp [oddRangeProd]
  | succ m ih =>
    intro a hsum
    have h2m : 2 * (m + 1) = 2 * m + 2 := by omega
    rw [h2m, oddRangeProd_peel_both (a + M) (2 * m), oddRangeProd_peel_both a (2 * m)]
    have hpair : ((a + M) * (a + M + 2 * (2 * m + 1))) % mod =
        (a * (a + 2 * (2 * m + 1))) % mod := by
      let b := a + 2 * (2 * m + 1)
      have hab : a + b = M := by omega
      have hexp : (a + M) * (b + M) = a * b + 2 * (M * M) := by
        calc (a + M) * (b + M)
            = a * (b + M) + M * (b + M) := Nat.add_mul a M (b + M)
          _ = (a * b + a * M) + (M * b + M * M) := by rw [Nat.mul_add a b M, Nat.mul_add M b M]
          _ = a * b + M * (a + b) + M * M := by rw [Nat.mul_add M a b, Nat.mul_comm a M]; omega
          _ = a * b + M * M + M * M := by rw [hab]
          _ = a * b + 2 * (M * M) := by omega
      have harg : a + M + 2 * (2 * m + 1) = b + M := by omega
      rw [harg, hexp]
      rcases hM2 with ⟨q, hq⟩
      rw [hq, Nat.add_mul_mod_self_left]
    rw [Nat.mul_mod, hpair, Nat.mul_mod (a * (a + 2 * (2 * m + 1)))]
    cases m with
    | zero =>
      simp [oddRangeProd]
    | succ m' =>
      have hsum' : (a + 2) + ((a + 2) + 2 * (2 * (m' + 1) - 1)) = M := by omega
      have harg2 : a + M + 2 = (a + 2) + M := by omega
      rw [harg2, ih (a + 2) hsum']

/-- **Theorem (Arbitrary-`r` 2-adic Gauss–Wilson Half-Period Congruence)**:
    For every `r ≥ 4`, `W_{r-1} ≡ 1 + 2^(r-1) (mod 2^(r+1))`. -/
theorem wilsonOdd_half_period_congr (r : Nat) (hr : 4 ≤ r) :
    wilsonOdd (r - 1) % (2 ^ (r + 1)) = (1 + 2 ^ (r - 1)) % (2 ^ (r + 1)) := by
  have haux : ∀ k : Nat, wilsonOdd (k + 3) % (2 ^ (k + 5)) = (1 + 2 ^ (k + 3)) % (2 ^ (k + 5)) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      unfold wilsonOdd
      have hsub1 : (k + 1 + 3) - 1 = k + 3 := by omega
      have hpow_split : 2 ^ (k + 3) = 2 ^ (k + 2) + 2 ^ (k + 2) := by
        rw [Nat.pow_succ 2 (k + 2)]; omega
      rw [hsub1, hpow_split, oddRangeProd_add]
      let M := 2 ^ (k + 3)
      have hshift_arg : 1 + 2 * 2 ^ (k + 2) = 1 + M := by
        show 1 + 2 * 2 ^ (k + 2) = 1 + 2 ^ (k + 3)
        rw [Nat.pow_succ 2 (k + 2)]; omega
      have hlen_even : 2 ^ (k + 2) = 2 * 2 ^ (k + 1) := by
        rw [Nat.pow_succ 2 (k + 1)]; omega
      have hM2_dvd : 2 ^ (k + 6) ∣ 2 * (M * M) := by
        have hpow : 2 * (M * M) = 2 ^ (2 * k + 7) := by
          show 2 * (2 ^ (k + 3) * 2 ^ (k + 3)) = 2 ^ (2 * k + 7)
          rw [← Nat.pow_add, Nat.mul_comm 2, ← Nat.pow_succ]
          congr 1; omega
        rw [hpow]
        exact two_pow_dvd_two_pow (by omega)
      have hsym : oddRangeProd (1 + M) (2 ^ (k + 2)) % (2 ^ (k + 6)) =
          oddRangeProd 1 (2 ^ (k + 2)) % (2 ^ (k + 6)) := by
        rw [hlen_even]
        apply oddRangeProd_shift_symmetric M (2 ^ (k + 6)) hM2_dvd (2 ^ (k + 1)) 1
        have hge : 1 ≤ 2 * 2 ^ (k + 1) := by
          have : 0 < 2 ^ (k + 1) := Nat.pow_pos (by decide)
          omega
        show 1 + (1 + 2 * (2 * 2 ^ (k + 1) - 1)) = 2 ^ (k + 3)
        rw [← hlen_even, Nat.pow_succ 2 (k + 2)]
        omega
      rw [hshift_arg, Nat.mul_mod, hsym, ← Nat.mul_mod]
      have hW_prev : oddRangeProd 1 (2 ^ (k + 2)) = wilsonOdd (k + 3) := by
        unfold wilsonOdd; congr 1
      rw [hW_prev]
      have hih_mod : wilsonOdd (k + 3) % (2 ^ (k + 5)) = 1 + 2 ^ (k + 3) := by
        have hlt : 1 + 2 ^ (k + 3) < 2 ^ (k + 5) := by
          have h1 : 2 ^ (k + 5) = 4 * 2 ^ (k + 3) := by
            rw [Nat.pow_succ 2 (k + 4), Nat.pow_succ 2 (k + 3)]; omega
          have h2 : 1 ≤ 2 ^ (k + 3) := Nat.pow_pos (by decide)
          omega
        rw [ih, Nat.mod_eq_of_lt hlt]
      let W := wilsonOdd (k + 3)
      have hW_eq : W = 1 + M + 2 ^ (k + 5) * (W / 2 ^ (k + 5)) := by
        have hdm := Nat.div_add_mod W (2 ^ (k + 5))
        rw [hih_mod] at hdm
        omega
      let u := W / 2 ^ (k + 5)
      have hsq : W * W = 1 + 2 * M + (M * M + 2 ^ (k + 6) * (u + M * u) + (2 ^ (k + 5) * u) * (2 ^ (k + 5) * u)) := by
        have h1 : W = (1 + M) + 2 ^ (k + 5) * u := hW_eq
        have h2 : 2 * 2 ^ (k + 5) = 2 ^ (k + 6) := by rw [Nat.pow_succ 2 (k + 5)]; omega
        let A := 1 + M
        let B := 2 ^ (k + 5) * u
        have hAB : (A + B) * (A + B) = A * A + 2 * B * A + B * B := by
          calc (A + B) * (A + B)
              = A * (A + B) + B * (A + B) := Nat.add_mul A B (A + B)
            _ = (A * A + A * B) + (B * A + B * B) := by rw [Nat.mul_add A A B, Nat.mul_add B A B]
            _ = A * A + 2 * B * A + B * B := by
                rw [Nat.mul_comm A B, Nat.mul_assoc 2 B A]; omega
        have hA : A * A = 1 + 2 * M + M * M := by
          calc (1 + M) * (1 + M)
              = 1 * (1 + M) + M * (1 + M) := Nat.add_mul 1 M (1 + M)
            _ = (1 + M) + (M + M * M) := by rw [Nat.one_mul, Nat.mul_add M 1 M, Nat.mul_one]
            _ = 1 + 2 * M + M * M := by omega
        have hB : 2 * B * A = 2 ^ (k + 6) * (u + M * u) := by
          calc 2 * (2 ^ (k + 5) * u) * (1 + M)
              = (2 * 2 ^ (k + 5)) * (u * (1 + M)) := by ac_rfl
            _ = 2 ^ (k + 6) * (u + M * u) := by rw [h2, Nat.mul_add u 1 M, Nat.mul_one, Nat.mul_comm u M]
        calc W * W
            = (A + B) * (A + B) := by rw [h1]
          _ = A * A + 2 * B * A + B * B := hAB
          _ = (1 + 2 * M + M * M) + 2 ^ (k + 6) * (u + M * u) + B * B := by rw [hA, hB]
          _ = 1 + 2 * M + (M * M + 2 ^ (k + 6) * (u + M * u) + B * B) := by omega
      have hdvd_rem : 2 ^ (k + 6) ∣
          (M * M + 2 ^ (k + 6) * (u + M * u) + (2 ^ (k + 5) * u) * (2 ^ (k + 5) * u)) := by
        have hd1 : 2 ^ (k + 6) ∣ M * M := by
          have hpow : M * M = 2 ^ (2 * k + 6) := by
            show 2 ^ (k + 3) * 2 ^ (k + 3) = 2 ^ (2 * k + 6)
            rw [← Nat.pow_add]; congr 1; omega
          rw [hpow]; exact two_pow_dvd_two_pow (by omega)
        have hd2 : 2 ^ (k + 6) ∣ 2 ^ (k + 6) * (u + M * u) := Nat.dvd_mul_right _ _
        have hd3 : 2 ^ (k + 6) ∣ (2 ^ (k + 5) * u) * (2 ^ (k + 5) * u) := by
          have h1 : (2 ^ (k + 5) * u) * (2 ^ (k + 5) * u) = (2 ^ (k + 5) * 2 ^ (k + 5)) * (u * u) := by ac_rfl
          rw [h1, ← Nat.pow_add]
          exact Nat.dvd_trans (two_pow_dvd_two_pow (by omega)) (Nat.dvd_mul_right _ _)
        exact Nat.dvd_add (Nat.dvd_add hd1 hd2) hd3
      rcases hdvd_rem with ⟨q, hq⟩
      have h2M : 2 * M = 2 ^ (k + 1 + 3) := by
        show 2 * 2 ^ (k + 3) = 2 ^ (k + 1 + 3)
        have hk4 : k + 1 + 3 = (k + 3) + 1 := by omega
        rw [hk4, Nat.pow_succ 2 (k + 3)]; omega
      have hgoal : (W * W) % 2 ^ (k + 1 + 5) = (1 + 2 ^ (k + 1 + 3)) % 2 ^ (k + 1 + 5) := by
        have hk6 : k + 1 + 5 = k + 6 := by omega
        rw [hk6, hsq, hq, h2M, Nat.add_mul_mod_self_left]
      exact hgoal
  have h1 : r - 1 = (r - 4) + 3 := by omega
  have h2 : r + 1 = (r - 4) + 5 := by omega
  rw [h1, h2]
  exact haux (r - 4)

private theorem halfPeriodRatio_step4 (r n : Nat) (hr : 4 ≤ r) (hn : n % 2 = 1) :
    halfPeriodRatio (n + 4) r % (2 ^ (r + 1)) = halfPeriodRatio n r % (2 ^ (r + 1)) := by
  unfold halfPeriodRatio
  let k := 2 ^ (r - 2)
  let M := 2 ^ (r - 1)
  have h2k : 2 * k = M := by
    show 2 * 2 ^ (r - 2) = 2 ^ (r - 1)
    have hsub : r - 1 = (r - 2) + 1 := by omega
    rw [hsub, Nat.pow_succ 2 (r - 2)]; omega
  -- Two-step telescoping: (n+2)(n+4) * Q(n+4) = Q(n) * (n+2+M)(n+4+M)
  have htele1 : (n + 2) * oddRangeProd (n + 4) k = oddRangeProd (n + 2) k * (n + 2 + M) := by
    have := oddRangeProd_step_telescope (n + 2) k
    rw [h2k] at this
    exact this
  have htele2 : (n + 4) * oddRangeProd (n + 6) k = oddRangeProd (n + 4) k * (n + 4 + M) := by
    have := oddRangeProd_step_telescope (n + 4) k
    rw [h2k] at this
    exact this
  have htele : ((n + 2) * (n + 4)) * oddRangeProd (n + 6) k =
      ((n + 2 + M) * (n + 4 + M)) * oddRangeProd (n + 2) k := by
    calc ((n + 2) * (n + 4)) * oddRangeProd (n + 6) k
        = (n + 2) * ((n + 4) * oddRangeProd (n + 6) k) := by ac_rfl
      _ = (n + 2) * (oddRangeProd (n + 4) k * (n + 4 + M)) := by rw [htele2]
      _ = ((n + 2) * oddRangeProd (n + 4) k) * (n + 4 + M) := by ac_rfl
      _ = (oddRangeProd (n + 2) k * (n + 2 + M)) * (n + 4 + M) := by rw [htele1]
      _ = ((n + 2 + M) * (n + 4 + M)) * oddRangeProd (n + 2) k := by ac_rfl
  -- (n+2+M)(n+4+M) ≡ (n+2)(n+4) (mod 2^(r+1)) because 4 ∣ (2n+6) and 2^(r+1) ∣ M^2
  have hfac : ((n + 2 + M) * (n + 4 + M)) % (2 ^ (r + 1)) =
      ((n + 2) * (n + 4)) % (2 ^ (r + 1)) := by
    have hexp : (n + 2 + M) * (n + 4 + M) =
        (n + 2) * (n + 4) + (M * (2 * n + 6) + M * M) := by
      calc (n + 2 + M) * (n + 4 + M)
          = (n + 2) * (n + 4 + M) + M * (n + 4 + M) := Nat.add_mul (n + 2) M (n + 4 + M)
        _ = ((n + 2) * (n + 4) + (n + 2) * M) + (M * (n + 4) + M * M) := by
            rw [Nat.mul_add (n + 2) (n + 4) M, Nat.mul_add M (n + 4) M]
        _ = (n + 2) * (n + 4) + (M * ((n + 2) + (n + 4)) + M * M) := by
            rw [Nat.mul_add M (n + 2) (n + 4), Nat.mul_comm (n + 2) M]; omega
        _ = (n + 2) * (n + 4) + (M * (2 * n + 6) + M * M) := by
            have : (n + 2) + (n + 4) = 2 * n + 6 := by omega
            rw [this]
    have hd1 : 2 ^ (r + 1) ∣ M * (2 * n + 6) := by
      refine ⟨(n + 3) / 2, ?_⟩
      have h4 : 2 ^ (r + 1) = M * 4 := by
        show 2 ^ (r + 1) = 2 ^ (r - 1) * 4
        have : r + 1 = (r - 1) + 2 := by omega
        rw [this, Nat.pow_add]
      rw [h4, Nat.mul_assoc]; congr 1; omega
    have hd2 : 2 ^ (r + 1) ∣ M * M := by
      have hpow : M * M = 2 ^ (2 * r - 2) := by
        show 2 ^ (r - 1) * 2 ^ (r - 1) = 2 ^ (2 * r - 2)
        rw [← Nat.pow_add]; congr 1; omega
      rw [hpow]; exact two_pow_dvd_two_pow (by omega)
    rcases Nat.dvd_add hd1 hd2 with ⟨q, hq⟩
    rw [hexp, hq, Nat.add_mul_mod_self_left]
  have hmul : (((n + 2) * (n + 4)) * oddRangeProd (n + 6) k) % (2 ^ (r + 1)) =
      (((n + 2) * (n + 4)) * oddRangeProd (n + 2) k) % (2 ^ (r + 1)) := by
    rw [htele, Nat.mul_mod, hfac, ← Nat.mul_mod]
  have hodd : ((n + 2) * (n + 4)) % 2 = 1 := by
    have h1 : (n + 2) % 2 = 1 := by omega
    have h2 : (n + 4) % 2 = 1 := by omega
    rw [Nat.mul_mod, h1, h2]
  have harg : n + 4 + 2 = n + 6 := by omega
  rw [harg]
  exact mul_mod_two_pow_cancel hodd (r + 1) hmul

/-- **Theorem (Exact Half-Period Ratio Formula mod `2^(r+1)`)**:
    For every `r ≥ 4` and every odd `n`,
    `Q(n, r) ≡ 1 + 2^r (mod 2^(r+1))` if `n ≡ 1 (mod 4)`, and
    `Q(n, r) ≡ 1 + 2^(r-1) (mod 2^(r+1))` if `n ≡ 3 (mod 4)`. -/
theorem halfPeriodRatio_mod_two_pow_succ (r n : Nat) (hr : 4 ≤ r) (hn : n % 2 = 1) :
    halfPeriodRatio n r % (2 ^ (r + 1)) =
      if n % 4 = 1 then (1 + 2 ^ r) % (2 ^ (r + 1))
      else (1 + 2 ^ (r - 1)) % (2 ^ (r + 1)) := by
  let M := 2 ^ (r - 1)
  have h2M : 2 * M = 2 ^ r := by
    show 2 * 2 ^ (r - 1) = 2 ^ r
    have : r = (r - 1) + 1 := by omega
    conv => rhs; rw [this, Nat.pow_succ]
    omega
  have hM2_dvd : 2 ^ (r + 1) ∣ M * M := by
    have hpow : M * M = 2 ^ (2 * r - 2) := by
      show 2 ^ (r - 1) * 2 ^ (r - 1) = 2 ^ (2 * r - 2)
      rw [← Nat.pow_add]; congr 1; omega
    rw [hpow]; exact two_pow_dvd_two_pow (by omega)
  have h4M : 4 * M = 2 ^ (r + 1) := by
    show 4 * 2 ^ (r - 1) = 2 ^ (r + 1)
    have : r + 1 = (r - 1) + 2 := by omega
    rw [this, Nat.pow_add]; omega
  -- Base n = 1: Q(1, r) = (1 + M) * W_{r-1} ≡ (1+M)^2 ≡ 1 + 2M = 1 + 2^r (mod 2^(r+1))
  have hbase1 : halfPeriodRatio 1 r % (2 ^ (r + 1)) = (1 + 2 ^ r) % (2 ^ (r + 1)) := by
    unfold halfPeriodRatio
    have htele := oddRangeProd_step_telescope 1 (2 ^ (r - 2))
    have h2k : 2 * 2 ^ (r - 2) = M := by
      show 2 * 2 ^ (r - 2) = 2 ^ (r - 1)
      have : r - 1 = (r - 2) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hW : oddRangeProd 1 (2 ^ (r - 2)) = wilsonOdd (r - 1) := by
      unfold wilsonOdd; congr 1
    rw [Nat.one_mul, h2k, hW] at htele
    rw [htele, Nat.mul_mod, wilsonOdd_half_period_congr r hr, ← Nat.mul_mod]
    have hexp : (1 + M) * (1 + M) = (1 + 2 ^ r) + M * M := by
      calc (1 + M) * (1 + M)
          = 1 * (1 + M) + M * (1 + M) := Nat.add_mul 1 M (1 + M)
        _ = (1 + M) + (M + M * M) := by rw [Nat.one_mul, Nat.mul_add M 1 M, Nat.mul_one]
        _ = (1 + 2 * M) + M * M := by omega
        _ = (1 + 2 ^ r) + M * M := by rw [h2M]
    rcases hM2_dvd with ⟨q, hq⟩
    rw [hexp, hq, Nat.add_mul_mod_self_left]
  -- Base n = 3: 3 * Q(3, r) = (3 + M) * Q(1, r) ≡ 3 * (1 + M) (mod 2^(r+1))
  have hbase3 : halfPeriodRatio 3 r % (2 ^ (r + 1)) = (1 + M) % (2 ^ (r + 1)) := by
    unfold halfPeriodRatio
    have htele := oddRangeProd_step_telescope 3 (2 ^ (r - 2))
    have h2k : 2 * 2 ^ (r - 2) = M := by
      show 2 * 2 ^ (r - 2) = 2 ^ (r - 1)
      have : r - 1 = (r - 2) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    rw [h2k] at htele
    have hQ1 : oddRangeProd 3 (2 ^ (r - 2)) = halfPeriodRatio 1 r := rfl
    have hmul : (3 * oddRangeProd 5 (2 ^ (r - 2))) % (2 ^ (r + 1)) =
        (3 * (1 + M)) % (2 ^ (r + 1)) := by
      rw [htele, hQ1, Nat.mul_mod, hbase1, ← Nat.mul_mod]
      have hexp : (1 + 2 ^ r) * (3 + M) = 3 * (1 + M) + (2 ^ (r + 1) + 2 * (M * M)) := by
        rw [← h2M, ← h4M]
        calc (1 + 2 * M) * (3 + M)
            = 1 * (3 + M) + (2 * M) * (3 + M) := Nat.add_mul 1 (2 * M) (3 + M)
          _ = (3 + M) + ((2 * M) * 3 + (2 * M) * M) := by rw [Nat.one_mul, Nat.mul_add (2 * M) 3 M]
          _ = 3 * (1 + M) + (4 * M + 2 * (M * M)) := by
              rw [Nat.mul_assoc 2 M M, Nat.mul_add 3 1 M]; omega
      have hdvd : 2 ^ (r + 1) ∣ (2 ^ (r + 1) + 2 * (M * M)) := by
        refine Nat.dvd_add (Nat.dvd_refl _) ?_
        rcases hM2_dvd with ⟨t, ht⟩
        exact ⟨2 * t, by rw [ht]; ac_rfl⟩
      rcases hdvd with ⟨q, hq⟩
      rw [hexp, hq, Nat.add_mul_mod_self_left]
    exact mul_mod_two_pow_cancel (by decide) (r + 1) hmul
  -- Induction on q = n / 4
  have hper : ∀ base : Nat, base % 2 = 1 → ∀ q : Nat,
      halfPeriodRatio (base + 4 * q) r % (2 ^ (r + 1)) = halfPeriodRatio base r % (2 ^ (r + 1)) := by
    intro base hb q
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : base + 4 * (q + 1) = (base + 4 * q) + 4 := by omega
      rw [heq, halfPeriodRatio_step4 r (base + 4 * q) hr (by omega), ih]
  by_cases h1 : n % 4 = 1
  · simp only [h1, ↓reduceIte]
    have heq : n = 1 + 4 * (n / 4) := by omega
    rw [heq, hper 1 (by decide) (n / 4), hbase1]
  · simp only [h1, ↓reduceIte]
    have h3 : n % 4 = 3 := by omega
    have heq : n = 3 + 4 * (n / 4) := by omega
    rw [heq, hper 3 (by decide) (n / 4), hbase3]

/-- **Theorem (Arbitrary-`r` 2-adic Periodicity of Odd Double Factorials)**:
    For every `r ≥ 3` and every odd `n`, `(n + 2^r)!! ≡ n!! (mod 2^r)`. -/
theorem df_odd_periodic_two_pow (r n : Nat) (hr : 3 ≤ r) (hn : n % 2 = 1) :
    doubleFactorial (n + 2 ^ r) % (2 ^ r) = doubleFactorial n % (2 ^ r) := by
  by_cases hr3 : r = 3
  · subst hr3; exact df_odd_step8_mod8 n hn
  · have hr4 : 4 ≤ r := by omega
    have hsplit : n + 2 ^ r = (n + 2 ^ (r - 1)) + 2 ^ (r - 1) := by
      have : r = (r - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
      omega
    have h2k : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
      have : r - 1 = (r - 2) + 1 := by omega
      rw [this, Nat.pow_succ]; omega
    have hhalf_step : ∀ x : Nat, x % 2 = 1 →
        doubleFactorial (x + 2 ^ (r - 1)) = doubleFactorial x * halfPeriodRatio x r := by
      intro x _
      rw [h2k, doubleFactorial_add_two_mul_oddRange]; rfl
    have hodd_mid : (n + 2 ^ (r - 1)) % 2 = 1 := by
      have hdvd2 : 2 ∣ 2 ^ (r - 1) := by
        have : r - 1 = (r - 2) + 1 := by omega
        rw [this, Nat.pow_succ]; exact Nat.dvd_mul_left _ _
      rcases hdvd2 with ⟨t, ht⟩; omega
    have hmod4_mid : (n + 2 ^ (r - 1)) % 4 = n % 4 := by
      have hdvd4 : 4 ∣ 2 ^ (r - 1) := by
        have : r - 1 = (r - 3) + 2 := by omega
        rw [this, Nat.pow_add]; exact Nat.dvd_mul_left _ _
      rcases hdvd4 with ⟨t, ht⟩; omega
    rw [hsplit, hhalf_step (n + 2 ^ (r - 1)) hodd_mid, hhalf_step n hn, Nat.mul_assoc]
    have hdiv : 2 ^ r ∣ 2 ^ (r + 1) := two_pow_dvd_two_pow (by omega)
    have hQ : ∀ x : Nat, x % 2 = 1 →
        halfPeriodRatio x r % (2 ^ r) =
          if x % 4 = 1 then 1 % (2 ^ r) else (1 + 2 ^ (r - 1)) % (2 ^ r) := by
      intro x hx
      calc halfPeriodRatio x r % (2 ^ r)
          = (halfPeriodRatio x r % (2 ^ (r + 1))) % (2 ^ r) := (Nat.mod_mod_of_dvd _ hdiv).symm
        _ = (if x % 4 = 1 then (1 + 2 ^ r) % (2 ^ (r + 1)) else (1 + 2 ^ (r - 1)) % (2 ^ (r + 1))) % (2 ^ r) := by
            rw [halfPeriodRatio_mod_two_pow_succ r x hr4 hx]
        _ = if x % 4 = 1 then 1 % (2 ^ r) else (1 + 2 ^ (r - 1)) % (2 ^ r) := by
            split
            · rw [Nat.mod_mod_of_dvd _ hdiv, Nat.add_mod_right]
            · rw [Nat.mod_mod_of_dvd _ hdiv]
    rw [Nat.mul_mod (doubleFactorial n), Nat.mul_mod (halfPeriodRatio n r),
      hQ n hn, hQ (n + 2 ^ (r - 1)) hodd_mid, hmod4_mid]
    by_cases h4 : n % 4 = 1
    · simp only [h4, ↓reduceIte]
      have h11 : (1 % 2 ^ r * (1 % 2 ^ r)) % 2 ^ r = 1 % 2 ^ r := by
        rw [← Nat.mul_mod, Nat.one_mul]
      rw [h11, ← Nat.mul_mod, Nat.mul_one]
    · simp only [h4, ↓reduceIte]
      have hsq : ((1 + 2 ^ (r - 1)) * (1 + 2 ^ (r - 1))) % (2 ^ r) = 1 % (2 ^ r) := by
        have h2M : 2 * 2 ^ (r - 1) = 2 ^ r := by
          have : r = (r - 1) + 1 := by omega
          conv => rhs; rw [this, Nat.pow_succ]
          omega
        have hexp : (1 + 2 ^ (r - 1)) * (1 + 2 ^ (r - 1)) =
            1 + (2 ^ r + 2 ^ (r - 1) * 2 ^ (r - 1)) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, ← h2M]; omega
        have hdvd : 2 ^ r ∣ (2 ^ r + 2 ^ (r - 1) * 2 ^ (r - 1)) := by
          refine Nat.dvd_add (Nat.dvd_refl _) ?_
          rw [← Nat.pow_add]
          exact two_pow_dvd_two_pow (by omega)
        rcases hdvd with ⟨q, hq⟩
        rw [hexp, hq, Nat.add_mul_mod_self_left]
      have hsq2 : ((1 + 2 ^ (r - 1)) % 2 ^ r * ((1 + 2 ^ (r - 1)) % 2 ^ r)) % 2 ^ r = 1 % 2 ^ r := by
        rw [← Nat.mul_mod]; exact hsq
      rw [hsq2, ← Nat.mul_mod, Nat.mul_one]

/-- **2-adic Lifting Theorem (Case `n ≡ 3 mod 8`)**:
    For every `r ≥ 4` and `n ≡ 3 (mod 8)`, `(n + 2^(r-1))!! ≡ n!! + 2^(r-1) (mod 2^r)`. -/
theorem df_odd_lifting_mod3 (r n : Nat) (hr : 4 ≤ r) (hn : n % 8 = 3) :
    doubleFactorial (n + 2 ^ (r - 1)) % (2 ^ r) =
      (doubleFactorial n + 2 ^ (r - 1)) % (2 ^ r) := by
  have h2k : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
    have : r - 1 = (r - 2) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  rw [h2k, doubleFactorial_add_two_mul_oddRange]
  have hQ : oddRangeProd (n + 2) (2 ^ (r - 2)) % (2 ^ r) = (1 + 2 ^ (r - 1)) % (2 ^ r) := by
    have hdiv : 2 ^ r ∣ 2 ^ (r + 1) := two_pow_dvd_two_pow (by omega)
    have h1 := halfPeriodRatio_mod_two_pow_succ r n hr (by omega)
    have h4 : n % 4 ≠ 1 := by omega
    simp only [h4, ↓reduceIte] at h1
    calc halfPeriodRatio n r % (2 ^ r)
        = (halfPeriodRatio n r % (2 ^ (r + 1))) % (2 ^ r) := (Nat.mod_mod_of_dvd _ hdiv).symm
      _ = ((1 + 2 ^ (r - 1)) % (2 ^ (r + 1))) % (2 ^ r) := by rw [h1]
      _ = (1 + 2 ^ (r - 1)) % (2 ^ r) := Nat.mod_mod_of_dvd _ hdiv
  rw [Nat.mul_mod, hQ, ← Nat.mul_mod, Nat.mul_add, Nat.mul_one]
  have hodd : doubleFactorial n % 2 = 1 := doubleFactorial_odd_is_odd n (by omega)
  have heq : doubleFactorial n * 2 ^ (r - 1) = 2 ^ (r - 1) + 2 ^ r * (doubleFactorial n / 2) := by
    have h2 : 2 ^ r = 2 ^ (r - 1) * 2 := by
      have : r = (r - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
    have hdf : doubleFactorial n = 1 + 2 * (doubleFactorial n / 2) := by omega
    calc doubleFactorial n * 2 ^ (r - 1)
        = (1 + 2 * (doubleFactorial n / 2)) * 2 ^ (r - 1) := by rw [← hdf]
      _ = 2 ^ (r - 1) + (2 ^ (r - 1) * 2) * (doubleFactorial n / 2) := by
          rw [Nat.add_mul, Nat.one_mul]; ac_rfl
      _ = 2 ^ (r - 1) + 2 ^ r * (doubleFactorial n / 2) := by rw [← h2]
  rw [heq, ← Nat.add_assoc, Nat.add_mul_mod_self_left, ← h2k]

/-- **2-adic Lifting Theorem (Case `n ≡ 5 mod 8`, half-period invariance)**:
    For every `r ≥ 4` and `n ≡ 5 (mod 8)`, `(n + 2^(r-1))!! ≡ n!! (mod 2^r)`. -/
theorem df_odd_lifting_mod5_half (r n : Nat) (hr : 4 ≤ r) (hn : n % 8 = 5) :
    doubleFactorial (n + 2 ^ (r - 1)) % (2 ^ r) = doubleFactorial n % (2 ^ r) := by
  have h2k : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
    have : r - 1 = (r - 2) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  rw [h2k, doubleFactorial_add_two_mul_oddRange]
  have hQ : oddRangeProd (n + 2) (2 ^ (r - 2)) % (2 ^ r) = 1 % (2 ^ r) := by
    have hdiv : 2 ^ r ∣ 2 ^ (r + 1) := two_pow_dvd_two_pow (by omega)
    have h1 := halfPeriodRatio_mod_two_pow_succ r n hr (by omega)
    have h4 : n % 4 = 1 := by omega
    simp only [h4, ↓reduceIte] at h1
    calc halfPeriodRatio n r % (2 ^ r)
        = (halfPeriodRatio n r % (2 ^ (r + 1))) % (2 ^ r) := (Nat.mod_mod_of_dvd _ hdiv).symm
      _ = ((1 + 2 ^ r) % (2 ^ (r + 1))) % (2 ^ r) := by rw [h1]
      _ = (1 + 2 ^ r) % (2 ^ r) := Nat.mod_mod_of_dvd _ hdiv
      _ = 1 % (2 ^ r) := Nat.add_mod_right 1 (2 ^ r)
  rw [Nat.mul_mod, hQ, ← Nat.mul_mod, Nat.mul_one]

/-- **2-adic Lifting Theorem (Case `n ≡ 5 mod 8`, quarter-period flip)**:
    For every `r ≥ 5` and `n ≡ 5 (mod 8)`, `(n + 2^(r-2))!! ≡ n!! + 2^(r-1) (mod 2^r)`. -/
theorem df_odd_lifting_mod5_quarter (r n : Nat) (hr : 5 ≤ r) (hn : n % 8 = 5) :
    doubleFactorial (n + 2 ^ (r - 2)) % (2 ^ r) =
      (doubleFactorial n + 2 ^ (r - 1)) % (2 ^ r) := by
  have h2k : 2 ^ (r - 2) = 2 * 2 ^ (r - 3) := by
    have : r - 2 = (r - 3) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  rw [h2k, doubleFactorial_add_two_mul_oddRange]
  have hQ : oddRangeProd (n + 2) (2 ^ (r - 3)) % (2 ^ r) = (1 + 2 ^ (r - 1)) % (2 ^ r) := by
    have h1 := halfPeriodRatio_mod_two_pow_succ (r - 1) n (by omega) (by omega)
    have h4 : n % 4 = 1 := by omega
    simp only [h4, ↓reduceIte] at h1
    have hs1 : (r - 1) + 1 = r := by omega
    have hs2 : (r - 1) - 2 = r - 3 := by omega
    rw [hs1] at h1
    unfold halfPeriodRatio at h1
    rw [hs2] at h1
    exact h1
  rw [Nat.mul_mod, hQ, ← Nat.mul_mod, Nat.mul_add, Nat.mul_one]
  have hodd : doubleFactorial n % 2 = 1 := doubleFactorial_odd_is_odd n (by omega)
  have heq : doubleFactorial n * 2 ^ (r - 1) = 2 ^ (r - 1) + 2 ^ r * (doubleFactorial n / 2) := by
    have h2 : 2 ^ r = 2 ^ (r - 1) * 2 := by
      have : r = (r - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
    have hdf : doubleFactorial n = 1 + 2 * (doubleFactorial n / 2) := by omega
    calc doubleFactorial n * 2 ^ (r - 1)
        = (1 + 2 * (doubleFactorial n / 2)) * 2 ^ (r - 1) := by rw [← hdf]
      _ = 2 ^ (r - 1) + (2 ^ (r - 1) * 2) * (doubleFactorial n / 2) := by
          rw [Nat.add_mul, Nat.one_mul]; ac_rfl
      _ = 2 ^ (r - 1) + 2 ^ r * (doubleFactorial n / 2) := by rw [← h2]
  rw [heq, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

private theorem mod_two_mul_cases {x u M : Nat} (hM : 0 < M)
    (hu : u < 2 * M) (hmod : x % M = u % M) :
    x % (2 * M) = u ∨ (x + M) % (2 * M) = u := by
  have hdivM : M ∣ (2 * M) := Nat.dvd_mul_left M 2
  have hlt1 : x % (2 * M) < 2 * M := Nat.mod_lt x (by omega)
  have h1 : (x % (2 * M)) % M = u % M := by
    rw [Nat.mod_mod_of_dvd _ hdivM]; exact hmod
  -- Both x % (2*M) and u lie in [0, 2M) and agree mod M
  have hsplit : ∀ a : Nat, a < 2 * M → a = a % M ∨ a = a % M + M := by
    intro a ha
    by_cases h : a < M
    · left; exact (Nat.mod_eq_of_lt h).symm
    · right
      have hsub : a % M = a - M := by
        rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
      omega
  have hflip_eq : (x + M) % (2 * M) = if x % (2 * M) < M then x % (2 * M) + M else x % (2 * M) - M := by
    rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : M < 2 * M)]
    split
    · exact Nat.mod_eq_of_lt (by omega)
    · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega
  rcases hsplit (x % (2 * M)) hlt1 with hx | hx <;> rcases hsplit u hu with hu' | hu'
  · left; omega
  · right; rw [hflip_eq]; split <;> omega
  · right; rw [hflip_eq]; split <;> omega
  · left; omega

private theorem add_mod_two_mul_ne {x M : Nat} (hM : 0 < M) :
    (x + M) % (2 * M) ≠ x % (2 * M) := by
  have hlt : x % (2 * M) < 2 * M := Nat.mod_lt x (by omega)
  rw [Nat.add_mod, Nat.mod_eq_of_lt (by omega : M < 2 * M)]
  by_cases h : x % (2 * M) < M
  · rw [Nat.mod_eq_of_lt (by omega)]; omega
  · rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]; omega

/-- **Bijectivity on `n ≡ 3 (mod 8)` (`∀ r ≥ 5`)**:
    For every `r ≥ 5` and every `u < 2^r` with `u ≡ 3 (mod 8)`, there exists a UNIQUE
    `n < 2^r` with `n ≡ 3 (mod 8)` such that `n!! ≡ u (mod 2^r)`. -/
theorem df_mod3_bijective_two_pow (r : Nat) (hr : 5 ≤ r) :
    ∀ u : Nat, u < 2 ^ r → u % 8 = 3 →
      ∃ n : Nat, n < 2 ^ r ∧ n % 8 = 3 ∧ doubleFactorial n % (2 ^ r) = u ∧
        ∀ n' : Nat, n' < 2 ^ r → n' % 8 = 3 → doubleFactorial n' % (2 ^ r) = u → n' = n := by
  have haux : ∀ k : Nat, ∀ u : Nat, u < 2 ^ (k + 5) → u % 8 = 3 →
      ∃ n : Nat, n < 2 ^ (k + 5) ∧ n % 8 = 3 ∧ doubleFactorial n % (2 ^ (k + 5)) = u ∧
        ∀ n' : Nat, n' < 2 ^ (k + 5) → n' % 8 = 3 → doubleFactorial n' % (2 ^ (k + 5)) = u → n' = n := by
    intro k
    induction k with
    | zero =>
      have h5 : ∀ u : Fin 32, u.val % 8 = 3 →
          ∃ n : Fin 32, n.val % 8 = 3 ∧ doubleFactorial n.val % 32 = u.val ∧
            ∀ n' : Fin 32, n'.val % 8 = 3 → doubleFactorial n'.val % 32 = u.val → n' = n := by decide
      intro u hu h8
      rcases h5 ⟨u, hu⟩ h8 with ⟨⟨n, hn⟩, hn8, hndf, huniq⟩
      refine ⟨n, hn, hn8, hndf, ?_⟩
      intro n' hn' hn'8 hn'df
      have := huniq ⟨n', hn'⟩ hn'8 hn'df
      exact congrArg Fin.val this
    | succ k ih =>
      intro u hu h8
      let M := 2 ^ (k + 5)
      have h2M : 2 ^ (k + 1 + 5) = 2 * M := by
        show 2 ^ (k + 6) = 2 * 2 ^ (k + 5); rw [Nat.pow_succ]; omega
      have hM_dvd8 : 8 ∣ M := show 2 ^ 3 ∣ 2 ^ (k + 5) from two_pow_dvd_two_pow (by omega)
      have hM_pos : 0 < M := Nat.pow_pos (by decide)
      have hu_mod8 : (u % M) % 8 = 3 := by
        rw [Nat.mod_mod_of_dvd u hM_dvd8]; exact h8
      rcases ih (u % M) (Nat.mod_lt u hM_pos) hu_mod8 with ⟨n₀, hn₀_lt, hn₀_8, hn₀_df, hn₀_uniq⟩
      have hlift : doubleFactorial (n₀ + M) % (2 * M) = (doubleFactorial n₀ + M) % (2 * M) := by
        have := df_odd_lifting_mod3 (k + 1 + 5) n₀ (by omega) hn₀_8
        simpa [h2M, M] using this
      have hdivM : M ∣ (2 * M) := Nat.dvd_mul_left M 2
      have hcases : doubleFactorial n₀ % (2 * M) = u ∨
          (doubleFactorial n₀ + M) % (2 * M) = u :=
        mod_two_mul_cases hM_pos (by rw [← h2M]; exact hu) hn₀_df
      have hmust : ∀ n' : Nat, n' < 2 * M → n' % 8 = 3 → doubleFactorial n' % (2 * M) = u →
          n' = n₀ ∨ n' = n₀ + M := by
        intro n' hn' hn'8 hn'df
        have hred : doubleFactorial (n' % M) % M = u % M := by
          have hper : doubleFactorial n' % M = doubleFactorial (n' % M) % M := by
            by_cases hlt : n' < M
            · rw [Nat.mod_eq_of_lt hlt]
            · have hsub : n' % M = n' - M := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              have heq : n' = n' % M + M := by omega
              conv => lhs; rw [heq]
              exact df_odd_periodic_two_pow (k + 5) (n' % M) (by omega) (by
                have : (n' % M) % 8 = 3 := by rw [Nat.mod_mod_of_dvd _ hM_dvd8]; exact hn'8
                omega)
          calc doubleFactorial (n' % M) % M
              = doubleFactorial n' % M := hper.symm
            _ = (doubleFactorial n' % (2 * M)) % M := (Nat.mod_mod_of_dvd _ hdivM).symm
            _ = u % M := by rw [hn'df]
        have hn'_mod8 : (n' % M) % 8 = 3 := by rw [Nat.mod_mod_of_dvd _ hM_dvd8]; exact hn'8
        have heq_mod : n' % M = n₀ := hn₀_uniq (n' % M) (Nat.mod_lt _ hM_pos) hn'_mod8 hred
        by_cases hlt : n' < M
        · left; rw [Nat.mod_eq_of_lt hlt] at heq_mod; exact heq_mod
        · right
          have hsub : n' % M = n' - M := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      rcases hcases with hmatch | hflip
      · refine ⟨n₀, by rw [h2M]; omega, hn₀_8, by rw [h2M]; exact hmatch, ?_⟩
        intro n' hn' hn'8 hn'df
        rw [h2M] at hn' hn'df
        rcases hmust n' hn' hn'8 hn'df with rfl | rfl
        · rfl
        · rw [hlift] at hn'df
          exact absurd (hn'df.trans hmatch.symm) (add_mod_two_mul_ne hM_pos)
      · have hn1_8 : (n₀ + M) % 8 = 3 := by
          rcases hM_dvd8 with ⟨t, ht⟩; omega
        refine ⟨n₀ + M, by rw [h2M]; omega, hn1_8, by rw [h2M, hlift]; exact hflip, ?_⟩
        intro n' hn' hn'8 hn'df
        rw [h2M] at hn' hn'df
        rcases hmust n' hn' hn'8 hn'df with rfl | rfl
        · exact absurd (hflip.trans hn'df.symm) (add_mod_two_mul_ne hM_pos)
        · rfl
  have hr_eq : r = (r - 5) + 5 := by omega
  rw [hr_eq]
  exact haux (r - 5)

/-- **Exact 2-to-1 Surjectivity on `n ≡ 5 (mod 8)` (`∀ r ≥ 5`)**:
    For every `r ≥ 5` and every `u < 2^r` with `u ≡ 15 (mod 16)`, there exists a UNIQUE
    `n₀ < 2^(r-1)` with `n₀ ≡ 5 (mod 8)` such that `n₀!! ≡ u (mod 2^r)` (and hence the
    fibers of `n ↦ n!! mod 2^r` on `{n < 2^r | n ≡ 5 mod 8}` are exact pairs `{n₀, n₀ + 2^(r-1)}`). -/
theorem df_mod5_bijective_half_two_pow (r : Nat) (hr : 5 ≤ r) :
    ∀ u : Nat, u < 2 ^ r → u % 16 = 15 →
      ∃ n₀ : Nat, n₀ < 2 ^ (r - 1) ∧ n₀ % 8 = 5 ∧ doubleFactorial n₀ % (2 ^ r) = u ∧
        ∀ n' : Nat, n' < 2 ^ (r - 1) → n' % 8 = 5 → doubleFactorial n' % (2 ^ r) = u → n' = n₀ := by
  have haux : ∀ k : Nat, ∀ u : Nat, u < 2 ^ (k + 5) → u % 16 = 15 →
      ∃ n₀ : Nat, n₀ < 2 ^ (k + 4) ∧ n₀ % 8 = 5 ∧ doubleFactorial n₀ % (2 ^ (k + 5)) = u ∧
        ∀ n' : Nat, n' < 2 ^ (k + 4) → n' % 8 = 5 → doubleFactorial n' % (2 ^ (k + 5)) = u → n' = n₀ := by
    intro k
    induction k with
    | zero =>
      have h5 : ∀ u : Fin 32, u.val % 16 = 15 →
          ∃ n : Fin 16, n.val % 8 = 5 ∧ doubleFactorial n.val % 32 = u.val ∧
            ∀ n' : Fin 16, n'.val % 8 = 5 → doubleFactorial n'.val % 32 = u.val → n' = n := by decide
      intro u hu h16
      rcases h5 ⟨u, hu⟩ h16 with ⟨⟨n, hn⟩, hn8, hndf, huniq⟩
      refine ⟨n, hn, hn8, hndf, ?_⟩
      intro n' hn' hn'8 hn'df
      exact congrArg Fin.val (huniq ⟨n', hn'⟩ hn'8 hn'df)
    | succ k ih =>
      intro u hu h16
      let H := 2 ^ (k + 4)
      let M := 2 ^ (k + 5)
      have hM_eq : M = 2 * H := by
        show 2 ^ (k + 5) = 2 * 2 ^ (k + 4); rw [Nat.pow_succ]; omega
      have h2M : 2 ^ (k + 1 + 5) = 2 * M := by
        show 2 ^ (k + 6) = 2 * 2 ^ (k + 5); rw [Nat.pow_succ]; omega
      have hH_dvd8 : 8 ∣ H := show 2 ^ 3 ∣ 2 ^ (k + 4) from two_pow_dvd_two_pow (by omega)
      have hM_dvd16 : 16 ∣ M := show 2 ^ 4 ∣ 2 ^ (k + 5) from two_pow_dvd_two_pow (by omega)
      have hM_pos : 0 < M := Nat.pow_pos (by decide)
      have hH_pos : 0 < H := Nat.pow_pos (by decide)
      have hu_mod16 : (u % M) % 16 = 15 := by rw [Nat.mod_mod_of_dvd u hM_dvd16]; exact h16
      rcases ih (u % M) (Nat.mod_lt u hM_pos) hu_mod16 with ⟨n₀, hn₀_lt, hn₀_8, hn₀_df, hn₀_uniq⟩
      have hlift : doubleFactorial (n₀ + H) % (2 * M) = (doubleFactorial n₀ + M) % (2 * M) := by
        have := df_odd_lifting_mod5_quarter (k + 1 + 5) n₀ (by omega) hn₀_8
        simpa [h2M, M, H] using this
      have hdivM : M ∣ (2 * M) := Nat.dvd_mul_left M 2
      have hcases : doubleFactorial n₀ % (2 * M) = u ∨
          (doubleFactorial n₀ + M) % (2 * M) = u :=
        mod_two_mul_cases hM_pos (by rw [← h2M]; exact hu) hn₀_df
      have hmust : ∀ n' : Nat, n' < M → n' % 8 = 5 → doubleFactorial n' % (2 * M) = u →
          n' = n₀ ∨ n' = n₀ + H := by
        intro n' hn' hn'8 hn'df
        have hn'_mod8 : (n' % H) % 8 = 5 := by rw [Nat.mod_mod_of_dvd _ hH_dvd8]; exact hn'8
        have hred : doubleFactorial (n' % H) % M = u % M := by
          have hhalf : doubleFactorial n' % M = doubleFactorial (n' % H) % M := by
            by_cases hlt : n' < H
            · rw [Nat.mod_eq_of_lt hlt]
            · have hsub : n' % H = n' - H := by
                rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
              have heq : n' = n' % H + H := by omega
              conv => lhs; rw [heq]
              have := df_odd_lifting_mod5_half (k + 5) (n' % H) (by omega) hn'_mod8
              simpa [M, H] using this
          calc doubleFactorial (n' % H) % M
              = doubleFactorial n' % M := hhalf.symm
            _ = (doubleFactorial n' % (2 * M)) % M := (Nat.mod_mod_of_dvd _ hdivM).symm
            _ = u % M := by rw [hn'df]
        have heq_mod : n' % H = n₀ := hn₀_uniq (n' % H) (Nat.mod_lt _ hH_pos) hn'_mod8 hred
        by_cases hlt : n' < H
        · left; rw [Nat.mod_eq_of_lt hlt] at heq_mod; exact heq_mod
        · right
          have hsub : n' % H = n' - H := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
      rcases hcases with hmatch | hflip
      · refine ⟨n₀, by show n₀ < M; omega, hn₀_8, by rw [h2M]; exact hmatch, ?_⟩
        intro n' hn' hn'8 hn'df
        rw [h2M] at hn'df
        rcases hmust n' hn' hn'8 hn'df with rfl | rfl
        · rfl
        · rw [hlift] at hn'df
          exact absurd (hn'df.trans hmatch.symm) (add_mod_two_mul_ne hM_pos)
      · have hn1_8 : (n₀ + H) % 8 = 5 := by rcases hH_dvd8 with ⟨t, ht⟩; omega
        refine ⟨n₀ + H, by show n₀ + H < M; omega, hn1_8, by rw [h2M, hlift]; exact hflip, ?_⟩
        intro n' hn' hn'8 hn'df
        rw [h2M] at hn'df
        rcases hmust n' hn' hn'8 hn'df with rfl | rfl
        · exact absurd (hflip.trans hn'df.symm) (add_mod_two_mul_ne hM_pos)
        · rfl
  have hr_eq : r = (r - 5) + 5 := by omega
  have hr1_eq : r - 1 = (r - 5) + 4 := by omega
  rw [hr1_eq, hr_eq]
  exact haux (r - 5)

/-! ## Part 9B: Hensel Lifting, Squares mod `2^s`, and Exact `43/48` 2-adic Haar Survival Formula (`∀ r ≥ 6`) -/

/-- Decidable predicate: `a` is a quadratic residue modulo `m`. -/
def isSqMod (a m : Nat) : Bool :=
  (List.range m).any (fun x => (x * x) % m == a % m)

/-- Exact count of quadratic residues in `{0, 1, ..., m - 1}` modulo `m`. -/
def squaresMod (m : Nat) : Nat :=
  ((List.range m).filter (fun a => isSqMod a m)).length

/-- Exact count of odd residues `n ∈ {0, ..., 2^r - 1}` surviving the `2`-adic square test
    `n!! + 1 ≡ □ (mod 2^r)`. -/
def dfOddSurvivors (r : Nat) : Nat :=
  ((List.range (2 ^ r)).filter (fun n => n % 2 == 1 && isSqMod (doubleFactorial n + 1) (2 ^ r))).length

private theorem isSqMod_iff {a m : Nat} (hm : 0 < m) :
    isSqMod a m = true ↔ ∃ x : Nat, (x * x) % m = a % m := by
  unfold isSqMod
  rw [List.any_eq_true]
  constructor
  · rintro ⟨x, _, hbeq⟩
    exact ⟨x, beq_iff_eq.mp hbeq⟩
  · rintro ⟨x, hx⟩
    refine ⟨x % m, List.mem_range.mpr (Nat.mod_lt x hm), beq_iff_eq.mpr ?_⟩
    rw [← Nat.mul_mod, hx]

private theorem isSqMod_congr {a b m : Nat} (hm : 0 < m) (h : a % m = b % m) :
    isSqMod a m = isSqMod b m := by
  apply Bool.eq_iff_iff.mpr
  rw [isSqMod_iff hm, isSqMod_iff hm, h]

private theorem not_isSqMod_of_mod8_eq2 {a r : Nat} (hr : 3 ≤ r) (h8 : a % 8 = 2) :
    isSqMod a (2 ^ r) = false := by
  cases h : isSqMod a (2 ^ r) with
  | false => rfl
  | true =>
    exfalso
    have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
    rcases (isSqMod_iff hpos).mp h with ⟨x, hx⟩
    have hdiv : 8 ∣ 2 ^ r := show 2 ^ 3 ∣ 2 ^ r from two_pow_dvd_two_pow hr
    have hmod8 : (x * x) % 8 = 2 := by
      calc (x * x) % 8
          = ((x * x) % (2 ^ r)) % 8 := (Nat.mod_mod_of_dvd _ hdiv).symm
        _ = (a % (2 ^ r)) % 8 := by rw [hx]
        _ = a % 8 := Nat.mod_mod_of_dvd _ hdiv
        _ = 2 := h8
    have hsq8 : ∀ y < 8, (y * y) % 8 ≠ 2 := by decide
    have hred : ((x % 8) * (x % 8)) % 8 = 2 := by rw [← Nat.mul_mod]; exact hmod8
    exact hsq8 (x % 8) (Nat.mod_lt x (by decide)) hred

/-- **Hensel Lifting for Odd Squares modulo `2^s` (`∀ s ≥ 3`)**:
    An odd integer `u` is a quadratic residue modulo `2^s` (`s ≥ 3`) if and only if
    `u ≡ 1 (mod 8)`. -/
theorem hensel_odd_sq_mod_two_pow (s u : Nat) (hs : 3 ≤ s) (hu : u % 2 = 1) :
    (∃ x : Nat, (x * x) % (2 ^ s) = u % (2 ^ s)) ↔ u % 8 = 1 := by
  constructor
  · rintro ⟨x, hx⟩
    have hdiv : 8 ∣ 2 ^ s := show 2 ^ 3 ∣ 2 ^ s from two_pow_dvd_two_pow hs
    have hmod8 : (x * x) % 8 = u % 8 := by
      calc (x * x) % 8
          = ((x * x) % (2 ^ s)) % 8 := (Nat.mod_mod_of_dvd _ hdiv).symm
        _ = (u % (2 ^ s)) % 8 := by rw [hx]
        _ = u % 8 := Nat.mod_mod_of_dvd _ hdiv
    have hcheck : ∀ y < 8, ((y * y) % 8) % 2 = 1 → (y * y) % 8 = 1 := by decide
    have hred : ((x % 8) * (x % 8)) % 8 = u % 8 := by rw [← Nat.mul_mod]; exact hmod8
    rw [← hred]
    exact hcheck (x % 8) (Nat.mod_lt x (by decide)) (by rw [hred]; omega)
  · intro h8
    have haux : ∀ k : Nat, ∃ x : Nat, (x * x) % (2 ^ (k + 3)) = u % (2 ^ (k + 3)) := by
      intro k
      induction k with
      | zero =>
        refine ⟨1, ?_⟩
        show 1 % 8 = u % 8
        omega
      | succ k ih =>
        rcases ih with ⟨x, hx⟩
        let M := 2 ^ (k + 3)
        have h2M : 2 ^ (k + 1 + 3) = 2 * M := by
          show 2 ^ (k + 4) = 2 * 2 ^ (k + 3)
          rw [Nat.pow_succ 2 (k + 3)]; omega
        have hM_pos : 0 < M := Nat.pow_pos (by decide)
        have hu_modM : (u % (2 * M)) % M = u % M :=
          Nat.mod_mod_of_dvd u (Nat.dvd_mul_left M 2)
        have hcases : (x * x) % (2 * M) = u % (2 * M) ∨
            (x * x + M) % (2 * M) = u % (2 * M) :=
          mod_two_mul_cases hM_pos (Nat.mod_lt u (by omega)) (hx.trans hu_modM.symm)
        rcases hcases with hmatch | hflip
        · exact ⟨x, by rw [h2M]; exact hmatch⟩
        · have hx_odd : x % 2 = 1 := by
            have hdiv2 : 2 ∣ M := show 2 ^ 1 ∣ 2 ^ (k + 3) from two_pow_dvd_two_pow (by omega)
            have hx2 : (x * x) % 2 = 1 := by
              calc (x * x) % 2
                  = ((x * x) % M) % 2 := (Nat.mod_mod_of_dvd _ hdiv2).symm
                _ = (u % M) % 2 := by rw [hx]
                _ = u % 2 := Nat.mod_mod_of_dvd _ hdiv2
                _ = 1 := hu
            rw [Nat.mul_mod] at hx2
            cases hmod : x % 2 with
            | zero => simp [hmod] at hx2
            | succ m => omega
          let h := 2 ^ (k + 2)
          have h2h : 2 * h = M := by
            show 2 * 2 ^ (k + 2) = 2 ^ (k + 3)
            rw [Nat.pow_succ 2 (k + 2)]; omega
          refine ⟨x + h, ?_⟩
          rw [h2M]
          have hexp : (x + h) * (x + h) = (x * x + M) + (2 * M * (x / 2) + h * h) := by
            have hx_eq : x = 1 + 2 * (x / 2) := by omega
            calc (x + h) * (x + h)
                = x * (x + h) + h * (x + h) := Nat.add_mul x h (x + h)
              _ = (x * x + x * h) + (h * x + h * h) := by rw [Nat.mul_add x x h, Nat.mul_add h x h]
              _ = x * x + (2 * h) * x + h * h := by
                  rw [Nat.mul_comm x h, Nat.mul_assoc 2 h x]; omega
              _ = x * x + M * (1 + 2 * (x / 2)) + h * h := by rw [h2h, ← hx_eq]
              _ = x * x + (M + M * (2 * (x / 2))) + h * h := by rw [Nat.mul_add M 1, Nat.mul_one]
              _ = (x * x + M) + (2 * M * (x / 2) + h * h) := by
                  have : M * (2 * (x / 2)) = 2 * M * (x / 2) := by ac_rfl
                  rw [this]; omega
          have hdvd_h2 : 2 * M ∣ h * h := by
            rw [← h2M]
            have hpow : h * h = 2 ^ (2 * k + 4) := by
              show 2 ^ (k + 2) * 2 ^ (k + 2) = 2 ^ (2 * k + 4)
              rw [← Nat.pow_add]; congr 1; omega
            rw [hpow]
            exact two_pow_dvd_two_pow (by omega)
          have hdvd_rem : 2 * M ∣ (2 * M * (x / 2) + h * h) :=
            Nat.dvd_add (Nat.dvd_mul_right _ _) hdvd_h2
          rcases hdvd_rem with ⟨q, hq⟩
          rw [hexp, hq, Nat.add_mul_mod_self_left, hflip]
    have hs_eq : s = (s - 3) + 3 := by omega
    rw [hs_eq]
    exact haux (s - 3)

private theorem isSqMod_four_mul (s a : Nat) (_hs : 1 ≤ s) :
    isSqMod (4 * a) (2 ^ (s + 2)) = isSqMod a (2 ^ s) := by
  have hpos1 : 0 < 2 ^ (s + 2) := Nat.pow_pos (by decide)
  have hpos2 : 0 < 2 ^ s := Nat.pow_pos (by decide)
  have h4pow : 2 ^ (s + 2) = 4 * 2 ^ s := by
    rw [Nat.pow_add, Nat.mul_comm]
  apply Bool.eq_iff_iff.mpr
  rw [isSqMod_iff hpos1, isSqMod_iff hpos2, h4pow]
  constructor
  · rintro ⟨x, hx⟩
    have hx_even : x % 2 = 0 := by
      have hdiv4 : 4 ∣ 4 * 2 ^ s := Nat.dvd_mul_right 4 _
      have hmod4 : (x * x) % 4 = 0 := by
        calc (x * x) % 4
            = ((x * x) % (4 * 2 ^ s)) % 4 := (Nat.mod_mod_of_dvd _ hdiv4).symm
          _ = ((4 * a) % (4 * 2 ^ s)) % 4 := by rw [hx]
          _ = (4 * a) % 4 := Nat.mod_mod_of_dvd _ hdiv4
          _ = 0 := Nat.mul_mod_right 4 a
      rw [Nat.mul_mod] at hmod4
      have hcheck : ∀ y < 4, (y * y) % 4 = 0 → y % 2 = 0 := by decide
      have : (x % 4) % 2 = 0 := hcheck (x % 4) (Nat.mod_lt x (by decide)) hmod4
      omega
    refine ⟨x / 2, ?_⟩
    have hx2 : x * x = 4 * ((x / 2) * (x / 2)) := by
      have hx_eq : x = 2 * (x / 2) := by omega
      calc x * x
          = (2 * (x / 2)) * (2 * (x / 2)) := by rw [← hx_eq]
        _ = 2 * (2 * ((x / 2) * (x / 2))) := by ac_rfl
        _ = 4 * ((x / 2) * (x / 2)) := by omega
    rw [hx2, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left] at hx
    exact Nat.eq_of_mul_eq_mul_left (by decide : 0 < 4) hx
  · rintro ⟨y, hy⟩
    refine ⟨2 * y, ?_⟩
    have hxy : (2 * y) * (2 * y) = 4 * (y * y) := by
      calc (2 * y) * (2 * y) = 2 * (2 * (y * y)) := by ac_rfl
        _ = 4 * (y * y) := by omega
    rw [hxy, Nat.mul_mod_mul_left, Nat.mul_mod_mul_left, hy]

private theorem isSqMod_sixteen_mul (r a : Nat) (hr : 5 ≤ r) :
    isSqMod (16 * a) (2 ^ r) = isSqMod a (2 ^ (r - 4)) := by
  have h1 : r = ((r - 4) + 2) + 2 := by omega
  have h16 : 16 * a = 4 * (4 * a) := by omega
  rw [h16]
  conv => lhs; rw [h1]
  rw [isSqMod_four_mul ((r - 4) + 2) (4 * a) (by omega),
      isSqMod_four_mul (r - 4) a (by omega)]

/-! ### Pure Lean 4 List-Bijection Counting Engine (Zero Mathlib) -/

private theorem length_le_of_nodup_subset :
    ∀ (l₁ l₂ : List Nat), l₁.Nodup → (∀ x, x ∈ l₁ → x ∈ l₂) → l₁.length ≤ l₂.length := by
  intro l₁
  induction l₁ with
  | nil => intro _ _ _; exact Nat.zero_le _
  | cons a tl ih =>
    intro l₂ hnd hsub
    have ha_mem : a ∈ l₂ := hsub a (List.mem_cons_self ..)
    have hpair := List.pairwise_cons.mp hnd
    have htl_nd : tl.Nodup := hpair.2
    have ha_not_tl : a ∉ tl := fun h => hpair.1 a h rfl
    let l₂' := l₂.erase a
    have htl_sub : ∀ x, x ∈ tl → x ∈ l₂' := by
      intro x hx
      have hne : x ≠ a := fun h => ha_not_tl (h ▸ hx)
      exact (List.mem_erase_of_ne hne).mpr (hsub x (List.mem_cons_of_mem a hx))
    have hle := ih l₂' htl_nd htl_sub
    have herase : l₂'.length + 1 = l₂.length := by
      rw [List.length_erase_of_mem ha_mem]
      have hpos : 0 < l₂.length := List.length_pos_of_mem ha_mem
      omega
    simp only [List.length_cons]
    omega

private theorem nodup_map_of_inj {f : Nat → Nat} :
    ∀ (l : List Nat), l.Nodup →
      (∀ x, x ∈ l → ∀ y, y ∈ l → f x = f y → x = y) →
      (l.map f).Nodup := by
  intro l
  induction l with
  | nil => intro _ _; simp
  | cons a tl ih =>
    intro hnd hinj
    have hpair := List.pairwise_cons.mp hnd
    have htl_nd : (tl.map f).Nodup := ih hpair.2 (fun x hx y hy hxy =>
      hinj x (List.mem_cons_of_mem a hx) y (List.mem_cons_of_mem a hy) hxy)
    rw [List.map_cons, List.nodup_cons]
    refine ⟨?_, htl_nd⟩
    intro hmem
    rcases List.mem_map.mp hmem with ⟨b, hb_mem, hfb⟩
    have hba : b = a := hinj b (List.mem_cons_of_mem a hb_mem) a (List.mem_cons_self ..) hfb
    exact hpair.1 b hb_mem hba.symm

private theorem length_eq_of_bij {l₁ l₂ : List Nat} (f : Nat → Nat)
    (hnd₁ : l₁.Nodup) (hnd₂ : l₂.Nodup)
    (hmap : ∀ x, x ∈ l₁ → f x ∈ l₂)
    (hinj : ∀ x, x ∈ l₁ → ∀ y, y ∈ l₁ → f x = f y → x = y)
    (hsurj : ∀ y, y ∈ l₂ → ∃ x, x ∈ l₁ ∧ f x = y) :
    l₁.length = l₂.length := by
  have hmap_nd : (l₁.map f).Nodup := nodup_map_of_inj l₁ hnd₁ hinj
  have hle1 : (l₁.map f).length ≤ l₂.length := by
    refine length_le_of_nodup_subset (l₁.map f) l₂ hmap_nd ?_
    intro y hy
    rcases List.mem_map.mp hy with ⟨x, hx, rfl⟩
    exact hmap x hx
  have hle2 : l₂.length ≤ (l₁.map f).length := by
    refine length_le_of_nodup_subset l₂ (l₁.map f) hnd₂ ?_
    intro y hy
    rcases hsurj y hy with ⟨x, hx, rfl⟩
    exact List.mem_map.mpr ⟨x, hx, rfl⟩
  rw [List.length_map] at hle1 hle2
  omega

private theorem filter_length_partition (l : List Nat) (p q : Nat → Bool) :
    (l.filter p).length =
      (l.filter (fun x => p x && q x)).length +
      (l.filter (fun x => p x && !q x)).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    cases hp : p a <;> cases hq : q a <;> simp [hp, hq, ih] <;> omega

private theorem filter_length_congr (l : List Nat) (p q : Nat → Bool)
    (h : ∀ x, x ∈ l → p x = q x) :
    (l.filter p).length = (l.filter q).length := by
  induction l with
  | nil => simp
  | cons a tl ih =>
    have ha : p a = q a := h a (List.mem_cons_self ..)
    have htl := ih (fun x hx => h x (List.mem_cons_of_mem a hx))
    simp only [List.filter_cons, ha]
    cases q a <;> simp [htl]

/-- **Recurrence for Squares modulo `2^s` (`∀ s ≥ 1`)**:
    `squaresMod (2^(s+2)) = 2^(s-1) + squaresMod (2^s)`. -/
theorem squaresMod_two_pow_step (s : Nat) (hs : 1 ≤ s) :
    squaresMod (2 ^ (s + 2)) = 2 ^ (s - 1) + squaresMod (2 ^ s) := by
  unfold squaresMod
  rw [filter_length_partition (List.range (2 ^ (s + 2)))
      (fun a => isSqMod a (2 ^ (s + 2))) (fun a => a % 2 == 1)]
  have hpos : 0 < 2 ^ (s + 2) := Nat.pow_pos (by decide)
  -- Odd squares mod 2^(s+2): exact bijection with List.range (2^(s-1)) via t ↦ 8*t + 1
  have hodd :
      ((List.range (2 ^ (s + 2))).filter (fun a => isSqMod a (2 ^ (s + 2)) && (a % 2 == 1))).length =
      2 ^ (s - 1) := by
    have hlen : (List.range (2 ^ (s - 1))).length = 2 ^ (s - 1) := List.length_range
    rw [← hlen]
    symm
    refine length_eq_of_bij (fun t => 8 * t + 1) List.nodup_range
      (List.nodup_range.filter _) ?_ ?_ ?_
    · intro t ht
      rw [List.mem_range] at ht
      have h8pow : 8 * 2 ^ (s - 1) = 2 ^ (s + 2) := by
        have : s + 2 = (s - 1) + 3 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      rw [List.mem_filter, List.mem_range]
      refine ⟨by omega, ?_⟩
      have hsq : isSqMod (8 * t + 1) (2 ^ (s + 2)) = true := by
        rw [isSqMod_iff hpos]
        exact (hensel_odd_sq_mod_two_pow (s + 2) (8 * t + 1) (by omega) (by omega)).mpr (by omega)
      simp [hsq, (by omega : (8 * t + 1) % 2 = 1)]
    · intro x _ y _ hxy; omega
    · intro a ha
      rw [List.mem_filter, List.mem_range, Bool.and_eq_true, beq_iff_eq] at ha
      rcases ha with ⟨ha_lt, hsq, ha_odd⟩
      have h8 : a % 8 = 1 :=
        (hensel_odd_sq_mod_two_pow (s + 2) a (by omega) ha_odd).mp ((isSqMod_iff hpos).mp hsq)
      have h8pow : 8 * 2 ^ (s - 1) = 2 ^ (s + 2) := by
        have : s + 2 = (s - 1) + 3 := by omega
        rw [this, Nat.pow_add, Nat.mul_comm]
      refine ⟨a / 8, List.mem_range.mpr (by omega), by omega⟩
  -- Even squares mod 2^(s+2): exact bijection with squares mod 2^s via t ↦ 4*t
  have heven :
      ((List.range (2 ^ (s + 2))).filter (fun a => isSqMod a (2 ^ (s + 2)) && !(a % 2 == 1))).length =
      ((List.range (2 ^ s)).filter (fun t => isSqMod t (2 ^ s))).length := by
    symm
    have h4pow : 4 * 2 ^ s = 2 ^ (s + 2) := by
      rw [Nat.pow_add, Nat.mul_comm]
    refine length_eq_of_bij (fun t => 4 * t) (List.nodup_range.filter _)
      (List.nodup_range.filter _) ?_ ?_ ?_
    · intro t ht
      rw [List.mem_filter, List.mem_range] at ht ⊢
      refine ⟨by omega, ?_⟩
      rw [Bool.and_eq_true, isSqMod_four_mul s t hs]
      refine ⟨ht.2, ?_⟩
      have : (4 * t) % 2 = 0 := by omega
      simp [this]
    · intro x _ y _ hxy; omega
    · intro a ha
      rw [List.mem_filter, List.mem_range, Bool.and_eq_true] at ha
      rcases ha with ⟨ha_lt, hsq, hnotodd⟩
      have ha_even : a % 2 = 0 := by
        cases h2 : a % 2 == 1 with
        | true => simp [h2] at hnotodd
        | false =>
          have : a % 2 ≠ 1 := by intro heq; simp [heq] at h2
          omega
      have ha_mod4 : a % 4 = 0 := by
        rcases (isSqMod_iff hpos).mp hsq with ⟨x, hx⟩
        have hdiv4 : 4 ∣ 2 ^ (s + 2) := show 2 ^ 2 ∣ 2 ^ (s + 2) from two_pow_dvd_two_pow (by omega)
        have hmod4 : (x * x) % 4 = a % 4 := by
          calc (x * x) % 4
              = ((x * x) % (2 ^ (s + 2))) % 4 := (Nat.mod_mod_of_dvd _ hdiv4).symm
            _ = (a % (2 ^ (s + 2))) % 4 := by rw [hx]
            _ = a % 4 := Nat.mod_mod_of_dvd _ hdiv4
        have hx4 : ((x % 4) * (x % 4)) % 4 = a % 4 := by rw [← Nat.mul_mod]; exact hmod4
        have hcheck : ∀ y < 4, ((y * y) % 4) % 2 = 0 → (y * y) % 4 = 0 := by decide
        rw [← hx4]
        exact hcheck (x % 4) (Nat.mod_lt x (by decide)) (by rw [hx4]; omega)
      refine ⟨a / 4, ?_, by omega⟩
      rw [List.mem_filter, List.mem_range]
      refine ⟨by omega, ?_⟩
      have ha_eq : a = 4 * (a / 4) := by omega
      rw [← isSqMod_four_mul s (a / 4) hs, ← ha_eq]
      exact hsq
  rw [hodd, heven]

/-- **Closed Form for Squares modulo `2^s` (`∀ s ≥ 2`)**:
    `3 * squaresMod (2^s) = 2^(s-1) + (if s % 2 = 0 then 4 else 5)`. -/
theorem squaresMod_two_pow_closed_form (s : Nat) (hs : 2 ≤ s) :
    3 * squaresMod (2 ^ s) = 2 ^ (s - 1) + if s % 2 = 0 then 4 else 5 := by
  have haux : ∀ k : Nat,
      (3 * squaresMod (2 ^ (2 * k + 2)) = 2 ^ (2 * k + 1) + 4) ∧
      (3 * squaresMod (2 ^ (2 * k + 3)) = 2 ^ (2 * k + 2) + 5) := by
    intro k
    induction k with
    | zero => decide
    | succ k ih =>
      constructor
      · have heq : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
        rw [heq, squaresMod_two_pow_step (2 * k + 2) (by omega)]
        have hsub : 2 * k + 2 - 1 = 2 * k + 1 := by omega
        have hpow : 2 ^ (2 * (k + 1) + 1) = 4 * 2 ^ (2 * k + 1) := by
          have : 2 * (k + 1) + 1 = (2 * k + 1) + 2 := by omega
          rw [this, Nat.pow_add, Nat.mul_comm]
        rw [hsub, Nat.mul_add, ih.1, hpow]; omega
      · have heq : 2 * (k + 1) + 3 = (2 * k + 3) + 2 := by omega
        rw [heq, squaresMod_two_pow_step (2 * k + 3) (by omega)]
        have hsub : 2 * k + 3 - 1 = 2 * k + 2 := by omega
        have hpow : 2 ^ (2 * (k + 1) + 2) = 4 * 2 ^ (2 * k + 2) := by
          have : 2 * (k + 1) + 2 = (2 * k + 2) + 2 := by omega
          rw [this, Nat.pow_add, Nat.mul_comm]
        rw [hsub, Nat.mul_add, ih.2, hpow]; omega
  by_cases hev : s % 2 = 0
  · simp only [hev, ↓reduceIte]
    have hs1 : s = 2 * ((s - 2) / 2) + 2 := by omega
    have hs2 : s - 1 = 2 * ((s - 2) / 2) + 1 := by omega
    rw [hs2]
    conv => lhs; rw [hs1]
    exact (haux ((s - 2) / 2)).1
  · simp only [hev, ↓reduceIte]
    have hs1 : s = 2 * ((s - 3) / 2) + 3 := by omega
    have hs2 : s - 1 = 2 * ((s - 3) / 2) + 2 := by omega
    rw [hs2]
    conv => lhs; rw [hs1]
    exact (haux ((s - 3) / 2)).2

private theorem df_mod8_of_mod8 (n : Nat) (hodd : n % 2 = 1) :
    doubleFactorial n % 8 =
      if n % 8 = 3 then 3 else if n % 8 = 5 then 7 else 1 := by
  have hper : ∀ base : Nat, base % 2 = 1 → ∀ q : Nat,
      doubleFactorial (base + 8 * q) % 8 = doubleFactorial base % 8 := by
    intro base hb q
    induction q with
    | zero => simp
    | succ q ih =>
      have heq : base + 8 * (q + 1) = (base + 8 * q) + 8 := by omega
      rw [heq, df_odd_step8_mod8 (base + 8 * q) (by omega), ih]
  have hcases : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
  rcases hcases with h1 | h3 | h5 | h7
  · have heq : n = 1 + 8 * (n / 8) := by omega
    rw [heq, hper 1 (by decide) (n / 8)]; simp; decide
  · have heq : n = 3 + 8 * (n / 8) := by omega
    rw [heq, hper 3 (by decide) (n / 8)]; simp; decide
  · have heq : n = 5 + 8 * (n / 8) := by omega
    rw [heq, hper 5 (by decide) (n / 8)]; simp; decide
  · have heq : n = 7 + 8 * (n / 8) := by omega
    rw [heq, hper 7 (by decide) (n / 8)]; simp; decide

private theorem df_mod16_of_mod8_eq5 (n : Nat) (h5 : n % 8 = 5) :
    doubleFactorial n % 16 = 15 := by
  have hstep : ∀ q : Nat, doubleFactorial (5 + 8 * q) % 16 = 15 := by
    intro q
    induction q with
    | zero => decide
    | succ q ih =>
      have heq : 5 + 8 * (q + 1) = (5 + 8 * q) + 2 ^ (4 - 1) := by omega
      rw [heq]
      have hlift := df_odd_lifting_mod5_half 4 (5 + 8 * q) (by omega) (by omega)
      simpa using hlift.trans ih
  have heq : n = 5 + 8 * (n / 8) := by omega
  rw [heq]
  exact hstep (n / 8)

/-- **Exact 2-adic Survival Decomposition (`∀ r ≥ 6`)**:
    For every `r ≥ 6`, the exact number of odd residues `n < 2^r` satisfying
    `n!! + 1 ≡ □ (mod 2^r)` decomposes into `2^(r-5)` survivors with `n ≡ 3 (mod 8)` plus
    `2 * squaresMod (2^(r-4))` survivors with `n ≡ 5 (mod 8)`. -/
theorem df_2adic_survival_decomp (r : Nat) (hr : 6 ≤ r) :
    dfOddSurvivors r = 2 ^ (r - 5) + 2 * squaresMod (2 ^ (r - 4)) := by
  unfold dfOddSurvivors
  have hpos : 0 < 2 ^ r := Nat.pow_pos (by decide)
  rw [filter_length_partition (List.range (2 ^ r))
      (fun n => n % 2 == 1 && isSqMod (doubleFactorial n + 1) (2 ^ r))
      (fun n => n % 8 == 3)]
  -- Part 1: n ≡ 3 (mod 8) contributes exactly 2^(r-5) survivors
  have hpart3 :
      ((List.range (2 ^ r)).filter (fun n =>
        (n % 2 == 1 && isSqMod (doubleFactorial n + 1) (2 ^ r)) && (n % 8 == 3))).length =
      2 ^ (r - 5) := by
    have hlen : (List.range (2 ^ (r - 5))).length = 2 ^ (r - 5) := List.length_range
    rw [← hlen]
    have h32pow : 32 * 2 ^ (r - 5) = 2 ^ r := by
      have : r = (r - 5) + 5 := by omega
      conv => rhs; rw [this, Nat.pow_add]
      ac_rfl
    have h4pow : 4 * 2 ^ (r - 2) = 2 ^ r := by
      have : r = (r - 2) + 2 := by omega
      conv => rhs; rw [this, Nat.pow_add]
      ac_rfl
    have hr2_eq : r = (r - 2) + 2 := by omega
    refine length_eq_of_bij (fun n => (doubleFactorial n % (2 ^ r)) / 32)
      (List.nodup_range.filter _) List.nodup_range ?_ ?_ ?_
    · intro n hn
      rw [List.mem_filter, List.mem_range] at hn
      rw [List.mem_range]
      have hlt : doubleFactorial n % (2 ^ r) < 2 ^ r := Nat.mod_lt _ hpos
      omega
    · intro n₁ hn₁ n₂ hn₂ hfeq
      rw [List.mem_filter, List.mem_range] at hn₁ hn₂
      have hn₁_lt : n₁ < 2 ^ r := hn₁.1
      have hn₂_lt : n₂ < 2 ^ r := hn₂.1
      have hn₁_8 : n₁ % 8 = 3 := by
        have := (Bool.and_eq_true _ _).mp hn₁.2
        exact beq_iff_eq.mp this.2
      have hn₂_8 : n₂ % 8 = 3 := by
        have := (Bool.and_eq_true _ _).mp hn₂.2
        exact beq_iff_eq.mp this.2
      have hsq₁ : isSqMod (doubleFactorial n₁ + 1) (2 ^ r) = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hn₁.2).1).2
      have hsq₂ : isSqMod (doubleFactorial n₂ + 1) (2 ^ r) = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hn₂.2).1).2
      have hmod32 : ∀ n : Nat, n % 8 = 3 → isSqMod (doubleFactorial n + 1) (2 ^ r) = true →
          (doubleFactorial n % (2 ^ r)) % 32 = 3 := by
        intro n hn8 hsq
        let u := doubleFactorial n % (2 ^ r)
        have hu8 : u % 8 = 3 := by
          have hdiv8 : 8 ∣ 2 ^ r := show 2 ^ 3 ∣ 2 ^ r from two_pow_dvd_two_pow (by omega)
          rw [Nat.mod_mod_of_dvd _ hdiv8, df_mod8_of_mod8 n (by omega)]
          simp [hn8]
        have hsq_u : isSqMod (u + 1) (2 ^ r) = true := by
          rw [← isSqMod_congr hpos (a := doubleFactorial n + 1) (b := u + 1)]
          · exact hsq
          · rw [Nat.add_mod, Nat.add_mod u 1, Nat.mod_mod]
        have hu1_eq : u + 1 = 4 * ((u + 1) / 4) := by omega
        have hsq_k : isSqMod ((u + 1) / 4) (2 ^ (r - 2)) = true := by
          rw [← isSqMod_four_mul (r - 2) ((u + 1) / 4) (by omega), ← hr2_eq, ← hu1_eq]
          exact hsq_u
        have hk8 : ((u + 1) / 4) % 8 = 1 :=
          (hensel_odd_sq_mod_two_pow (r - 2) ((u + 1) / 4) (by omega) (by omega)).mp
            ((isSqMod_iff (Nat.pow_pos (by decide))).mp hsq_k)
        omega
      have hm1 := hmod32 n₁ hn₁_8 hsq₁
      have hm2 := hmod32 n₂ hn₂_8 hsq₂
      have hu_eq : doubleFactorial n₁ % (2 ^ r) = doubleFactorial n₂ % (2 ^ r) := by omega
      have hdiv8 : 8 ∣ 2 ^ r := show 2 ^ 3 ∣ 2 ^ r from two_pow_dvd_two_pow (by omega)
      have hu1_8 : (doubleFactorial n₁ % (2 ^ r)) % 8 = 3 := by
        rw [Nat.mod_mod_of_dvd _ hdiv8, df_mod8_of_mod8 n₁ (by omega)]; simp [hn₁_8]
      rcases df_mod3_bijective_two_pow r (by omega) (doubleFactorial n₁ % (2 ^ r))
          (Nat.mod_lt _ hpos) hu1_8 with ⟨n₀, _, _, _, huniq⟩
      have h1 : n₁ = n₀ := huniq n₁ hn₁_lt hn₁_8 rfl
      have h2 : n₂ = n₀ := huniq n₂ hn₂_lt hn₂_8 hu_eq.symm
      exact h1.trans h2.symm
    · intro t ht
      rw [List.mem_range] at ht
      let u := 32 * t + 3
      have hu_lt : u < 2 ^ r := by omega
      have hu_8 : u % 8 = 3 := by omega
      rcases df_mod3_bijective_two_pow r (by omega) u hu_lt hu_8 with ⟨n, hn_lt, hn_8, hndf, _⟩
      have hsq_u : isSqMod (u + 1) (2 ^ r) = true := by
        have hu1 : u + 1 = 4 * (8 * t + 1) := by omega
        rw [hu1]
        conv => lhs; rw [hr2_eq]
        rw [isSqMod_four_mul (r - 2) (8 * t + 1) (by omega),
            isSqMod_iff (Nat.pow_pos (by decide))]
        exact (hensel_odd_sq_mod_two_pow (r - 2) (8 * t + 1) (by omega) (by omega)).mpr (by omega)
      have hsq_n : isSqMod (doubleFactorial n + 1) (2 ^ r) = true := by
        rw [isSqMod_congr hpos (a := doubleFactorial n + 1) (b := u + 1)]
        · exact hsq_u
        · rw [Nat.add_mod, hndf, Nat.add_mod u 1, Nat.mod_eq_of_lt hu_lt]
      refine ⟨n, ?_, ?_⟩
      · rw [List.mem_filter, List.mem_range]
        refine ⟨hn_lt, ?_⟩
        simp [hn_8, hsq_n, (by omega : n % 2 = 1)]
      · rw [hndf]; omega
  -- Part 2: all other odd survivors must satisfy n ≡ 5 (mod 8)
  have hpart5_eq :
      ((List.range (2 ^ r)).filter (fun n =>
        (n % 2 == 1 && isSqMod (doubleFactorial n + 1) (2 ^ r)) && !(n % 8 == 3))).length =
      ((List.range (2 ^ r)).filter (fun n =>
        n % 8 == 5 && isSqMod (doubleFactorial n + 1) (2 ^ r))).length := by
    apply filter_length_congr
    intro n _
    cases hodd : (n % 2 == 1) with
    | false =>
      have hn_ne5 : (n % 8 == 5) = false := by
        have : n % 2 ≠ 1 := by intro h; simp [h] at hodd
        have : n % 8 ≠ 5 := by omega
        exact beq_false_of_ne this
      simp [hn_ne5]
    | true =>
      have hn_odd : n % 2 = 1 := beq_iff_eq.mp hodd
      have hcases : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
      rcases hcases with h1 | h3 | h5 | h7
      · have hmod8 : (doubleFactorial n + 1) % 8 = 2 := by
          have hd := df_mod8_of_mod8 n hn_odd
          simp [h1] at hd; omega
        have hfalse := not_isSqMod_of_mod8_eq2 (r := r) (by omega) hmod8
        simp [h1, hfalse]
      · simp [h3]
      · simp [h5]
      · have hmod8 : (doubleFactorial n + 1) % 8 = 2 := by
          have hd := df_mod8_of_mod8 n hn_odd
          simp [h7] at hd; omega
        have hfalse := not_isSqMod_of_mod8_eq2 (r := r) (by omega) hmod8
        simp [h7, hfalse]
  -- Split n ≡ 5 (mod 8) into lower half [0, 2^(r-1)) and upper half [2^(r-1), 2^r)
  let H := 2 ^ (r - 1)
  have h2H : 2 ^ r = 2 * H := by
    show 2 ^ r = 2 * 2 ^ (r - 1)
    have : r = (r - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    omega
  have hH_dvd8 : 8 ∣ H := show 2 ^ 3 ∣ 2 ^ (r - 1) from two_pow_dvd_two_pow (by omega)
  have hpart5_split :
      ((List.range (2 ^ r)).filter (fun n =>
        n % 8 == 5 && isSqMod (doubleFactorial n + 1) (2 ^ r))).length =
      2 * ((List.range (2 ^ r)).filter (fun n =>
        (n % 8 == 5 && isSqMod (doubleFactorial n + 1) (2 ^ r)) && decide (n < H))).length := by
    rw [filter_length_partition (List.range (2 ^ r))
        (fun n => n % 8 == 5 && isSqMod (doubleFactorial n + 1) (2 ^ r))
        (fun n => decide (n < H))]
    have hhi_eq_lo :
        ((List.range (2 ^ r)).filter (fun n =>
          (n % 8 == 5 && isSqMod (doubleFactorial n + 1) (2 ^ r)) && decide (n < H))).length =
        ((List.range (2 ^ r)).filter (fun n =>
          (n % 8 == 5 && isSqMod (doubleFactorial n + 1) (2 ^ r)) && !decide (n < H))).length := by
      refine length_eq_of_bij (fun n => n + H)
        (List.nodup_range.filter _) (List.nodup_range.filter _) ?_ ?_ ?_
      · intro n hn
        rw [List.mem_filter, List.mem_range] at hn ⊢
        have hlt_H : n < H := of_decide_eq_true ((Bool.and_eq_true _ _).mp hn.2).2
        have h5 : n % 8 = 5 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hn.2).1).1
        have hsq : isSqMod (doubleFactorial n + 1) (2 ^ r) = true :=
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hn.2).1).2
        have h5' : (n + H) % 8 = 5 := by rcases hH_dvd8 with ⟨t, ht⟩; omega
        have hlift : doubleFactorial (n + H) % (2 ^ r) = doubleFactorial n % (2 ^ r) :=
          df_odd_lifting_mod5_half r n (by omega) h5
        have hsq' : isSqMod (doubleFactorial (n + H) + 1) (2 ^ r) = true := by
          rw [isSqMod_congr hpos (a := doubleFactorial (n + H) + 1) (b := doubleFactorial n + 1)]
          · exact hsq
          · rw [Nat.add_mod, hlift, ← Nat.add_mod]
        refine ⟨by omega, ?_⟩
        have hnotlt : ¬ (n + H < H) := by omega
        simp [h5', hsq', hnotlt]
      · intro x _ y _ hxy; omega
      · intro m hm
        rw [List.mem_filter, List.mem_range] at hm
        have hge_H : H ≤ m := by
          have hdec := ((Bool.and_eq_true _ _).mp hm.2).2
          have hfalse : decide (m < H) = false := by cases h : decide (m < H) <;> simp [h] at hdec ⊢
          have : ¬ (m < H) := of_decide_eq_false hfalse
          omega
        have h5 : m % 8 = 5 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hm.2).1).1
        have hsq : isSqMod (doubleFactorial m + 1) (2 ^ r) = true :=
          ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hm.2).1).2
        let n := m - H
        have hn_lt : n < H := by omega
        have hn_5 : n % 8 = 5 := by rcases hH_dvd8 with ⟨t, ht⟩; omega
        have hm_eq : m = n + H := by omega
        have hlift : doubleFactorial (n + H) % (2 ^ r) = doubleFactorial n % (2 ^ r) :=
          df_odd_lifting_mod5_half r n (by omega) hn_5
        have hsq_n : isSqMod (doubleFactorial n + 1) (2 ^ r) = true := by
          rw [isSqMod_congr hpos (a := doubleFactorial n + 1) (b := doubleFactorial m + 1)]
          · exact hsq
          · rw [hm_eq, Nat.add_mod, ← hlift, ← Nat.add_mod]
        refine ⟨n, ?_, by omega⟩
        rw [List.mem_filter, List.mem_range]
        refine ⟨by omega, ?_⟩
        simp [hn_5, hsq_n, hn_lt]
    rw [← hhi_eq_lo]; omega
  -- Lower half of n ≡ 5 (mod 8) bijects onto squaresMod (2^(r-4))
  have hpart5_lo :
      ((List.range (2 ^ r)).filter (fun n =>
        (n % 8 == 5 && isSqMod (doubleFactorial n + 1) (2 ^ r)) && decide (n < H))).length =
      squaresMod (2 ^ (r - 4)) := by
    unfold squaresMod
    have h16pow : 16 * 2 ^ (r - 4) = 2 ^ r := by
      have : r = (r - 4) + 4 := by omega
      conv => rhs; rw [this, Nat.pow_add]
      ac_rfl
    have hpos4 : 0 < 2 ^ (r - 4) := Nat.pow_pos (by decide)
    refine length_eq_of_bij (fun n => ((doubleFactorial n % (2 ^ r) + 1) / 16) % (2 ^ (r - 4)))
      (List.nodup_range.filter _) (List.nodup_range.filter _) ?_ ?_ ?_
    · intro n hn
      rw [List.mem_filter, List.mem_range] at hn ⊢
      have h5 : n % 8 = 5 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hn.2).1).1
      have hsq : isSqMod (doubleFactorial n + 1) (2 ^ r) = true :=
        ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hn.2).1).2
      let u := doubleFactorial n % (2 ^ r)
      have hu16 : u % 16 = 15 := by
        have hdiv16 : 16 ∣ 2 ^ r := show 2 ^ 4 ∣ 2 ^ r from two_pow_dvd_two_pow (by omega)
        rw [Nat.mod_mod_of_dvd _ hdiv16]
        exact df_mod16_of_mod8_eq5 n h5
      have hu1_eq : u + 1 = 16 * ((u + 1) / 16) := by omega
      have hsq_u : isSqMod (16 * ((u + 1) / 16)) (2 ^ r) = true := by
        rw [← hu1_eq, ← isSqMod_congr hpos (a := doubleFactorial n + 1) (b := u + 1)]
        · exact hsq
        · rw [Nat.add_mod, Nat.add_mod u 1, Nat.mod_mod]
      have hsq_t : isSqMod ((u + 1) / 16) (2 ^ (r - 4)) = true := by
        rw [← isSqMod_sixteen_mul r ((u + 1) / 16) (by omega)]
        exact hsq_u
      refine ⟨Nat.mod_lt _ hpos4, ?_⟩
      rw [isSqMod_congr hpos4 (a := ((u + 1) / 16) % (2 ^ (r - 4))) (b := (u + 1) / 16) (Nat.mod_mod _ _)]
      exact hsq_t
    · intro n₁ hn₁ n₂ hn₂ hfeq
      rw [List.mem_filter, List.mem_range] at hn₁ hn₂
      have hn₁_H : n₁ < H := of_decide_eq_true ((Bool.and_eq_true _ _).mp hn₁.2).2
      have hn₂_H : n₂ < H := of_decide_eq_true ((Bool.and_eq_true _ _).mp hn₂.2).2
      have hn₁_5 : n₁ % 8 = 5 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hn₁.2).1).1
      have hn₂_5 : n₂ % 8 = 5 := beq_iff_eq.mp ((Bool.and_eq_true _ _).mp ((Bool.and_eq_true _ _).mp hn₂.2).1).1
      let u₁ := doubleFactorial n₁ % (2 ^ r)
      let u₂ := doubleFactorial n₂ % (2 ^ r)
      have hdiv16 : 16 ∣ 2 ^ r := show 2 ^ 4 ∣ 2 ^ r from two_pow_dvd_two_pow (by omega)
      have hu₁_16 : u₁ % 16 = 15 := by rw [Nat.mod_mod_of_dvd _ hdiv16]; exact df_mod16_of_mod8_eq5 n₁ hn₁_5
      have hu₂_16 : u₂ % 16 = 15 := by rw [Nat.mod_mod_of_dvd _ hdiv16]; exact df_mod16_of_mod8_eq5 n₂ hn₂_5
      have hu₁_lt : u₁ < 2 ^ r := Nat.mod_lt _ hpos
      have hu₂_lt : u₂ < 2 ^ r := Nat.mod_lt _ hpos
      -- Since 1 ≤ (u+1)/16 ≤ 2^(r-4), the value mod 2^(r-4) uniquely determines (u+1)/16
      have hq_eq : (u₁ + 1) / 16 = (u₂ + 1) / 16 := by
        have h1_lo : 1 ≤ (u₁ + 1) / 16 := by omega
        have h1_hi : (u₁ + 1) / 16 ≤ 2 ^ (r - 4) := by omega
        have h2_lo : 1 ≤ (u₂ + 1) / 16 := by omega
        have h2_hi : (u₂ + 1) / 16 ≤ 2 ^ (r - 4) := by omega
        have hfeq' : ((u₁ + 1) / 16) % (2 ^ (r - 4)) = ((u₂ + 1) / 16) % (2 ^ (r - 4)) := hfeq
        by_cases hm1 : (u₁ + 1) / 16 = 2 ^ (r - 4) <;> by_cases hm2 : (u₂ + 1) / 16 = 2 ^ (r - 4)
        · omega
        · have hf1 : ((u₁ + 1) / 16) % (2 ^ (r - 4)) = 0 := by rw [hm1, Nat.mod_self]
          have hf2 : ((u₂ + 1) / 16) % (2 ^ (r - 4)) = (u₂ + 1) / 16 := Nat.mod_eq_of_lt (by omega)
          omega
        · have hf1 : ((u₁ + 1) / 16) % (2 ^ (r - 4)) = (u₁ + 1) / 16 := Nat.mod_eq_of_lt (by omega)
          have hf2 : ((u₂ + 1) / 16) % (2 ^ (r - 4)) = 0 := by rw [hm2, Nat.mod_self]
          omega
        · have hf1 : ((u₁ + 1) / 16) % (2 ^ (r - 4)) = (u₁ + 1) / 16 := Nat.mod_eq_of_lt (by omega)
          have hf2 : ((u₂ + 1) / 16) % (2 ^ (r - 4)) = (u₂ + 1) / 16 := Nat.mod_eq_of_lt (by omega)
          omega
      have hu_eq : u₁ = u₂ := by omega
      rcases df_mod5_bijective_half_two_pow r (by omega) u₁ hu₁_lt hu₁_16 with ⟨n₀, _, _, _, huniq⟩
      have h1 : n₁ = n₀ := huniq n₁ hn₁_H hn₁_5 rfl
      have h2 : n₂ = n₀ := huniq n₂ hn₂_H hn₂_5 hu_eq.symm
      exact h1.trans h2.symm
    · intro t ht
      rw [List.mem_filter, List.mem_range] at ht
      rcases ht with ⟨ht_lt, hsq_t⟩
      let u := if t = 0 then 2 ^ r - 1 else 16 * t - 1
      have hu_lt : u < 2 ^ r := by
        by_cases h0 : t = 0
        · simp [u, h0]; omega
        · simp [u, h0]; omega
      have hu_16 : u % 16 = 15 := by
        by_cases h0 : t = 0
        · simp [u, h0]; omega
        · simp [u, h0]; omega
      have hu_f : ((u + 1) / 16) % (2 ^ (r - 4)) = t := by
        by_cases h0 : t = 0
        · simp [u, h0]
          have : (2 ^ r - 1 + 1) / 16 = 2 ^ (r - 4) := by omega
          rw [this, Nat.mod_self]
        · simp [u, h0]
          have : (16 * t - 1 + 1) / 16 = t := by omega
          rw [this, Nat.mod_eq_of_lt ht_lt]
      have hsq_u : isSqMod (u + 1) (2 ^ r) = true := by
        by_cases h0 : t = 0
        · simp only [u, h0, ↓reduceIte]
          have : 2 ^ r - 1 + 1 = 2 ^ r := by omega
          rw [this, isSqMod_iff hpos]
          exact ⟨0, by simp⟩
        · simp only [u, h0, ↓reduceIte]
          have : 16 * t - 1 + 1 = 16 * t := by omega
          rw [this, isSqMod_sixteen_mul r t (by omega)]
          exact hsq_t
      rcases df_mod5_bijective_half_two_pow r (by omega) u hu_lt hu_16 with ⟨n₀, hn₀_H, hn₀_5, hndf, _⟩
      have hsq_n : isSqMod (doubleFactorial n₀ + 1) (2 ^ r) = true := by
        rw [isSqMod_congr hpos (a := doubleFactorial n₀ + 1) (b := u + 1)]
        · exact hsq_u
        · rw [Nat.add_mod, hndf, Nat.add_mod u 1, Nat.mod_eq_of_lt hu_lt]
      refine ⟨n₀, ?_, ?_⟩
      · rw [List.mem_filter, List.mem_range]
        refine ⟨by omega, ?_⟩
        have hn₀_H' : n₀ < H := hn₀_H
        simp [hn₀_5, hsq_n, hn₀_H']
      · rw [hndf]; exact hu_f
  rw [hpart3, hpart5_eq, hpart5_split, hpart5_lo]

/-- **Main Theorem (Exact Arbitrary-`r` 2-adic Survival Formula & `43/48` Haar Density)**:
    For every `r ≥ 6`,
    `48 * dfOddSurvivors r = 5 * 2^(r-1) + (if r % 2 = 0 then 128 else 160)`.
    Dividing by `48 * 2^(r-1)` gives the exact `2`-adic survival proportion
    `dfOddSurvivors r / 2^(r-1) = 5/48 + (8 or 10)/(3 * 2^(r-1)) → 5/48`,
    confirming an exact `43/48 = 89.5833...%` asymptotic `2`-adic obstruction density. -/
theorem df_2adic_exact_closed_form (r : Nat) (hr : 6 ≤ r) :
    48 * dfOddSurvivors r = 5 * 2 ^ (r - 1) + if r % 2 = 0 then 128 else 160 := by
  rw [df_2adic_survival_decomp r hr]
  have hsq := squaresMod_two_pow_closed_form (r - 4) (by omega)
  have hpar : (r - 4) % 2 = r % 2 := by omega
  have hsub : r - 4 - 1 = r - 5 := by omega
  have hpow : 16 * 2 ^ (r - 5) = 2 ^ (r - 1) := by
    have : r - 1 = (r - 5) + 4 := by omega
    conv => rhs; rw [this, Nat.pow_add]
    ac_rfl
  rw [hpar, hsub] at hsq
  by_cases hev : r % 2 = 0
  · simp only [hev, ↓reduceIte] at hsq ⊢
    omega
  · simp only [hev, ↓reduceIte] at hsq ⊢
    omega

/-- **Corollary (Non-Asymptotic `5/48` Sandwich Bound for All `r ≥ 6`)**:
    For every `r ≥ 6`, `5 * 2^(r-1) < 48 * dfOddSurvivors r ≤ 5 * 2^(r-1) + 160`,
    giving exact convergence `dfOddSurvivors r / 2^(r-1) → 5/48` (obstruction density `43/48`). -/
theorem df_2adic_haar_asymptotic_bounds (r : Nat) (hr : 6 ≤ r) :
    5 * 2 ^ (r - 1) < 48 * dfOddSurvivors r ∧
    48 * dfOddSurvivors r ≤ 5 * 2 ^ (r - 1) + 160 := by
  rw [df_2adic_exact_closed_form r hr]
  split <;> omega

/-!
## Part 10: Unified `p`-adic Obstructions, Complete 2-adic Pushforward, & Baker `abc` Closures

We establish:
- **Part 10A**: Universal elementary inequality `(n!_(k))^k ≥ n!` for ALL `k ≥ 1, n ≥ 1`,
  `k = 6` sporadic solutions and mod-6 obstruction, and total `2`-adic obstruction for all
  shifted double factorials `n!! + a = m²` with `a ≡ 4 (mod 8)`.
- **Part 10B**: Complete `2`-adic pushforward of `n!!` on all four odd branches mod `8`
  (`df_mod7_bijective_two_pow`, `df_mod1_bijective_half_two_pow`), and the complete arbitrary-`r`
  `2`-adic exact closed form for `n!_(4) + 1 = m²` (`3 * mf4OddSurvivors r = 2^(r-3) + {4, 5}`,
  proving `23/24 = 95.833%` odd obstruction and `23/48 = 47.917%` all-integer obstruction).
- **Part 10C**: Universal odd-prime Teichmüller–Fermat-quotient lifting theorem for ALL primes
  `p ≥ 5`, all `a`, and all `r ≥ 2`.
- **Part 10D**: Universal `k`-fold multifactorial / higher-power `abc` and Baker (2004)
  explicit integer closure certificates across `k = 1..6`, all `ℓ ≥ 3`, and all `|a| ≤ 50`.
-/

-- ============================================================================
-- Part 10A: Universal `(n!_(k))^k ≥ n!`, `k = 6`, and Shifted Obstruction
-- ============================================================================

private theorem factorial_le_pow_self (a : Nat) : factorial a ≤ a ^ a := by
  induction a with
  | zero => decide
  | succ m ih =>
    simp only [factorial]
    have h1 : m ^ m ≤ (m + 1) ^ m := pow_le_pow_left (by omega) m
    have h2 : factorial m ≤ (m + 1) ^ m := Nat.le_trans ih h1
    calc (m + 1) * factorial m ≤ (m + 1) * (m + 1) ^ m := Nat.mul_le_mul_left (m + 1) h2
      _ = (m + 1) ^ (m + 1) := by rw [Nat.pow_succ, Nat.mul_comm]

private theorem factorial_add_le_mul_pow (n k : Nat) :
    factorial (n + k) ≤ factorial n * (n + k) ^ k := by
  induction k with
  | zero => simp
  | succ j ih =>
    have h1 : n + (j + 1) = (n + j) + 1 := by omega
    rw [h1]
    simp only [factorial]
    have hpow : (n + j) ^ j ≤ (n + j + 1) ^ j := pow_le_pow_left (by omega) j
    have hih : factorial (n + j) ≤ factorial n * (n + j + 1) ^ j :=
      Nat.le_trans ih (Nat.mul_le_mul_left _ hpow)
    calc (n + j + 1) * factorial (n + j)
        ≤ (n + j + 1) * (factorial n * (n + j + 1) ^ j) := Nat.mul_le_mul_left _ hih
      _ = factorial n * ((n + j + 1) ^ j * (n + j + 1)) := by ac_rfl
      _ = factorial n * (n + j + 1) ^ (j + 1) := by rw [← Nat.pow_succ]

private theorem multifactorial_base_eq {k n : Nat} (h1 : 1 ≤ n) (hle : n ≤ k) :
    multifactorial k n = n := by
  unfold multifactorial
  cases n with
  | zero => omega
  | succ m =>
    simp only [multifactorialAux]
    have hle' : m + 1 ≤ k := hle
    simp [hle']

private theorem multifactorial_pow_ge_factorial_aux (k : Nat) (hk : 1 ≤ k) :
    ∀ n : Nat, 1 ≤ n → factorial n ≤ (multifactorial k n) ^ k := by
  intro n
  induction n using Nat.strongRecOn with
  | ind n ih =>
    intro h1
    by_cases hle : n ≤ k
    · rw [multifactorial_base_eq h1 hle]
      have h1' : factorial n ≤ n ^ n := factorial_le_pow_self n
      have h2' : n ^ n ≤ n ^ k := Nat.pow_le_pow_right h1 hle
      exact Nat.le_trans h1' h2'
    · have hm_pos : 1 ≤ n - k := by omega
      have hsub : n - k + k = n := by omega
      have hstep : multifactorial k n = n * multifactorial k (n - k) := by
        conv => lhs; rw [← hsub]
        rw [mf_add_step (by omega) (by omega), hsub]
      rw [hstep, Nat.mul_pow]
      have hih : factorial (n - k) ≤ (multifactorial k (n - k)) ^ k := ih (n - k) (by omega) hm_pos
      have hfac : factorial n ≤ factorial (n - k) * n ^ k := by
        have h := factorial_add_le_mul_pow (n - k) k
        rwa [hsub] at h
      calc factorial n
          ≤ factorial (n - k) * n ^ k := hfac
        _ ≤ (multifactorial k (n - k)) ^ k * n ^ k := Nat.mul_le_mul_right (n ^ k) hih
        _ = n ^ k * (multifactorial k (n - k)) ^ k := Nat.mul_comm _ _

/-- **Universal Multifactorial Lower Bound**:
    For every `k ≥ 1` and every `n ≥ 1`, `(n!_(k))^k ≥ n!`.
    Combined with Stirling's bound `n! ≥ (n/e)^n`, this yields `(n!_(k))^k · e^n ≥ n^n`
    uniformly for all `k`-fold multifactorials. -/
theorem multifactorial_pow_ge_factorial (k n : Nat) (hk : 1 ≤ k) (hn : 1 ≤ n) :
    factorial n ≤ (multifactorial k n) ^ k :=
  multifactorial_pow_ge_factorial_aux k hk n hn

/-- Known sporadic solutions to `n!_(6) + 1 = m²` (complete up to `10⁹` and under Baker `abc`). -/
theorem mf6_known_solutions :
    multifactorial 6 3 + 1 = 2 * 2 ∧
    multifactorial 6 14 + 1 = 15 * 15 := by
  decide

private theorem mf6_mod3_eq1_of_res14 (n : Nat) (h1 : 1 ≤ n)
    (hres : n % 6 = 1 ∨ n % 6 = 4) :
    multifactorial 6 n % 3 = 1 := by
  induction n using Nat.strongRecOn with
  | ind n ih =>
    by_cases hle : n ≤ 6
    · have hcase : n = 1 ∨ n = 4 := by omega
      rcases hcase with rfl | rfl <;> decide
    · have hsub : n - 6 + 6 = n := by omega
      have hstep : multifactorial 6 n = n * multifactorial 6 (n - 6) := by
        conv => lhs; rw [← hsub]
        rw [mf_add_step (by decide) (by omega), hsub]
      rw [hstep, Nat.mul_mod]
      have hih : multifactorial 6 (n - 6) % 3 = 1 := ih (n - 6) (by omega) (by omega) (by omega)
      have hn3 : n % 3 = 1 := by omega
      rw [hn3, hih]

/-- **Mod-3 Obstruction for `k = 6`**:
    If `n ≥ 1` and `n ≡ 1` or `4 (mod 6)`, then `n!_(6) + 1 ≠ m²` (33.3% ruled out mod 3). -/
theorem mf6_mod6_obstruction (n m : Nat) (h1 : 1 ≤ n)
    (hres : n % 6 = 1 ∨ n % 6 = 4) :
    multifactorial 6 n + 1 ≠ m * m := by
  intro heq
  have hmod := mf6_mod3_eq1_of_res14 n h1 hres
  have hsq : (m * m) % 3 = 2 := by
    rw [← heq, Nat.add_mod, hmod]
  have hm3 : m % 3 = 0 ∨ m % 3 = 1 ∨ m % 3 = 2 := by omega
  rcases hm3 with h | h | h <;> rw [Nat.mul_mod, h] at hsq <;> omega

/-- **Total 2-adic Obstruction for Shifted Double Factorials (`a ≡ 4 mod 8`)**:
    For EVERY shift `a ≡ 4 (mod 8)` and EVERY odd `n ≥ 1`, `n!! + a ≠ m²`
    (100% of all odd integers are 2-adically obstructed). -/
theorem df_odd_shift_mod8_eq4_obstruction (n m a : Nat) (hodd : n % 2 = 1) (ha : a % 8 = 4) :
    doubleFactorial n + a ≠ m * m := by
  intro heq
  have hdf8 : doubleFactorial n % 8 = 1 ∨ doubleFactorial n % 8 = 3 ∨
              doubleFactorial n % 8 = 7 := by
    have hper : doubleFactorial n % 8 = doubleFactorial (n % 8) % 8 := by
      suffices ∀ q r0 : Nat, r0 % 2 = 1 → doubleFactorial (r0 + 8 * q) % 8 = doubleFactorial r0 % 8 by
        have hdecomp : n = n % 8 + 8 * (n / 8) := by omega
        conv => lhs; rw [hdecomp]
        exact this (n / 8) (n % 8) (by omega)
      intro q
      induction q with
      | zero => intro r0 _; simp
      | succ q' ih =>
        intro r0 hr0
        have hrew : r0 + 8 * (q' + 1) = (r0 + 8 * q') + 8 := by omega
        rw [hrew, df_odd_step8_mod8 _ (by omega)]
        exact ih r0 hr0
    rw [hper]
    have hcases : n % 8 = 1 ∨ n % 8 = 3 ∨ n % 8 = 5 ∨ n % 8 = 7 := by omega
    rcases hcases with h | h | h | h <;> rw [h] <;> decide
  have hsq : (m * m) % 8 = 0 ∨ (m * m) % 8 = 1 ∨ (m * m) % 8 = 4 := by
    have hm : m % 8 = 0 ∨ m % 8 = 1 ∨ m % 8 = 2 ∨ m % 8 = 3 ∨
              m % 8 = 4 ∨ m % 8 = 5 ∨ m % 8 = 6 ∨ m % 8 = 7 := by omega
    rcases hm with h | h | h | h | h | h | h | h <;> rw [Nat.mul_mod, h] <;> omega
  have hsum : (m * m) % 8 = (doubleFactorial n % 8 + a % 8) % 8 := by
    rw [← heq, Nat.add_mod]
  omega

-- ============================================================================
-- Part 10B: Complete 2-adic Pushforward (`n ≡ 1, 7 mod 8`) & Arbitrary-`r` `k = 4`
-- ============================================================================

private theorem df_odd_lifting_mod7 (r n : Nat) (hr : 4 ≤ r) (hn : n % 8 = 7) :
    doubleFactorial (n + 2 ^ (r - 1)) % (2 ^ r) =
      (doubleFactorial n + 2 ^ (r - 1)) % (2 ^ r) := by
  have h2k : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
    have : r - 1 = (r - 2) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  rw [h2k, doubleFactorial_add_two_mul_oddRange]
  have hQ : oddRangeProd (n + 2) (2 ^ (r - 2)) % (2 ^ r) = (1 + 2 ^ (r - 1)) % (2 ^ r) := by
    have hdiv : 2 ^ r ∣ 2 ^ (r + 1) := two_pow_dvd_two_pow (by omega)
    have h1 := halfPeriodRatio_mod_two_pow_succ r n hr (by omega)
    have h4 : n % 4 ≠ 1 := by omega
    simp only [h4, ↓reduceIte] at h1
    calc halfPeriodRatio n r % (2 ^ r)
        = (halfPeriodRatio n r % (2 ^ (r + 1))) % (2 ^ r) := (Nat.mod_mod_of_dvd _ hdiv).symm
      _ = ((1 + 2 ^ (r - 1)) % (2 ^ (r + 1))) % (2 ^ r) := by rw [h1]
      _ = (1 + 2 ^ (r - 1)) % (2 ^ r) := Nat.mod_mod_of_dvd _ hdiv
  rw [Nat.mul_mod, hQ, ← Nat.mul_mod, Nat.mul_add, Nat.mul_one]
  have hodd : doubleFactorial n % 2 = 1 := doubleFactorial_odd_is_odd n (by omega)
  have heq : doubleFactorial n * 2 ^ (r - 1) = 2 ^ (r - 1) + 2 ^ r * (doubleFactorial n / 2) := by
    have h2 : 2 ^ r = 2 ^ (r - 1) * 2 := by
      have : r = (r - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
    have hdf : doubleFactorial n = 1 + 2 * (doubleFactorial n / 2) := by omega
    calc doubleFactorial n * 2 ^ (r - 1)
        = (1 + 2 * (doubleFactorial n / 2)) * 2 ^ (r - 1) := by rw [← hdf]
      _ = 2 ^ (r - 1) + (2 ^ (r - 1) * 2) * (doubleFactorial n / 2) := by
          rw [Nat.add_mul, Nat.one_mul]; ac_rfl
      _ = 2 ^ (r - 1) + 2 ^ r * (doubleFactorial n / 2) := by rw [← h2]
  rw [heq, ← Nat.add_assoc, Nat.add_mul_mod_self_left, ← h2k]

private theorem df_odd_lifting_mod1_half (r n : Nat) (hr : 4 ≤ r) (hn : n % 8 = 1) :
    doubleFactorial (n + 2 ^ (r - 1)) % (2 ^ r) = doubleFactorial n % (2 ^ r) := by
  have h2k : 2 ^ (r - 1) = 2 * 2 ^ (r - 2) := by
    have : r - 1 = (r - 2) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  rw [h2k, doubleFactorial_add_two_mul_oddRange]
  have hQ : oddRangeProd (n + 2) (2 ^ (r - 2)) % (2 ^ r) = 1 % (2 ^ r) := by
    have hdiv : 2 ^ r ∣ 2 ^ (r + 1) := two_pow_dvd_two_pow (by omega)
    have h1 := halfPeriodRatio_mod_two_pow_succ r n hr (by omega)
    have h4 : n % 4 = 1 := by omega
    simp only [h4, ↓reduceIte] at h1
    calc halfPeriodRatio n r % (2 ^ r)
        = (halfPeriodRatio n r % (2 ^ (r + 1))) % (2 ^ r) := (Nat.mod_mod_of_dvd _ hdiv).symm
      _ = ((1 + 2 ^ r) % (2 ^ (r + 1))) % (2 ^ r) := by rw [h1]
      _ = (1 + 2 ^ r) % (2 ^ r) := Nat.mod_mod_of_dvd _ hdiv
      _ = 1 % (2 ^ r) := Nat.add_mod_right 1 (2 ^ r)
  rw [Nat.mul_mod, hQ, ← Nat.mul_mod, Nat.mul_one]

private theorem df_odd_lifting_mod1_quarter (r n : Nat) (hr : 5 ≤ r) (hn : n % 8 = 1) :
    doubleFactorial (n + 2 ^ (r - 2)) % (2 ^ r) =
      (doubleFactorial n + 2 ^ (r - 1)) % (2 ^ r) := by
  have h2k : 2 ^ (r - 2) = 2 * 2 ^ (r - 3) := by
    have : r - 2 = (r - 3) + 1 := by omega
    rw [this, Nat.pow_succ]; omega
  rw [h2k, doubleFactorial_add_two_mul_oddRange]
  have hQ : oddRangeProd (n + 2) (2 ^ (r - 3)) % (2 ^ r) = (1 + 2 ^ (r - 1)) % (2 ^ r) := by
    have h1 := halfPeriodRatio_mod_two_pow_succ (r - 1) n (by omega) (by omega)
    have h4 : n % 4 = 1 := by omega
    simp only [h4, ↓reduceIte] at h1
    have hs1 : (r - 1) + 1 = r := by omega
    have hs2 : (r - 1) - 2 = r - 3 := by omega
    rw [hs1] at h1
    unfold halfPeriodRatio at h1
    rw [hs2] at h1
    exact h1
  rw [Nat.mul_mod, hQ, ← Nat.mul_mod, Nat.mul_add, Nat.mul_one]
  have hodd : doubleFactorial n % 2 = 1 := doubleFactorial_odd_is_odd n (by omega)
  have heq : doubleFactorial n * 2 ^ (r - 1) = 2 ^ (r - 1) + 2 ^ r * (doubleFactorial n / 2) := by
    have h2 : 2 ^ r = 2 ^ (r - 1) * 2 := by
      have : r = (r - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
    have hdf : doubleFactorial n = 1 + 2 * (doubleFactorial n / 2) := by omega
    calc doubleFactorial n * 2 ^ (r - 1)
        = (1 + 2 * (doubleFactorial n / 2)) * 2 ^ (r - 1) := by rw [← hdf]
      _ = 2 ^ (r - 1) + (2 ^ (r - 1) * 2) * (doubleFactorial n / 2) := by
          rw [Nat.add_mul, Nat.one_mul]; ac_rfl
      _ = 2 ^ (r - 1) + 2 ^ r * (doubleFactorial n / 2) := by rw [← h2]
  rw [heq, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

/-- **Complete 2-adic Pushforward (Branch `n ≡ 7 mod 8`)**:
    For every `r ≥ 5`, `n ↦ n!! mod 2^r` restricts to an exact bijection from
    `{n < 2^r : n ≡ 7 (mod 8)}` onto `{u < 2^r : u ≡ 1 (mod 8)}`. -/
theorem df_mod7_bijective_two_pow (r : Nat) (hr : 5 ≤ r) :
    (∀ n₁ n₂ : Nat, n₁ < 2 ^ r → n₂ < 2 ^ r → n₁ % 8 = 7 → n₂ % 8 = 7 →
      doubleFactorial n₁ % (2 ^ r) = doubleFactorial n₂ % (2 ^ r) → n₁ = n₂) ∧
    (∀ u : Nat, u < 2 ^ r → u % 8 = 1 →
      ∃ n : Nat, n < 2 ^ r ∧ n % 8 = 7 ∧ doubleFactorial n % (2 ^ r) = u) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 5 := ⟨r - 5, by omega⟩
  induction k with
  | zero =>
    constructor
    · intro n₁ n₂ h1 h2 hm1 hm2 heq
      have hfin : ∀ a b : Fin 32, a.val % 8 = 7 → b.val % 8 = 7 →
          doubleFactorial a.val % 32 = doubleFactorial b.val % 32 → a.val = b.val := by decide
      exact hfin ⟨n₁, h1⟩ ⟨n₂, h2⟩ hm1 hm2 heq
    · intro u hu hum
      have hfin : ∀ v : Fin 32, v.val % 8 = 1 →
          ∃ a : Fin 32, a.val % 8 = 7 ∧ doubleFactorial a.val % 32 = v.val := by decide
      obtain ⟨a, ha1, ha2⟩ := hfin ⟨u, hu⟩ hum
      exact ⟨a.val, a.isLt, ha1, ha2⟩
  | succ k ih =>
    have ih' := ih (by omega)
    let M := 2 ^ (k + 5)
    have hM2 : 2 ^ (k + 6) = 2 * M := by rw [Nat.pow_succ]; omega
    have hMpos : 0 < M := Nat.pow_pos (by decide)
    have h8M : 8 ∣ M := show 2 ^ 3 ∣ 2 ^ (k + 5) from two_pow_dvd_two_pow (by omega)
    have hlift : ∀ n : Nat, n % 8 = 7 →
        doubleFactorial (n + M) % (2 * M) = (doubleFactorial n + M) % (2 * M) := by
      intro n hn
      have h := df_odd_lifting_mod7 (k + 6) n (by omega) hn
      have hsub : k + 6 - 1 = k + 5 := by omega
      rw [hsub, hM2] at h
      exact h
    constructor
    · intro n₁ n₂ h1 h2 hm1 hm2 heq
      rw [hM2] at h1 h2 heq
      have hdivM : M ∣ (2 * M) := Nat.dvd_mul_left M 2
      have hmodM : doubleFactorial (n₁ % M) % M = doubleFactorial (n₂ % M) % M := by
        have hstep : ∀ n : Nat, n < 2 * M → n % 8 = 7 →
            doubleFactorial n % M = doubleFactorial (n % M) % M := by
          intro n hnLT hn8
          by_cases hlt : n < M
          · rw [Nat.mod_eq_of_lt hlt]
          · have hsub : n = (n - M) + M := by omega
            have hnm : n % M = n - M := by
              rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
            rw [hnm]
            conv => lhs; rw [hsub]
            have hmod8 : (n - M) % 8 = 7 := by
              obtain ⟨c, hc⟩ := h8M; omega
            have hl := hlift (n - M) hmod8
            calc doubleFactorial ((n - M) + M) % M
                = (doubleFactorial ((n - M) + M) % (2 * M)) % M := (Nat.mod_mod_of_dvd _ hdivM).symm
              _ = ((doubleFactorial (n - M) + M) % (2 * M)) % M := by rw [hl]
              _ = (doubleFactorial (n - M) + M) % M := Nat.mod_mod_of_dvd _ hdivM
              _ = doubleFactorial (n - M) % M := Nat.add_mod_right _ M
        rw [← hstep n₁ h1 hm1, ← hstep n₂ h2 hm2]
        calc doubleFactorial n₁ % M
            = (doubleFactorial n₁ % (2 * M)) % M := (Nat.mod_mod_of_dvd _ hdivM).symm
          _ = (doubleFactorial n₂ % (2 * M)) % M := by rw [heq]
          _ = doubleFactorial n₂ % M := Nat.mod_mod_of_dvd _ hdivM
      have hm1' : (n₁ % M) % 8 = 7 := by rw [Nat.mod_mod_of_dvd _ h8M]; exact hm1
      have hm2' : (n₂ % M) % 8 = 7 := by rw [Nat.mod_mod_of_dvd _ h8M]; exact hm2
      have hbase_eq : n₁ % M = n₂ % M :=
        ih'.1 (n₁ % M) (n₂ % M) (Nat.mod_lt _ hMpos) (Nat.mod_lt _ hMpos) hm1' hm2' hmodM
      by_cases h1lt : n₁ < M <;> by_cases h2lt : n₂ < M
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hbase_eq; exact hbase_eq
      · rw [Nat.mod_eq_of_lt h1lt] at hbase_eq
        have hn2 : n₂ = n₁ + M := by
          have : n₂ % M = n₂ - M := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hn2, hlift n₁ hm1] at heq
        exact absurd heq.symm (add_mod_two_mul_ne hMpos)
      · rw [Nat.mod_eq_of_lt h2lt] at hbase_eq
        have hn1 : n₁ = n₂ + M := by
          have : n₁ % M = n₁ - M := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hn1, hlift n₂ hm2] at heq
        exact absurd heq (add_mod_two_mul_ne hMpos)
      · have h1s : n₁ % M = n₁ - M := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2s : n₂ % M = n₂ - M := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · intro u hu hum
      rw [hM2] at hu ⊢
      have hum' : (u % M) % 8 = 1 := by rw [Nat.mod_mod_of_dvd _ h8M]; exact hum
      obtain ⟨n₀, hn₀_lt, hn₀_8, hn₀_eq⟩ := ih'.2 (u % M) (Nat.mod_lt _ hMpos) hum'
      rcases mod_two_mul_cases hMpos hu hn₀_eq with hc1 | hc2
      · exact ⟨n₀, by omega, hn₀_8, hc1⟩
      · refine ⟨n₀ + M, by omega, ?_, ?_⟩
        · obtain ⟨c, hc⟩ := h8M; omega
        · rw [hlift n₀ hn₀_8]; exact hc2

/-- **Complete 2-adic Pushforward (Branch `n ≡ 1 mod 8`)**:
    For every `r ≥ 5`:
    1. Half-period invariance: `(n + 2^(r-1))!! ≡ n!! (mod 2^r)` for all `n ≡ 1 (mod 8)`.
    2. Exact bijection: `n ↦ n!! mod 2^r` bijects `{n < 2^(r-1) : n ≡ 1 (mod 8)}` onto
       `{u < 2^r : u ≡ 1 (mod 16)}` (so `n ↦ n!! mod 2^r` is exact 2-to-1 on `n ≡ 1 (mod 8)`). -/
theorem df_mod1_bijective_half_two_pow (r : Nat) (hr : 5 ≤ r) :
    (∀ n : Nat, n % 8 = 1 →
      doubleFactorial (n + 2 ^ (r - 1)) % (2 ^ r) = doubleFactorial n % (2 ^ r)) ∧
    (∀ n₁ n₂ : Nat, n₁ < 2 ^ (r - 1) → n₂ < 2 ^ (r - 1) → n₁ % 8 = 1 → n₂ % 8 = 1 →
      doubleFactorial n₁ % (2 ^ r) = doubleFactorial n₂ % (2 ^ r) → n₁ = n₂) ∧
    (∀ u : Nat, u < 2 ^ r → u % 16 = 1 →
      ∃ n : Nat, n < 2 ^ (r - 1) ∧ n % 8 = 1 ∧ doubleFactorial n % (2 ^ r) = u) := by
  refine ⟨fun n hn => df_odd_lifting_mod1_half r n (by omega) hn, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 5 := ⟨r - 5, by omega⟩
  induction k with
  | zero =>
    constructor
    · intro n₁ n₂ h1 h2 hm1 hm2 heq
      have hfin : ∀ a b : Fin 16, a.val % 8 = 1 → b.val % 8 = 1 →
          doubleFactorial a.val % 32 = doubleFactorial b.val % 32 → a.val = b.val := by decide
      exact hfin ⟨n₁, h1⟩ ⟨n₂, h2⟩ hm1 hm2 heq
    · intro u hu hum
      have hfin : ∀ v : Fin 32, v.val % 16 = 1 →
          ∃ a : Fin 16, a.val % 8 = 1 ∧ doubleFactorial a.val % 32 = v.val := by decide
      obtain ⟨a, ha1, ha2⟩ := hfin ⟨u, hu⟩ hum
      exact ⟨a.val, a.isLt, ha1, ha2⟩
  | succ k ih =>
    have ih' := ih (by omega)
    let H := 2 ^ (k + 4)
    let M := 2 ^ (k + 5)
    have hM_eq : M = 2 * H := by
      show 2 ^ (k + 5) = 2 * 2 ^ (k + 4)
      rw [Nat.pow_succ]; omega
    have hM2 : 2 ^ (k + 6) = 2 * M := by rw [Nat.pow_succ]; omega
    have hsub6 : k + 6 - 1 = k + 5 := by omega
    have hsub5 : k + 5 - 1 = k + 4 := by omega
    rw [hsub5] at ih'
    rw [hsub6]
    have hHpos : 0 < H := Nat.pow_pos (by decide)
    have hMpos : 0 < M := Nat.pow_pos (by decide)
    have h8H : 8 ∣ H := show 2 ^ 3 ∣ 2 ^ (k + 4) from two_pow_dvd_two_pow (by omega)
    have h16M : 16 ∣ M := show 2 ^ 4 ∣ 2 ^ (k + 5) from two_pow_dvd_two_pow (by omega)
    have hqtr : ∀ n : Nat, n % 8 = 1 →
        doubleFactorial (n + H) % (2 * M) = (doubleFactorial n + M) % (2 * M) := by
      intro n hn
      have h := df_odd_lifting_mod1_quarter (k + 6) n (by omega) hn
      have hs1 : k + 6 - 2 = k + 4 := by omega
      have hs2 : k + 6 - 1 = k + 5 := by omega
      rw [hs1, hs2, hM2] at h
      exact h
    constructor
    · intro n₁ n₂ h1 h2 hm1 hm2 heq
      rw [hM2] at heq
      have hdivM : M ∣ (2 * M) := Nat.dvd_mul_left M 2
      have hstep : ∀ n : Nat, n < M → n % 8 = 1 →
          doubleFactorial n % M = doubleFactorial (n % H) % M := by
        intro n hnLT hn8
        by_cases hlt : n < H
        · rw [Nat.mod_eq_of_lt hlt]
        · have hsub : n = (n - H) + H := by omega
          have hnm : n % H = n - H := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hnm]
          conv => lhs; rw [hsub]
          have hmod8 : (n - H) % 8 = 1 := by obtain ⟨c, hc⟩ := h8H; omega
          have hl := hqtr (n - H) hmod8
          calc doubleFactorial ((n - H) + H) % M
              = (doubleFactorial ((n - H) + H) % (2 * M)) % M := (Nat.mod_mod_of_dvd _ hdivM).symm
            _ = ((doubleFactorial (n - H) + M) % (2 * M)) % M := by rw [hl]
            _ = (doubleFactorial (n - H) + M) % M := Nat.mod_mod_of_dvd _ hdivM
            _ = doubleFactorial (n - H) % M := Nat.add_mod_right _ M
      have hmodM : doubleFactorial (n₁ % H) % M = doubleFactorial (n₂ % H) % M := by
        rw [← hstep n₁ h1 hm1, ← hstep n₂ h2 hm2]
        calc doubleFactorial n₁ % M
            = (doubleFactorial n₁ % (2 * M)) % M := (Nat.mod_mod_of_dvd _ hdivM).symm
          _ = (doubleFactorial n₂ % (2 * M)) % M := by rw [heq]
          _ = doubleFactorial n₂ % M := Nat.mod_mod_of_dvd _ hdivM
      have hm1' : (n₁ % H) % 8 = 1 := by rw [Nat.mod_mod_of_dvd _ h8H]; exact hm1
      have hm2' : (n₂ % H) % 8 = 1 := by rw [Nat.mod_mod_of_dvd _ h8H]; exact hm2
      have hbase_eq : n₁ % H = n₂ % H :=
        ih'.1 (n₁ % H) (n₂ % H) (Nat.mod_lt _ hHpos) (Nat.mod_lt _ hHpos) hm1' hm2' hmodM
      by_cases h1lt : n₁ < H <;> by_cases h2lt : n₂ < H
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hbase_eq; exact hbase_eq
      · rw [Nat.mod_eq_of_lt h1lt] at hbase_eq
        have hn2 : n₂ = n₁ + H := by
          have : n₂ % H = n₂ - H := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hn2, hqtr n₁ hm1] at heq
        exact absurd heq.symm (add_mod_two_mul_ne hMpos)
      · rw [Nat.mod_eq_of_lt h2lt] at hbase_eq
        have hn1 : n₁ = n₂ + H := by
          have : n₁ % H = n₁ - H := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hn1, hqtr n₂ hm2] at heq
        exact absurd heq (add_mod_two_mul_ne hMpos)
      · have h1s : n₁ % H = n₁ - H := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2s : n₂ % H = n₂ - H := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · intro u hu hum
      rw [hM2] at hu ⊢
      have hum' : (u % M) % 16 = 1 := by rw [Nat.mod_mod_of_dvd _ h16M]; exact hum
      obtain ⟨n₀, hn₀_lt, hn₀_8, hn₀_eq⟩ := ih'.2 (u % M) (Nat.mod_lt _ hMpos) hum'
      rcases mod_two_mul_cases hMpos hu hn₀_eq with hc1 | hc2
      · exact ⟨n₀, by omega, hn₀_8, hc1⟩
      · refine ⟨n₀ + H, by omega, ?_, ?_⟩
        · obtain ⟨c, hc⟩ := h8H; omega
        · rw [hqtr n₀ hn₀_8]; exact hc2

-- --- Arbitrary-`r` 2-adic Exact Closed Form for `k = 4` (`n!_(4) + 1 = m²`) ---

/-- Product of `k` consecutive terms stepping by `4` starting at `a`:
    `a * (a + 4) * ... * (a + 4*(k - 1))`. -/
def step4Prod (a : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => step4Prod a k * (a + 4 * k)

private theorem step4Prod_add (a k₁ k₂ : Nat) :
    step4Prod a (k₁ + k₂) = step4Prod a k₁ * step4Prod (a + 4 * k₁) k₂ := by
  induction k₂ with
  | zero => simp [step4Prod]
  | succ k₂ ih =>
    have h1 : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    have h2 : a + 4 * (k₁ + k₂) = (a + 4 * k₁) + 4 * k₂ := by omega
    rw [h1, step4Prod, ih, step4Prod, h2, Nat.mul_assoc]

private theorem step4Prod_odd (a k : Nat) (ha : a % 2 = 1) : step4Prod a k % 2 = 1 := by
  induction k with
  | zero => simp [step4Prod]
  | succ k ih =>
    rw [step4Prod, Nat.mul_mod, ih]
    have : (a + 4 * k) % 2 = 1 := by omega
    rw [this]

/-- Shifting every factor in an even-length `step4Prod` of odd numbers by `M` preserves the
    product modulo `2 * M`: `∏_{j=0}^{2t-1} (a + 4j + M) ≡ ∏_{j=0}^{2t-1} (a + 4j) (mod 2*M)`. -/
private theorem step4Prod_shift_even_len (a M t : Nat) (ha : a % 2 = 1) (hM : M % 2 = 0) :
    step4Prod (a + M) (2 * t) % (2 * M) = step4Prod a (2 * t) % (2 * M) := by
  induction t with
  | zero => simp [step4Prod]
  | succ t ih =>
    have h2 : 2 * (t + 1) = 2 * t + 2 := by omega
    rw [h2, step4Prod_add, step4Prod_add]
    have hpair : ∀ x : Nat, x % 2 = 1 →
        step4Prod (x + M) 2 % (2 * M) = step4Prod x 2 % (2 * M) := by
      intro x _hx
      simp only [step4Prod, Nat.one_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      have hsum_even : 2 * x + 4 + M = 2 * (x + 2 + M / 2) := by omega
      have h1 : (x + M) * (x + M + 4) = x * (x + 4) + M * (2 * x + 4 + M) := by
        have ha1 : (x + M) * (x + M + 4) = x * x + x * M + x * 4 + (M * x + M * M + M * 4) := by
          rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have ha2 : x * (x + 4) + M * (2 * x + 4 + M) =
            x * x + x * 4 + (M * (2 * x) + M * 4 + M * M) := by
          rw [Nat.mul_add, Nat.mul_add, Nat.mul_add]
        have h2x : M * (2 * x) = x * M + M * x := by
          rw [Nat.two_mul, Nat.mul_add, Nat.mul_comm M x]
        rw [ha1, ha2, h2x]; omega
      have hexp : (x + M) * (x + M + 4) = x * (x + 4) + (2 * M) * (x + 2 + M / 2) := by
        calc (x + M) * (x + M + 4)
            = x * (x + 4) + M * (2 * x + 4 + M) := h1
          _ = x * (x + 4) + M * (2 * (x + 2 + M / 2)) := by rw [hsum_even]
          _ = x * (x + 4) + (2 * M) * (x + 2 + M / 2) := by ac_rfl
      rw [hexp, Nat.add_mul_mod_self_left]
    have hrew : (a + M) + 4 * (2 * t) = (a + 4 * (2 * t)) + M := by omega
    rw [hrew, Nat.mul_mod, ih, hpair (a + 4 * (2 * t)) (by omega), ← Nat.mul_mod]

/-- Full `k = 4` block product `W_4(r) = ∏_{j=0}^{2^(r-2)-1} (3 + 4j)`. -/
def mf4BlockProd (r : Nat) : Nat := step4Prod 3 (2 ^ (r - 2))

/-- **Exact `k = 4` Block Product Congruence (`∀ r ≥ 3`)**:
    `W_4(r) = ∏_{j=0}^{2^(r-2)-1} (3 + 4j) ≡ 1 + 2^(r-1) (mod 2^r)`. -/
theorem mf4_block_prod_congr (r : Nat) (hr : 3 ≤ r) :
    mf4BlockProd r % (2 ^ r) = (1 + 2 ^ (r - 1)) % (2 ^ r) := by
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  induction k with
  | zero => decide
  | succ k ih =>
    have ih' := ih (by omega)
    let M := 2 ^ (k + 3)
    have hM2 : 2 ^ (k + 4) = 2 * M := by rw [Nat.pow_succ]; omega
    have hMeven : M % 2 = 0 := by
      show 2 ^ (k + 3) % 2 = 0
      have : 2 ^ (k + 3) = 2 * 2 ^ (k + 2) := by rw [Nat.pow_succ]; omega
      rw [this]; omega
    unfold mf4BlockProd at ih' ⊢
    have hs1 : k + 4 - 2 = (k + 1) + 1 := by omega
    have hs2 : k + 3 - 2 = k + 1 := by omega
    have hs3 : k + 4 - 1 = k + 3 := by omega
    have hs4 : k + 3 - 1 = k + 2 := by omega
    rw [hs2, hs4] at ih'
    rw [hs1, hs3, hM2]
    have hpow_add : 2 ^ ((k + 1) + 1) = 2 ^ (k + 1) + 2 ^ (k + 1) := by
      rw [Nat.pow_succ, Nat.mul_two]
    rw [hpow_add, step4Prod_add]
    have h4pow : 4 * 2 ^ (k + 1) = M := by
      show 4 * 2 ^ (k + 1) = 2 ^ (k + 3)
      have hadd : k + 3 = (k + 1) + 2 := by omega
      conv => rhs; rw [hadd, Nat.pow_add]
      rw [show (2 : Nat) ^ 2 = 4 by rfl, Nat.mul_comm]
    rw [h4pow]
    have heven_len : 2 ^ (k + 1) = 2 * 2 ^ k := by rw [Nat.pow_succ]; omega
    have hshift : step4Prod (3 + M) (2 ^ (k + 1)) % (2 * M) =
                  step4Prod 3 (2 ^ (k + 1)) % (2 * M) := by
      rw [heven_len]
      exact step4Prod_shift_even_len 3 M (2 ^ k) (by decide) hMeven
    rw [Nat.mul_mod, hshift, ← Nat.mul_mod]
    let A := step4Prod 3 (2 ^ (k + 1))
    let H := 2 ^ (k + 2)
    have hMH : M = 2 * H := by
      show 2 ^ (k + 3) = 2 * 2 ^ (k + 2)
      rw [Nat.pow_succ]; omega
    have hA_mod : A % M = 1 + H := by
      rw [ih', Nat.mod_eq_of_lt]
      have hH_ge : 4 ≤ H := by
        show 4 ≤ 2 ^ (k + 2)
        exact Nat.pow_le_pow_right (n := 2) (by decide) (show 2 ≤ k + 2 by omega)
      omega
    have hA_eq : A = (1 + H) + M * (A / M) := by
      have := Nat.div_add_mod A M; omega
    have hH2_dvd : (2 * M) ∣ (H * H) := by
      show 2 * 2 ^ (k + 3) ∣ 2 ^ (k + 2) * 2 ^ (k + 2)
      rw [← Nat.pow_add]
      have hL : 2 * 2 ^ (k + 3) = 2 ^ (k + 4) := by rw [Nat.pow_succ]; omega
      rw [hL]
      exact two_pow_dvd_two_pow (by omega)
    have hM2_dvd : (2 * M) ∣ (M * M) := by
      refine ⟨H, ?_⟩
      calc M * M = M * (2 * H) := by conv => lhs; rhs; rw [hMH]
        _ = (2 * M) * H := by ac_rfl
    obtain ⟨c1, hc1⟩ := hH2_dvd
    obtain ⟨c2, hc2⟩ := hM2_dvd
    let q := A / M
    have hsq : A * A = (1 + M) + (2 * M) * (c1 + q * (1 + H) + c2 * (q * q)) := by
      have hmid : (1 + H) * (M * q) + M * q * (1 + H) = (2 * M) * (q * (1 + H)) := by
        rw [Nat.mul_comm (1 + H) (M * q), ← Nat.two_mul]; ac_rfl
      have hhh : (1 + H) * (1 + H) = 1 + 2 * H + H * H := by
        rw [Nat.add_mul, Nat.mul_add, Nat.mul_add, Nat.one_mul, Nat.mul_one, Nat.two_mul]; omega
      have hmq : (M * q) * (M * q) = (M * M) * (q * q) := by ac_rfl
      have hc2' : (M * M) * (q * q) = (2 * M) * (c2 * (q * q)) := by rw [hc2, Nat.mul_assoc]
      have hdist : (2 * M) * (c1 + q * (1 + H) + c2 * (q * q)) =
          (2 * M) * c1 + (2 * M) * (q * (1 + H)) + (2 * M) * (c2 * (q * q)) := by
        rw [Nat.mul_add, Nat.mul_add]
      have hexp : ((1 + H) + M * q) * ((1 + H) + M * q) =
          (1 + H) * (1 + H) + ((1 + H) * (M * q) + M * q * (1 + H)) + (M * q) * (M * q) := by
        rw [Nat.add_mul, Nat.mul_add (1 + H), Nat.mul_add (M * q)]; omega
      calc A * A
          = ((1 + H) + M * q) * ((1 + H) + M * q) := by rw [← hA_eq]
        _ = (1 + H) * (1 + H) + ((1 + H) * (M * q) + M * q * (1 + H)) + (M * q) * (M * q) := hexp
        _ = (1 + 2 * H + H * H) + (2 * M) * (q * (1 + H)) + (M * M) * (q * q) := by
            rw [hhh, hmid, hmq]
        _ = (1 + M) + (2 * M) * c1 + (2 * M) * (q * (1 + H)) + (2 * M) * (c2 * (q * q)) := by
            rw [← hMH, hc1, hc2']
        _ = (1 + M) + (2 * M) * (c1 + q * (1 + H) + c2 * (q * q)) := by
            rw [hdist]; omega
    rw [hsq, Nat.add_mul_mod_self_left]

private theorem mf4_add_four_mul (n t : Nat) (hn : 1 ≤ n) :
    multifactorial 4 (n + 4 * t) = multifactorial 4 n * step4Prod (n + 4) t := by
  induction t with
  | zero => simp [step4Prod]
  | succ t ih =>
    have h1 : n + 4 * (t + 1) = (n + 4 * t) + 4 := by omega
    rw [h1, mf_add_step (by decide) (by omega), ih, step4Prod]
    have h2 : (n + 4 * t) + 4 = (n + 4) + 4 * t := by omega
    rw [h2]; ac_rfl

private theorem dvd_sub_of_mod_eq_local {m a b : Nat} (hle : b ≤ a) (hmod : a % m = b % m) :
    m ∣ (a - b) := by
  have ha := Nat.div_add_mod a m
  have hb := Nat.div_add_mod b m
  have hq : b / m ≤ a / m := by
    by_cases hm : m = 0
    · subst hm; simp
    · exact Nat.div_le_div_right hle
  refine ⟨a / m - b / m, ?_⟩
  rw [Nat.mul_sub_left_distrib]
  omega

private theorem mf4_step4Prod_any_start_congr (r a : Nat) (hr : 3 ≤ r) (ha : a % 4 = 3) :
    step4Prod a (2 ^ (r - 2)) % (2 ^ r) = (1 + 2 ^ (r - 1)) % (2 ^ r) := by
  have hshift : ∀ t : Nat, step4Prod (3 + 4 * t) (2 ^ (r - 2)) % (2 ^ r) =
      step4Prod 3 (2 ^ (r - 2)) % (2 ^ r) := by
    intro t
    induction t with
    | zero => simp
    | succ t ih =>
      have h1 : 3 + 4 * (t + 1) = (3 + 4 * t) + 4 := by omega
      have h2 : step4Prod (3 + 4 * t) (2 ^ (r - 2) + 1) =
                step4Prod (3 + 4 * t) (2 ^ (r - 2)) * ((3 + 4 * t) + 4 * 2 ^ (r - 2)) := by
        rw [step4Prod]
      have h3 : step4Prod (3 + 4 * t) (1 + 2 ^ (r - 2)) =
                (3 + 4 * t) * step4Prod ((3 + 4 * t) + 4) (2 ^ (r - 2)) := by
        rw [step4Prod_add]
        simp [step4Prod]
      have hcomm : 2 ^ (r - 2) + 1 = 1 + 2 ^ (r - 2) := Nat.add_comm _ _
      have h4pow : 4 * 2 ^ (r - 2) = 2 ^ r := by
        have h22 : (2 : Nat) ^ 2 = 4 := rfl
        have hadd : r = (r - 2) + 2 := by omega
        conv => rhs; rw [hadd, Nat.pow_add, h22]
        exact Nat.mul_comm _ _
      have heq_prod : ((3 + 4 * t) * step4Prod ((3 + 4 * t) + 4) (2 ^ (r - 2))) % (2 ^ r) =
                      ((3 + 4 * t) * step4Prod (3 + 4 * t) (2 ^ (r - 2))) % (2 ^ r) := by
        rw [← h3, ← hcomm, h2, h4pow]
        rw [Nat.mul_mod, Nat.add_mod_right, ← Nat.mul_mod, Nat.mul_comm]
      have hodd : (3 + 4 * t) % 2 = 1 := by omega
      have hcop : Nat.Coprime (3 + 4 * t) (2 ^ r) := by
        apply Nat.Coprime.pow_right
        have h2' : Nat.gcd (3 + 4 * t) 2 = 1 := by
          rw [Nat.gcd_comm, Nat.gcd_rec]; simp [hodd]
        exact h2'
      have hcancel : ∀ x y : Nat, ((3 + 4 * t) * x) % (2 ^ r) = ((3 + 4 * t) * y) % (2 ^ r) →
          x % (2 ^ r) = y % (2 ^ r) := by
        intro x y hxy
        have h1' : ((3 + 4 * t) * (x % (2 ^ r))) % (2 ^ r) =
                   ((3 + 4 * t) * (y % (2 ^ r))) % (2 ^ r) := by
          calc ((3 + 4 * t) * (x % (2 ^ r))) % (2 ^ r)
              = ((3 + 4 * t) * x) % (2 ^ r) := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
            _ = ((3 + 4 * t) * y) % (2 ^ r) := hxy
            _ = ((3 + 4 * t) * (y % (2 ^ r))) % (2 ^ r) := by
                symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
        by_cases hle : x % (2 ^ r) ≤ y % (2 ^ r)
        · have hsub_dvd : (2 ^ r) ∣ ((3 + 4 * t) * (y % (2 ^ r) - x % (2 ^ r))) := by
            rw [Nat.mul_sub_left_distrib]
            exact dvd_sub_of_mod_eq_local (Nat.mul_le_mul_left _ hle) h1'.symm
          have hd : (2 ^ r) ∣ (y % (2 ^ r) - x % (2 ^ r)) := hcop.symm.dvd_of_dvd_mul_left hsub_dvd
          have hlt : y % (2 ^ r) - x % (2 ^ r) < 2 ^ r := by
            have := Nat.mod_lt y (Nat.pow_pos (a := 2) (n := r) (by decide)); omega
          have hz : y % (2 ^ r) - x % (2 ^ r) = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
          omega
        · have hsub_dvd : (2 ^ r) ∣ ((3 + 4 * t) * (x % (2 ^ r) - y % (2 ^ r))) := by
            rw [Nat.mul_sub_left_distrib]
            exact dvd_sub_of_mod_eq_local (Nat.mul_le_mul_left _ (by omega)) h1'
          have hd : (2 ^ r) ∣ (x % (2 ^ r) - y % (2 ^ r)) := hcop.symm.dvd_of_dvd_mul_left hsub_dvd
          have hlt : x % (2 ^ r) - y % (2 ^ r) < 2 ^ r := by
            have := Nat.mod_lt x (Nat.pow_pos (a := 2) (n := r) (by decide)); omega
          have hz : x % (2 ^ r) - y % (2 ^ r) = 0 := Nat.eq_zero_of_dvd_of_lt hd hlt
          omega
      rw [h1, hcancel _ _ heq_prod, ih]
  have ha_eq : a = 3 + 4 * (a / 4) := by omega
  rw [ha_eq, hshift (a / 4)]
  exact mf4_block_prod_congr r hr

private theorem mf4_odd_lifting_mod3 (r n : Nat) (hr : 3 ≤ r) (hn : n % 4 = 3) :
    multifactorial 4 (n + 2 ^ r) % (2 ^ r) = (multifactorial 4 n + 2 ^ (r - 1)) % (2 ^ r) := by
  have h4pow : 2 ^ r = 4 * 2 ^ (r - 2) := by
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    have hadd : r = (r - 2) + 2 := by omega
    conv => lhs; rw [hadd, Nat.pow_add, h22]
    exact Nat.mul_comm _ _
  rw [h4pow, mf4_add_four_mul n (2 ^ (r - 2)) (by omega)]
  rw [← h4pow, Nat.mul_mod, mf4_step4Prod_any_start_congr r (n + 4) hr (by omega),
      ← Nat.mul_mod, Nat.mul_add, Nat.mul_one]
  have hodd : multifactorial 4 n % 2 = 1 := by
    have ha : n = 3 + 4 * (n / 4) := by omega
    rw [ha, mf4_add_four_mul 3 (n / 4) (by decide), Nat.mul_mod]
    have h3 : multifactorial 4 3 % 2 = 1 := by decide
    rw [h3, step4Prod_odd 7 (n / 4) (by decide)]
  have heq : multifactorial 4 n * 2 ^ (r - 1) =
             2 ^ (r - 1) + 2 ^ r * (multifactorial 4 n / 2) := by
    have h2 : 2 ^ r = 2 ^ (r - 1) * 2 := by
      have : r = (r - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
    have hmf : multifactorial 4 n = 1 + 2 * (multifactorial 4 n / 2) := by omega
    calc multifactorial 4 n * 2 ^ (r - 1)
        = (1 + 2 * (multifactorial 4 n / 2)) * 2 ^ (r - 1) := by rw [← hmf]
      _ = 2 ^ (r - 1) + (2 ^ (r - 1) * 2) * (multifactorial 4 n / 2) := by
          rw [Nat.add_mul, Nat.one_mul]; ac_rfl
      _ = 2 ^ (r - 1) + 2 ^ r * (multifactorial 4 n / 2) := by rw [← h2]
  rw [heq, ← Nat.add_assoc, Nat.add_mul_mod_self_left]

/-- **Exact `k = 4` 2-adic Bijection & Periodicity (`∀ r ≥ 3`)**:
    For every `r ≥ 3`:
    1. Periodicity: `(n + 2^(r+1))!_(4) ≡ n!_(4) (mod 2^r)` for all `n ≡ 3 (mod 4)`.
    2. Exact bijection: `m ↦ (3 + 4m)!_(4) mod 2^r` bijects `{0 ≤ m < 2^(r-1)}` onto ALL
       `2^(r-1)` odd residues modulo `2^r`. -/
theorem mf4_mod3_bijective_two_pow (r : Nat) (hr : 3 ≤ r) :
    (∀ n : Nat, n % 4 = 3 →
      multifactorial 4 (n + 2 ^ (r + 1)) % (2 ^ r) = multifactorial 4 n % (2 ^ r)) ∧
    (∀ m₁ m₂ : Nat, m₁ < 2 ^ (r - 1) → m₂ < 2 ^ (r - 1) →
      multifactorial 4 (3 + 4 * m₁) % (2 ^ r) = multifactorial 4 (3 + 4 * m₂) % (2 ^ r) →
      m₁ = m₂) ∧
    (∀ u : Nat, u < 2 ^ r → u % 2 = 1 →
      ∃ m : Nat, m < 2 ^ (r - 1) ∧ multifactorial 4 (3 + 4 * m) % (2 ^ r) = u) := by
  have hper : ∀ r' : Nat, 3 ≤ r' → ∀ n : Nat, n % 4 = 3 →
      multifactorial 4 (n + 2 ^ (r' + 1)) % (2 ^ r') = multifactorial 4 n % (2 ^ r') := by
    intro r' hr' n hn
    have h2 : 2 ^ (r' + 1) = 2 ^ r' + 2 ^ r' := by rw [Nat.pow_succ, Nat.mul_two]
    have h4dvd : 4 ∣ 2 ^ r' := show 2 ^ 2 ∣ 2 ^ r' from two_pow_dvd_two_pow (by omega)
    have hn' : (n + 2 ^ r') % 4 = 3 := by obtain ⟨c, hc⟩ := h4dvd; omega
    rw [h2, ← Nat.add_assoc, mf4_odd_lifting_mod3 r' (n + 2 ^ r') hr' hn',
        Nat.add_mod, mf4_odd_lifting_mod3 r' n hr' hn, ← Nat.add_mod, Nat.add_assoc]
    have hsum : 2 ^ (r' - 1) + 2 ^ (r' - 1) = 2 ^ r' := by
      have : r' = (r' - 1) + 1 := by omega
      conv => rhs; rw [this, Nat.pow_succ, Nat.mul_two]
    rw [hsum, Nat.add_mod_right]
  refine ⟨hper r hr, ?_⟩
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 3 := ⟨r - 3, by omega⟩
  induction k with
  | zero =>
    constructor
    · intro m₁ m₂ h1 h2 heq
      have hfin : ∀ a b : Fin 4,
          multifactorial 4 (3 + 4 * a.val) % 8 = multifactorial 4 (3 + 4 * b.val) % 8 →
          a.val = b.val := by decide
      exact hfin ⟨m₁, h1⟩ ⟨m₂, h2⟩ heq
    · intro u hu hodd
      have hfin : ∀ v : Fin 8, v.val % 2 = 1 →
          ∃ a : Fin 4, multifactorial 4 (3 + 4 * a.val) % 8 = v.val := by decide
      obtain ⟨a, ha⟩ := hfin ⟨u, hu⟩ hodd
      exact ⟨a.val, a.isLt, ha⟩
  | succ k ih =>
    have ih' := ih (by omega)
    let M := 2 ^ (k + 3)
    let H := 2 ^ (k + 2)
    have hM2 : 2 ^ (k + 4) = 2 * M := by rw [Nat.pow_succ]; omega
    have hM_sub : k + 4 - 1 = k + 3 := by omega
    have hH_sub : k + 3 - 1 = k + 2 := by omega
    rw [hH_sub] at ih'
    rw [hM_sub]
    have hMpos : 0 < M := Nat.pow_pos (by decide)
    have hHpos : 0 < H := Nat.pow_pos (by decide)
    have hMH : M = 2 * H := by
      show 2 ^ (k + 3) = 2 * 2 ^ (k + 2)
      rw [Nat.pow_succ]; omega
    have hlift : ∀ m : Nat,
        multifactorial 4 (3 + 4 * (m + H)) % (2 * M) =
          (multifactorial 4 (3 + 4 * m) + M) % (2 * M) := by
      intro m
      have hrew : 3 + 4 * (m + H) = (3 + 4 * m) + 2 ^ (k + 4) := by
        have h4H : 4 * H = 2 ^ (k + 4) := by
          show 4 * 2 ^ (k + 2) = 2 ^ (k + 4)
          have hadd : k + 4 = (k + 2) + 2 := by omega
          conv => rhs; rw [hadd, Nat.pow_add]
          rw [show (2 : Nat) ^ 2 = 4 by rfl, Nat.mul_comm]
        omega
      rw [hrew, ← hM2]
      have h := mf4_odd_lifting_mod3 (k + 4) (3 + 4 * m) (by omega) (by omega)
      have hs : k + 4 - 1 = k + 3 := by omega
      rw [hs] at h
      exact h
    constructor
    · intro m₁ m₂ h1 h2 heq
      rw [hM2] at heq
      have hdivM : M ∣ (2 * M) := Nat.dvd_mul_left M 2
      have hstep : ∀ m : Nat, m < M →
          multifactorial 4 (3 + 4 * m) % M = multifactorial 4 (3 + 4 * (m % H)) % M := by
        intro m hmLT
        by_cases hlt : m < H
        · rw [Nat.mod_eq_of_lt hlt]
        · have hsub : m = (m - H) + H := by omega
          have hmm : m % H = m - H := by
            rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          rw [hmm]
          conv => lhs; rw [hsub]
          calc multifactorial 4 (3 + 4 * ((m - H) + H)) % M
              = (multifactorial 4 (3 + 4 * ((m - H) + H)) % (2 * M)) % M :=
                (Nat.mod_mod_of_dvd _ hdivM).symm
            _ = ((multifactorial 4 (3 + 4 * (m - H)) + M) % (2 * M)) % M := by rw [hlift]
            _ = (multifactorial 4 (3 + 4 * (m - H)) + M) % M := Nat.mod_mod_of_dvd _ hdivM
            _ = multifactorial 4 (3 + 4 * (m - H)) % M := Nat.add_mod_right _ M
      have hmodM : multifactorial 4 (3 + 4 * (m₁ % H)) % M =
                   multifactorial 4 (3 + 4 * (m₂ % H)) % M := by
        rw [← hstep m₁ h1, ← hstep m₂ h2]
        calc multifactorial 4 (3 + 4 * m₁) % M
            = (multifactorial 4 (3 + 4 * m₁) % (2 * M)) % M := (Nat.mod_mod_of_dvd _ hdivM).symm
          _ = (multifactorial 4 (3 + 4 * m₂) % (2 * M)) % M := by rw [heq]
          _ = multifactorial 4 (3 + 4 * m₂) % M := Nat.mod_mod_of_dvd _ hdivM
      have hbase_eq : m₁ % H = m₂ % H :=
        ih'.1 (m₁ % H) (m₂ % H) (Nat.mod_lt _ hHpos) (Nat.mod_lt _ hHpos) hmodM
      by_cases h1lt : m₁ < H <;> by_cases h2lt : m₂ < H
      · rw [Nat.mod_eq_of_lt h1lt, Nat.mod_eq_of_lt h2lt] at hbase_eq; exact hbase_eq
      · rw [Nat.mod_eq_of_lt h1lt] at hbase_eq
        have hm2 : m₂ = m₁ + H := by
          have : m₂ % H = m₂ - H := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hm2, hlift m₁] at heq
        exact absurd heq.symm (add_mod_two_mul_ne hMpos)
      · rw [Nat.mod_eq_of_lt h2lt] at hbase_eq
        have hm1 : m₁ = m₂ + H := by
          have : m₁ % H = m₁ - H := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
          omega
        rw [hm1, hlift m₂] at heq
        exact absurd heq (add_mod_two_mul_ne hMpos)
      · have h1s : m₁ % H = m₁ - H := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        have h2s : m₂ % H = m₂ - H := by rw [Nat.mod_eq_sub_mod (by omega), Nat.mod_eq_of_lt (by omega)]
        omega
    · intro u hu hodd
      rw [hM2] at hu ⊢
      have h2M : 2 ∣ M := show 2 ^ 1 ∣ 2 ^ (k + 3) from two_pow_dvd_two_pow (by omega)
      have hodd' : (u % M) % 2 = 1 := by rw [Nat.mod_mod_of_dvd _ h2M]; exact hodd
      obtain ⟨m₀, hm₀_lt, hm₀_eq⟩ := ih'.2 (u % M) (Nat.mod_lt _ hMpos) hodd'
      rcases mod_two_mul_cases hMpos hu hm₀_eq with hc1 | hc2
      · exact ⟨m₀, by omega, hc1⟩
      · refine ⟨m₀ + H, by omega, ?_⟩
        rw [hlift m₀]; exact hc2

/-- Number of surviving odd residue classes `n ∈ {1, 3, ..., 2^(r+1)-1}` (one full period
    modulo `2^r`) for which `n!_(4) + 1` is a square modulo `2^r`. -/
def mf4OddSurvivors (r : Nat) : Nat :=
  ((List.range (2 ^ (r + 1))).filter (fun n =>
    decide (n % 2 = 1) && isSqMod ((multifactorial 4 n + 1) % (2 ^ r)) (2 ^ r))).length

/-- **Exact Arbitrary-`r` 2-adic Survival Formula for `k = 4` (`23/24` Odd Obstruction)**:
    For every `r ≥ 4`,
    `3 * mf4OddSurvivors r = 2^(r-3) + (if r % 2 = 0 then 4 else 5)`.
    Since there are `2^r` odd residues in `{1, 3, ..., 2^(r+1)-1}`, the `2`-adic Haar survival
    measure on odd integers is `lim_{r → ∞} mf4OddSurvivors r / 2^r = 1/24`
    (`23/24 = 95.8333...%` of odd integers obstructed, `23/48 = 47.9166...%` of all integers). -/
theorem mf4_2adic_exact_closed_form (r : Nat) (hr : 4 ≤ r) :
    3 * mf4OddSurvivors r = 2 ^ (r - 3) + if r % 2 = 0 then 4 else 5 := by
  suffices hcount : mf4OddSurvivors r = squaresMod (2 ^ (r - 2)) by
    rw [hcount]
    have hsq := squaresMod_two_pow_closed_form (r - 2) (by omega)
    have hpar : (r - 2) % 2 = r % 2 := by omega
    have hsub : r - 2 - 1 = r - 3 := by omega
    rw [hpar, hsub] at hsq
    exact hsq
  have hmod1_zero : ∀ n : Nat, n % 4 = 1 →
      isSqMod ((multifactorial 4 n + 1) % (2 ^ r)) (2 ^ r) = false := by
    intro n hn1
    have hmf1 : multifactorial 4 n % 4 = 1 := by
      have ha : n = 1 + 4 * (n / 4) := by omega
      rw [ha, mf4_add_four_mul 1 (n / 4) (by decide)]
      have h1 : multifactorial 4 1 = 1 := by decide
      rw [h1, Nat.one_mul]
      suffices ∀ t : Nat, step4Prod 5 t % 4 = 1 by exact this (n / 4)
      intro t
      induction t with
      | zero => decide
      | succ t ih =>
        rw [step4Prod, Nat.mul_mod, ih]
        have : (5 + 4 * t) % 4 = 1 := by omega
        rw [this]
    have h4dvd : 4 ∣ 2 ^ r := show 2 ^ 2 ∣ 2 ^ r from two_pow_dvd_two_pow (by omega)
    cases hsq : isSqMod ((multifactorial 4 n + 1) % (2 ^ r)) (2 ^ r) with
    | false => rfl
    | true =>
      obtain ⟨x, hx⟩ := (isSqMod_iff (Nat.pow_pos (by decide))).mp hsq
      have hmod4 : (x * x) % 4 = 2 := by
        calc (x * x) % 4
            = ((x * x) % (2 ^ r)) % 4 := (Nat.mod_mod_of_dvd _ h4dvd).symm
          _ = (((multifactorial 4 n + 1) % (2 ^ r)) % (2 ^ r)) % 4 := by rw [hx]
          _ = (multifactorial 4 n + 1) % 4 := by rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ h4dvd]
          _ = (multifactorial 4 n % 4 + 1 % 4) % 4 := Nat.add_mod _ _ _
          _ = 2 := by rw [hmf1]
      have hx4 : x % 4 = 0 ∨ x % 4 = 1 ∨ x % 4 = 2 ∨ x % 4 = 3 := by omega
      rcases hx4 with h | h | h | h <;> rw [Nat.mul_mod, h] at hmod4 <;> omega
  unfold mf4OddSurvivors squaresMod
  let M := 2 ^ r
  let Q := 2 ^ (r - 2)
  have hM4Q : M = 4 * Q := by
    show 2 ^ r = 4 * 2 ^ (r - 2)
    have h22 : (2 : Nat) ^ 2 = 4 := rfl
    have hadd : r = (r - 2) + 2 := by omega
    conv => lhs; rw [hadd, Nat.pow_add, h22]
    exact Nat.mul_comm _ _
  have hQpos : 0 < Q := Nat.pow_pos (by decide)
  have hMpos : 0 < M := Nat.pow_pos (by decide)
  have h4dvd : 4 ∣ M := ⟨Q, hM4Q⟩
  have h2dvd : 2 ∣ M := show 2 ^ 1 ∣ 2 ^ r from two_pow_dvd_two_pow (by omega)
  have hbij := mf4_mod3_bijective_two_pow r (by omega)
  have h4mod_of : ∀ n : Nat, n % 4 = 3 → isSqMod ((multifactorial 4 n + 1) % M) M = true →
      ((multifactorial 4 n + 1) % M) % 4 = 0 := by
    intro n hn3 hsq
    obtain ⟨x, hx⟩ := (isSqMod_iff hMpos).mp hsq
    have hmf_odd : multifactorial 4 n % 2 = 1 := by
      have ha : n = 3 + 4 * (n / 4) := by omega
      rw [ha, mf4_add_four_mul 3 (n / 4) (by decide), Nat.mul_mod]
      have h3 : multifactorial 4 3 % 2 = 1 := by decide
      rw [h3, step4Prod_odd 7 (n / 4) (by decide)]
    have hx_even : x % 2 = 0 := by
      have h2 : (x * x) % 2 = 0 := by
        calc (x * x) % 2
            = ((x * x) % M) % 2 := (Nat.mod_mod_of_dvd _ h2dvd).symm
          _ = (((multifactorial 4 n + 1) % M) % M) % 2 := by rw [hx]
          _ = (multifactorial 4 n + 1) % 2 := by rw [Nat.mod_mod, Nat.mod_mod_of_dvd _ h2dvd]
          _ = 0 := by omega
      have hx2 : x % 2 = 0 ∨ x % 2 = 1 := by omega
      rcases hx2 with h | h
      · exact h
      · rw [Nat.mul_mod, h] at h2; omega
    calc ((multifactorial 4 n + 1) % M) % 4
        = (((multifactorial 4 n + 1) % M) % M) % 4 := by rw [Nat.mod_mod]
      _ = ((x * x) % M) % 4 := by rw [← hx]
      _ = (x * x) % 4 := Nat.mod_mod_of_dvd _ h4dvd
      _ = 0 := by
          have : x = 2 * (x / 2) := by omega
          rw [this]
          have h22 : 2 * 2 = 4 := rfl
          have : 2 * (x / 2) * (2 * (x / 2)) = 4 * ((x / 2) * (x / 2)) := by
            rw [← h22]; ac_rfl
          rw [this, Nat.mul_mod_right]
  have hsq4_iff : ∀ a : Nat, isSqMod (4 * a) M = isSqMod a Q := by
    intro a
    have hr' : r = (r - 2) + 2 := by omega
    show isSqMod (4 * a) (2 ^ r) = isSqMod a (2 ^ (r - 2))
    conv => lhs; rw [hr']
    exact isSqMod_four_mul (r - 2) a (by omega)
  let f : Nat → Nat := fun n => ((multifactorial 4 n + 1) % M) / 4
  refine length_eq_of_bij f
    (List.nodup_range.filter _)
    (List.nodup_range.filter _) ?_ ?_ ?_
  · intro n hn
    rw [List.mem_filter, List.mem_range] at hn ⊢
    rcases hn with ⟨_hn_lt, hcond⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hcond
    rcases hcond with ⟨hodd, hsq⟩
    have hlt_M : (multifactorial 4 n + 1) % M < M := Nat.mod_lt _ hMpos
    refine ⟨by dsimp [f]; omega, ?_⟩
    have hn3 : n % 4 = 3 := by
      by_cases h3 : n % 4 = 3
      · exact h3
      · have hn1 : n % 4 = 1 := by omega
        rw [hmod1_zero n hn1] at hsq; exact absurd hsq Bool.false_ne_true
    have h4mod := h4mod_of n hn3 hsq
    have h4f : (multifactorial 4 n + 1) % M = 4 * f n := by dsimp [f]; omega
    rw [h4f, hsq4_iff] at hsq
    exact hsq
  · intro n₁ hn₁ n₂ hn₂ heq
    rw [List.mem_filter, List.mem_range] at hn₁ hn₂
    rcases hn₁ with ⟨h1lt, hc1⟩
    rcases hn₂ with ⟨h2lt, hc2⟩
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hc1 hc2
    have hn1_3 : n₁ % 4 = 3 := by
      by_cases h3 : n₁ % 4 = 3
      · exact h3
      · have : n₁ % 4 = 1 := by omega
        rw [hmod1_zero n₁ this] at hc1; exact absurd hc1.2 Bool.false_ne_true
    have hn2_3 : n₂ % 4 = 3 := by
      by_cases h3 : n₂ % 4 = 3
      · exact h3
      · have : n₂ % 4 = 1 := by omega
        rw [hmod1_zero n₂ this] at hc2; exact absurd hc2.2 Bool.false_ne_true
    have h4_1 := h4mod_of n₁ hn1_3 hc1.2
    have h4_2 := h4mod_of n₂ hn2_3 hc2.2
    dsimp [f] at heq
    have hadd_eq : (multifactorial 4 n₁ + 1) % M = (multifactorial 4 n₂ + 1) % M := by omega
    have hmf_eq : multifactorial 4 n₁ % M = multifactorial 4 n₂ % M := by
      have h1' : (multifactorial 4 n₁ + 1) % M = (multifactorial 4 n₁ % M + 1) % M := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < M by omega)]
      have h2' : (multifactorial 4 n₂ + 1) % M = (multifactorial 4 n₂ % M + 1) % M := by
        rw [Nat.add_mod, Nat.mod_eq_of_lt (show 1 < M by omega)]
      have hl1 := Nat.mod_lt (multifactorial 4 n₁) hMpos
      have hl2 := Nat.mod_lt (multifactorial 4 n₂) hMpos
      rw [h1', h2'] at hadd_eq
      by_cases ha : multifactorial 4 n₁ % M + 1 < M <;>
      by_cases hb : multifactorial 4 n₂ % M + 1 < M
      · rw [Nat.mod_eq_of_lt ha, Nat.mod_eq_of_lt hb] at hadd_eq; omega
      · rw [Nat.mod_eq_of_lt ha] at hadd_eq
        have hb' : multifactorial 4 n₂ % M + 1 = M := by omega
        rw [hb', Nat.mod_self] at hadd_eq; omega
      · rw [Nat.mod_eq_of_lt hb] at hadd_eq
        have ha' : multifactorial 4 n₁ % M + 1 = M := by omega
        rw [ha', Nat.mod_self] at hadd_eq; omega
      · omega
    have h1_eq : n₁ = 3 + 4 * (n₁ / 4) := by omega
    have h2_eq : n₂ = 3 + 4 * (n₂ / 4) := by omega
    have h2r : 2 ^ (r + 1) = 4 * 2 ^ (r - 1) := by
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      have hadd : r + 1 = (r - 1) + 2 := by omega
      conv => lhs; rw [hadd, Nat.pow_add, h22]
      exact Nat.mul_comm _ _
    have hm1_lt : n₁ / 4 < 2 ^ (r - 1) := by omega
    have hm2_lt : n₂ / 4 < 2 ^ (r - 1) := by omega
    rw [h1_eq, h2_eq] at hmf_eq
    have hq_eq : n₁ / 4 = n₂ / 4 := hbij.2.1 (n₁ / 4) (n₂ / 4) hm1_lt hm2_lt hmf_eq
    omega
  · intro s hs
    rw [List.mem_filter, List.mem_range] at hs
    rcases hs with ⟨hs_lt, hsq_s⟩
    let u := if s = 0 then M - 1 else 4 * s - 1
    have hu_lt : u < M := by dsimp [u]; split <;> omega
    have hu_odd : u % 2 = 1 := by
      have hMeven : M % 2 = 0 := by
        show 2 ^ r % 2 = 0
        have h2r' : 2 ^ r = 2 * 2 ^ (r - 1) := by
          have hadd : r = (r - 1) + 1 := by omega
          conv => lhs; rw [hadd, Nat.pow_succ]
          exact Nat.mul_comm _ _
        rw [h2r']; omega
      dsimp [u]; split <;> omega
    obtain ⟨m, hm_lt, hm_eq⟩ := hbij.2.2 u hu_lt hu_odd
    let n := 3 + 4 * m
    have h2r : 2 ^ (r + 1) = 4 * 2 ^ (r - 1) := by
      have h22 : (2 : Nat) ^ 2 = 4 := rfl
      have hadd : r + 1 = (r - 1) + 2 := by omega
      conv => lhs; rw [hadd, Nat.pow_add, h22]
      exact Nat.mul_comm _ _
    have hn_lt : n < 2 ^ (r + 1) := by dsimp [n]; omega
    have hadd_4s : (multifactorial 4 n + 1) % M = 4 * s := by
      rw [Nat.add_mod, hm_eq]
      dsimp [u]
      by_cases hs0 : s = 0
      · simp only [hs0, ↓reduceIte]
        have h1 : (M - 1 + 1 % M) % M = 0 := by
          rw [Nat.mod_eq_of_lt (show 1 < M by omega)]
          have : M - 1 + 1 = M := by omega
          rw [this, Nat.mod_self]
        rw [h1]
      · simp only [hs0, ↓reduceIte]
        rw [Nat.mod_eq_of_lt (show 1 < M by omega)]
        have : 4 * s - 1 + 1 = 4 * s := by omega
        rw [this, Nat.mod_eq_of_lt (by omega)]
    have hsq_4s : isSqMod (4 * s) M = true := by
      rw [hsq4_iff]; exact hsq_s
    refine ⟨n, ?_, ?_⟩
    · rw [List.mem_filter, List.mem_range]
      refine ⟨hn_lt, ?_⟩
      simp only [Bool.and_eq_true, decide_eq_true_eq]
      exact ⟨by dsimp [n]; omega, by rw [hadd_4s]; exact hsq_4s⟩
    · dsimp [f]; rw [hadd_4s]; omega

-- ============================================================================
-- Part 10C: Universal Odd-Prime Teichmüller–Fermat-Quotient Lifting (`p ≥ 5`)
-- ============================================================================

/-- General arithmetic-progression product `∏_{j=0}^{k-1} (a + step * j)`. -/
def stepProd (a step : Nat) : Nat → Nat
  | 0 => 1
  | k + 1 => stepProd a step k * (a + step * k)

/-- Formal linear-perturbation derivative of `stepProd`:
    `stepProd (a + t*M) p k ≡ stepProd a p k + t*M * stepProdDeriv a p k (mod S)` whenever `S ∣ M²`. -/
def stepProdDeriv (a p : Nat) : Nat → Nat
  | 0 => 0
  | k + 1 => stepProdDeriv a p k * (a + p * k) + stepProd a p k

/-- Full prime block product `B_r(a) = ∏_{j=0}^{p^(r-1)-1} (a + j*p)`. -/
def primeBlockProd (p a r : Nat) : Nat := stepProd a p (p ^ (r - 1))

/-- Period ratio `R_r(m) = ∏_{j=1}^{d*p^(r-1)} (a + (m + j)*p)` for `n!_(p)` on residue class `a (mod p)`. -/
def mfPrimeRatio (p a d r m : Nat) : Nat := stepProd (a + (m + 1) * p) p (d * p ^ (r - 1))

private def triSum : Nat → Nat
  | 0 => 0
  | k + 1 => triSum k + k

private def elemSym2 : Nat → Nat
  | 0 => 0
  | k + 1 => elemSym2 k + k * triSum k

private theorem two_mul_triSum (k : Nat) : 2 * triSum k = k * (k - 1) := by
  induction k with
  | zero => simp [triSum]
  | succ k ih =>
    rw [triSum, Nat.mul_add, ih]
    cases k with
    | zero => decide
    | succ k' =>
      have h1 : k' + 1 - 1 = k' := by omega
      have h2 : k' + 1 + 1 - 1 = k' + 1 := by omega
      rw [h1, h2]
      calc (k' + 1) * k' + 2 * (k' + 1)
          = k' * (k' + 1) + 2 * (k' + 1) := by rw [Nat.mul_comm (k' + 1) k']
        _ = (k' + 2) * (k' + 1) := (Nat.add_mul k' 2 (k' + 1)).symm
        _ = (k' + 1 + 1) * (k' + 1) := rfl

private theorem twentyfour_mul_elemSym2 (k : Nat) (hk : 2 ≤ k) :
    24 * elemSym2 k = k * (k - 1) * (k - 2) * (3 * k - 1) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero => decide
  | succ m ih =>
    have ih' := ih (by omega)
    have hrew : m + 1 + 2 = (m + 2) + 1 := by omega
    rw [hrew, elemSym2, Nat.mul_add, ih']
    have htri : 2 * triSum (m + 2) = (m + 2) * (m + 1) := by
      have := two_mul_triSum (m + 2)
      have hsub : m + 2 - 1 = m + 1 := by omega
      rwa [hsub] at this
    have h24 : 24 * ((m + 2) * triSum (m + 2)) = 12 * (m + 2) * ((m + 2) * (m + 1)) := by
      calc 24 * ((m + 2) * triSum (m + 2))
          = 12 * (m + 2) * (2 * triSum (m + 2)) := by
              have h12 : 12 * 2 = 24 := rfl
              rw [← h12]; ac_rfl
        _ = 12 * (m + 2) * ((m + 2) * (m + 1)) := by rw [htri]
    rw [h24]
    have hs1 : m + 2 - 1 = m + 1 := by omega
    have hs2 : m + 2 - 2 = m := by omega
    have hs3 : 3 * (m + 2) - 1 = 3 * m + 5 := by omega
    have hs4 : m + 2 + 1 - 1 = m + 2 := by omega
    have hs5 : m + 2 + 1 - 2 = m + 1 := by omega
    have hs6 : 3 * (m + 2 + 1) - 1 = 3 * m + 8 := by omega
    rw [hs1, hs2, hs3, hs4, hs5, hs6]
    have hpoly : m * (3 * m + 5) + 12 * (m + 2) = (m + 2 + 1) * (3 * m + 8) := by
      simp only [Nat.mul_add, Nat.add_mul]
      have h3m : m * (3 * m) = 3 * (m * m) := by ac_rfl
      have h3m' : (m + 2) * (3 * m) = 3 * (m * m) + 6 * m := by
        rw [Nat.add_mul]
        have : m * (3 * m) = 3 * (m * m) := by ac_rfl
        have : 2 * (3 * m) = 6 * m := by omega
        omega
      omega
    have hlhs : (m + 2) * (m + 1) * m * (3 * m + 5) + 12 * (m + 2) * ((m + 2) * (m + 1)) =
        (m + 2) * (m + 1) * (m * (3 * m + 5) + 12 * (m + 2)) := by
      have h1 : (m + 2) * (m + 1) * m * (3 * m + 5) = (m + 2) * (m + 1) * (m * (3 * m + 5)) := by ac_rfl
      have h2 : 12 * (m + 2) * ((m + 2) * (m + 1)) = (m + 2) * (m + 1) * (12 * (m + 2)) := by ac_rfl
      rw [h1, h2, ← Nat.mul_add]
    have hrhs : (m + 2 + 1) * (m + 2) * (m + 1) * (3 * m + 8) =
        (m + 2) * (m + 1) * ((m + 2 + 1) * (3 * m + 8)) := by ac_rfl
    rw [hlhs, hrhs, hpoly]

private theorem stepProd_add (a step k₁ k₂ : Nat) :
    stepProd a step (k₁ + k₂) = stepProd a step k₁ * stepProd (a + step * k₁) step k₂ := by
  induction k₂ with
  | zero => simp [stepProd]
  | succ k₂ ih =>
    have h1 : k₁ + (k₂ + 1) = (k₁ + k₂) + 1 := by omega
    have h2 : a + step * (k₁ + k₂) = (a + step * k₁) + step * k₂ := by
      rw [Nat.mul_add]; omega
    rw [h1, stepProd, ih, stepProd, h2, Nat.mul_assoc]

private theorem pow_dvd_pow_of_le (p a b : Nat) (h : a ≤ b) : p ^ a ∣ p ^ b := by
  refine ⟨p ^ (b - a), ?_⟩
  rw [← Nat.pow_add, show a + (b - a) = b by omega]

private theorem stepProd_shift_linear (a p t M S k : Nat) (hM2 : S ∣ M * M) :
    stepProd (a + t * M) p k % S = (stepProd a p k + t * M * stepProdDeriv a p k) % S := by
  induction k with
  | zero => simp [stepProd, stepProdDeriv]
  | succ k ih =>
    rw [stepProd, Nat.mul_mod, ih, ← Nat.mul_mod]
    obtain ⟨c, hc⟩ := hM2
    let P := stepProd a p k
    let D := stepProdDeriv a p k
    let x := a + p * k
    have hrew : a + t * M + p * k = x + t * M := by dsimp [x]; omega
    rw [hrew]
    have hexp : (P + t * M * D) * (x + t * M) =
        (P * x + t * M * (D * x + P)) + S * (c * (t * t * D)) := by
      have hMM : (t * M * D) * (t * M) = S * (c * (t * t * D)) := by
        calc (t * M * D) * (t * M)
            = (M * M) * (t * t * D) := by ac_rfl
          _ = (S * c) * (t * t * D) := by rw [hc]
          _ = S * (c * (t * t * D)) := by ac_rfl
      have h1 : (P + t * M * D) * (x + t * M) =
          P * x + P * (t * M) + (t * M * D) * x + (t * M * D) * (t * M) := by
        rw [Nat.add_mul, Nat.mul_add P, Nat.mul_add (t * M * D)]; ac_rfl
      have h2 : P * (t * M) + (t * M * D) * x = t * M * (D * x + P) := by
        have ha : P * (t * M) = t * M * P := Nat.mul_comm _ _
        have hb : (t * M * D) * x = t * M * (D * x) := by ac_rfl
        rw [ha, hb, Nat.add_comm, ← Nat.mul_add]
      rw [h1, hMM]
      have h3 : P * x + P * (t * M) + t * M * D * x = P * x + (P * (t * M) + t * M * D * x) := by omega
      rw [h3, h2]
    rw [hexp, Nat.add_mul_mod_self_left]
    rfl

private theorem stepProd_mod_p (a p k : Nat) : stepProd a p k % p = (a ^ k) % p := by
  induction k with
  | zero => simp [stepProd]
  | succ k ih =>
    rw [stepProd, Nat.mul_mod, ih, Nat.add_mul_mod_self_left, ← Nat.mul_mod, Nat.pow_succ]

private theorem stepProdDeriv_mod_p (a p k : Nat) (hk : 1 ≤ k) :
    stepProdDeriv a p k % p = (k * a ^ (k - 1)) % p := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 1 := ⟨k - 1, by omega⟩
  induction m with
  | zero => simp [stepProdDeriv, stepProd]
  | succ m ih =>
    have ih' := ih (by omega)
    have hsub1 : m + 1 - 1 = m := by omega
    have hsub2 : m + 1 + 1 - 1 = m + 1 := by omega
    rw [hsub1] at ih'
    rw [hsub2, stepProdDeriv, Nat.add_mod, Nat.mul_mod, ih', Nat.add_mul_mod_self_left,
        stepProd_mod_p, ← Nat.mul_mod, ← Nat.add_mod]
    have hpow : (m + 1) * a ^ m * a + a ^ (m + 1) = (m + 1 + 1) * a ^ (m + 1) := by
      have ha : (m + 1) * a ^ m * a = (m + 1) * a ^ (m + 1) := by rw [Nat.pow_succ]; ac_rfl
      calc (m + 1) * a ^ m * a + a ^ (m + 1)
          = (m + 1) * a ^ (m + 1) + 1 * a ^ (m + 1) := by rw [ha, Nat.one_mul]
        _ = (m + 1 + 1) * a ^ (m + 1) := (Nat.add_mul (m + 1) 1 (a ^ (m + 1))).symm
    rw [hpow]

private theorem stepProd_block_mul (a p L M : Nat) (hLM : M = p * L) (m : Nat) :
    stepProd a p (m * L) = match m with
      | 0 => 1
      | m' + 1 => stepProd a p (m' * L) * stepProd (a + m' * M) p L := by
  cases m with
  | zero => simp [stepProd]
  | succ m' =>
    have h1 : (m' + 1) * L = m' * L + L := by rw [Nat.add_mul, Nat.one_mul]
    rw [h1, stepProd_add]
    have h2 : p * (m' * L) = m' * M := by rw [hLM]; ac_rfl
    rw [h2]

private theorem linear_prod_pow_congr (B D M S : Nat) (hM2 : S ∣ M * M) :
    ∀ m : Nat, 1 ≤ m →
      (match m with
        | 0 => 1
        | _ => 0) = 0 ∧
      ∀ (f : Nat → Nat),
        (∀ t, f t % S = (B + t * M * D) % S) →
        (Nat.rec (motive := fun _ => Nat) 1 (fun t acc => acc * f t) m) % S =
          (B ^ m + triSum m * M * D * B ^ (m - 1)) % S := by
  intro m hm
  constructor
  · cases m with
    | zero => omega
    | succ _ => rfl
  · obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
    induction k with
    | zero =>
      intro f hf
      show (1 * f 0) % S = (B ^ 1 + triSum 1 * M * D * B ^ 0) % S
      simp only [triSum, Nat.one_mul, Nat.zero_mul, Nat.add_zero, Nat.pow_one]
      have h0 := hf 0
      simpa only [Nat.zero_mul, Nat.add_zero] using h0
    | succ k ih =>
      intro f hf
      have ih' := ih (by omega) f hf
      have hrec : (Nat.rec (motive := fun _ => Nat) 1 (fun t acc => acc * f t) (k + 1 + 1)) =
          (Nat.rec (motive := fun _ => Nat) 1 (fun t acc => acc * f t) (k + 1)) * f (k + 1) := rfl
      rw [hrec, Nat.mul_mod, ih', hf (k + 1), ← Nat.mul_mod]
      obtain ⟨c, hc⟩ := hM2
      have hs1 : k + 1 - 1 = k := by omega
      have hs2 : k + 1 + 1 - 1 = k + 1 := by omega
      rw [hs1]
      rw [hs2]
      let T := triSum (k + 1)
      have hexp : (B ^ (k + 1) + T * M * D * B ^ k) * (B + (k + 1) * M * D) =
          (B ^ (k + 1 + 1) + (T + (k + 1)) * M * D * B ^ (k + 1)) +
          S * (c * (T * (k + 1) * D * D * B ^ k)) := by
        have h1 : (B ^ (k + 1) + T * M * D * B ^ k) * (B + (k + 1) * M * D) =
            B ^ (k + 1) * B + B ^ (k + 1) * ((k + 1) * M * D) +
            (T * M * D * B ^ k) * B + (T * M * D * B ^ k) * ((k + 1) * M * D) := by
          rw [Nat.add_mul, Nat.mul_add (B ^ (k + 1)), Nat.mul_add (T * M * D * B ^ k)]; ac_rfl
        have hpow1 : B ^ (k + 1) * B = B ^ (k + 1 + 1) := (Nat.pow_succ B (k + 1)).symm
        have hmid1 : B ^ (k + 1) * ((k + 1) * M * D) = (k + 1) * M * D * B ^ (k + 1) := by ac_rfl
        have hmid2 : (T * M * D * B ^ k) * B = T * M * D * B ^ (k + 1) := by
          rw [Nat.pow_succ]; ac_rfl
        have hmid : (k + 1) * M * D * B ^ (k + 1) + T * M * D * B ^ (k + 1) =
            (T + (k + 1)) * M * D * B ^ (k + 1) := by
          have ha : (k + 1) * M * D * B ^ (k + 1) = (k + 1) * (M * D * B ^ (k + 1)) := by ac_rfl
          have hb : T * M * D * B ^ (k + 1) = T * (M * D * B ^ (k + 1)) := by ac_rfl
          have hc' : (T + (k + 1)) * M * D * B ^ (k + 1) = (T + (k + 1)) * (M * D * B ^ (k + 1)) := by ac_rfl
          rw [ha, hb, hc', Nat.add_comm, ← Nat.add_mul]
        have htail : (T * M * D * B ^ k) * ((k + 1) * M * D) =
            S * (c * (T * (k + 1) * D * D * B ^ k)) := by
          calc (T * M * D * B ^ k) * ((k + 1) * M * D)
              = (M * M) * (T * (k + 1) * D * D * B ^ k) := by ac_rfl
            _ = (S * c) * (T * (k + 1) * D * D * B ^ k) := by rw [hc]
            _ = S * (c * (T * (k + 1) * D * D * B ^ k)) := by ac_rfl
        rw [h1, hpow1, hmid1, hmid2, htail]
        have hasso : B ^ (k + 1 + 1) + (k + 1) * M * D * B ^ (k + 1) + T * M * D * B ^ (k + 1) =
            B ^ (k + 1 + 1) + ((k + 1) * M * D * B ^ (k + 1) + T * M * D * B ^ (k + 1)) := by omega
        rw [hasso, hmid]
      rw [hexp, Nat.add_mul_mod_self_left]
      rfl

/-- **Universal Odd-Prime Block Induction Step (`∀` odd `p ≥ 3`, `∀ a`, `∀ r ≥ 2`)**:
    `B_{r+1}(a) = ∏_{j=0}^{p^r - 1} (a + j·p) ≡ B_r(a)^p (mod p^{r+2})`. -/
theorem primeBlockProd_step_congr (p a r : Nat) (hodd : p % 2 = 1) (hp : 3 ≤ p) (hr : 2 ≤ r) :
    primeBlockProd p a (r + 1) % (p ^ (r + 2)) = (primeBlockProd p a r ^ p) % (p ^ (r + 2)) := by
  unfold primeBlockProd
  have hsub1 : r + 1 - 1 = r := by omega
  rw [hsub1]
  let L := p ^ (r - 1)
  let M := p ^ r
  let S := p ^ (r + 2)
  have hpr : p ^ r = p * L := by
    show p ^ r = p * p ^ (r - 1)
    have : r = (r - 1) + 1 := by omega
    conv => lhs; rw [this, Nat.pow_succ]
    exact Nat.mul_comm _ _
  have hM2 : S ∣ M * M := by
    show p ^ (r + 2) ∣ p ^ r * p ^ r
    rw [← Nat.pow_add]
    exact pow_dvd_pow_of_le p (r + 2) (r + r) (by omega)
  have hrec_eq : ∀ m : Nat, stepProd a p (m * L) =
      Nat.rec (motive := fun _ => Nat) 1 (fun t acc => acc * stepProd (a + t * M) p L) m := by
    intro m
    induction m with
    | zero => rw [Nat.zero_mul]; rfl
    | succ m' ih =>
      rw [stepProd_block_mul a p L M hpr (m' + 1)]
      dsimp only
      rw [ih]
  rw [hpr, hrec_eq p]
  have hlin := (linear_prod_pow_congr (stepProd a p L) (stepProdDeriv a p L) M S hM2 p (by omega)).2
    (fun t => stepProd (a + t * M) p L)
    (fun t => stepProd_shift_linear a p t M S L hM2)
  rw [hlin]
  have htri_dvd : p ∣ triSum p := by
    refine ⟨(p - 1) / 2, ?_⟩
    have h2t := two_mul_triSum p
    have heven : p - 1 = 2 * ((p - 1) / 2) := by omega
    have : 2 * triSum p = 2 * (p * ((p - 1) / 2)) := by
      calc 2 * triSum p = p * (p - 1) := h2t
        _ = p * (2 * ((p - 1) / 2)) := by rw [← heven]
        _ = 2 * (p * ((p - 1) / 2)) := by ac_rfl
    omega
  have hLpos : 1 ≤ L := Nat.pow_pos (by omega)
  have hLdvd : p ∣ L := by
    have h1 := pow_dvd_pow_of_le p 1 (r - 1) (by omega)
    simpa only [Nat.pow_one] using h1
  have hD_dvd : p ∣ stepProdDeriv a p L := by
    rw [Nat.dvd_iff_mod_eq_zero, stepProdDeriv_mod_p a p L hLpos]
    obtain ⟨q, hq⟩ := hLdvd
    rw [hq, Nat.mul_assoc, Nat.mul_mod_right]
  obtain ⟨u, hu⟩ := htri_dvd
  obtain ⟨v, hv⟩ := hD_dvd
  have hS_eq : S = p * p * M := by
    show p ^ (r + 2) = p * p * p ^ r
    rw [Nat.pow_succ, Nat.pow_succ]; ac_rfl
  have hterm_eq : triSum p * M * stepProdDeriv a p L * stepProd a p L ^ (p - 1) =
      S * (u * v * stepProd a p L ^ (p - 1)) := by
    rw [hu, hv, hS_eq]; ac_rfl
  rw [hterm_eq, Nat.add_mul_mod_self_left]

private theorem stepProd_mod_p_cube (a p k : Nat) (hk : 2 ≤ k) :
    stepProd a p k % (p ^ 3) =
      (a ^ k + p * triSum k * a ^ (k - 1) + p ^ 2 * elemSym2 k * a ^ (k - 2)) % (p ^ 3) := by
  obtain ⟨m, rfl⟩ : ∃ m, k = m + 2 := ⟨k - 2, by omega⟩
  induction m with
  | zero =>
    simp only [stepProd, triSum, elemSym2, Nat.one_mul, Nat.mul_zero, Nat.add_zero,
      Nat.mul_one, Nat.zero_add, Nat.zero_mul]
    have h2 : a * (a + p) = a ^ 2 + p * a ^ 1 := by
      rw [Nat.mul_add, Nat.pow_two, Nat.pow_one, Nat.mul_comm a p]
    rw [h2]
  | succ m ih =>
    have ih' := ih (by omega)
    have hrew : m + 1 + 2 = (m + 2) + 1 := by omega
    rw [hrew, stepProd, Nat.mul_mod, ih', ← Nat.mul_mod]
    have hs1 : m + 2 - 1 = m + 1 := by omega
    have hs2 : m + 2 - 2 = m := by omega
    have hs3 : m + 2 + 1 - 1 = m + 2 := by omega
    have hs4 : m + 2 + 1 - 2 = m + 1 := by omega
    rw [hs1, hs2, hs3, hs4]
    let e1 := triSum (m + 2)
    let e2 := elemSym2 (m + 2)
    let j := m + 2
    have hexp : (a ^ j + p * e1 * a ^ (m + 1) + p ^ 2 * e2 * a ^ m) * (a + p * j) =
        (a ^ (j + 1) + p * (e1 + j) * a ^ j + p ^ 2 * (e2 + j * e1) * a ^ (m + 1)) +
        p ^ 3 * (j * e2 * a ^ m) := by
      have ha1 : a ^ j * a = a ^ (j + 1) := (Nat.pow_succ a j).symm
      have ha2 : a ^ (m + 1) * a = a ^ j := by
        show a ^ (m + 1) * a = a ^ (m + 2); exact (Nat.pow_succ a (m + 1)).symm
      have ha3 : a ^ m * a = a ^ (m + 1) := (Nat.pow_succ a m).symm
      have hp2 : p * p = p ^ 2 := (Nat.pow_two p).symm
      have hp3 : p ^ 2 * p = p ^ 3 := (Nat.pow_succ p 2).symm
      have hdist : (a ^ j + p * e1 * a ^ (m + 1) + p ^ 2 * e2 * a ^ m) * (a + p * j) =
          (a ^ j * a + a ^ j * (p * j)) +
          (p * e1 * a ^ (m + 1) * a + p * e1 * a ^ (m + 1) * (p * j)) +
          (p ^ 2 * e2 * a ^ m * a + p ^ 2 * e2 * a ^ m * (p * j)) := by
        rw [Nat.add_mul, Nat.add_mul, Nat.mul_add (a ^ j),
            Nat.mul_add (p * e1 * a ^ (m + 1)), Nat.mul_add (p ^ 2 * e2 * a ^ m)]
      have ht1 : a ^ j * (p * j) = p * j * a ^ j := by ac_rfl
      have ht2 : p * e1 * a ^ (m + 1) * a = p * e1 * a ^ j := by rw [Nat.mul_assoc, ha2]
      have ht3 : p * e1 * a ^ (m + 1) * (p * j) = p ^ 2 * (j * e1) * a ^ (m + 1) := by
        rw [← hp2]; ac_rfl
      have ht4 : p ^ 2 * e2 * a ^ m * a = p ^ 2 * e2 * a ^ (m + 1) := by rw [Nat.mul_assoc, ha3]
      have ht5 : p ^ 2 * e2 * a ^ m * (p * j) = p ^ 3 * (j * e2 * a ^ m) := by
        rw [← hp3]; ac_rfl
      have hsum1 : p * j * a ^ j + p * e1 * a ^ j = p * (e1 + j) * a ^ j := by
        have h1' : p * j * a ^ j = j * (p * a ^ j) := by ac_rfl
        have h2' : p * e1 * a ^ j = e1 * (p * a ^ j) := by ac_rfl
        have h3' : p * (e1 + j) * a ^ j = (e1 + j) * (p * a ^ j) := by ac_rfl
        rw [h1', h2', h3', Nat.add_comm, ← Nat.add_mul]
      have hsum2 : p ^ 2 * (j * e1) * a ^ (m + 1) + p ^ 2 * e2 * a ^ (m + 1) =
          p ^ 2 * (e2 + j * e1) * a ^ (m + 1) := by
        have h1' : p ^ 2 * (j * e1) * a ^ (m + 1) = (j * e1) * (p ^ 2 * a ^ (m + 1)) := by ac_rfl
        have h2' : p ^ 2 * e2 * a ^ (m + 1) = e2 * (p ^ 2 * a ^ (m + 1)) := by ac_rfl
        have h3' : p ^ 2 * (e2 + j * e1) * a ^ (m + 1) = (e2 + j * e1) * (p ^ 2 * a ^ (m + 1)) := by ac_rfl
        rw [h1', h2', h3', Nat.add_comm, ← Nat.add_mul]
      rw [hdist, ha1, ht1, ht2, ht3, ht4, ht5]
      have hre : a ^ (j + 1) + p * j * a ^ j + (p * e1 * a ^ j + p ^ 2 * (j * e1) * a ^ (m + 1)) +
          (p ^ 2 * e2 * a ^ (m + 1) + p ^ 3 * (j * e2 * a ^ m)) =
          a ^ (j + 1) + (p * j * a ^ j + p * e1 * a ^ j) +
          (p ^ 2 * (j * e1) * a ^ (m + 1) + p ^ 2 * e2 * a ^ (m + 1)) +
          p ^ 3 * (j * e2 * a ^ m) := by omega
      rw [hre, hsum1, hsum2]
    rw [hexp, Nat.add_mul_mod_self_left]
    rfl

private theorem pow_add_mul_linear_congr (x y M S : Nat) (hM2 : S ∣ M * M) :
    ∀ m : Nat, 1 ≤ m →
      (x + y * M) ^ m % S = (x ^ m + m * x ^ (m - 1) * y * M) % S := by
  intro m hm
  obtain ⟨k, rfl⟩ : ∃ k, m = k + 1 := ⟨m - 1, by omega⟩
  induction k with
  | zero => simp
  | succ k ih =>
    have ih' := ih (by omega)
    rw [Nat.pow_succ, Nat.mul_mod, ih', ← Nat.mul_mod]
    obtain ⟨c, hc⟩ := hM2
    have hs1 : k + 1 - 1 = k := by omega
    have hs2 : k + 1 + 1 - 1 = k + 1 := by omega
    rw [hs1, hs2]
    have hexp : (x ^ (k + 1) + (k + 1) * x ^ k * y * M) * (x + y * M) =
        (x ^ (k + 1 + 1) + (k + 1 + 1) * x ^ (k + 1) * y * M) +
        S * (c * ((k + 1) * x ^ k * y * y)) := by
      have h1 : (x ^ (k + 1) + (k + 1) * x ^ k * y * M) * (x + y * M) =
          x ^ (k + 1) * x + x ^ (k + 1) * (y * M) +
          ((k + 1) * x ^ k * y * M) * x + ((k + 1) * x ^ k * y * M) * (y * M) := by
        rw [Nat.add_mul, Nat.mul_add (x ^ (k + 1)), Nat.mul_add ((k + 1) * x ^ k * y * M)]; ac_rfl
      have hpow1 : x ^ (k + 1) * x = x ^ (k + 1 + 1) := (Nat.pow_succ x (k + 1)).symm
      have ht1 : x ^ (k + 1) * (y * M) = x ^ (k + 1) * y * M := by ac_rfl
      have ht2 : ((k + 1) * x ^ k * y * M) * x = (k + 1) * x ^ (k + 1) * y * M := by
        rw [Nat.pow_succ]; ac_rfl
      have hmid : x ^ (k + 1) * y * M + (k + 1) * x ^ (k + 1) * y * M =
          (k + 1 + 1) * x ^ (k + 1) * y * M := by
        have h2' : (k + 1) * x ^ (k + 1) * y * M = (k + 1) * (x ^ (k + 1) * y * M) := by ac_rfl
        have h3' : (k + 1 + 1) * x ^ (k + 1) * y * M = (k + 1 + 1) * (x ^ (k + 1) * y * M) := by ac_rfl
        rw [h2', h3']
        calc x ^ (k + 1) * y * M + (k + 1) * (x ^ (k + 1) * y * M)
            = (k + 1) * (x ^ (k + 1) * y * M) + 1 * (x ^ (k + 1) * y * M) := by
                rw [Nat.one_mul, Nat.add_comm]
          _ = (k + 1 + 1) * (x ^ (k + 1) * y * M) := (Nat.add_mul (k + 1) 1 _).symm
      have htail : ((k + 1) * x ^ k * y * M) * (y * M) =
          S * (c * ((k + 1) * x ^ k * y * y)) := by
        calc ((k + 1) * x ^ k * y * M) * (y * M)
            = (M * M) * ((k + 1) * x ^ k * y * y) := by ac_rfl
          _ = (S * c) * ((k + 1) * x ^ k * y * y) := by rw [hc]
          _ = S * (c * ((k + 1) * x ^ k * y * y)) := by ac_rfl
      rw [h1, hpow1, ht1, ht2, htail]
      have hasso : x ^ (k + 1 + 1) + x ^ (k + 1) * y * M + (k + 1) * x ^ (k + 1) * y * M =
          x ^ (k + 1 + 1) + (x ^ (k + 1) * y * M + (k + 1) * x ^ (k + 1) * y * M) := by omega
      rw [hasso, hmid]
    rw [hexp, Nat.add_mul_mod_self_left]

private theorem cancel_coprime_mod {c M x y : Nat} (hM : 0 < M) (hcop : Nat.Coprime c M)
    (heq : (c * x) % M = (c * y) % M) : x % M = y % M := by
  have h1' : (c * (x % M)) % M = (c * (y % M)) % M := by
    calc (c * (x % M)) % M = (c * x) % M := by rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
      _ = (c * y) % M := heq
      _ = (c * (y % M)) % M := by symm; rw [Nat.mul_mod, Nat.mod_mod, ← Nat.mul_mod]
  by_cases hle : x % M ≤ y % M
  · have hsub : M ∣ c * (y % M - x % M) := by
      rw [Nat.mul_sub_left_distrib]
      exact dvd_sub_of_mod_eq_local (Nat.mul_le_mul_left _ hle) h1'.symm
    have hd : M ∣ (y % M - x % M) := hcop.symm.dvd_of_dvd_mul_left hsub
    have hlt : y % M - x % M < M := by have := Nat.mod_lt y hM; omega
    have hz := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega
  · have hsub : M ∣ c * (x % M - y % M) := by
      rw [Nat.mul_sub_left_distrib]
      exact dvd_sub_of_mod_eq_local (Nat.mul_le_mul_left _ (by omega)) h1'
    have hd : M ∣ (x % M - y % M) := hcop.symm.dvd_of_dvd_mul_left hsub
    have hlt : x % M - y % M < M := by have := Nat.mod_lt x hM; omega
    have hz := Nat.eq_zero_of_dvd_of_lt hd hlt
    omega

/-- **Universal Odd-Prime Teichmüller–Fermat-Quotient Lifting Theorem (`∀ p` with `gcd(p, 6) = 1`, `∀ r ≥ 2`)**:
    For every integer `p ≥ 5` with `p % 6 = 1` or `p % 6 = 5` (in particular EVERY prime `p ≥ 5`),
    every `a` coprime to `p`, and every `r ≥ 2`:
    `2a · B_r(a) + a^{p^{r-1}} · p^r ≡ 2a · a^{p^{r-1}} (mod p^{r+1})`,
    i.e., `B_r(a) ≡ a^{p^{r-1}} · (1 - p^r / (2a)) (mod p^{r+1})`. -/
theorem primeBlockProd_teichmuller_fermat_congr (p a r : Nat)
    (hp6 : p % 6 = 1 ∨ p % 6 = 5) (hp5 : 5 ≤ p) (hcop : Nat.Coprime a p) (hr : 2 ≤ r) :
    (2 * a * primeBlockProd p a r + a ^ (p ^ (r - 1)) * p ^ r) % (p ^ (r + 1)) =
      (2 * a * a ^ (p ^ (r - 1))) % (p ^ (r + 1)) := by
  have hodd : p % 2 = 1 := by omega
  have hcop2 : Nat.Coprime 2 p := by
    show Nat.gcd 2 p = 1
    rw [Nat.gcd_rec]; simp [hodd]
  have hcop2a : Nat.Coprime (2 * a) p := hcop2.mul_left hcop
  obtain ⟨k, rfl⟩ : ∃ k, r = k + 2 := ⟨r - 2, by omega⟩
  induction k with
  | zero =>
    -- Base case r = 2 (mod p^3)
    unfold primeBlockProd
    have hsub1 : 0 + 2 - 1 = 1 := rfl
    rw [hsub1, Nat.pow_one]
    have h3 : 0 + 2 + 1 = 3 := rfl
    have h2 : 0 + 2 = 2 := rfl
    rw [h3, h2]
    have hstep := stepProd_mod_p_cube a p p (by omega)
    rw [Nat.add_mod, Nat.mul_mod (2 * a), hstep, ← Nat.mul_mod, ← Nat.add_mod]
    -- Show 2 * p * triSum p + p^2 = p^3
    have htri : 2 * p * triSum p + p ^ 2 = p ^ 3 := by
      have ht := two_mul_triSum p
      have h1 : 2 * p * triSum p = p * (2 * triSum p) := by ac_rfl
      rw [h1, ht]
      have hp2 : p * (p - 1) + p = p * p := by
        have : p - 1 + 1 = p := by omega
        calc p * (p - 1) + p = p * (p - 1) + p * 1 := by rw [Nat.mul_one]
          _ = p * (p - 1 + 1) := (Nat.mul_add p (p - 1) 1).symm
          _ = p * p := by rw [this]
      calc p * (p * (p - 1)) + p ^ 2
          = p * (p * (p - 1) + p) := by rw [Nat.mul_add, Nat.pow_two]
        _ = p * (p * p) := by rw [hp2]
        _ = p ^ 3 := by rw [show (3 : Nat) = 2 + 1 by rfl, Nat.pow_succ, Nat.pow_two]; ac_rfl
    -- Show p ∣ elemSym2 p (since 24 ∣ (p-1)*(p-2)*(3p-1) when gcd(p, 6) = 1)
    have he2_dvd : p ∣ elemSym2 p := by
      have h24 := twentyfour_mul_elemSym2 p (by omega)
      have h24_dvd : 24 ∣ (p - 1) * (p - 2) * (3 * p - 1) := by
        have hmod24 : p % 24 = 1 ∨ p % 24 = 5 ∨ p % 24 = 7 ∨ p % 24 = 11 ∨
            p % 24 = 13 ∨ p % 24 = 17 ∨ p % 24 = 19 ∨ p % 24 = 23 := by omega
        rw [Nat.dvd_iff_mod_eq_zero, Nat.mul_mod ((p - 1) * (p - 2)), Nat.mul_mod (p - 1)]
        have hm1 : (p - 1) % 24 = (p % 24 + 23) % 24 := by omega
        have hm2 : (p - 2) % 24 = (p % 24 + 22) % 24 := by omega
        have hm3 : (3 * p - 1) % 24 = (3 * (p % 24) + 23) % 24 := by omega
        rw [hm1, hm2, hm3]
        rcases hmod24 with h | h | h | h | h | h | h | h <;> rw [h] <;> decide
      obtain ⟨q, hq⟩ := h24_dvd
      refine ⟨q, ?_⟩
      have hmul : 24 * elemSym2 p = 24 * (p * q) := by
        calc 24 * elemSym2 p
            = p * (p - 1) * (p - 2) * (3 * p - 1) := h24
          _ = p * ((p - 1) * (p - 2) * (3 * p - 1)) := by ac_rfl
          _ = p * (24 * q) := by rw [hq]
          _ = 24 * (p * q) := by ac_rfl
      omega
    obtain ⟨q, hq⟩ := he2_dvd
    have hp_eq : a * a ^ (p - 1) = a ^ p := by
      have : p = (p - 1) + 1 := by omega
      conv => rhs; rw [this, Nat.pow_succ, Nat.mul_comm]
    have hbig : 2 * a * (a ^ p + p * triSum p * a ^ (p - 1) + p ^ 2 * elemSym2 p * a ^ (p - 2)) +
        a ^ p * p ^ 2 =
        2 * a * a ^ p + p ^ 3 * (a ^ p + 2 * a * q * a ^ (p - 2)) := by
      have hdist : 2 * a * (a ^ p + p * triSum p * a ^ (p - 1) + p ^ 2 * elemSym2 p * a ^ (p - 2)) =
          2 * a * a ^ p + 2 * a * (p * triSum p * a ^ (p - 1)) +
          2 * a * (p ^ 2 * elemSym2 p * a ^ (p - 2)) := by
        rw [Nat.mul_add, Nat.mul_add]
      have ht1 : 2 * a * (p * triSum p * a ^ (p - 1)) + a ^ p * p ^ 2 = p ^ 3 * a ^ p := by
        calc 2 * a * (p * triSum p * a ^ (p - 1)) + a ^ p * p ^ 2
            = (2 * p * triSum p) * (a * a ^ (p - 1)) + p ^ 2 * a ^ p := by ac_rfl
          _ = (2 * p * triSum p) * a ^ p + p ^ 2 * a ^ p := by rw [hp_eq]
          _ = (2 * p * triSum p + p ^ 2) * a ^ p := (Nat.add_mul _ _ _).symm
          _ = p ^ 3 * a ^ p := by rw [htri]
      have ht2 : 2 * a * (p ^ 2 * elemSym2 p * a ^ (p - 2)) = p ^ 3 * (2 * a * q * a ^ (p - 2)) := by
        have hp3 : p ^ 2 * p = p ^ 3 := (Nat.pow_succ p 2).symm
        calc 2 * a * (p ^ 2 * elemSym2 p * a ^ (p - 2))
            = 2 * a * (p ^ 2 * (p * q) * a ^ (p - 2)) := by rw [hq]
          _ = (p ^ 2 * p) * (2 * a * q * a ^ (p - 2)) := by ac_rfl
          _ = p ^ 3 * (2 * a * q * a ^ (p - 2)) := by rw [hp3]
      rw [hdist]
      have hre : 2 * a * a ^ p + 2 * a * (p * triSum p * a ^ (p - 1)) +
          2 * a * (p ^ 2 * elemSym2 p * a ^ (p - 2)) + a ^ p * p ^ 2 =
          2 * a * a ^ p + (2 * a * (p * triSum p * a ^ (p - 1)) + a ^ p * p ^ 2) +
          2 * a * (p ^ 2 * elemSym2 p * a ^ (p - 2)) := by omega
      rw [hre, ht1, ht2, Nat.mul_add]; omega
    rw [hbig, Nat.add_mul_mod_self_left]
  | succ k ih =>
    have ih' := ih (by omega)
    let r0 := k + 2
    let B := primeBlockProd p a r0
    let A := a ^ (p ^ (r0 - 1))
    have hAp : a ^ (p ^ (k + 1 + 2 - 1)) = A ^ p := by
      show a ^ (p ^ (k + 1 + 2 - 1)) = (a ^ (p ^ (k + 2 - 1))) ^ p
      have he1 : k + 1 + 2 - 1 = (k + 2 - 1) + 1 := by omega
      rw [he1, Nat.pow_succ, Nat.pow_mul]
    have hstep := primeBlockProd_step_congr p a r0 hodd (by omega) (by omega)
    have hr1 : k + 1 + 2 = r0 + 1 := by omega
    have hr2 : k + 1 + 2 + 1 = r0 + 2 := by omega
    rw [hr1, hr2, hAp]
    rw [Nat.add_mod, Nat.mul_mod (2 * a), hstep, ← Nat.mul_mod, ← Nat.add_mod]
    have hM2 : p ^ (r0 + 2) ∣ p ^ r0 * p ^ r0 := by
      rw [← Nat.pow_add]; exact pow_dvd_pow_of_le p (r0 + 2) (r0 + r0) (by omega)
    have hpow_eq : (2 * a * B + A * p ^ r0) ^ p % (p ^ (r0 + 2)) =
                   (2 * a * A) ^ p % (p ^ (r0 + 2)) := by
      have hlft : ∀ x y : Nat, x % (p ^ (r0 + 1)) = y % (p ^ (r0 + 1)) →
          x ^ p % (p ^ (r0 + 2)) = y ^ p % (p ^ (r0 + 2)) := by
        intro x y hxy
        have hlift_one : ∀ u q : Nat, (u + q * p ^ (r0 + 1)) ^ p % (p ^ (r0 + 2)) =
            u ^ p % (p ^ (r0 + 2)) := by
          intro u q
          have hM2' : p ^ (r0 + 2) ∣ p ^ (r0 + 1) * p ^ (r0 + 1) := by
            rw [← Nat.pow_add]; exact pow_dvd_pow_of_le p (r0 + 2) ((r0 + 1) + (r0 + 1)) (by omega)
          rw [pow_add_mul_linear_congr u q (p ^ (r0 + 1)) (p ^ (r0 + 2)) hM2' p (by omega)]
          have hp2 : p * u ^ (p - 1) * q * p ^ (r0 + 1) = p ^ (r0 + 2) * (u ^ (p - 1) * q) := by
            rw [Nat.pow_succ p (r0 + 1)]; ac_rfl
          rw [hp2, Nat.add_mul_mod_self_left]
        have hx := Nat.div_add_mod x (p ^ (r0 + 1))
        have hy := Nat.div_add_mod y (p ^ (r0 + 1))
        have hx' : x = x % (p ^ (r0 + 1)) + (x / (p ^ (r0 + 1))) * p ^ (r0 + 1) := by
          rw [Nat.mul_comm]; omega
        have hy' : y = y % (p ^ (r0 + 1)) + (y / (p ^ (r0 + 1))) * p ^ (r0 + 1) := by
          rw [Nat.mul_comm]; omega
        conv => lhs; rw [hx']
        conv => rhs; rw [hy']
        rw [hlift_one, hlift_one, hxy]
      exact hlft _ _ ih'
    rw [pow_add_mul_linear_congr (2 * a * B) A (p ^ r0) (p ^ (r0 + 2)) hM2 p (by omega)] at hpow_eq
    have hmodp : (2 * a * B) % p = (2 * a * A) % p := by
      have hp_dvd : p ∣ p ^ (r0 + 1) := by
        have h1 := pow_dvd_pow_of_le p 1 (r0 + 1) (by omega)
        simpa only [Nat.pow_one] using h1
      have hpr_dvd : p ∣ p ^ r0 := by
        have h1 := pow_dvd_pow_of_le p 1 r0 (by omega)
        simpa only [Nat.pow_one] using h1
      obtain ⟨q, hq⟩ := hpr_dvd
      calc (2 * a * B) % p
          = (2 * a * B + A * (p * q)) % p := by
              rw [show A * (p * q) = p * (A * q) by ac_rfl, Nat.add_mul_mod_self_left]
        _ = (2 * a * B + A * p ^ r0) % p := by rw [← hq]
        _ = ((2 * a * B + A * p ^ r0) % (p ^ (r0 + 1))) % p := (Nat.mod_mod_of_dvd _ hp_dvd).symm
        _ = ((2 * a * A) % (p ^ (r0 + 1))) % p := by rw [ih']
        _ = (2 * a * A) % p := Nat.mod_mod_of_dvd _ hp_dvd
    have hpow_modp : ((2 * a * B) ^ (p - 1)) % p = ((2 * a * A) ^ (p - 1)) % p := by
      have hpow_congr : ∀ m : Nat, ((2 * a * B) ^ m) % p = ((2 * a * A) ^ m) % p := by
        intro m
        induction m with
        | zero => rfl
        | succ m ihm => rw [Nat.pow_succ, Nat.pow_succ, Nat.mul_mod, ihm, hmodp, ← Nat.mul_mod]
      exact hpow_congr (p - 1)
    have hshift_term : (p * (2 * a * B) ^ (p - 1) * A * p ^ r0) % (p ^ (r0 + 2)) =
                       (p * (2 * a * A) ^ (p - 1) * A * p ^ r0) % (p ^ (r0 + 2)) := by
      have hS_split : p ^ (r0 + 2) = p * p ^ (r0 + 1) := by
        rw [Nat.pow_succ p (r0 + 1), Nat.mul_comm]
      have h1 : p * (2 * a * B) ^ (p - 1) * A * p ^ r0 =
          p ^ (r0 + 1) * ((2 * a * B) ^ (p - 1) * A) := by
        rw [Nat.pow_succ p r0]; ac_rfl
      have h2 : p * (2 * a * A) ^ (p - 1) * A * p ^ r0 =
          p ^ (r0 + 1) * ((2 * a * A) ^ (p - 1) * A) := by
        rw [Nat.pow_succ p r0]; ac_rfl
      rw [h1, h2, hS_split, Nat.mul_comm p (p ^ (r0 + 1)),
          Nat.mul_mod_mul_left, Nat.mul_mod_mul_left]
      congr 1
      rw [Nat.mul_mod, hpow_modp, ← Nat.mul_mod]
    rw [Nat.add_mod, hshift_term, ← Nat.add_mod] at hpow_eq
    have hfacL : (2 * a * B) ^ p + p * (2 * a * A) ^ (p - 1) * A * p ^ r0 =
        (2 * a) ^ (p - 1) * (2 * a * B ^ p + A ^ p * p ^ (r0 + 1)) := by
      have h2ap : (2 * a) ^ p = (2 * a) ^ (p - 1) * (2 * a) := by
        have : p = (p - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
      have hAp' : A ^ (p - 1) * A = A ^ p := by
        have : p = (p - 1) + 1 := by omega
        conv => rhs; rw [this, Nat.pow_succ]
      have hpr1 : p * p ^ r0 = p ^ (r0 + 1) := by rw [Nat.pow_succ p r0, Nat.mul_comm]
      rw [Nat.mul_pow (2 * a) B, Nat.mul_pow (2 * a) A, h2ap, Nat.mul_add]
      have ht1 : (2 * a) ^ (p - 1) * (2 * a) * B ^ p = (2 * a) ^ (p - 1) * (2 * a * B ^ p) := by ac_rfl
      have ht2 : p * ((2 * a) ^ (p - 1) * A ^ (p - 1)) * A * p ^ r0 =
          (2 * a) ^ (p - 1) * (A ^ p * p ^ (r0 + 1)) := by
        calc p * ((2 * a) ^ (p - 1) * A ^ (p - 1)) * A * p ^ r0
            = (2 * a) ^ (p - 1) * ((A ^ (p - 1) * A) * (p * p ^ r0)) := by ac_rfl
          _ = (2 * a) ^ (p - 1) * (A ^ p * p ^ (r0 + 1)) := by rw [hAp', hpr1]
      rw [ht1, ht2]
    have hfacR : (2 * a * A) ^ p = (2 * a) ^ (p - 1) * (2 * a * A ^ p) := by
      have h2ap : (2 * a) ^ p = (2 * a) ^ (p - 1) * (2 * a) := by
        have : p = (p - 1) + 1 := by omega
        conv => lhs; rw [this, Nat.pow_succ]
      rw [Nat.mul_pow (2 * a) A, h2ap]; ac_rfl
    rw [hfacL, hfacR] at hpow_eq
    have hcop_pow : Nat.Coprime ((2 * a) ^ (p - 1)) (p ^ (r0 + 2)) :=
      (hcop2a.pow_left (p - 1)).pow_right (r0 + 2)
    exact cancel_coprime_mod (Nat.pow_pos (by omega)) hcop_pow hpow_eq

/-- **Universal Odd-Prime Ratio Telescoping & Block Power Identity (`∀ r ≥ 2`)**:
    1. Exact telescoping identity:
       `R_r(m + 1) · (a + (m + 1)p) = R_r(m) · (a + (m + 1)p + d · p^r)`,
       giving the exact linear slope `c_{p,a}(m + 1) - c_{p,a}(m) ≡ d · a⁻¹ (mod p)`.
    2. Full `d`-block power congruence:
       `∏_{j=0}^{d·p^(r-1)-1} (a + j·p) ≡ B_r(a)^d (mod p^{r+1})`. -/
theorem mf_prime_ratio_slope_congr (p a d r m : Nat) (hr : 2 ≤ r) :
    mfPrimeRatio p a d r (m + 1) * (a + (m + 1) * p) =
      mfPrimeRatio p a d r m * (a + (m + 1) * p + d * p ^ r) ∧
    stepProd a p (d * p ^ (r - 1)) % (p ^ (r + 1)) =
      (primeBlockProd p a r ^ d) % (p ^ (r + 1)) := by
  constructor
  · unfold mfPrimeRatio
    let L := d * p ^ (r - 1)
    have h1 : stepProd (a + (m + 1) * p) p (L + 1) =
              stepProd (a + (m + 1) * p) p L * (a + (m + 1) * p + p * L) := by
      rw [stepProd]
    have h2 : stepProd (a + (m + 1) * p) p (1 + L) =
              (a + (m + 1) * p) * stepProd (a + (m + 1 + 1) * p) p L := by
      rw [stepProd_add]
      simp only [stepProd, Nat.one_mul, Nat.mul_zero, Nat.add_zero, Nat.mul_one]
      have hrew : a + (m + 1) * p + p = a + (m + 1 + 1) * p := by
        rw [Nat.add_mul (m + 1) 1 p, Nat.one_mul]; omega
      rw [hrew]
    have hpL : p * L = d * p ^ r := by
      show p * (d * p ^ (r - 1)) = d * p ^ r
      have : r = (r - 1) + 1 := by omega
      conv => rhs; rw [this, Nat.pow_succ]
      ac_rfl
    have hcomm : L + 1 = 1 + L := Nat.add_comm _ _
    rw [Nat.mul_comm, ← h2, ← hcomm, h1, hpL]
  · unfold primeBlockProd
    let L := p ^ (r - 1)
    let M := p ^ r
    let S := p ^ (r + 1)
    have hpr : M = p * L := by
      show p ^ r = p * p ^ (r - 1)
      have : r = (r - 1) + 1 := by omega
      conv => lhs; rw [this, Nat.pow_succ]
      exact Nat.mul_comm _ _
    have hM2 : S ∣ M * M := by
      show p ^ (r + 1) ∣ p ^ r * p ^ r
      rw [← Nat.pow_add]; exact pow_dvd_pow_of_le p (r + 1) (r + r) (by omega)
    have hshift_eq : ∀ t : Nat, stepProd (a + t * M) p L % S = stepProd a p L % S := by
      intro t
      by_cases hp0 : p = 0
      · subst hp0
        have hM0 : M = 0 := by show 0 ^ r = 0; rw [Nat.zero_pow (by omega)]
        simp [hM0]
      · rw [stepProd_shift_linear a p t M S L hM2]
        have hLdvd : p ∣ L := by
          have h1 := pow_dvd_pow_of_le p 1 (r - 1) (by omega)
          simpa only [Nat.pow_one] using h1
        have hD_dvd : p ∣ stepProdDeriv a p L := by
          rw [Nat.dvd_iff_mod_eq_zero, stepProdDeriv_mod_p a p L (Nat.pow_pos (by omega))]
          obtain ⟨q, hq⟩ := hLdvd
          rw [hq, Nat.mul_assoc, Nat.mul_mod_right]
        obtain ⟨v, hv⟩ := hD_dvd
        have hSM : S = p * M := by
          show p ^ (r + 1) = p * p ^ r; rw [Nat.pow_succ, Nat.mul_comm]
        have hterm : t * M * stepProdDeriv a p L = S * (t * v) := by
          rw [hv, hSM]; ac_rfl
        rw [hterm, Nat.add_mul_mod_self_left]
    induction d with
    | zero => simp [stepProd]
    | succ d ih =>
      rw [stepProd_block_mul a p L M hpr (d + 1)]
      dsimp only
      rw [Nat.mul_mod, ih, hshift_eq d, ← Nat.mul_mod]
      dsimp only [L]
      rw [← Nat.pow_succ]

-- ============================================================================
-- Part 10D: Universal Effective-`abc` & Pure-`Nat` Baker (2004) Closure
-- ============================================================================

/-- **Universal Multifactorial & Higher-Power Effective-`abc` Closure Theorem**:
    For ANY multifactorial step `k ≥ 1`, ANY power `ell ≥ 2`, ANY quality `q = p / r < ell`,
    and ANY threshold `N0`: if `B + 1 = m^ell` satisfies `(m^ell)^r < (m · R)^p`,
    `(N0 · E_den)^n ≤ B^k · E_num^n` (from `(n!_(k))^k ≥ n! ≥ (n/e)^n`), and
    `R · C_den^n ≤ C_num^n` (from `rad(n!_(k)) ≤ n# = e^{ϑ(n)}`), and the single integer
    certificate
      `E_num^(ell*r - p) · C_num^(k*ell*p) ≤ (N0 · E_den)^(ell*r - p) · C_den^(k*ell*p)`
    holds, then NO solution exists with `n ≥ N0`. -/
theorem abc_closure_mf_power_general
    {n k ell B m R N0 p r E_num E_den C_num C_den : Nat}
    (hk : 1 ≤ k) (hell : 2 ≤ ell) (hpr : p < ell * r)
    (hEnum : 0 < E_num) (hCden : 0 < C_den)
    (heq : B + 1 = m ^ ell)
    (habc : (m ^ ell) ^ r < (m * R) ^ p)
    (hstir : (N0 * E_den) ^ n ≤ B ^ k * E_num ^ n)
    (hrad : R * C_den ^ n ≤ C_num ^ n)
    (hcrit : E_num ^ (ell * r - p) * C_num ^ (k * ell * p) ≤
             (N0 * E_den) ^ (ell * r - p) * C_den ^ (k * ell * p)) :
    False := by
  have hpow_lt : ((m ^ ell) ^ r) ^ ell < ((m * R) ^ p) ^ ell := by
    have hlt_pow : ∀ a b t : Nat, 1 ≤ t → a < b → a ^ t < b ^ t := by
      intro a b t ht hab
      obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      induction j with
      | zero => simpa using hab
      | succ j ih =>
        have ih' := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]
        have hbpos : 0 < b := by omega
        calc a ^ (j + 1) * a ≤ a ^ (j + 1) * b := Nat.mul_le_mul_left _ (by omega)
          _ < b ^ (j + 1) * b := Nat.mul_lt_mul_of_pos_right ih' hbpos
    exact hlt_pow _ _ ell (by omega) habc
  have h1 : (m ^ ell) ^ (ell * r) = (m ^ ell) ^ (ell * r - p) * (m ^ ell) ^ p := by
    rw [← Nat.pow_add, show ell * r - p + p = ell * r by omega]
  have h2 : ((m * R) ^ p) ^ ell = (m ^ ell) ^ p * R ^ (ell * p) := by
    rw [Nat.mul_pow, Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, ← Nat.pow_mul,
        Nat.mul_comm p ell]
  rw [← Nat.pow_mul, Nat.mul_comm r ell, h1, h2] at hpow_lt
  have hm_ell_lt : (m ^ ell) ^ (ell * r - p) < R ^ (ell * p) := by
    rw [Nat.mul_comm ((m ^ ell) ^ (ell * r - p))] at hpow_lt
    exact Nat.lt_of_mul_lt_mul_left hpow_lt
  have hB_lt : B ^ (ell * r - p) < R ^ (ell * p) := by
    have hBm : B ≤ m ^ ell := by omega
    exact Nat.lt_of_le_of_lt (pow_le_pow_left hBm (ell * r - p)) hm_ell_lt
  have hBk_lt : (B ^ k) ^ (ell * r - p) < R ^ (k * ell * p) := by
    have hlt_pow : ∀ a b t : Nat, 1 ≤ t → a < b → a ^ t < b ^ t := by
      intro a b t ht hab
      obtain ⟨j, rfl⟩ : ∃ j, t = j + 1 := ⟨t - 1, by omega⟩
      induction j with
      | zero => simpa using hab
      | succ j ih =>
        have ih' := ih (by omega)
        rw [Nat.pow_succ, Nat.pow_succ]
        have hbpos : 0 < b := by omega
        calc a ^ (j + 1) * a ≤ a ^ (j + 1) * b := Nat.mul_le_mul_left _ (by omega)
          _ < b ^ (j + 1) * b := Nat.mul_lt_mul_of_pos_right ih' hbpos
    have h := hlt_pow _ _ k hk hB_lt
    rw [← Nat.pow_mul B, Nat.mul_comm (ell * r - p) k, Nat.pow_mul B k, ← Nat.pow_mul R] at h
    have hexp : ell * p * k = k * ell * p := by ac_rfl
    rwa [hexp] at h
  generalize hd : ell * r - p = d at hBk_lt hcrit
  generalize he : k * ell * p = e at hBk_lt hcrit
  have hL : ((N0 * E_den) ^ d * C_den ^ e) ^ n ≤
            (B ^ k) ^ d * E_num ^ (d * n) * C_den ^ (e * n) := by
    have hs1 := pow_le_pow_left hstir d
    rw [← Nat.pow_mul (N0 * E_den), Nat.mul_pow (B ^ k), ← Nat.pow_mul E_num] at hs1
    have hs2 := Nat.mul_le_mul_right (C_den ^ (e * n)) hs1
    have hl_rw : ((N0 * E_den) ^ d * C_den ^ e) ^ n =
        (N0 * E_den) ^ (n * d) * C_den ^ (e * n) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm d n]
    have he_rw : E_num ^ (n * d) = E_num ^ (d * n) := by rw [Nat.mul_comm]
    rw [hl_rw]
    simpa [he_rw] using hs2
  have hR : R ^ e * C_den ^ (e * n) ≤ C_num ^ (e * n) := by
    have hr1 := pow_le_pow_left hrad e
    rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm n e] at hr1
    exact hr1
  have hpos : 0 < E_num ^ (d * n) * C_den ^ (e * n) :=
    Nat.mul_pos (Nat.pow_pos hEnum) (Nat.pow_pos hCden)
  have hlt : (B ^ k) ^ d * E_num ^ (d * n) * C_den ^ (e * n) <
             R ^ e * E_num ^ (d * n) * C_den ^ (e * n) := by
    have := Nat.mul_lt_mul_of_pos_right hBk_lt hpos
    simpa [Nat.mul_assoc] using this
  have hcrit_n : (E_num ^ d * C_num ^ e) ^ n ≤ ((N0 * E_den) ^ d * C_den ^ e) ^ n :=
    pow_le_pow_left hcrit n
  have hR_mul : R ^ e * E_num ^ (d * n) * C_den ^ (e * n) ≤ (E_num ^ d * C_num ^ e) ^ n := by
    have hr2 := Nat.mul_le_mul_left (E_num ^ (d * n)) hR
    have hl_rw : R ^ e * E_num ^ (d * n) * C_den ^ (e * n) =
        E_num ^ (d * n) * (R ^ e * C_den ^ (e * n)) := by ac_rfl
    have hr_rw : (E_num ^ d * C_num ^ e) ^ n = E_num ^ (d * n) * C_num ^ (e * n) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]
    rw [hl_rw, hr_rw]
    exact hr2
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hL (Nat.lt_of_lt_of_le hlt (Nat.le_trans hR_mul hcrit_n)))

/-- **Universal Pure-`Nat` Baker (2004) Explicit `abc` Closure Theorem (`ω`-Split Form)**:
    For ANY multifactorial step `k ≥ 1`, ANY exponent `ell ≥ 2`, ANY shift `|a| ≤ A` (covering
    BOTH `B + a = m^ell` and `B - a = m^ell` via `B ≤ c` and `m^ell ≤ c`), ANY Taylor parameter
    `ε = 1/v`, and ANY rational large-prime slope `s / t` with `v^t ≤ N0^s`:
    if `D := v*t*ell - ((v+1)*t + v*s) > 0`, and
    - Baker's Taylor bound holds: `5^v * c^v < 6^v * (R * A * m)^(v + 1) * v^(v * (w1 + w2))`,
    - Large-prime split holds: `N0^w2 ≤ m` (every prime divisor of `m` not dividing `n!_(k)` is `> n ≥ N0`),
    - Stirling–multifactorial bound holds: `(N0 * E_den)^n ≤ B^k * E_num^n`,
    - Combined radical + `π(n)` + shift bound holds:
      `6^v * (R * A)^(v + 1) * v^(v * w1) * B_den^n ≤ 5^v * B_num^n`,
    - Single integer certificate holds:
      `E_num^D * B_num^(k * t * ell) ≤ (N0 * E_den)^D * B_den^(k * t * ell)`,
    then NO solution exists with `n ≥ N0`. -/
theorem baker_closure_mf_power_general
    {n k ell B c m R A N0 v s t w1 w2 E_num E_den B_num B_den : Nat}
    (hk : 1 ≤ k) (hell : 2 ≤ ell) (ht : 1 ≤ t) (_hcpos : 0 < c)
    (hEnum : 0 < E_num) (hBden : 0 < B_den)
    (hBc : B ≤ c) (hmc : m ^ ell ≤ c)
    (hDpos : (v + 1) * t + v * s < v * t * ell)
    (hvt : v ^ t ≤ N0 ^ s)
    (hw2 : N0 ^ w2 ≤ m)
    (hbaker : 5 ^ v * c ^ v < 6 ^ v * (R * A * m) ^ (v + 1) * v ^ (v * (w1 + w2)))
    (hstir : (N0 * E_den) ^ n ≤ B ^ k * E_num ^ n)
    (hcomb : 6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1) * B_den ^ n ≤ 5 ^ v * B_num ^ n)
    (hcrit : E_num ^ (v * t * ell - ((v + 1) * t + v * s)) * B_num ^ (k * t * ell) ≤
             (N0 * E_den) ^ (v * t * ell - ((v + 1) * t + v * s)) * B_den ^ (k * t * ell)) :
    False := by
  let D := v * t * ell - ((v + 1) * t + v * s)
  have hlt_pow : ∀ a b e : Nat, 1 ≤ e → a < b → a ^ e < b ^ e := by
    intro a b e he hab
    obtain ⟨j, rfl⟩ : ∃ j, e = j + 1 := ⟨e - 1, by omega⟩
    induction j with
    | zero => simpa using hab
    | succ j ih =>
      have ih' := ih (by omega)
      rw [Nat.pow_succ, Nat.pow_succ]
      have hbpos : 0 < b := by omega
      calc a ^ (j + 1) * a ≤ a ^ (j + 1) * b := Nat.mul_le_mul_left _ (by omega)
        _ < b ^ (j + 1) * b := Nat.mul_lt_mul_of_pos_right ih' hbpos
  have hb_t : (5 ^ v * c ^ v) ^ t <
      (6 ^ v * (R * A * m) ^ (v + 1) * v ^ (v * (w1 + w2))) ^ t :=
    hlt_pow _ _ t ht hbaker
  have hv_w2 : (v ^ (v * w2)) ^ t ≤ m ^ (v * s) := by
    calc (v ^ (v * w2)) ^ t
        = (v ^ t) ^ (v * w2) := by rw [← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm]
      _ ≤ (N0 ^ s) ^ (v * w2) := pow_le_pow_left hvt (v * w2)
      _ = (N0 ^ w2) ^ (v * s) := by
          rw [← Nat.pow_mul, ← Nat.pow_mul]; congr 1; ac_rfl
      _ ≤ m ^ (v * s) := pow_le_pow_left hw2 (v * s)
  have hsplit_rhs : (6 ^ v * (R * A * m) ^ (v + 1) * v ^ (v * (w1 + w2))) ^ t ≤
      (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ t * m ^ ((v + 1) * t + v * s) := by
    have h1 : 6 ^ v * (R * A * m) ^ (v + 1) * v ^ (v * (w1 + w2)) =
        (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) * (m ^ (v + 1) * v ^ (v * w2)) := by
      rw [Nat.mul_pow (R * A) m, Nat.mul_add v w1 w2, Nat.pow_add v (v * w1) (v * w2)]
      ac_rfl
    have h2 : (m ^ (v + 1) * v ^ (v * w2)) ^ t ≤ m ^ ((v + 1) * t + v * s) := by
      rw [Nat.mul_pow (m ^ (v + 1)), ← Nat.pow_mul m (v + 1) t, Nat.pow_add m]
      exact Nat.mul_le_mul_left _ hv_w2
    rw [h1, Nat.mul_pow _ (m ^ (v + 1) * v ^ (v * w2))]
    exact Nat.mul_le_mul_left _ h2
  have hstep1 : (5 ^ v) ^ t * c ^ (v * t) <
      (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ t * m ^ ((v + 1) * t + v * s) := by
    have hl : (5 ^ v * c ^ v) ^ t = (5 ^ v) ^ t * c ^ (v * t) := by
      rw [Nat.mul_pow (5 ^ v) (c ^ v), ← Nat.pow_mul c]
    rw [← hl]
    exact Nat.lt_of_lt_of_le hb_t hsplit_rhs
  have hstep2 : ((5 ^ v) ^ t * c ^ (v * t)) ^ ell <
      ((6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ t * m ^ ((v + 1) * t + v * s)) ^ ell :=
    hlt_pow _ _ ell (by omega) hstep1
  have hmlt : (m ^ ((v + 1) * t + v * s)) ^ ell ≤ c ^ ((v + 1) * t + v * s) := by
    rw [← Nat.pow_mul, Nat.mul_comm _ ell, Nat.pow_mul]
    exact pow_le_pow_left hmc _
  have hstep3 : ((5 ^ v) ^ (t * ell) * c ^ D) * c ^ ((v + 1) * t + v * s) <
      ((6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ (t * ell)) * c ^ ((v + 1) * t + v * s) := by
    have hl : ((5 ^ v) ^ t * c ^ (v * t)) ^ ell =
        ((5 ^ v) ^ (t * ell) * c ^ D) * c ^ ((v + 1) * t + v * s) := by
      rw [Nat.mul_pow ((5 ^ v) ^ t) (c ^ (v * t)), ← Nat.pow_mul (5 ^ v), ← Nat.pow_mul c,
          Nat.mul_assoc ((5 ^ v) ^ (t * ell)), ← Nat.pow_add c]
      congr 2; dsimp [D]; omega
    have hr : ((6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ t * m ^ ((v + 1) * t + v * s)) ^ ell ≤
        (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ (t * ell) * c ^ ((v + 1) * t + v * s) := by
      rw [Nat.mul_pow, ← Nat.pow_mul]
      exact Nat.mul_le_mul_left _ hmlt
    rw [← hl]
    exact Nat.lt_of_lt_of_le hstep2 hr
  have hc_lt : (5 ^ v) ^ (t * ell) * c ^ D <
      (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ (t * ell) := by
    rw [Nat.mul_comm _ (c ^ ((v + 1) * t + v * s)),
        Nat.mul_comm ((6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ (t * ell))] at hstep3
    exact Nat.lt_of_mul_lt_mul_left hstep3
  have hB_lt : (5 ^ v) ^ (k * t * ell) * (B ^ k) ^ D <
      (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ (k * t * ell) := by
    have h1 := Nat.lt_of_le_of_lt (Nat.mul_le_mul_left _ (pow_le_pow_left hBc D)) hc_lt
    have h2 := hlt_pow _ _ k hk h1
    rw [Nat.mul_pow, ← Nat.pow_mul (5 ^ v), ← Nat.pow_mul B, Nat.mul_comm D k, Nat.pow_mul B k D,
        ← Nat.pow_mul (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1))] at h2
    have heq : t * ell * k = k * t * ell := by ac_rfl
    rwa [heq] at h2
  let M := k * t * ell
  let P5 := (5 ^ v) ^ M
  have hcomb_M : (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ M * B_den ^ (M * n) ≤
      P5 * B_num ^ (M * n) := by
    have hc1 := pow_le_pow_left hcomb M
    rw [Nat.mul_pow _ (B_den ^ n), Nat.mul_pow (5 ^ v) (B_num ^ n),
        ← Nat.pow_mul B_den, ← Nat.pow_mul B_num, Nat.mul_comm n M] at hc1
    exact hc1
  have hL : P5 * ((N0 * E_den) ^ D * B_den ^ M) ^ n ≤
      P5 * (B ^ k) ^ D * E_num ^ (D * n) * B_den ^ (M * n) := by
    have hs1 := pow_le_pow_left hstir D
    rw [← Nat.pow_mul (N0 * E_den), Nat.mul_pow (B ^ k), ← Nat.pow_mul E_num] at hs1
    have hs2 := Nat.mul_le_mul_left P5 (Nat.mul_le_mul_right (B_den ^ (M * n)) hs1)
    have hl_rw : P5 * ((N0 * E_den) ^ D * B_den ^ M) ^ n =
        P5 * ((N0 * E_den) ^ (n * D) * B_den ^ (M * n)) := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul, Nat.mul_comm D n]
    have hr_rw : P5 * ((B ^ k) ^ D * E_num ^ (n * D) * B_den ^ (M * n)) =
        P5 * (B ^ k) ^ D * E_num ^ (D * n) * B_den ^ (M * n) := by
      rw [Nat.mul_comm n D]; ac_rfl
    rw [hl_rw, ← hr_rw]; exact hs2
  have hpos : 0 < E_num ^ (D * n) * B_den ^ (M * n) :=
    Nat.mul_pos (Nat.pow_pos hEnum) (Nat.pow_pos hBden)
  have hmid : P5 * (B ^ k) ^ D * E_num ^ (D * n) * B_den ^ (M * n) <
      (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ M * E_num ^ (D * n) * B_den ^ (M * n) := by
    have hB_lt' : P5 * (B ^ k) ^ D < (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ M := hB_lt
    have := Nat.mul_lt_mul_of_pos_right hB_lt' hpos
    simpa [Nat.mul_assoc] using this
  have hR_mul : (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ M * E_num ^ (D * n) * B_den ^ (M * n) ≤
      P5 * (E_num ^ D * B_num ^ M) ^ n := by
    have hr2 := Nat.mul_le_mul_left (E_num ^ (D * n)) hcomb_M
    have hl_rw : (6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ M * E_num ^ (D * n) * B_den ^ (M * n) =
        E_num ^ (D * n) * ((6 ^ v * (R * A) ^ (v + 1) * v ^ (v * w1)) ^ M * B_den ^ (M * n)) := by ac_rfl
    have hr_rw : E_num ^ (D * n) * (P5 * B_num ^ (M * n)) = P5 * (E_num ^ D * B_num ^ M) ^ n := by
      rw [Nat.mul_pow, ← Nat.pow_mul, ← Nat.pow_mul]; ac_rfl
    rw [hl_rw, ← hr_rw]; exact hr2
  have hcrit_n : P5 * (E_num ^ D * B_num ^ M) ^ n ≤ P5 * ((N0 * E_den) ^ D * B_den ^ M) ^ n :=
    Nat.mul_le_mul_left P5 (pow_le_pow_left hcrit n)
  exact Nat.lt_irrefl _ (Nat.lt_of_le_of_lt hL (Nat.lt_of_lt_of_le hmid (Nat.le_trans hR_mul hcrit_n)))

section
set_option exponentiation.threshold 10000

/-- **Effective-`abc` Multifactorial Closure Certificates at `N0 = 10⁹` (`k = 3, 4, 5, 6`)**:
    Plugged directly into `abc_closure_mf_power_general` (`E = 27182819/10^7`, `C = 27628/10^4`):
    - `k = 3`: closes all `q ≤ 1.52`,
    - `k = 4`: closes all `q ≤ 1.41`,
    - `k = 5`: closes all `q ≤ 1.31`,
    - `k = 6`: closes all `q ≤ 1.23`. -/
theorem abc_closure_mf3456_1e9_certs :
    (27182819 ^ 48 * 27628 ^ (6 * 152) ≤ (10 ^ 9 * 10 ^ 7) ^ 48 * (10 ^ 4) ^ (6 * 152)) ∧
    (27182819 ^ 59 * 27628 ^ (8 * 141) ≤ (10 ^ 9 * 10 ^ 7) ^ 59 * (10 ^ 4) ^ (8 * 141)) ∧
    (27182819 ^ 69 * 27628 ^ (10 * 131) ≤ (10 ^ 9 * 10 ^ 7) ^ 69 * (10 ^ 4) ^ (10 * 131)) ∧
    (27182819 ^ 77 * 27628 ^ (12 * 123) ≤ (10 ^ 9 * 10 ^ 7) ^ 77 * (10 ^ 4) ^ (12 * 123)) := by
  decide

/-- **Effective-`abc` Higher-Power Double-Factorial Closure Certificates at `N0 = 10⁹`**:
    Plugged directly into `abc_closure_mf_power_general` (`k = 2`):
    - `n!! + 1 = m³`: closes all `q ≤ 2.29`,
    - `n!! + 1 = m⁴`: closes all `q ≤ 2.83`,
    - `n!! + 1 = m⁵`: closes all `q ≤ 3.29`,
    - `n!! + 1 = m⁷`: closes all `q ≤ 4.06`. -/
theorem abc_closure_df_powers_1e9_certs :
    (27182819 ^ 71 * 27628 ^ (6 * 229) ≤ (10 ^ 9 * 10 ^ 7) ^ 71 * (10 ^ 4) ^ (6 * 229)) ∧
    (27182819 ^ 117 * 27628 ^ (8 * 283) ≤ (10 ^ 9 * 10 ^ 7) ^ 117 * (10 ^ 4) ^ (8 * 283)) ∧
    (27182819 ^ 171 * 27628 ^ (10 * 329) ≤ (10 ^ 9 * 10 ^ 7) ^ 171 * (10 ^ 4) ^ (10 * 329)) ∧
    (27182819 ^ 294 * 27628 ^ (14 * 406) ≤ (10 ^ 9 * 10 ^ 7) ^ 294 * (10 ^ 4) ^ (14 * 406)) := by
  decide

/-- **Complete Pure-`Nat` Baker (2004) Explicit `abc` Closure Certificates**:
    Plugged directly into `baker_closure_mf_power_general` (using `e < 2719/1000`, `e^{ϑ(n)} < (2763/1000)^n`,
    `π(n) < 1.25506 n / log n`), closing ALL 8 regimes strictly below our exhaustive sieve horizons:
    1. `k = 1` (`n! + 1 = m²`): `N0 = 800 ≪ 10¹⁵` (`v = 6, s = 2, t = 7`),
    2. `k = 2` (`n!! + 1 = m²`): `N0 = 15,000 ≪ 10¹¹` (`v = 9, s = 3, t = 13`),
    3. `k = 3` (`n!_(3) + 1 = m²`): `N0 = 260,000 ≪ 10⁹` (`v = 11, s = 1, t = 5`),
    4. `k = 4` (`n!_(4) + 1 = m²`): `N0 = 3,500,000 ≪ 10⁹` (`v = 14, s = 2, t = 11`),
    5. `k = 5` (`n!_(5) + 1 = m²`): `N0 = 45,000,000 ≪ 10⁹` (`v = 16, s = 1, t = 6`),
    6. `k = 6` (`n!_(6) + 1 = m²`): `N0 = 520,000,000 < 10⁹` (`v = 18, s = 2, t = 13`),
    7. `k = 2`, ALL higher powers `ell ≥ 3` (`n!! + 1 = m^ell`): `N0 = 1,000` (`v = 5, s = 1, t = 4`),
    8. `k = 2`, ALL 100 shifted equations `n!! + a = m²` (`1 ≤ |a| ≤ 50`): `N0 = 15,000 ≪ 10⁷`. -/
theorem baker_closure_mf1_to_6_and_powers_certs :
    (6 ^ 7 ≤ 800 ^ 2 ∧ 2719 ^ 23 * 926541 ^ 14 ≤ (800 * 1000) ^ 23 * 100 ^ 14) ∧
    (9 ^ 13 ≤ 15000 ^ 3 ∧ 2719 ^ 77 * 34260246 ^ 52 ≤ (15000 * 1000) ^ 77 * 100 ^ 52) ∧
    (11 ^ 5 ≤ 260000 ^ 1 ∧ 2719 ^ 39 * 281614245 ^ 30 ≤ (260000 * 1000) ^ 39 * 100 ^ 30) ∧
    (14 ^ 11 ≤ 3500000 ^ 2 ∧ 2719 ^ 115 * 9061345087 ^ 88 ≤ (3500000 * 1000) ^ 115 * 100 ^ 88) ∧
    (16 ^ 6 ≤ 45000000 ^ 1 ∧ 2719 ^ 74 * 75093705317 ^ 60 ≤ (45000000 * 1000) ^ 74 * 100 ^ 60) ∧
    (18 ^ 13 ≤ 520000000 ^ 2 ∧ 2719 ^ 185 * 629848459532 ^ 156 ≤ (520000000 * 1000) ^ 185 * 100 ^ 156) ∧
    (5 ^ 4 ≤ 1000 ^ 1 ∧ 2719 ^ 31 * 192157 ^ 24 ≤ (1000 * 1000) ^ 31 * 100 ^ 24) ∧
    (9 ^ 13 ≤ 15000 ^ 3 ∧ 2719 ^ 77 * 34485837 ^ 52 ≤ (15000 * 1000) ^ 77 * 100 ^ 52) := by
  decide

end

end Brocard




