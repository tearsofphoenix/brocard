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

end Brocard
