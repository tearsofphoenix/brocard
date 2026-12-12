import Mathlib.NumberTheory.Bertrand
import PadeLean.Prop21EndToEnd

namespace PadeLean

open Finset Polynomial Classical

/-!
# Track 4: Full Unconditional `Theorem 1.1`, `Corollary 1.2`, and Bertrand Shifted-Monomial Closure

This module closes the reduction from `PadeLean.proposition_2_1_kappa2_end_to_end` to:
1. **Bertrand Shifted-Monomial Finiteness** (`monomial_factorial_no_solution_of_gt` and
   `shifted_monomial_factorial_no_solution_of_gt`): unconditional finiteness of `A * n! = y^r`
   and `s * n! = a * (b * x + c)^r` for `r ≥ 2` via Bertrand's postulate.
2. **Tschirnhaus Depression Identity & Full `Theorem 1.1`** (`theorem_1_1_main` /
   `theorem_1_1_poly_factorial_dyadic`): `# {N ≤ n < 2N : ∃ x ∈ ℤ, s * n! = P(x)} ≤ C * N^{5/6}`
   for any `P ∈ ℤ[X]` with `deg P ≥ 2` and any `s ∈ ℤ \ {0}`.
3. **Dyadic-to-Cumulative Summation & `Corollary 1.2`** (`theorem_1_1_poly_factorial_cumulative`
   and `corollary_1_2_brocard`): `# {1 ≤ n ≤ N : ∃ x ∈ ℕ, n! + 1 = x^2} ≤ C * N^{5/6}`.
-/

/-! ## Section 1: Shifted-Monomial Finiteness via Bertrand's Postulate -/

/-- If `p` is prime and `p ≤ n < 2 * p`, then `p^2` does not divide `n!`. -/
theorem not_prime_sq_dvd_factorial_of_lt_two_mul
    {p : ℕ} (hp : Nat.Prime p) :
    ∀ {n : ℕ}, p ≤ n → n < 2 * p → ¬ (p ^ 2 ∣ n.factorial)
  | 0, hpn, _ => by
      have hp_pos := hp.pos
      omega
  | n + 1, hpn, h2p => by
      rcases eq_or_lt_of_le hpn with heq | hlt
      · intro hdvd
        rw [sq, Nat.factorial_succ, ← heq] at hdvd
        have hdvd' : p ∣ n.factorial := (Nat.mul_dvd_mul_iff_left hp.pos).mp hdvd
        have hle : p ≤ n := hp.dvd_factorial.mp hdvd'
        omega
      · intro hdvd
        have hnot_dvd : ¬ (p ∣ n + 1) := by
          rintro ⟨q, hq⟩
          rcases q with _ | _ | q'
          · omega
          · omega
          · have h2p_le : 2 * p ≤ n + 1 := by
              rw [hq, mul_comm 2 p]
              exact Nat.mul_le_mul_left p (by omega)
            omega
        have hcop : Nat.Coprime (p ^ 2) (n + 1) :=
          (hp.coprime_iff_not_dvd.mpr hnot_dvd).pow_left 2
        rw [Nat.factorial_succ] at hdvd
        have hdvd_fac : p ^ 2 ∣ n.factorial := hcop.dvd_of_dvd_mul_left hdvd
        exact not_prime_sq_dvd_factorial_of_lt_two_mul hp (by omega) (by omega) hdvd_fac

/-- **Shifted-Monomial Finiteness via Bertrand's Postulate**:
For any `A ∈ ℤ \ {0}` and `r ≥ 2`, if `n ≥ 2 * A.natAbs + 2`, then there is no `y ∈ ℤ`
such that `A * (n! : ℤ) = y ^ r`. -/
theorem monomial_factorial_no_solution_of_gt
    (A : ℤ) (hA : A ≠ 0) (r : ℕ) (hr : 2 ≤ r) (n : ℕ) (hn : 2 * A.natAbs + 2 ≤ n) :
    ¬ ∃ y : ℤ, A * (n.factorial : ℤ) = y ^ r := by
  rintro ⟨y, hy⟩
  have ha_pos : 1 ≤ A.natAbs := Int.natAbs_pos.mpr hA
  set k : ℕ := n / 2
  have hk_ge : A.natAbs + 1 ≤ k := by omega
  have hk_ne : k ≠ 0 := by omega
  obtain ⟨p, hp, hkp, hp2k⟩ := Nat.exists_prime_lt_and_le_two_mul k hk_ne
  have hpn : p ≤ n := by omega
  have hn_lt_2p : n < 2 * p := by omega
  have ha_lt_p : A.natAbs < p := by omega
  have hnat : A.natAbs * n.factorial = y.natAbs ^ r := by
    have h1 := congrArg Int.natAbs hy
    rw [Int.natAbs_mul, Int.natAbs_natCast, Int.natAbs_pow] at h1
    exact h1
  have hp_dvd_fac : p ∣ n.factorial := hp.dvd_factorial.mpr hpn
  have hp_dvd_pow : p ∣ y.natAbs ^ r := by
    rw [← hnat]
    exact dvd_mul_of_dvd_right hp_dvd_fac A.natAbs
  have hp_dvd_y : p ∣ y.natAbs := hp.dvd_of_dvd_pow hp_dvd_pow
  have hp2_dvd_pow : p ^ 2 ∣ y.natAbs ^ r :=
    (pow_dvd_pow_of_dvd hp_dvd_y 2).trans (pow_dvd_pow y.natAbs hr)
  rw [← hnat] at hp2_dvd_pow
  have hnot_dvd_a : ¬ (p ∣ A.natAbs) := by
    intro hdvd
    have := Nat.le_of_dvd (by omega) hdvd
    omega
  have hcop : Nat.Coprime (p ^ 2) A.natAbs :=
    (hp.coprime_iff_not_dvd.mpr hnot_dvd_a).pow_left 2
  have hp2_dvd_fac : p ^ 2 ∣ n.factorial := hcop.dvd_of_dvd_mul_left hp2_dvd_pow
  exact not_prime_sq_dvd_factorial_of_lt_two_mul hp hpn hn_lt_2p hp2_dvd_fac

/-- Shifted-monomial corollary: for any `s, a ∈ ℤ \ {0}`, `b, c ∈ ℤ`, and `r ≥ 2`,
the equation `s * n! = a * (b * x + c) ^ r` has no integer solutions `x` once
`n ≥ 2 * (a ^ (r - 1) * s).natAbs + 2`. -/
theorem shifted_monomial_factorial_no_solution_of_gt
    (s a b c : ℤ) (hs : s ≠ 0) (ha : a ≠ 0) (r : ℕ) (hr : 2 ≤ r)
    (n : ℕ) (hn : 2 * (a ^ (r - 1) * s).natAbs + 2 ≤ n) :
    ¬ ∃ x : ℤ, s * (n.factorial : ℤ) = a * (b * x + c) ^ r := by
  rintro ⟨x, hx⟩
  have hA_ne : a ^ (r - 1) * s ≠ 0 := mul_ne_zero (pow_ne_zero (r - 1) ha) hs
  refine monomial_factorial_no_solution_of_gt (a ^ (r - 1) * s) hA_ne r hr n hn
    ⟨a * (b * x + c), ?_⟩
  have hr_eq : (r - 1) + 1 = r := by omega
  calc (a ^ (r - 1) * s) * (n.factorial : ℤ)
      = a ^ (r - 1) * (s * (n.factorial : ℤ)) := by ring
    _ = a ^ (r - 1) * (a * (b * x + c) ^ r) := by rw [hx]
    _ = (a ^ (r - 1) * a) * (b * x + c) ^ r := by ring
    _ = a ^ r * (b * x + c) ^ r := by rw [← pow_succ, hr_eq]
    _ = (a * (b * x + c)) ^ r := (mul_pow a (b * x + c) r).symm

/-! ## Section 2: Tschirnhaus Depression Identity & Full `Theorem 1.1` -/

/-- Exact dyadic solution set `{N ≤ n < 2N : ∃ x ∈ ℤ, s * n! = P(x)}` for `Theorem 1.1`. -/
noncomputable def polyFactorialSolutions (P : Polynomial ℤ) (s : ℤ) (N : ℕ) : Finset ℕ :=
  (Finset.Ico N (2 * N)).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)

/-- Real cast of an integer equals plus or minus the real cast of its `natAbs`. -/
theorem int_cast_eq_natAbs_or_neg (m : ℤ) :
    (m : ℝ) = (m.natAbs : ℝ) ∨ (m : ℝ) = -(m.natAbs : ℝ) := by
  set k : ℕ := m.natAbs
  have hm : m = (k : ℤ) ∨ m = -(k : ℤ) := Int.natAbs_eq m
  rcases hm with h | h
  · left
    have hR := congrArg (fun t : ℤ => (t : ℝ)) h
    simpa using hR
  · right
    have hR := congrArg (fun t : ℤ => (t : ℝ)) h
    simpa using hR

/-- Real absolute value of an integer cast equals the real cast of its `natAbs`. -/
theorem abs_int_cast_eq_natAbs (m : ℤ) : |(m : ℝ)| = (m.natAbs : ℝ) := by
  rcases int_cast_eq_natAbs_or_neg m with h | h
  · rw [h, abs_of_nonneg (Nat.cast_nonneg _)]
  · rw [h, abs_neg, abs_of_nonneg (Nat.cast_nonneg _)]

/-- Polynomial evaluation distributes over finite sums. -/
theorem poly_eval_finset_sum {ι : Type*} (s : Finset ι) (f : ι → Polynomial ℤ) (y : ℤ) :
    (∑ i ∈ s, f i).eval y = ∑ i ∈ s, (f i).eval y := by
  induction s using Finset.cons_induction with
  | empty => simp
  | cons a s ha ih => rw [Finset.sum_cons, Polynomial.eval_add, ih, Finset.sum_cons]

/-- Tschirnhaus scaling multiplier `M_P = r^r * a_r^{r - 1}` for `P ∈ ℤ[X]` of degree `r`. -/
def tschirnhausMultiplier (P : Polynomial ℤ) : ℤ :=
  (P.natDegree : ℤ) ^ P.natDegree * P.leadingCoeff ^ (P.natDegree - 1)

/-- Depressed remainder polynomial `Q ∈ ℤ[Y]` of degree `≤ r - 2` satisfying
`M_P * P(x) = y^r + Q(y)` for `y = r * a_r * x + a_{r - 1}`. -/
noncomputable def tschirnhausRemainder (P : Polynomial ℤ) : Polynomial ℤ :=
  let r := P.natDegree
  let a_r := P.leadingCoeff
  let c := P.coeff (r - 1)
  (∑ k ∈ Finset.range (r - 1),
    Polynomial.C ((Nat.choose r k : ℤ) * (-c) ^ (r - k) +
      (r : ℤ) * c * (Nat.choose (r - 1) k : ℤ) * (-c) ^ (r - 1 - k)) * Polynomial.X ^ k) +
  (∑ j ∈ Finset.range (r - 1),
    Polynomial.C (P.coeff j * (r : ℤ) ^ (r - j) * a_r ^ (r - 1 - j)) *
      (Polynomial.X - Polynomial.C c) ^ j)

/-- `tschirnhausRemainder P` has `natDegree ≤ P.natDegree - 2` (hence `< P.natDegree - 1`
whenever `2 ≤ P.natDegree`). -/
theorem tschirnhausRemainder_natDegree_le
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) :
    (tschirnhausRemainder P).natDegree ≤ P.natDegree - 2 := by
  dsimp [tschirnhausRemainder]
  refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun k hk => ?_
    have hk_lt : k < P.natDegree - 1 := Finset.mem_range.mp hk
    exact (Polynomial.natDegree_C_mul_X_pow_le _ k).trans (by omega)
  · refine Polynomial.natDegree_sum_le_of_forall_le _ _ fun j hj => ?_
    have hj_lt : j < P.natDegree - 1 := Finset.mem_range.mp hj
    have hlin : (Polynomial.X - Polynomial.C (P.coeff (P.natDegree - 1))).natDegree ≤ 1 := by
      refine (Polynomial.natDegree_sub_le _ _).trans ?_
      exact max_le Polynomial.natDegree_X_le
        (by rw [Polynomial.natDegree_C]; exact Nat.zero_le 1)
    have hpow : ((Polynomial.X - Polynomial.C (P.coeff (P.natDegree - 1))) ^ j).natDegree ≤ j := by
      calc ((Polynomial.X - Polynomial.C (P.coeff (P.natDegree - 1))) ^ j).natDegree
          ≤ j * (Polynomial.X - Polynomial.C (P.coeff (P.natDegree - 1))).natDegree :=
            Polynomial.natDegree_pow_le
        _ ≤ j * 1 := Nat.mul_le_mul_left j hlin
        _ = j := mul_one j
    calc (Polynomial.C (P.coeff j * (P.natDegree : ℤ) ^ (P.natDegree - j) *
            P.leadingCoeff ^ (P.natDegree - 1 - j)) *
            (Polynomial.X - Polynomial.C (P.coeff (P.natDegree - 1))) ^ j).natDegree
        ≤ (Polynomial.C (P.coeff j * (P.natDegree : ℤ) ^ (P.natDegree - j) *
            P.leadingCoeff ^ (P.natDegree - 1 - j))).natDegree +
          ((Polynomial.X - Polynomial.C (P.coeff (P.natDegree - 1))) ^ j).natDegree :=
          Polynomial.natDegree_mul_le
      _ ≤ 0 + j := add_le_add (by rw [Polynomial.natDegree_C]) hpow
      _ ≤ P.natDegree - 2 := by omega

/-- All coefficients of `tschirnhausRemainder P` at indices `k ≥ P.natDegree - 1` vanish
(in particular at `P.natDegree - 1` and `P.natDegree`). -/
theorem tschirnhausRemainder_coeff_eq_zero
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) {k : ℕ} (hk : P.natDegree - 1 ≤ k) :
    (tschirnhausRemainder P).coeff k = 0 := by
  refine Polynomial.coeff_eq_zero_of_natDegree_lt ?_
  have hle := tschirnhausRemainder_natDegree_le P hdeg
  omega

/-- **Tschirnhaus Depression Evaluation Identity**:
For every `P ∈ ℤ[X]` with `r = P.natDegree ≥ 2` and every `x ∈ ℤ`, setting
`y = r * P.leadingCoeff * x + P.coeff (r - 1)`, we have
`tschirnhausMultiplier P * P.eval x = y ^ r + (tschirnhausRemainder P).eval y`. -/
theorem tschirnhaus_depression_eval_id
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) (x : ℤ) :
    let r := P.natDegree
    let y : ℤ := (r : ℤ) * P.leadingCoeff * x + P.coeff (r - 1)
    tschirnhausMultiplier P * P.eval x = y ^ r + (tschirnhausRemainder P).eval y := by
  set r := P.natDegree
  set a_r := P.leadingCoeff
  set c := P.coeff (r - 1)
  set y : ℤ := (r : ℤ) * a_r * x + c
  change ((r : ℤ) ^ r * a_r ^ (r - 1)) * P.eval x = y ^ r + (tschirnhausRemainder P).eval y
  have hr_eq : (r - 1) + 1 = r := by omega
  have hu_eq : (r : ℤ) * a_r * x = y - c := by dsimp [y]; ring
  -- Step 1: Expand `M_P * P.eval x` into top two terms plus `range (r - 1)` sum
  have hlhs :
      ((r : ℤ) ^ r * a_r ^ (r - 1)) * P.eval x =
        (y - c) ^ r + (r : ℤ) * c * (y - c) ^ (r - 1) +
          ∑ j ∈ Finset.range (r - 1),
            (P.coeff j * (r : ℤ) ^ (r - j) * a_r ^ (r - 1 - j)) * (y - c) ^ j := by
    rw [Polynomial.eval_eq_sum_range x]
    change ((r : ℤ) ^ r * a_r ^ (r - 1)) * (∑ j ∈ Finset.range (r + 1), P.coeff j * x ^ j) = _
    rw [Finset.sum_range_succ _ r]
    conv_lhs =>
      arg 2; arg 1; arg 1
      rw [← hr_eq]
    rw [Finset.sum_range_succ _ (r - 1)]
    rw [mul_add, mul_add, Finset.mul_sum]
    have htop :
        ((r : ℤ) ^ r * a_r ^ (r - 1)) * (P.coeff r * x ^ r) = (y - c) ^ r := by
      have hcr : P.coeff r = a_r := Polynomial.coeff_natDegree
      rw [hcr]
      calc ((r : ℤ) ^ r * a_r ^ (r - 1)) * (a_r * x ^ r)
          = (r : ℤ) ^ r * (a_r ^ (r - 1) * a_r) * x ^ r := by ring
        _ = (r : ℤ) ^ r * a_r ^ r * x ^ r := by rw [← pow_succ, hr_eq]
        _ = ((r : ℤ) * a_r * x) ^ r := by rw [mul_pow, mul_pow]
        _ = (y - c) ^ r := by rw [hu_eq]
    have hsub :
        ((r : ℤ) ^ r * a_r ^ (r - 1)) * (P.coeff (r - 1) * x ^ (r - 1)) =
          (r : ℤ) * c * (y - c) ^ (r - 1) := by
      change ((r : ℤ) ^ r * a_r ^ (r - 1)) * (c * x ^ (r - 1)) = _
      have hrr : (r : ℤ) ^ r = (r : ℤ) ^ (r - 1) * (r : ℤ) := by
        calc (r : ℤ) ^ r = (r : ℤ) ^ ((r - 1) + 1) := by rw [hr_eq]
          _ = (r : ℤ) ^ (r - 1) * (r : ℤ) := pow_succ (r : ℤ) (r - 1)
      rw [hrr]
      calc ((r : ℤ) ^ (r - 1) * (r : ℤ) * a_r ^ (r - 1)) * (c * x ^ (r - 1))
          = (r : ℤ) * c * ((r : ℤ) ^ (r - 1) * a_r ^ (r - 1) * x ^ (r - 1)) := by ring
        _ = (r : ℤ) * c * ((r : ℤ) * a_r * x) ^ (r - 1) := by rw [mul_pow, mul_pow]
        _ = (r : ℤ) * c * (y - c) ^ (r - 1) := by rw [hu_eq]
    have hlow :
        (∑ j ∈ Finset.range (r - 1), ((r : ℤ) ^ r * a_r ^ (r - 1)) * (P.coeff j * x ^ j)) =
          ∑ j ∈ Finset.range (r - 1),
            (P.coeff j * (r : ℤ) ^ (r - j) * a_r ^ (r - 1 - j)) * (y - c) ^ j := by
      refine Finset.sum_congr rfl fun j hj => ?_
      have hj_lt : j < r - 1 := Finset.mem_range.mp hj
      have hr_split : (r - j) + j = r := by omega
      have hr1_split : (r - 1 - j) + j = r - 1 := by omega
      have hpow_r : (r : ℤ) ^ r = (r : ℤ) ^ (r - j) * (r : ℤ) ^ j := by
        calc (r : ℤ) ^ r = (r : ℤ) ^ ((r - j) + j) := by rw [hr_split]
          _ = (r : ℤ) ^ (r - j) * (r : ℤ) ^ j := pow_add (r : ℤ) (r - j) j
      have hpow_ar : a_r ^ (r - 1) = a_r ^ (r - 1 - j) * a_r ^ j := by
        calc a_r ^ (r - 1) = a_r ^ ((r - 1 - j) + j) := by rw [hr1_split]
          _ = a_r ^ (r - 1 - j) * a_r ^ j := pow_add a_r (r - 1 - j) j
      rw [hpow_r, hpow_ar]
      calc ((r : ℤ) ^ (r - j) * (r : ℤ) ^ j * (a_r ^ (r - 1 - j) * a_r ^ j)) * (P.coeff j * x ^ j)
          = (P.coeff j * (r : ℤ) ^ (r - j) * a_r ^ (r - 1 - j)) *
              ((r : ℤ) ^ j * a_r ^ j * x ^ j) := by ring
        _ = (P.coeff j * (r : ℤ) ^ (r - j) * a_r ^ (r - 1 - j)) *
              ((r : ℤ) * a_r * x) ^ j := by rw [mul_pow, mul_pow]
        _ = (P.coeff j * (r : ℤ) ^ (r - j) * a_r ^ (r - 1 - j)) * (y - c) ^ j := by rw [hu_eq]
    rw [htop, hsub, hlow]
    ring
  -- Step 2: Binomial cancellation of the `y ^ (r - 1)` term
  have hbinom :
      (y - c) ^ r + (r : ℤ) * c * (y - c) ^ (r - 1) =
        y ^ r + ∑ k ∈ Finset.range (r - 1),
          ((Nat.choose r k : ℤ) * (-c) ^ (r - k) +
            (r : ℤ) * c * (Nat.choose (r - 1) k : ℤ) * (-c) ^ (r - 1 - k)) * y ^ k := by
    have hsub_eq : y - c = y + (-c) := sub_eq_add_neg y c
    rw [hsub_eq]
    have hb1 := add_pow y (-c) r
    rw [Finset.sum_range_succ _ r] at hb1
    conv at hb1 =>
      rhs; arg 1; arg 1
      rw [← hr_eq]
    rw [Finset.sum_range_succ _ (r - 1)] at hb1
    have hchoose_r1 : Nat.choose r (r - 1) = r := by
      rw [Nat.choose_symm (by omega : 1 ≤ r), Nat.choose_one_right]
    have hdiff_r1 : r - (r - 1) = 1 := by omega
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one,
      hdiff_r1, pow_one, hchoose_r1] at hb1
    have hb2 := add_pow y (-c) (r - 1)
    rw [Finset.sum_range_succ _ (r - 1)] at hb2
    simp only [Nat.sub_self, pow_zero, Nat.choose_self, Nat.cast_one, mul_one] at hb2
    have hsum_add :
        (∑ k ∈ Finset.range (r - 1), y ^ k * (-c) ^ (r - k) * (Nat.choose r k : ℤ)) +
        (∑ k ∈ Finset.range (r - 1),
          (r : ℤ) * c * (y ^ k * (-c) ^ (r - 1 - k) * (Nat.choose (r - 1) k : ℤ))) =
        ∑ k ∈ Finset.range (r - 1),
          ((Nat.choose r k : ℤ) * (-c) ^ (r - k) +
            (r : ℤ) * c * (Nat.choose (r - 1) k : ℤ) * (-c) ^ (r - 1 - k)) * y ^ k := by
      rw [← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun k _ => by ring
    rw [hb1, hb2, mul_add, Finset.mul_sum]
    have hcancel : y ^ (r - 1) * (-c) * (r : ℤ) + (r : ℤ) * c * y ^ (r - 1) = 0 := by ring
    linarith only [hsum_add, hcancel]
  -- Step 3: Match `(tschirnhausRemainder P).eval y`
  have heval_Q :
      (tschirnhausRemainder P).eval y =
        (∑ k ∈ Finset.range (r - 1),
          ((Nat.choose r k : ℤ) * (-c) ^ (r - k) +
            (r : ℤ) * c * (Nat.choose (r - 1) k : ℤ) * (-c) ^ (r - 1 - k)) * y ^ k) +
        (∑ j ∈ Finset.range (r - 1),
          (P.coeff j * (r : ℤ) ^ (r - j) * a_r ^ (r - 1 - j)) * (y - c) ^ j) := by
    dsimp [tschirnhausRemainder]
    rw [Polynomial.eval_add, poly_eval_finset_sum, poly_eval_finset_sum]
    congr 1
    · refine Finset.sum_congr rfl fun k _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C]
      rfl
    · refine Finset.sum_congr rfl fun j _ => ?_
      simp only [Polynomial.eval_mul, Polynomial.eval_pow, Polynomial.eval_sub,
        Polynomial.eval_X, Polynomial.eval_C]
      rfl
  rw [hlhs, hbinom, heval_Q]
  ring

/-- Explicit height constant `C_Q > 0` bounding `|(Q.eval y : ℝ)| ≤ C_Q * |y|^{r - 2}` for `|y| ≥ 1`. -/
noncomputable def tschirnhausBoundConst (P : Polynomial ℤ) : ℝ :=
  1 + ∑ k ∈ Finset.range (P.natDegree - 1), |((tschirnhausRemainder P).coeff k : ℝ)|

theorem one_le_tschirnhausBoundConst (P : Polynomial ℤ) :
    1 ≤ tschirnhausBoundConst P := by
  dsimp [tschirnhausBoundConst]
  have hnn : (0 : ℝ) ≤ ∑ k ∈ Finset.range (P.natDegree - 1),
      |((tschirnhausRemainder P).coeff k : ℝ)| :=
    Finset.sum_nonneg fun _ _ => abs_nonneg _
  linarith only [hnn]

/-- Remainder polynomial magnitude bound at `y = 0`:
`|((tschirnhausRemainder P).eval 0 : ℝ)| ≤ tschirnhausBoundConst P`. -/
theorem tschirnhausRemainder_eval_zero_abs_le
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) :
    |(((tschirnhausRemainder P).eval 0 : ℤ) : ℝ)| ≤ tschirnhausBoundConst P := by
  have hdeg_lt : (tschirnhausRemainder P).natDegree < P.natDegree - 1 := by
    have hle := tschirnhausRemainder_natDegree_le P hdeg
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg_lt 0]
  push_cast
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  dsimp [tschirnhausBoundConst]
  have hsum_le :
      (∑ k ∈ Finset.range (P.natDegree - 1),
        |((tschirnhausRemainder P).coeff k : ℝ) * (0 : ℝ) ^ k|) ≤
      ∑ k ∈ Finset.range (P.natDegree - 1), |((tschirnhausRemainder P).coeff k : ℝ)| := by
    refine Finset.sum_le_sum fun k _ => ?_
    rw [abs_mul]
    rcases k with _ | k'
    · simp
    · simp [zero_pow (Nat.succ_ne_zero k')]
  linarith only [hsum_le]

/-- Remainder polynomial magnitude bound for `y ≠ 0`:
`|((tschirnhausRemainder P).eval y : ℝ)| ≤ tschirnhausBoundConst P * (y.natAbs : ℝ) ^ (r - 2)`. -/
theorem tschirnhausRemainder_eval_abs_le
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) {y : ℤ} (hy : y ≠ 0) :
    |(((tschirnhausRemainder P).eval y : ℤ) : ℝ)| ≤
      tschirnhausBoundConst P * (y.natAbs : ℝ) ^ (P.natDegree - 2) := by
  have hy_abs : |(y : ℝ)| = (y.natAbs : ℝ) := abs_int_cast_eq_natAbs y
  have hy1 : (1 : ℝ) ≤ (y.natAbs : ℝ) := by
    exact_mod_cast (Int.natAbs_pos.mpr hy)
  have hdeg_lt : (tschirnhausRemainder P).natDegree < P.natDegree - 1 := by
    have hle := tschirnhausRemainder_natDegree_le P hdeg
    omega
  rw [Polynomial.eval_eq_sum_range' hdeg_lt y]
  push_cast
  calc |∑ k ∈ Finset.range (P.natDegree - 1),
          ((tschirnhausRemainder P).coeff k : ℝ) * (y : ℝ) ^ k|
      ≤ ∑ k ∈ Finset.range (P.natDegree - 1),
          |((tschirnhausRemainder P).coeff k : ℝ) * (y : ℝ) ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (P.natDegree - 1),
          |((tschirnhausRemainder P).coeff k : ℝ)| * (y.natAbs : ℝ) ^ (P.natDegree - 2) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_lt : k < P.natDegree - 1 := Finset.mem_range.mp hk
        rw [abs_mul, abs_pow, hy_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact pow_le_pow_right₀ hy1 (by omega : k ≤ P.natDegree - 2)
    _ = (∑ k ∈ Finset.range (P.natDegree - 1),
          |((tschirnhausRemainder P).coeff k : ℝ)|) * (y.natAbs : ℝ) ^ (P.natDegree - 2) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ tschirnhausBoundConst P * (y.natAbs : ℝ) ^ (P.natDegree - 2) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [tschirnhausBoundConst]
        linarith

/-- Core `Theorem 1.1` reduction assuming `0 < P.leadingCoeff`:
for large `N > C_Q^{r - 1}`, every `n ∈ polyFactorialSolutions P s N` lies in the single
depressed set `depressedSolutions r (M_P * s).natAbs 1 C_Q N`. -/
theorem theorem_1_1_pos_leadingCoeff
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) (hlead : 0 < P.leadingCoeff)
    (s : ℤ) (hs : s ≠ 0) :
    ∃ C_bound : ℝ, 0 < C_bound ∧
      ∀ N : ℕ, 1 ≤ N →
        ((polyFactorialSolutions P s N).card : ℝ) ≤
          C_bound * (N : ℝ) ^ ((5 : ℝ) / 6) := by
  set r := P.natDegree
  set M_P := tschirnhausMultiplier P
  have hM_pos : 0 < M_P := by
    dsimp [M_P, tschirnhausMultiplier]
    have hr_pos : (0 : ℤ) < (r : ℤ) := by exact_mod_cast (by omega : 0 < r)
    exact mul_pos (pow_pos hr_pos r) (pow_pos hlead (r - 1))
  set s' : ℤ := M_P * s
  have hs'_ne : s' ≠ 0 := mul_ne_zero (ne_of_gt hM_pos) hs
  set s_nat : ℕ := s'.natAbs
  have hs_nat1 : 1 ≤ s_nat := Int.natAbs_pos.mpr hs'_ne
  set C_Q : ℝ := tschirnhausBoundConst P
  have hCQ1 : 1 ≤ C_Q := one_le_tschirnhausBoundConst P
  have hCQ_pos : 0 < C_Q := lt_of_lt_of_le zero_lt_one hCQ1
  obtain ⟨C_dep, hC_dep_pos, hC_dep⟩ :=
    proposition_2_1_kappa2_end_to_end r s_nat 1 hdeg hs_nat1 (le_refl 1) C_Q hCQ_pos
  refine ⟨max C_dep (C_Q ^ (r - 1)), lt_of_lt_of_le hC_dep_pos (le_max_left _ _), fun N hN1 => ?_⟩
  by_cases hN_large : C_Q ^ (r - 1) < (N : ℝ)
  · -- Large `N`: `polyFactorialSolutions P s N ⊆ depressedSolutions r s_nat 1 C_Q N`
    have hsub : polyFactorialSolutions P s N ⊆ depressedSolutions r s_nat 1 C_Q N := by
      intro n hn
      simp only [polyFactorialSolutions, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨hn_low, hn_high⟩, ⟨x, hx⟩⟩
      simp only [depressedSolutions, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hn_low, hn_high⟩, ?_⟩
      set y : ℤ := (r : ℤ) * P.leadingCoeff * x + P.coeff (r - 1)
      have hdep_id : s' * (n.factorial : ℤ) = y ^ r + (tschirnhausRemainder P).eval y := by
        calc s' * (n.factorial : ℤ)
            = M_P * (s * (n.factorial : ℤ)) := by dsimp [s']; ring
          _ = M_P * P.eval x := by rw [hx]
          _ = y ^ r + (tschirnhausRemainder P).eval y :=
              tschirnhaus_depression_eval_id P hdeg x
      have hn_gt_CQ : C_Q ^ (r - 1) < (n : ℝ) :=
        lt_of_lt_of_le hN_large (by exact_mod_cast hn_low)
      have hn_le_sn : (n : ℝ) ≤ (s_nat : ℝ) * (n.factorial : ℝ) := by
        have h1 : (n : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast self_le_factorial n
        have h2 : (1 : ℝ) ≤ (s_nat : ℝ) := by exact_mod_cast hs_nat1
        have hfac_nn : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1, h2, hfac_nn]
      have hs'_sign : (s' : ℝ) = (s_nat : ℝ) ∨ (s' : ℝ) = -(s_nat : ℝ) :=
        int_cast_eq_natAbs_or_neg s'
      -- Rule out `y = 0`
      have hy_ne : y ≠ 0 := by
        intro hy0
        rw [hy0, zero_pow (by omega : r ≠ 0), zero_add] at hdep_id
        have hR : (s' : ℝ) * (n.factorial : ℝ) = (((tschirnhausRemainder P).eval 0 : ℤ) : ℝ) := by
          exact_mod_cast hdep_id
        have habs_s : |(s' : ℝ) * (n.factorial : ℝ)| = (s_nat : ℝ) * (n.factorial : ℝ) := by
          rw [abs_mul, abs_int_cast_eq_natAbs s', abs_of_nonneg (Nat.cast_nonneg _)]
        have hQ0 := tschirnhausRemainder_eval_zero_abs_le P hdeg
        have hCQ_pow : C_Q ≤ C_Q ^ (r - 1) := by
          calc C_Q = C_Q ^ 1 := (pow_one C_Q).symm
            _ ≤ C_Q ^ (r - 1) := pow_le_pow_right₀ hCQ1 (by omega : 1 ≤ r - 1)
        have hle1 : (s_nat : ℝ) * (n.factorial : ℝ) ≤ C_Q := by
          rw [← habs_s, hR]
          exact hQ0
        linarith only [hn_gt_CQ, hn_le_sn, hle1, hCQ_pow]
      -- Now `y ≠ 0`: set `z = y.natAbs ≥ 1`
      set z : ℕ := y.natAbs
      have hz1 : 1 ≤ z := Int.natAbs_pos.mpr hy_ne
      have hQy := tschirnhausRemainder_eval_abs_le P hdeg hy_ne
      have hR_id : (s' : ℝ) * (n.factorial : ℝ) - (y : ℝ) ^ r =
          (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
        have hcast : (s' : ℝ) * (n.factorial : ℝ) =
            (y : ℝ) ^ r + (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
          exact_mod_cast hdep_id
        linarith only [hcast]
      have hy_pow_sign : (y : ℝ) ^ r = (z : ℝ) ^ r ∨ (y : ℝ) ^ r = -(z : ℝ) ^ r := by
        have habs_yr : |(y : ℝ) ^ r| = (z : ℝ) ^ r := by
          rw [abs_pow, abs_int_cast_eq_natAbs y]
        rcases le_or_gt 0 ((y : ℝ) ^ r) with hnn | hneg
        · left
          rw [← habs_yr, abs_of_nonneg hnn]
        · right
          rw [← habs_yr, abs_of_neg hneg]
          ring
      -- Opposite-sign impossibility helper
      have hopp_impossible :
          ¬ ((s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r ≤ C_Q * (z : ℝ) ^ (r - 2)) := by
        intro hopp
        have hsn_nn : (0 : ℝ) ≤ (s_nat : ℝ) * (n.factorial : ℝ) := by positivity
        have hzr_nn : (0 : ℝ) ≤ (z : ℝ) ^ r := by positivity
        have hzr_le : (z : ℝ) ^ r ≤ C_Q * (z : ℝ) ^ (r - 2) := by
          linarith only [hopp, hsn_nn]
        have hr_split : r = (r - 2) + 2 := by omega
        have hzr_eq : (z : ℝ) ^ r = (z : ℝ) ^ 2 * (z : ℝ) ^ (r - 2) := by
          conv_lhs => rw [hr_split, pow_add]
          ring
        rw [hzr_eq] at hzr_le
        have hzr2_pos : (0 : ℝ) < (z : ℝ) ^ (r - 2) :=
          pow_pos (Nat.cast_pos.mpr hz1) (r - 2)
        have hz2_le : (z : ℝ) ^ 2 ≤ C_Q := le_of_mul_le_mul_right hzr_le hzr2_pos
        have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
        have hz_le_CQ : (z : ℝ) ≤ C_Q := by nlinarith only [hz1R, hz2_le]
        have hpow_le : (z : ℝ) ^ (r - 2) ≤ C_Q ^ (r - 2) :=
          pow_le_pow_left₀ (by positivity) hz_le_CQ (r - 2)
        have hmul_CQ : C_Q * (z : ℝ) ^ (r - 2) ≤ C_Q ^ (r - 1) := by
          have hr1_split : r - 1 = (r - 2) + 1 := by omega
          calc C_Q * (z : ℝ) ^ (r - 2)
              ≤ C_Q * C_Q ^ (r - 2) := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCQ_pos)
            _ = C_Q ^ ((r - 2) + 1) := (pow_succ' C_Q (r - 2)).symm
            _ = C_Q ^ (r - 1) := by rw [← hr1_split]
        linarith only [hn_gt_CQ, hn_le_sn, hopp, hzr_nn, hmul_CQ]
      refine ⟨z, hz1, ?_⟩
      rw [Nat.cast_one, one_mul]
      rcases hs'_sign with hs_pos | hs_neg <;> rcases hy_pow_sign with hy_pos | hy_neg
      · -- `(+, +)`
        have heq : (s_nat : ℝ) * (n.factorial : ℝ) - (z : ℝ) ^ r =
            (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
          rw [← hs_pos, ← hy_pos]; exact hR_id
        rw [heq]; exact hQy
      · -- `(+, -)` -> opposite sign contradiction
        exfalso
        have heq : (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r =
            (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
          have h1 := hR_id
          rw [hs_pos, hy_neg] at h1
          linarith only [h1]
        have hnn : (0 : ℝ) ≤ (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r := by positivity
        have hle : (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r ≤ C_Q * (z : ℝ) ^ (r - 2) := by
          calc (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r
              = |(s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r| := (abs_of_nonneg hnn).symm
            _ = |(((tschirnhausRemainder P).eval y : ℤ) : ℝ)| := by rw [heq]
            _ ≤ C_Q * (z : ℝ) ^ (r - 2) := hQy
        exact hopp_impossible hle
      · -- `(-, +)` -> opposite sign contradiction
        exfalso
        have heq : -((s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r) =
            (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
          have h1 := hR_id
          rw [hs_neg, hy_pos] at h1
          linarith only [h1]
        have hnn : (0 : ℝ) ≤ (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r := by positivity
        have hle : (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r ≤ C_Q * (z : ℝ) ^ (r - 2) := by
          calc (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r
              = |-((s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r)| := by
                rw [abs_neg, abs_of_nonneg hnn]
            _ = |(((tschirnhausRemainder P).eval y : ℤ) : ℝ)| := by rw [heq]
            _ ≤ C_Q * (z : ℝ) ^ (r - 2) := hQy
        exact hopp_impossible hle
      · -- `(-, -)`
        have heq : -((s_nat : ℝ) * (n.factorial : ℝ) - (z : ℝ) ^ r) =
            (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
          have h1 := hR_id
          rw [hs_neg, hy_neg] at h1
          linarith only [h1]
        have habs : |(s_nat : ℝ) * (n.factorial : ℝ) - (z : ℝ) ^ r| =
            |(((tschirnhausRemainder P).eval y : ℤ) : ℝ)| := by
          rw [← heq, abs_neg]
        rw [habs]; exact hQy
    have hcard : ((polyFactorialSolutions P s N).card : ℝ) ≤
        ((depressedSolutions r s_nat 1 C_Q N).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans ((hC_dep N hN1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · -- Small `N ≤ C_Q ^ (r - 1)`
    have hN_le : (N : ℝ) ≤ C_Q ^ (r - 1) := not_lt.mp hN_large
    have hcard_le_N : (polyFactorialSolutions P s N).card ≤ N := by
      calc (polyFactorialSolutions P s N).card
          ≤ (Finset.Ico N (2 * N)).card := Finset.card_filter_le _ _
        _ = N := by simp; omega
    have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h1_le_N56 : (1 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 6) :=
      Real.one_le_rpow hN1_R (by norm_num)
    calc ((polyFactorialSolutions P s N).card : ℝ)
        ≤ (N : ℝ) := by exact_mod_cast hcard_le_N
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (max C_dep (C_Q ^ (r - 1))) * (N : ℝ) ^ ((5 : ℝ) / 6) :=
          mul_le_mul (hN_le.trans (le_max_right _ _)) h1_le_N56 zero_le_one
            (le_of_lt (lt_of_lt_of_le hC_dep_pos (le_max_left _ _)))

/-- Negating both `P` and `s` leaves `polyFactorialSolutions` unchanged. -/
theorem polyFactorialSolutions_neg (P : Polynomial ℤ) (s : ℤ) (N : ℕ) :
    polyFactorialSolutions (-P) (-s) N = polyFactorialSolutions P s N := by
  ext n
  simp only [polyFactorialSolutions, Finset.mem_filter, Polynomial.eval_neg, neg_mul]
  refine and_congr_right' (exists_congr fun x => ?_)
  exact neg_inj

/-- **Full Unconditional `Theorem 1.1` (`thm:main`) — Dyadic Form**:
For any polynomial `P ∈ ℤ[X]` of degree `r ≥ 2` and any nonzero `s ∈ ℤ`, there exists a constant
`C_bound > 0` such that for all `N ≥ 1`,
`# {N ≤ n < 2N : ∃ x ∈ ℤ, s * n! = P(x)} ≤ C_bound * N^{5/6}`. -/
theorem theorem_1_1_main
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) :
    ∃ C_bound : ℝ, 0 < C_bound ∧
      ∀ N : ℕ, 1 ≤ N →
        ((polyFactorialSolutions P s N).card : ℝ) ≤
          C_bound * (N : ℝ) ^ ((5 : ℝ) / 6) := by
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  rcases lt_or_gt_of_ne hlead_ne with hneg | hpos
  · have hdeg_neg : 2 ≤ (-P).natDegree := by rwa [Polynomial.natDegree_neg]
    have hlead_neg : 0 < (-P).leadingCoeff := by
      rw [Polynomial.leadingCoeff_neg]
      linarith only [hneg]
    have hs_neg : -s ≠ 0 := neg_ne_zero.mpr hs
    obtain ⟨C_bound, hC_pos, hC⟩ :=
      theorem_1_1_pos_leadingCoeff (-P) hdeg_neg hlead_neg (-s) hs_neg
    refine ⟨C_bound, hC_pos, fun N hN1 => ?_⟩
    rw [← polyFactorialSolutions_neg P s N]
    exact hC N hN1
  · exact theorem_1_1_pos_leadingCoeff P hdeg hpos s hs

/-- Alias for `theorem_1_1_main` matching dyadic naming convention. -/
theorem theorem_1_1_poly_factorial_dyadic
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) :
    ∃ C_bound : ℝ, 0 < C_bound ∧
      ∀ N : ℕ, 1 ≤ N →
        ((polyFactorialSolutions P s N).card : ℝ) ≤
          C_bound * (N : ℝ) ^ ((5 : ℝ) / 6) :=
  theorem_1_1_main P hdeg s hs

/-! ## Section 3: Dyadic Summation, Cumulative `Theorem 1.1`, and `Corollary 1.2` -/

/-- General dyadic-to-cumulative summation lemma for exponent `5 / 6`:
if `# {M ≤ n < 2M : p n} ≤ C * M^{5/6}` for all `M ≥ 1`, then
`# {1 ≤ n ≤ N : p n} ≤ (C * 2^{5/6} / (2^{5/6} - 1)) * N^{5/6}` for all `N ≥ 1`. -/
theorem dyadic_to_cumulative_five_sixths
    (p : ℕ → Prop) [DecidablePred p]
    {C : ℝ} (hC : 0 < C)
    (hdyadic : ∀ M : ℕ, 1 ≤ M →
      (((Finset.Ico M (2 * M)).filter p).card : ℝ) ≤ C * (M : ℝ) ^ ((5 : ℝ) / 6)) :
    let q : ℝ := (2 : ℝ) ^ ((5 : ℝ) / 6)
    0 < C * (q / (q - 1)) ∧
      ∀ N : ℕ, 1 ≤ N →
        (((Finset.Icc 1 N).filter p).card : ℝ) ≤
          (C * (q / (q - 1))) * (N : ℝ) ^ ((5 : ℝ) / 6) := by
  intro q
  have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) (by norm_num)
  have hq_pos : 0 < q := lt_trans zero_lt_one hq_gt1
  have hqm1_pos : 0 < q - 1 := sub_pos.mpr hq_gt1
  refine ⟨by positivity, fun N hN1 => ?_⟩
  set K : ℕ := Nat.log 2 N
  have h2K_le_N : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hsub :
      (Finset.Icc 1 N).filter p ⊆
        (Finset.range (K + 1)).biUnion (fun k => (Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter p) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hpn⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨Nat.log 2 n, ?_, ⟨?_, ?_⟩, hpn⟩
    · by_contra hge
      have hK_le : K + 1 ≤ Nat.log 2 n := not_lt.mp hge
      have h1 : 2 ^ (K + 1) ≤ 2 ^ Nat.log 2 n :=
        Nat.pow_le_pow_right (by omega : 0 < 2) hK_le
      have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have h3 : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) N
      omega
    · exact Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    · have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      simpa [Nat.succ_eq_add_one, pow_succ'] using hlt
  have hcard_nat :
      ((Finset.Icc 1 N).filter p).card ≤
        ∑ k ∈ Finset.range (K + 1), ((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2k_rpow : ∀ k : ℕ, (((2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 6)) = q ^ k := by
    intro k
    dsimp [q]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) k, ← Real.rpow_natCast ((2 : ℝ) ^ ((5 : ℝ) / 6)) k,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm]
  have hgeom :
      ∑ k ∈ Finset.range (K + 1), q ^ k ≤ (q / (q - 1)) * (N : ℝ) ^ ((5 : ℝ) / 6) := by
    have hmul := geom_sum_mul q (K + 1)
    have hsum_le : (∑ k ∈ Finset.range (K + 1), q ^ k) * (q - 1) ≤ q * q ^ K := by
      rw [hmul, pow_succ']
      linarith
    have hqK_le : q ^ K ≤ (N : ℝ) ^ ((5 : ℝ) / 6) := by
      rw [← h2k_rpow K]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2K_le_N) (by norm_num)
    have hdiv : ∑ k ∈ Finset.range (K + 1), q ^ k ≤ (q * q ^ K) / (q - 1) := by
      rwa [le_div_iff₀ hqm1_pos]
    calc ∑ k ∈ Finset.range (K + 1), q ^ k
        ≤ (q * q ^ K) / (q - 1) := hdiv
      _ = (q / (q - 1)) * q ^ K := by ring
      _ ≤ (q / (q - 1)) * (N : ℝ) ^ ((5 : ℝ) / 6) :=
          mul_le_mul_of_nonneg_left hqK_le (by positivity)
  calc (((Finset.Icc 1 N).filter p).card : ℝ)
      ≤ ∑ k ∈ Finset.range (K + 1), (((Finset.Ico (2 ^ k) (2 * 2 ^ k)).filter p).card : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ ∑ k ∈ Finset.range (K + 1), C * ((2 ^ k : ℕ) : ℝ) ^ ((5 : ℝ) / 6) := by
        refine Finset.sum_le_sum fun k _ => ?_
        exact hdyadic (2 ^ k) (Nat.one_le_pow k 2 (by omega))
    _ = C * ∑ k ∈ Finset.range (K + 1), q ^ k := by
        rw [← Finset.mul_sum]
        congr 1
        refine Finset.sum_congr rfl fun k _ => h2k_rpow k
    _ ≤ C * ((q / (q - 1)) * (N : ℝ) ^ ((5 : ℝ) / 6)) :=
        mul_le_mul_of_nonneg_left hgeom (le_of_lt hC)
    _ = (C * (q / (q - 1))) * (N : ℝ) ^ ((5 : ℝ) / 6) := by ring

/-- **Full Unconditional `Theorem 1.1` — Cumulative `[1, N]` Form**:
For any `P ∈ ℤ[X]` with `deg P ≥ 2` and any nonzero `s ∈ ℤ`, there exists `C_cum > 0` such that
for all `N ≥ 1`,
`# {1 ≤ n ≤ N : ∃ x ∈ ℤ, s * n! = P(x)} ≤ C_cum * N^{5/6}`. -/
theorem theorem_1_1_poly_factorial_cumulative
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) :
    ∃ C_cum : ℝ, 0 < C_cum ∧
      ∀ N : ℕ, 1 ≤ N →
        (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
          C_cum * (N : ℝ) ^ ((5 : ℝ) / 6) := by
  obtain ⟨C_dyad, hC_pos, hC_dyad⟩ := theorem_1_1_main P hdeg s hs
  have hsum := dyadic_to_cumulative_five_sixths
    (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x) hC_pos
    (fun M hM => by
      simpa [polyFactorialSolutions] using hC_dyad M hM)
  exact ⟨_, hsum.1, hsum.2⟩

/-- **`Corollary 1.2` (`cor:brocard`) — Unconditional `O(N^{5/6})` Bound for Brocard's Problem**:
There exists an unconditional constant `C_brocard > 0` such that for every `N ≥ 1`,
`# {1 ≤ n ≤ N : ∃ x ∈ ℕ, n! + 1 = x^2} ≤ C_brocard * N^{5/6}`. -/
theorem corollary_1_2_brocard :
    ∃ C_brocard : ℝ, 0 < C_brocard ∧
      ∀ N : ℕ, 1 ≤ N →
        (((Finset.Icc 1 N).filter (fun n => ∃ x : ℕ, n.factorial + 1 = x ^ 2)).card : ℝ) ≤
          C_brocard * (N : ℝ) ^ ((5 : ℝ) / 6) := by
  set P : Polynomial ℤ := Polynomial.X ^ 2 - Polynomial.C 1
  have hdeg : 2 ≤ P.natDegree := by
    refine Polynomial.le_natDegree_of_ne_zero ?_
    change (Polynomial.X ^ 2 - Polynomial.C (1 : ℤ)).coeff 2 ≠ 0
    rw [Polynomial.coeff_sub, Polynomial.coeff_X_pow_self, Polynomial.coeff_C_succ]
    norm_num
  obtain ⟨C_cum, hC_pos, hC_cum⟩ :=
    theorem_1_1_poly_factorial_cumulative P hdeg 1 one_ne_zero
  refine ⟨C_cum, hC_pos, fun N hN1 => ?_⟩
  have hsub :
      (Finset.Icc 1 N).filter (fun n => ∃ x : ℕ, n.factorial + 1 = x ^ 2) ⊆
        (Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, (1 : ℤ) * (n.factorial : ℤ) = P.eval x) := by
    intro n hn
    simp only [Finset.mem_filter] at hn ⊢
    rcases hn with ⟨hn_mem, ⟨x, hx⟩⟩
    refine ⟨hn_mem, ⟨(x : ℤ), ?_⟩⟩
    dsimp [P]
    simp only [Polynomial.eval_sub, Polynomial.eval_pow, Polynomial.eval_X, Polynomial.eval_C,
      one_mul]
    have hxZ : (n.factorial : ℤ) + 1 = (x : ℤ) ^ 2 := by exact_mod_cast hx
    linarith only [hxZ]
  have hcard :
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℕ, n.factorial + 1 = x ^ 2)).card : ℝ) ≤
        (((Finset.Icc 1 N).filter
          (fun n => ∃ x : ℤ, (1 : ℤ) * (n.factorial : ℤ) = P.eval x)).card : ℝ) := by
    exact_mod_cast Finset.card_le_card hsub
  exact hcard.trans (hC_cum N hN1)

end PadeLean
