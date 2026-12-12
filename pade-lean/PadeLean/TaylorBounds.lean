import Mathlib.RingTheory.PowerSeries.Basic
import Mathlib.Data.Nat.Factorization.Basic
import Mathlib.Basic.Real.Basic
import Mathlib.Tactic

namespace PadeLean

open Finset

/-- `(-1)^k * binom(-1/r, k) = (∏_{t=0}^{k-1} (t*r + 1)) / (r^k * k!)`. -/
def negInvBinom (r k : ℕ) : ℚ :=
  (∏ t ∈ range k, ((t : ℚ) * (r : ℚ) + 1)) /
    ((r : ℚ) ^ k * (Nat.factorial k : ℚ))

@[simp]
theorem negInvBinom_zero (r : ℕ) : negInvBinom r 0 = 1 := by
  simp [negInvBinom]

theorem negInvBinom_succ {r : ℕ} (_hr : 1 ≤ r) (k : ℕ) :
    negInvBinom r (k + 1) =
      negInvBinom r k * (((k : ℚ) * (r : ℚ) + 1) / ((r : ℚ) * ((k : ℚ) + 1))) := by
  unfold negInvBinom
  rw [Finset.prod_range_succ, pow_succ, Nat.factorial_succ, div_mul_div_comm]
  push_cast
  congr 1
  ring

theorem negInvBinom_nonneg {r : ℕ} (hr : 1 ≤ r) : ∀ k : ℕ, 0 ≤ negInvBinom r k
  | 0 => by simp
  | k + 1 => by
      rw [negInvBinom_succ hr k]
      refine mul_nonneg (negInvBinom_nonneg hr k) ?_
      have hr0 : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
      positivity

theorem negInvBinom_le_one {r : ℕ} (hr : 1 ≤ r) : ∀ k : ℕ, negInvBinom r k ≤ 1
  | 0 => by simp
  | k + 1 => by
      rw [negInvBinom_succ hr k]
      have hr1 : (1 : ℚ) ≤ (r : ℚ) := Nat.one_le_cast.mpr hr
      have hr0 : (0 : ℚ) < (r : ℚ) := Nat.cast_pos.mpr hr
      have hk_den : (0 : ℚ) < (r : ℚ) * ((k : ℚ) + 1) := by positivity
      have hfrac : ((k : ℚ) * (r : ℚ) + 1) / ((r : ℚ) * ((k : ℚ) + 1)) ≤ 1 := by
        rw [div_le_one hk_den]
        nlinarith
      have hfrac0 : 0 ≤ ((k : ℚ) * (r : ℚ) + 1) / ((r : ℚ) * ((k : ℚ) + 1)) := by positivity
      calc negInvBinom r k * (((k : ℚ) * (r : ℚ) + 1) / ((r : ℚ) * ((k : ℚ) + 1)))
          ≤ 1 * 1 := mul_le_mul (negInvBinom_le_one hr k) hfrac hfrac0 zero_le_one
        _ = 1 := one_mul 1

/-- `k!` divides any product of `k` consecutive integers `∏_{t=0}^{k-1} (u + t)`. -/
theorem factorial_dvd_ascProd : ∀ k u : ℕ, Nat.factorial k ∣ ∏ t ∈ range k, (u + t)
  | 0, _ => by simp
  | k + 1, 0 => by
      have h0 : 0 ∈ range (k + 1) := Finset.mem_range.mpr (Nat.succ_pos k)
      have hprod : ∏ t ∈ range (k + 1), (0 + t) = 0 := by
        refine Finset.prod_eq_zero h0 ?_
        simp
      rw [hprod]
      exact dvd_zero _
  | k + 1, u + 1 => by
      have hpeel_top :
          ∏ t ∈ range (k + 1), (u + 1 + t) =
            (∏ t ∈ range k, (u + 1 + t)) * (u + 1 + k) := Finset.prod_range_succ _ k
      have hpeel_bot :
          ∏ t ∈ range (k + 1), (u + t) =
            u * (∏ t ∈ range k, (u + 1 + t)) := by
        rw [Finset.prod_range_succ' _ k]
        simp only [add_zero, mul_comm]
        congr 1
        refine Finset.prod_congr rfl fun t _ => by ring
      have hid :
          ∏ t ∈ range (k + 1), (u + 1 + t) =
            (∏ t ∈ range (k + 1), (u + t)) +
              (k + 1) * (∏ t ∈ range k, (u + 1 + t)) := by
        rw [hpeel_top, hpeel_bot]
        ring
      rw [hid]
      refine dvd_add (factorial_dvd_ascProd (k + 1) u) ?_
      rw [Nat.factorial_succ]
      exact mul_dvd_mul_left (k + 1) (factorial_dvd_ascProd k (u + 1))

theorem int_dvd_prod_sub_prod {ι : Type*} [DecidableEq ι] (s : Finset ι)
    (a b : ι → ℤ) (M : ℤ) (h : ∀ t ∈ s, M ∣ a t - b t) :
    M ∣ (∏ t ∈ s, a t) - (∏ t ∈ s, b t) := by
  induction s using Finset.induction_on with
  | empty => simp
  | @insert x s1 hx ih =>
      rw [Finset.prod_insert hx, Finset.prod_insert hx]
      have hx_dvd : M ∣ a x - b x := h x (Finset.mem_insert_self x s1)
      have hs_dvd : M ∣ (∏ t ∈ s1, a t) - (∏ t ∈ s1, b t) :=
        ih (fun t ht => h t (Finset.mem_insert_of_mem ht))
      have hsplit :
          a x * (∏ t ∈ s1, a t) - b x * (∏ t ∈ s1, b t) =
            (a x - b x) * (∏ t ∈ s1, a t) +
              b x * ((∏ t ∈ s1, a t) - (∏ t ∈ s1, b t)) := by ring
      rw [hsplit]
      exact dvd_add (dvd_mul_of_dvd_left hx_dvd _) (dvd_mul_of_dvd_right hs_dvd _)

/-- Elementary Bézout congruence proof of BPZ Lemma 4.1: for every prime `p ∤ r`,
`p^{v_p(k!)} ∣ ∏_{t=0}^{k-1} (t*r + 1)`. -/
theorem prime_pow_dvd_prod_tr_add_one {r k p : ℕ} (hp : p.Prime) (hpr : ¬ p ∣ r) :
    p ^ (Nat.factorial k).factorization p ∣ ∏ t ∈ range k, (t * r + 1) := by
  let e := (Nat.factorial k).factorization p
  let M : ℕ := p ^ e
  have hM_pos : 0 < M := pow_pos hp.pos e
  have hM_int_pos : (0 : ℤ) < (M : ℤ) := Nat.cast_pos.mpr hM_pos
  have hcop : Nat.Coprime r M := (hp.coprime_iff_not_dvd.mpr hpr).symm.pow_right e
  let a : ℤ := Nat.gcdA r M
  let b : ℤ := Nat.gcdB r M
  have hbez : (1 : ℤ) = (r : ℤ) * a + (M : ℤ) * b := by
    have h := Nat.gcd_eq_gcd_ab r M
    rw [hcop.gcd_eq_one] at h
    simpa using h
  let u : ℕ := (a % (M : ℤ)).toNat
  have hu_eq : (u : ℤ) = a % (M : ℤ) :=
    Int.toNat_of_nonneg (Int.emod_nonneg a (ne_of_gt hM_int_pos))
  have hru : (M : ℤ) ∣ 1 - (r : ℤ) * (u : ℤ) := by
    refine ⟨b + (r : ℤ) * (a / (M : ℤ)), ?_⟩
    have hdiv : (M : ℤ) * (a / (M : ℤ)) + (u : ℤ) = a := by
      rw [hu_eq]
      exact Int.mul_ediv_add_emod a (M : ℤ)
    linear_combination hbez - (r : ℤ) * hdiv
  have hprod_cong :
      (M : ℤ) ∣
        (∏ t ∈ range k, ((t : ℤ) * (r : ℤ) + 1)) -
          (∏ t ∈ range k, ((r : ℤ) * ((u : ℤ) + (t : ℤ)))) := by
    refine int_dvd_prod_sub_prod (range k) _ _ (M : ℤ) fun t _ => ?_
    have hdiff : ((t : ℤ) * (r : ℤ) + 1) - (r : ℤ) * ((u : ℤ) + (t : ℤ)) =
        1 - (r : ℤ) * (u : ℤ) := by ring
    rw [hdiff]
    exact hru
  have hfac_dvd : M ∣ ∏ t ∈ range k, (u + t) :=
    dvd_trans (Nat.ordProj_dvd (Nat.factorial k) p) (factorial_dvd_ascProd k u)
  have hrhs_dvd : (M : ℤ) ∣ ∏ t ∈ range k, ((r : ℤ) * ((u : ℤ) + (t : ℤ))) := by
    rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_range]
    have hcast : (M : ℤ) ∣ (∏ t ∈ range k, ((u : ℤ) + (t : ℤ))) := by
      exact_mod_cast hfac_dvd
    exact dvd_mul_of_dvd_right hcast _
  have hlhs_int : (M : ℤ) ∣ ∏ t ∈ range k, ((t : ℤ) * (r : ℤ) + 1) := by
    have := dvd_add hprod_cong hrhs_dvd
    simpa using this
  exact_mod_cast hlhs_int

/-- `radFactorial r k = ∏_{p ∣ r} p^{v_p(k!)}`. -/
def radFactorial (r k : ℕ) : ℕ :=
  ∏ p ∈ r.primeFactors, p ^ (Nat.factorial k).factorization p

theorem radFactorial_pos (r k : ℕ) : 0 < radFactorial r k := by
  unfold radFactorial
  refine Finset.prod_pos fun p hp => ?_
  exact pow_pos (Nat.prime_of_mem_primeFactors hp).pos _

theorem dvd_of_forall_prime_factorization_dvd :
    ∀ {n A : ℕ}, 0 < n → (∀ p : ℕ, p.Prime → p ^ n.factorization p ∣ A) → n ∣ A := by
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro A hn hprime
      by_cases hn1 : n = 1
      · subst hn1; exact one_dvd A
      · have hn2 : 2 ≤ n := by omega
        let p := n.minFac
        have hp : p.Prime := Nat.minFac_prime (by omega)
        have hpn : p ∣ n := Nat.minFac_dvd n
        let e := n.factorization p
        have he_pos : 1 ≤ e := hp.factorization_pos_of_dvd (by omega) hpn
        have hpe_dvd : p ^ e ∣ n := Nat.ordProj_dvd n p
        let m := n / p ^ e
        have hpe_pos : 0 < p ^ e := pow_pos hp.pos e
        have hnm : p ^ e * m = n := Nat.mul_div_cancel' hpe_dvd
        have hm_pos : 0 < m := Nat.div_pos (Nat.le_of_dvd hn hpe_dvd) hpe_pos
        have hm_lt : m < n := by
          have hp2 : 2 ≤ p ^ e := by
            calc 2 ≤ p ^ 1 := by simpa using hp.two_le
              _ ≤ p ^ e := Nat.pow_le_pow_right hp.pos he_pos
          nlinarith
        have hfp : (p ^ e).factorization p = e := by
          simp [hp.factorization_pow]
        have hvm0 : m.factorization p = 0 := by
          have hmul := congr_arg (fun f => f p)
            (Nat.factorization_mul (ne_of_gt hpe_pos) (ne_of_gt hm_pos))
          rw [hnm, Finsupp.add_apply, hfp] at hmul
          change e = e + m.factorization p at hmul
          omega
        have hpm_not_dvd : ¬ p ∣ m := fun hpm => by
          have := hp.factorization_pos_of_dvd (ne_of_gt hm_pos) hpm
          omega
        have hcop_pm : Nat.Coprime (p ^ e) m :=
          (hp.coprime_iff_not_dvd.mpr hpm_not_dvd).pow_left e
        have hm_dvd_A : m ∣ A := by
          refine ih m hm_lt hm_pos fun q hq => ?_
          have hmul := congr_arg (fun f => f q)
            (Nat.factorization_mul (ne_of_gt hpe_pos) (ne_of_gt hm_pos))
          rw [hnm, Finsupp.add_apply] at hmul
          by_cases hqp : q = p
          · subst hqp
            simp [hvm0]
          · have hle : m.factorization q ≤ n.factorization q := by omega
            exact dvd_trans (Nat.pow_dvd_pow q hle) (hprime q hq)
        rw [← hnm]
        exact hcop_pm.mul_dvd_of_dvd_of_dvd (hprime p hp) hm_dvd_A

theorem factorial_dvd_radFactorial_mul_prod {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    Nat.factorial k ∣ radFactorial r k * ∏ t ∈ range k, (t * r + 1) := by
  refine dvd_of_forall_prime_factorization_dvd (Nat.factorial_pos k) fun p hp => ?_
  by_cases hpr : p ∣ r
  · have hmem : p ∈ r.primeFactors := Nat.mem_primeFactors.mpr ⟨hp, hpr, by omega⟩
    exact dvd_mul_of_dvd_left (Finset.dvd_prod_of_mem _ hmem) _
  · exact dvd_mul_of_dvd_right (prime_pow_dvd_prod_tr_add_one hp hpr) _

/-- **BPZ Lemma 4.1 (`negInvBinom_radFactorial_int`)**:
`(r^k * ∏_{p ∣ r} p^{v_p(k!)}) * (-1)^k binom(-1/r, k) ∈ ℤ`. -/
theorem negInvBinom_radFactorial_int {r : ℕ} (hr : 1 ≤ r) (k : ℕ) :
    ∃ z : ℤ, ((r ^ k * radFactorial r k : ℕ) : ℚ) * negInvBinom r k = z := by
  obtain ⟨q, hq⟩ := factorial_dvd_radFactorial_mul_prod hr k
  refine ⟨(q : ℤ), ?_⟩
  unfold negInvBinom
  have hr0 : (r : ℚ) ^ k ≠ 0 := pow_ne_zero k (Nat.cast_ne_zero.mpr (by omega))
  have hfac0 : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hqQ : ((radFactorial r k : ℚ) * ∏ t ∈ range k, ((t : ℚ) * (r : ℚ) + 1)) =
      (Nat.factorial k : ℚ) * (q : ℚ) := by
    exact_mod_cast hq
  push_cast
  rw [mul_div_assoc', mul_assoc ((r : ℚ) ^ k), hqQ]
  field_simp [hr0, hfac0]

theorem factorization_factorial_rec {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, (Nat.factorial k).factorization p =
      k / p + (Nat.factorial (k / p)).factorization p
  | 0 => by simp
  | k + 1 => by
      have hmul := congr_arg (fun f => f p)
        (Nat.factorization_mul (by omega : k + 1 ≠ 0) (Nat.factorial_ne_zero k))
      rw [Nat.factorial_succ, hmul, Finsupp.add_apply, factorization_factorial_rec hp k]
      by_cases hdvd : p ∣ k + 1
      · obtain ⟨m, hm⟩ := hdvd
        have hm_pos : 1 ≤ m := by
          rcases m with _ | m1
          · simp at hm
          · omega
        have hdiv1 : (k + 1) / p = m := by
          rw [hm, Nat.mul_div_right m hp.pos]
        have hk_eq : k = p * (m - 1) + (p - 1) := by
          have hp1 : 1 ≤ p := hp.pos
          zify [hm_pos, hp1] at hm ⊢
          linarith
        have hdiv0 : k / p = m - 1 := by
          rw [hk_eq, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt (Nat.sub_lt hp.pos Nat.zero_lt_one),
            add_zero]
        have hm_succ : m = (m - 1) + 1 := by omega
        have hpm := congr_arg (fun f => f p)
          (Nat.factorization_mul (ne_of_gt hp.pos) (by omega : m ≠ 0))
        have hmfac := congr_arg (fun f => f p)
          (Nat.factorization_mul (by omega : (m - 1) + 1 ≠ 0) (Nat.factorial_ne_zero (m - 1)))
        rw [hdiv1, hdiv0, hm, hpm, Finsupp.add_apply, hp.factorization_self]
        conv_rhs => rw [hm_succ, Nat.factorial_succ, hmfac, Finsupp.add_apply, ← hm_succ]
        omega
      · have hv0 : (k + 1).factorization p = 0 :=
          Nat.factorization_eq_zero_of_not_dvd hdvd
        have hdiv_eq : (k + 1) / p = k / p := by
          have hk1 : k + 1 = p * (k / p) + (k % p + 1) := by
            have := Nat.div_add_mod k p
            omega
          have hlt : k % p + 1 < p := by
            have hlt0 : k % p < p := Nat.mod_lt k hp.pos
            by_contra hge
            have heq : k % p + 1 = p := by omega
            have : p ∣ k + 1 := ⟨k / p + 1, by linarith⟩
            exact hdvd this
          rw [hk1, Nat.mul_add_div hp.pos, Nat.div_eq_of_lt hlt, add_zero]
        rw [hv0, hdiv_eq, zero_add]

theorem factorization_factorial_le {p : ℕ} (hp : p.Prime) :
    ∀ k : ℕ, (Nat.factorial k).factorization p ≤ k := by
  intro k
  induction k using Nat.strong_induction_on with
  | ind k ih =>
      rcases k with _ | k1
      · simp
      · rw [factorization_factorial_rec hp (k1 + 1)]
        have hlt : (k1 + 1) / p < k1 + 1 := Nat.div_lt_self (Nat.succ_pos k1) hp.one_lt
        have hih := ih ((k1 + 1) / p) hlt
        have hmul : 2 * ((k1 + 1) / p) ≤ p * ((k1 + 1) / p) :=
          Nat.mul_le_mul_right _ hp.two_le
        have hdiv : p * ((k1 + 1) / p) ≤ k1 + 1 := Nat.mul_div_le (k1 + 1) p
        omega

theorem radFactorial_dvd_pow {r : ℕ} (_hr : 1 ≤ r) (k : ℕ) :
    radFactorial r k ∣ r ^ k := by
  unfold radFactorial
  have h1 : (∏ p ∈ r.primeFactors, p ^ (Nat.factorial k).factorization p) ∣
      ∏ p ∈ r.primeFactors, p ^ k := by
    refine Finset.prod_dvd_prod_of_dvd _ _ fun p hp => ?_
    have hprime : p.Prime := Nat.prime_of_mem_primeFactors hp
    exact Nat.pow_dvd_pow p (factorization_factorial_le hprime k)
  have hpow_prod : ∏ p ∈ r.primeFactors, p ^ k = (∏ p ∈ r.primeFactors, p) ^ k :=
    Finset.prod_pow _ _ _
  rw [hpow_prod] at h1
  refine dvd_trans h1 (pow_dvd_pow_of_dvd ?_ k)
  exact Nat.prod_primeFactors_dvd r

theorem radFactorial_mul_dvd_add (r a b : ℕ) :
    radFactorial r a * radFactorial r b ∣ radFactorial r (a + b) := by
  unfold radFactorial
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_dvd_prod_of_dvd _ _ fun p _ => ?_
  rw [← pow_add]
  refine Nat.pow_dvd_pow p ?_
  have hchoose : Nat.factorial a * Nat.factorial b ∣ Nat.factorial (a + b) := by
    refine ⟨Nat.choose (a + b) a, ?_⟩
    have h := Nat.choose_mul_factorial_mul_factorial (Nat.le_add_right a b)
    rw [Nat.add_sub_cancel_left] at h
    linarith
  have hle := (Nat.factorization_le_iff_dvd
    (mul_ne_zero (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b))
    (Nat.factorial_ne_zero (a + b))).mpr hchoose p
  rw [Nat.factorization_mul (Nat.factorial_ne_zero a) (Nat.factorial_ne_zero b),
    Finsupp.add_apply] at hle
  exact hle

/-- Stars-and-bars weak-composition count of `ℓ` into `B` parts. -/
def starsBars : ℕ → ℕ → ℕ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | B + 1, ℓ => ∑ s ∈ range (ℓ + 1), starsBars B (ℓ - s)

theorem starsBars_succ_succ (B ℓ : ℕ) :
    starsBars (B + 1) (ℓ + 1) = starsBars B (ℓ + 1) + starsBars (B + 1) ℓ := by
  dsimp [starsBars]
  rw [Finset.sum_range_succ' _ (ℓ + 1)]
  simp only [Nat.sub_zero, Nat.succ_sub_succ, add_comm]

theorem starsBars_le_two_pow : ∀ B ℓ : ℕ, starsBars B ℓ ≤ 2 ^ (ℓ + B)
  | 0, 0 => by simp [starsBars]
  | 0, _ + 1 => by simp [starsBars]
  | B + 1, 0 => by
      dsimp [starsBars]
      simp only [sum_singleton, Nat.zero_sub]
      calc starsBars B 0 ≤ 2 ^ (0 + B) := starsBars_le_two_pow B 0
        _ ≤ 2 ^ (0 + (B + 1)) := Nat.pow_le_pow_right (by decide) (by omega)
  | B + 1, ℓ + 1 => by
      rw [starsBars_succ_succ]
      have h1 := starsBars_le_two_pow B (ℓ + 1)
      have h2 := starsBars_le_two_pow (B + 1) ℓ
      have he1 : ℓ + 1 + B = ℓ + B + 1 := by omega
      have he2 : ℓ + (B + 1) = ℓ + B + 1 := by omega
      have he3 : ℓ + 1 + (B + 1) = (ℓ + B + 1) + 1 := by omega
      rw [he1] at h1
      rw [he2] at h2
      rw [he3, pow_succ]
      omega

/-- Power series `(1 - j X)^{-1/r} = ∑_{n ≥ 0} negInvBinom r n * j^n * X^n`. -/
def factorSeries (r j : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => negInvBinom r n * (j : ℚ) ^ n

/-- Formal power series `ω(X) = ∏_{j=1}^B (1 - j X)^{-1/r}` (`B = β - 1`). -/
noncomputable def omegaSeries (r : ℕ) : ℕ → PowerSeries ℚ
  | 0 => 1
  | B + 1 => omegaSeries r B * factorSeries r (B + 1)

/-- `ℓ`-th Taylor coefficient `b_ℓ` of `ω(X) = ∏_{j=1}^B (1 - j X)^{-1/r}`. -/
noncomputable def taylorCoeff (r B ℓ : ℕ) : ℚ :=
  PowerSeries.coeff ℓ (omegaSeries r B)

theorem taylorCoeff_zero_B (r : ℕ) : ∀ ℓ : ℕ, taylorCoeff r 0 ℓ = if ℓ = 0 then 1 else 0
  | 0 => by simp [taylorCoeff, omegaSeries]
  | _ + 1 => by simp [taylorCoeff, omegaSeries]

theorem taylorCoeff_succ_B (r B ℓ : ℕ) :
    taylorCoeff r (B + 1) ℓ =
      ∑ s ∈ range (ℓ + 1),
        taylorCoeff r B (ℓ - s) * (negInvBinom r s * ((B + 1 : ℕ) : ℚ) ^ s) := by
  unfold taylorCoeff
  rw [omegaSeries, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  rw [← Finset.sum_flip]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsle : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  simp [factorSeries, Nat.sub_sub_self hsle]

theorem taylorCoeff_nonneg {r : ℕ} (hr : 1 ≤ r) : ∀ B ℓ : ℕ, 0 ≤ taylorCoeff r B ℓ
  | 0, ℓ => by
      rw [taylorCoeff_zero_B]
      split_ifs <;> norm_num
  | B + 1, ℓ => by
      rw [taylorCoeff_succ_B]
      refine Finset.sum_nonneg fun s _ => ?_
      refine mul_nonneg (taylorCoeff_nonneg hr B (ℓ - s)) ?_
      exact mul_nonneg (negInvBinom_nonneg hr s) (by positivity)

theorem taylorCoeff_le_pow_mul_starsBars {r : ℕ} (hr : 1 ≤ r) :
    ∀ (B M ℓ : ℕ), B ≤ M → taylorCoeff r B ℓ ≤ (M : ℚ) ^ ℓ * (starsBars B ℓ : ℚ)
  | 0, _, 0, _ => by simp [taylorCoeff_zero_B, starsBars]
  | 0, _, _ + 1, _ => by simp [taylorCoeff_zero_B, starsBars]
  | B + 1, M, ℓ, hBM => by
      rw [taylorCoeff_succ_B]
      calc ∑ s ∈ range (ℓ + 1),
            taylorCoeff r B (ℓ - s) * (negInvBinom r s * ((B + 1 : ℕ) : ℚ) ^ s)
          ≤ ∑ s ∈ range (ℓ + 1),
              ((M : ℚ) ^ (ℓ - s) * (starsBars B (ℓ - s) : ℚ)) * ((M : ℚ) ^ s) := by
            refine Finset.sum_le_sum fun s _ => ?_
            have h1 := taylorCoeff_le_pow_mul_starsBars hr B M (ℓ - s) (by omega)
            have h2 : negInvBinom r s * ((B + 1 : ℕ) : ℚ) ^ s ≤ (M : ℚ) ^ s := by
              calc negInvBinom r s * ((B + 1 : ℕ) : ℚ) ^ s
                  ≤ 1 * (M : ℚ) ^ s := by
                    refine mul_le_mul (negInvBinom_le_one hr s) ?_ (by positivity) zero_le_one
                    exact pow_le_pow_left₀ (by positivity) (by exact_mod_cast hBM) s
                _ = (M : ℚ) ^ s := one_mul _
            exact mul_le_mul h1 h2 (mul_nonneg (negInvBinom_nonneg hr s) (by positivity))
              (by positivity)
        _ = ∑ s ∈ range (ℓ + 1), (M : ℚ) ^ ℓ * (starsBars B (ℓ - s) : ℚ) := by
            refine Finset.sum_congr rfl fun s hs => ?_
            have hsle : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
            calc ((M : ℚ) ^ (ℓ - s) * (starsBars B (ℓ - s) : ℚ)) * (M : ℚ) ^ s
                = ((M : ℚ) ^ (ℓ - s) * (M : ℚ) ^ s) * (starsBars B (ℓ - s) : ℚ) := by ring
              _ = (M : ℚ) ^ ℓ * (starsBars B (ℓ - s) : ℚ) := by
                  rw [← pow_add, Nat.sub_add_cancel hsle]
        _ = (M : ℚ) ^ ℓ * (starsBars (B + 1) ℓ : ℚ) := by
            dsimp [starsBars]
            push_cast
            rw [Finset.mul_sum]

/-- **Lemma 3.1 (`lem:taylor`) — Positivity and upper bound**:
`0 ≤ b_ℓ ≤ 2^β * (2β)^ℓ` for `ω(X) = ∏_{j=1}^{β-1} (1 - j X)^{-1/r}`. -/
theorem lemma31_taylor_upper_bound {r β : ℕ} (hr : 1 ≤ r) (_hβ : 2 ≤ β) (ℓ : ℕ) :
    0 ≤ taylorCoeff r (β - 1) ℓ ∧
      taylorCoeff r (β - 1) ℓ ≤ (2 : ℚ) ^ β * (2 * (β : ℚ)) ^ ℓ := by
  refine ⟨taylorCoeff_nonneg hr (β - 1) ℓ, ?_⟩
  calc taylorCoeff r (β - 1) ℓ
      ≤ (β : ℚ) ^ ℓ * (starsBars (β - 1) ℓ : ℚ) :=
        taylorCoeff_le_pow_mul_starsBars hr (β - 1) β ℓ (by omega)
    _ ≤ (β : ℚ) ^ ℓ * ((2 ^ (ℓ + (β - 1)) : ℕ) : ℚ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast starsBars_le_two_pow (β - 1) ℓ
    _ ≤ (β : ℚ) ^ ℓ * ((2 ^ (ℓ + β) : ℕ) : ℚ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : ℓ + (β - 1) ≤ ℓ + β)
    _ = (2 : ℚ) ^ β * (2 * (β : ℚ)) ^ ℓ := by
        push_cast
        rw [pow_add, mul_pow]
        ring

@[simp]
theorem radFactorial_zero (r : ℕ) : radFactorial r 0 = 1 := by
  unfold radFactorial
  refine Finset.prod_eq_one fun p _ => ?_
  simp

theorem taylorCoeff_radFactorial_int {r : ℕ} (hr : 1 ≤ r) :
    ∀ B ℓ : ℕ, ∃ z : ℤ, ((r ^ ℓ * radFactorial r ℓ : ℕ) : ℚ) * taylorCoeff r B ℓ = z
  | 0, ℓ => by
      rw [taylorCoeff_zero_B]
      split_ifs with h0
      · subst h0; exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
  | B + 1, ℓ => by
      rw [taylorCoeff_succ_B, Finset.mul_sum]
      have hterm : ∀ s ∈ range (ℓ + 1),
          ∃ z : ℤ,
            ((r ^ ℓ * radFactorial r ℓ : ℕ) : ℚ) *
              (taylorCoeff r B (ℓ - s) * (negInvBinom r s * ((B + 1 : ℕ) : ℚ) ^ s)) = z := by
        intro s hs
        have hsle : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        obtain ⟨z1, hz1⟩ := taylorCoeff_radFactorial_int hr B (ℓ - s)
        obtain ⟨z2, hz2⟩ := negInvBinom_radFactorial_int hr s
        have hdvd : radFactorial r (ℓ - s) * radFactorial r s ∣ radFactorial r ℓ := by
          have h := radFactorial_mul_dvd_add r (ℓ - s) s
          rwa [Nat.sub_add_cancel hsle] at h
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨z1 * z2 * (q : ℤ) * ((B + 1 : ℕ) : ℤ) ^ s, ?_⟩
        have hr_pow : r ^ ℓ = r ^ (ℓ - s) * r ^ s := by
          rw [← pow_add, Nat.sub_add_cancel hsle]
        have hcast_lhs :
            ((r ^ ℓ * radFactorial r ℓ : ℕ) : ℚ) =
              ((r ^ (ℓ - s) * radFactorial r (ℓ - s) : ℕ) : ℚ) *
                ((r ^ s * radFactorial r s : ℕ) : ℚ) * (q : ℚ) := by
          rw [hr_pow, hq]
          push_cast
          ring
        rw [hcast_lhs]
        calc (((r ^ (ℓ - s) * radFactorial r (ℓ - s) : ℕ) : ℚ) *
                ((r ^ s * radFactorial r s : ℕ) : ℚ) * (q : ℚ)) *
              (taylorCoeff r B (ℓ - s) * (negInvBinom r s * ((B + 1 : ℕ) : ℚ) ^ s))
            = (((r ^ (ℓ - s) * radFactorial r (ℓ - s) : ℕ) : ℚ) * taylorCoeff r B (ℓ - s)) *
                (((r ^ s * radFactorial r s : ℕ) : ℚ) * negInvBinom r s) *
                (q : ℚ) * ((B + 1 : ℕ) : ℚ) ^ s := by ring
          _ = (z1 : ℚ) * (z2 : ℚ) * (q : ℚ) * ((B + 1 : ℕ) : ℚ) ^ s := by rw [hz1, hz2]
          _ = ((z1 * z2 * (q : ℤ) * ((B + 1 : ℕ) : ℤ) ^ s : ℤ) : ℚ) := by push_cast; ring
      choose zf hzf using hterm
      refine ⟨∑ s ∈ range (ℓ + 1), if hs : s ∈ range (ℓ + 1) then zf s hs else 0, ?_⟩
      rw [Int.cast_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [hs, ↓reduceDIte]
      exact hzf s hs

/-- **Lemma 3.1 (`lem:taylor`) — Denominator bound**:
`r^(2ℓ) * b_ℓ ∈ ℤ` for all `B, ℓ ≥ 0`. -/
theorem lemma31_taylor_denom_r_two_ell {r : ℕ} (hr : 1 ≤ r) (B ℓ : ℕ) :
    ∃ z : ℤ, ((r ^ (2 * ℓ) : ℕ) : ℚ) * taylorCoeff r B ℓ = z := by
  obtain ⟨z0, hz0⟩ := taylorCoeff_radFactorial_int hr B ℓ
  obtain ⟨q, hq⟩ := radFactorial_dvd_pow hr ℓ
  refine ⟨(q : ℤ) * z0, ?_⟩
  have hpow : ((r ^ (2 * ℓ) : ℕ) : ℚ) = (q : ℚ) * ((r ^ ℓ * radFactorial r ℓ : ℕ) : ℚ) := by
    have : r ^ (2 * ℓ) = q * (r ^ ℓ * radFactorial r ℓ) := by
      calc r ^ (2 * ℓ) = r ^ ℓ * r ^ ℓ := by rw [two_mul, pow_add]
        _ = r ^ ℓ * (radFactorial r ℓ * q) := by rw [hq]
        _ = q * (r ^ ℓ * radFactorial r ℓ) := by ring
    exact_mod_cast this
  rw [hpow, mul_assoc, hz0]
  push_cast
  ring

/-- **Lemma 3.2 (`lem:initial-pade`) — Integrality of `P₀`**:
Rescaling `p_{i,k} = r^(2D) * p̃_{i,k}` makes every coefficient `p_{0,v}` (`0 ≤ v ≤ D`) an integer. -/
theorem lemma32_P0_coeff_integral {r m D : ℕ} (hr : 1 ≤ r)
    (B : Fin m → ℕ) (pTilde : Fin m → Fin (D + 1) → ℤ)
    (v : Fin (D + 1)) :
    ∃ z : ℤ,
      (- ∑ i : Fin m, ∑ k : Fin (D + 1),
          if (k : ℕ) ≤ (v : ℕ) then
            (((r ^ (2 * D) : ℕ) : ℚ) * (pTilde i k : ℚ)) *
              taylorCoeff r (B i) ((v : ℕ) - (k : ℕ))
          else 0) = z := by
  have hterm : ∀ (i : Fin m) (k : Fin (D + 1)),
      ∃ z : ℤ,
        (if (k : ℕ) ≤ (v : ℕ) then
          (((r ^ (2 * D) : ℕ) : ℚ) * (pTilde i k : ℚ)) *
            taylorCoeff r (B i) ((v : ℕ) - (k : ℕ))
        else 0) = z := by
    intro i k
    by_cases hkv : (k : ℕ) ≤ (v : ℕ)
    · simp only [hkv, ↓reduceIte]
      obtain ⟨zb, hzb⟩ := lemma31_taylor_denom_r_two_ell hr (B i) ((v : ℕ) - (k : ℕ))
      have hle : 2 * ((v : ℕ) - (k : ℕ)) ≤ 2 * D := by
        have := v.isLt
        omega
      refine ⟨((r ^ (2 * D - 2 * ((v : ℕ) - (k : ℕ))) : ℕ) : ℤ) * pTilde i k * zb, ?_⟩
      have hpow :
          ((r ^ (2 * D) : ℕ) : ℚ) =
            ((r ^ (2 * D - 2 * ((v : ℕ) - (k : ℕ))) : ℕ) : ℚ) *
              ((r ^ (2 * ((v : ℕ) - (k : ℕ))) : ℕ) : ℚ) := by
        have : r ^ (2 * D) =
            r ^ (2 * D - 2 * ((v : ℕ) - (k : ℕ))) * r ^ (2 * ((v : ℕ) - (k : ℕ))) := by
          rw [← pow_add, Nat.sub_add_cancel hle]
        exact_mod_cast this
      rw [hpow]
      calc (((r ^ (2 * D - 2 * ((v : ℕ) - (k : ℕ))) : ℕ) : ℚ) *
              ((r ^ (2 * ((v : ℕ) - (k : ℕ))) : ℕ) : ℚ) * (pTilde i k : ℚ)) *
            taylorCoeff r (B i) ((v : ℕ) - (k : ℕ))
          = ((r ^ (2 * D - 2 * ((v : ℕ) - (k : ℕ))) : ℕ) : ℚ) * (pTilde i k : ℚ) *
              (((r ^ (2 * ((v : ℕ) - (k : ℕ))) : ℕ) : ℚ) *
                taylorCoeff r (B i) ((v : ℕ) - (k : ℕ))) := by ring
        _ = ((r ^ (2 * D - 2 * ((v : ℕ) - (k : ℕ))) : ℕ) : ℚ) * (pTilde i k : ℚ) * (zb : ℚ) := by
            rw [hzb]
        _ = ((((r ^ (2 * D - 2 * ((v : ℕ) - (k : ℕ))) : ℕ) : ℤ) * pTilde i k * zb : ℤ) : ℚ) := by
            push_cast; ring
    · simp only [hkv, ↓reduceIte]
      exact ⟨0, by simp⟩
  choose zf hzf using hterm
  refine ⟨- ∑ i : Fin m, ∑ k : Fin (D + 1), zf i k, ?_⟩
  rw [Int.cast_neg, Int.cast_sum]
  congr 1
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [Int.cast_sum]
  refine Finset.sum_congr rfl fun k _ => hzf i k

/-- **Lemma 3.2 (`lem:initial-pade`) — Exact absorption threshold `D₀ = 13` for `m = 4, ε₀ = 2`**:
`32 * (D + 1)^2 ≤ 2^D` fails at `D = 12` and holds for every `D ≥ 13`. -/
theorem lemma32_absorption_threshold_m4 :
    ¬ (32 * (12 + 1) ^ 2 ≤ 2 ^ 12) ∧ ∀ D : ℕ, 13 ≤ D → 32 * (D + 1) ^ 2 ≤ 2 ^ D := by
  refine ⟨by decide, ?_⟩
  intro D hD
  obtain ⟨t, rfl⟩ := Nat.exists_eq_add_of_le hD
  clear hD
  induction t with
  | zero => decide
  | succ t ih =>
      have hstep : 32 * (13 + (t + 1) + 1) ^ 2 ≤ 2 * (32 * (13 + t + 1) ^ 2) := by
        have hid : 32 * (13 + (t + 1) + 1) ^ 2 + 32 * (t ^ 2 + 26 * t + 167) =
            2 * (32 * (13 + t + 1) ^ 2) := by ring
        omega
      calc 32 * (13 + (t + 1) + 1) ^ 2
          ≤ 2 * (32 * (13 + t + 1) ^ 2) := hstep
        _ ≤ 2 * 2 ^ (13 + t) := Nat.mul_le_mul_left 2 ih
        _ = 2 ^ (13 + (t + 1)) := by
            have : 13 + (t + 1) = (13 + t) + 1 := by omega
            rw [this, pow_succ']

end PadeLean
