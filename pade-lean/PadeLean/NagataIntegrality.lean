import PadeLean.DetNonzero
import Mathlib.Tactic

namespace PadeLean

open Finset Polynomial

/-!
# Section 3: Nagata Integrality, Denominators, and Evaluation Bounds (Lemma 5.1 & Prop 2.4)

Self-contained machine-checked proofs of all components of Lemma 5.1 (`lem:rank-angle`)
and Proposition 2.4(2)–(4):
1. Binomial product rule `padeAngle T (TA₁ + TA₂) 1 k` and single-factor closed form
   `padeScaledAngle (polyT r M) (singleTA j M) 1 s`;
2. Sharp Nagata integrality `(radFactorial r k) • P_i^{⟨k⟩} ∈ ℤ[X]` and `(r^k) • P_i^{⟨k⟩} ∈ ℤ[X]`,
   together with `deg P_i^{⟨k⟩} ≤ D + k * M`;
3. Denominator clearance at `1 / n₀` (`r^k n₀^{D + k M} P_i^{⟨k⟩}(1/n₀) ∈ ℤ`) and common
   denominator `Z = r^{a+m} n₀^{D + (a+m) M}`;
4. Explicit evaluation bound `|P_i^{⟨k⟩}(1/n₀)| ≤ (4 r 𝒩)^{k+1} 2^M B₀` (Lemma 5.1(4));
5. Power-series remainder operator identity `R^{⟨k⟩} = (T^k / k!) D^k R` and geometric tail bound.
-/

theorem padeScaledAngle_zero_TA_one (T : Polynomial ℤ) :
    ∀ k : ℕ, padeScaledAngle T 0 1 k = if k = 0 then 1 else 0
  | 0 => rfl
  | k + 1 => by
      cases k with
      | zero => simp [padeScaledAngle]
      | succ m =>
          have ih := padeScaledAngle_zero_TA_one T (m + 1)
          simp only [Nat.succ_ne_zero, ↓reduceIte] at ih
          rw [padeScaledAngle, ih]
          simp

theorem padeAngle_zero_TA_one (T : Polynomial ℤ) (k : ℕ) :
    padeAngle T 0 1 k = if k = 0 then 1 else 0 := by
  unfold padeAngle
  rw [padeScaledAngle_zero_TA_one]
  split_ifs with hk
  · subst hk; simp
  · simp

/-- Binomial convolution identity for `padeScaledAngle T (TA₁ + TA₂) 1 k` in `ℤ[X]`. -/
theorem padeScaledAngle_add_TA (T TA₁ TA₂ : Polynomial ℤ) :
    ∀ k : ℕ,
      padeScaledAngle T (TA₁ + TA₂) 1 k =
        ∑ s ∈ range (k + 1),
          (Nat.choose k s : ℤ) •
            (padeScaledAngle T TA₁ 1 (k - s) * padeScaledAngle T TA₂ 1 s)
  | 0 => by simp [padeScaledAngle]
  | k + 1 => by
      rw [padeScaledAngle, padeScaledAngle_add_TA T TA₁ TA₂ k]
      rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hsplit :
          ∑ s ∈ range (k + 1),
              (T * derivative ((Nat.choose k s : ℤ) •
                  (padeScaledAngle T TA₁ 1 (k - s) * padeScaledAngle T TA₂ 1 s)) +
                (TA₁ + TA₂ - (k : ℤ) • derivative T) *
                  ((Nat.choose k s : ℤ) •
                    (padeScaledAngle T TA₁ 1 (k - s) * padeScaledAngle T TA₂ 1 s))) =
            ∑ s ∈ range (k + 1),
              (Nat.choose k s : ℤ) •
                (padeScaledAngle T TA₁ 1 (k - s + 1) * padeScaledAngle T TA₂ 1 s) +
            ∑ s ∈ range (k + 1),
              (Nat.choose k s : ℤ) •
                (padeScaledAngle T TA₁ 1 (k - s) * padeScaledAngle T TA₂ 1 (s + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsle : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hk_split : (k : ℤ) = ((k - s : ℕ) : ℤ) + (s : ℤ) := by omega
        rw [map_zsmul, derivative_mul]
        dsimp [padeScaledAngle]
        rw [hk_split]
        simp only [zsmul_eq_mul, Int.cast_add]
        ring
      rw [hsplit]
      have h1 :
          ∑ s ∈ range (k + 1),
              (Nat.choose k s : ℤ) •
                (padeScaledAngle T TA₁ 1 (k - s + 1) * padeScaledAngle T TA₂ 1 s) =
            ∑ s ∈ range (k + 2),
              (Nat.choose k s : ℤ) •
                (padeScaledAngle T TA₁ 1 (k + 1 - s) * padeScaledAngle T TA₂ 1 s) := by
        rw [Finset.sum_range_succ _ (k + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
        simp only [Nat.cast_zero, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun s hs => ?_
        have hsle : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        have hsub : k - s + 1 = k + 1 - s := by omega
        rw [hsub]
      have h2 :
          ∑ s ∈ range (k + 1),
              (Nat.choose k s : ℤ) •
                (padeScaledAngle T TA₁ 1 (k - s) * padeScaledAngle T TA₂ 1 (s + 1)) =
            ∑ s ∈ range (k + 2),
              (if s = 0 then (0 : ℤ) else (Nat.choose k (s - 1) : ℤ)) •
                (padeScaledAngle T TA₁ 1 (k + 1 - s) * padeScaledAngle T TA₂ 1 s) := by
        rw [Finset.sum_range_succ' _ (k + 1)]
        simp only [↓reduceIte, zero_smul, add_zero, Nat.succ_ne_zero, Nat.succ_sub_succ_eq_sub,
          Nat.sub_zero]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun s _ => ?_
      cases s with
      | zero => simp
      | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_smul,
            Nat.choose_succ_succ]
          push_cast
          rw [add_comm (Nat.choose k m : ℤ)]

/-- Multiplicative convolution rule for `padeAngle T (TA₁ + TA₂) 1 k` in `ℚ[X]`. -/
theorem padeAngle_add_TA (T TA₁ TA₂ : Polynomial ℤ) (k : ℕ) :
    padeAngle T (TA₁ + TA₂) 1 k =
      ∑ s ∈ range (k + 1), padeAngle T TA₁ 1 (k - s) * padeAngle T TA₂ 1 s := by
  unfold padeAngle
  rw [padeScaledAngle_add_TA, Polynomial.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s hs => ?_
  have hsle : s ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
  have hchoose_fac :
      (Nat.choose k s : ℚ) * ((Nat.factorial (k - s) : ℚ) * (Nat.factorial s : ℚ)) =
        (Nat.factorial k : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hsle
    have hQ : ((Nat.choose k s * (k - s).factorial * s.factorial : ℕ) : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast (by simpa [mul_assoc, mul_comm, mul_left_comm] using hnat)
    push_cast at hQ
    linarith
  have hk0 : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hks0 : (Nat.factorial (k - s) : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero _)
  have hs0 : (Nat.factorial s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  have hscalar :
      ((1 : ℚ) / (Nat.factorial k : ℚ)) * (Nat.choose k s : ℚ) =
        ((1 : ℚ) / (Nat.factorial (k - s) : ℚ)) * ((1 : ℚ) / (Nat.factorial s : ℚ)) := by
    field_simp [hk0, hks0, hs0]
    linarith
  simp only [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C,
    apply_intCastRingHom, Int.cast_natCast]
  rw [← mul_assoc, ← C_mul, hscalar, C_mul]
  ring

/-- Exact closed-form formula for a single logarithmic-derivative term `singleTA j M`. -/
theorem padeScaledAngle_singleTA {r j M : ℕ} (hj1 : 1 ≤ j) (hjM : j ≤ M) :
    ∀ s : ℕ,
      padeScaledAngle (polyT r M) (singleTA j M) 1 s =
        C ((∏ t ∈ range s, ((t * r + 1 : ℕ) : ℤ)) * (j : ℤ) ^ s) *
          (denomProd 1 j * denomProd (j + 1) (M + 1)) ^ s
  | 0 => by simp [padeScaledAngle]
  | s + 1 => by
      rw [padeScaledAngle, padeScaledAngle_singleTA hj1 hjM s]
      set Q : Polynomial ℤ := denomProd 1 j * denomProd (j + 1) (M + 1)
      set cs : ℤ := (∏ t ∈ range s, ((t * r + 1 : ℕ) : ℤ)) * (j : ℤ) ^ s
      have hT_eq : polyT r M = C (r : ℤ) * (1 - C (j : ℤ) * X) * Q := by
        unfold polyT
        rw [← denomFactor_mul_compl hj1 hjM]
        dsimp [denomFactor, Q]
        ring
      have hT_deriv :
          derivative (polyT r M) =
            C (-(r : ℤ) * (j : ℤ)) * Q + C (r : ℤ) * (1 - C (j : ℤ) * X) * derivative Q := by
        rw [hT_eq, derivative_mul, derivative_mul, map_sub, derivative_one,
          derivative_mul, derivative_X]
        simp only [derivative_C, zero_mul, zero_add, mul_one, zero_sub, C_mul, C_neg]
        ring
      have hS_eq : singleTA j M = C (j : ℤ) * Q := rfl
      have hcs_succ :
          (∏ t ∈ range (s + 1), ((t * r + 1 : ℕ) : ℤ)) * (j : ℤ) ^ (s + 1) =
            cs * (((s * r + 1 : ℕ) : ℤ) * (j : ℤ)) := by
        rw [Finset.prod_range_succ, pow_succ]
        dsimp [cs]
        ring
      rw [hcs_succ]
      cases s with
      | zero =>
          rw [hT_deriv, hT_eq, hS_eq]
          simp
          ring
      | succ m =>
          have hQ_deriv :
              derivative (C cs * Q ^ (m + 1)) =
                C cs * C ((m + 1 : ℕ) : ℤ) * Q ^ m * derivative Q := by
            rw [derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow]
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, C_add, C_1, map_natCast]
            ring
          rw [hQ_deriv, hT_deriv, hT_eq, hS_eq]
          simp only [zsmul_eq_mul, Nat.cast_add, Nat.cast_mul, Nat.cast_one,
            Int.cast_add, Int.cast_natCast, Int.cast_one,
            C_add, C_mul, C_neg, C_1, map_natCast, pow_succ]
          ring

theorem padeAngle_singleTA {r j M : ℕ} (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hjM : j ≤ M) (s : ℕ) :
    padeAngle (polyT r M) (singleTA j M) 1 s =
      ((r : ℚ) ^ s * negInvBinom r s * (j : ℚ) ^ s) •
        (((denomProd 1 j * denomProd (j + 1) (M + 1)).map (Int.castRingHom ℚ)) ^ s) := by
  unfold padeAngle negInvBinom
  rw [padeScaledAngle_singleTA hj1 hjM s]
  have hr0 : (r : ℚ) ^ s ≠ 0 := pow_ne_zero s (Nat.cast_ne_zero.mpr (by omega))
  have hfac0 : (Nat.factorial s : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero s)
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, apply_intCastRingHom,
    Polynomial.smul_eq_C_mul]
  rw [← mul_assoc, ← C_mul]
  congr 1
  rw [C_inj]
  push_cast
  set prodQ : ℚ := ∏ x ∈ range s, ((x : ℚ) * (r : ℚ) + 1)
  field_simp [hr0, hfac0]

theorem padeAngle_singleTA_radFactorial_int {r j M : ℕ} (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hjM : j ≤ M)
    (s : ℕ) :
    ∃ G : Polynomial ℤ,
      ((radFactorial r s : ℕ) : ℚ) • padeAngle (polyT r M) (singleTA j M) 1 s =
        G.map (Int.castRingHom ℚ) := by
  obtain ⟨z, hz⟩ := negInvBinom_radFactorial_int hr s
  refine ⟨C (z * (j : ℤ) ^ s) * (denomProd 1 j * denomProd (j + 1) (M + 1)) ^ s, ?_⟩
  rw [padeAngle_singleTA hr hj1 hjM s, smul_smul]
  have hscalar :
      ((radFactorial r s : ℕ) : ℚ) * ((r : ℚ) ^ s * negInvBinom r s * (j : ℚ) ^ s) =
        ((z * (j : ℤ) ^ s : ℤ) : ℚ) := by
    calc ((radFactorial r s : ℕ) : ℚ) * ((r : ℚ) ^ s * negInvBinom r s * (j : ℚ) ^ s)
        = (((r ^ s * radFactorial r s : ℕ) : ℚ) * negInvBinom r s) * (j : ℚ) ^ s := by
          push_cast
          ring
      _ = (z : ℚ) * (j : ℚ) ^ s := by rw [hz]
      _ = ((z * (j : ℤ) ^ s : ℤ) : ℚ) := by push_cast; ring
  rw [hscalar]
  simp [Polynomial.map_mul, Polynomial.map_pow, Polynomial.smul_eq_C_mul]

/-- Factor-by-factor `B`-induction: `(radFactorial r ℓ) • padeAngle (polyT r M) (polyTA B M) 1 ℓ ∈ ℤ[X]`. -/
theorem padeAngle_one_radFactorial_int {r M : ℕ} (hr : 1 ≤ r) :
    ∀ {B : ℕ}, B ≤ M → ∀ ℓ : ℕ,
      ∃ G : Polynomial ℤ,
        ((radFactorial r ℓ : ℕ) : ℚ) • padeAngle (polyT r M) (polyTA B M) 1 ℓ =
          G.map (Int.castRingHom ℚ)
  | 0, _, ℓ => by
      rw [polyTA_zero, padeAngle_zero_TA_one]
      split_ifs with h0
      · subst h0; exact ⟨1, by simp⟩
      · exact ⟨0, by simp⟩
  | B + 1, hBM, ℓ => by
      rw [polyTA_succ, padeAngle_add_TA, Finset.smul_sum]
      have hterm : ∀ s ∈ range (ℓ + 1),
          ∃ G : Polynomial ℤ,
            ((radFactorial r ℓ : ℕ) : ℚ) •
              (padeAngle (polyT r M) (polyTA B M) 1 (ℓ - s) *
                padeAngle (polyT r M) (singleTA (B + 1) M) 1 s) =
              G.map (Int.castRingHom ℚ) := by
        intro s hs
        have hsle : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
        obtain ⟨G1, hG1⟩ := padeAngle_one_radFactorial_int hr (by omega : B ≤ M) (ℓ - s)
        obtain ⟨G2, hG2⟩ := padeAngle_singleTA_radFactorial_int hr (by omega : 1 ≤ B + 1) hBM s
        have hdvd : radFactorial r (ℓ - s) * radFactorial r s ∣ radFactorial r ℓ := by
          have h := radFactorial_mul_dvd_add r (ℓ - s) s
          rwa [Nat.sub_add_cancel hsle] at h
        obtain ⟨q, hq⟩ := hdvd
        refine ⟨C (q : ℤ) * G1 * G2, ?_⟩
        have hfac_cast :
            ((radFactorial r ℓ : ℕ) : ℚ) =
              (q : ℚ) * ((radFactorial r (ℓ - s) : ℕ) : ℚ) * ((radFactorial r s : ℕ) : ℚ) := by
          rw [hq]
          push_cast
          ring
        rw [hfac_cast]
        calc ((q : ℚ) * ((radFactorial r (ℓ - s) : ℕ) : ℚ) * ((radFactorial r s : ℕ) : ℚ)) •
              (padeAngle (polyT r M) (polyTA B M) 1 (ℓ - s) *
                padeAngle (polyT r M) (singleTA (B + 1) M) 1 s)
            = (q : ℚ) •
                ((((radFactorial r (ℓ - s) : ℕ) : ℚ) •
                    padeAngle (polyT r M) (polyTA B M) 1 (ℓ - s)) *
                  (((radFactorial r s : ℕ) : ℚ) •
                    padeAngle (polyT r M) (singleTA (B + 1) M) 1 s)) := by
              simp only [Polynomial.smul_eq_C_mul, C_mul]
              ring
          _ = (q : ℚ) • (G1.map (Int.castRingHom ℚ) * G2.map (Int.castRingHom ℚ)) := by
              rw [hG1, hG2]
          _ = (C (q : ℤ) * G1 * G2).map (Int.castRingHom ℚ) := by
              simp [Polynomial.map_mul, Polynomial.smul_eq_C_mul, mul_assoc]
      choose Gf hGf using hterm
      refine ⟨∑ s ∈ range (ℓ + 1), if hs : s ∈ range (ℓ + 1) then Gf s hs else 0, ?_⟩
      rw [Polynomial.map_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      simp only [hs, ↓reduceDIte]
      exact hGf s hs

/-- General-`P` Leibniz decomposition for `padeScaledAngle T TA P k` in `ℤ[X]`. -/
theorem padeScaledAngle_leibniz (T TA P : Polynomial ℤ) :
    ∀ k : ℕ,
      padeScaledAngle T TA P k =
        ∑ ℓ ∈ range (k + 1),
          (Nat.choose k ℓ : ℤ) •
            ((T ^ (k - ℓ) * iterDeriv (k - ℓ) P) * padeScaledAngle T TA 1 ℓ)
  | 0 => by simp [padeScaledAngle, iterDeriv]
  | k + 1 => by
      rw [padeScaledAngle, padeScaledAngle_leibniz T TA P k]
      rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hH_step : ∀ m : ℕ,
          T * derivative (T ^ m * iterDeriv m P) - ((m : ℤ) • derivative T) * (T ^ m * iterDeriv m P) =
            T ^ (m + 1) * iterDeriv (m + 1) P := by
        intro m
        cases m with
        | zero =>
            simp [iterDeriv_succ]
        | succ m1 =>
            rw [derivative_mul, derivative_pow, iterDeriv_succ]
            simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one,
              map_natCast, zsmul_eq_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, pow_succ]
            ring
      have hsplit :
          ∑ ℓ ∈ range (k + 1),
              (T * derivative ((Nat.choose k ℓ : ℤ) •
                  ((T ^ (k - ℓ) * iterDeriv (k - ℓ) P) * padeScaledAngle T TA 1 ℓ)) +
                (TA - (k : ℤ) • derivative T) *
                  ((Nat.choose k ℓ : ℤ) •
                    ((T ^ (k - ℓ) * iterDeriv (k - ℓ) P) * padeScaledAngle T TA 1 ℓ))) =
            ∑ ℓ ∈ range (k + 1),
              (Nat.choose k ℓ : ℤ) •
                ((T ^ (k - ℓ + 1) * iterDeriv (k - ℓ + 1) P) * padeScaledAngle T TA 1 ℓ) +
            ∑ ℓ ∈ range (k + 1),
              (Nat.choose k ℓ : ℤ) •
                ((T ^ (k - ℓ) * iterDeriv (k - ℓ) P) * padeScaledAngle T TA 1 (ℓ + 1)) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hle : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        have hk_split : (k : ℤ) = ((k - ℓ : ℕ) : ℤ) + (ℓ : ℤ) := by omega
        rw [map_zsmul, derivative_mul]
        have hid :
            T * ((T ^ (k - ℓ) * iterDeriv (k - ℓ) P) * derivative (padeScaledAngle T TA 1 ℓ) +
                derivative (T ^ (k - ℓ) * iterDeriv (k - ℓ) P) * padeScaledAngle T TA 1 ℓ) +
              (TA - (k : ℤ) • derivative T) *
                ((T ^ (k - ℓ) * iterDeriv (k - ℓ) P) * padeScaledAngle T TA 1 ℓ) =
            (T * derivative (T ^ (k - ℓ) * iterDeriv (k - ℓ) P) -
                (((k - ℓ : ℕ) : ℤ) • derivative T) * (T ^ (k - ℓ) * iterDeriv (k - ℓ) P)) *
              padeScaledAngle T TA 1 ℓ +
            (T ^ (k - ℓ) * iterDeriv (k - ℓ) P) *
              (T * derivative (padeScaledAngle T TA 1 ℓ) +
                (TA - (ℓ : ℤ) • derivative T) * padeScaledAngle T TA 1 ℓ) := by
          rw [hk_split]
          simp only [zsmul_eq_mul, Int.cast_add]
          ring
        rw [hH_step (k - ℓ)] at hid
        dsimp [padeScaledAngle]
        simp only [zsmul_eq_mul] at hid ⊢
        linear_combination (Nat.choose k ℓ : Polynomial ℤ) * hid
      rw [hsplit]
      have h1 :
          ∑ ℓ ∈ range (k + 1),
              (Nat.choose k ℓ : ℤ) •
                ((T ^ (k - ℓ + 1) * iterDeriv (k - ℓ + 1) P) * padeScaledAngle T TA 1 ℓ) =
            ∑ ℓ ∈ range (k + 2),
              (Nat.choose k ℓ : ℤ) •
                ((T ^ (k + 1 - ℓ) * iterDeriv (k + 1 - ℓ) P) * padeScaledAngle T TA 1 ℓ) := by
        rw [Finset.sum_range_succ _ (k + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
        simp only [Nat.cast_zero, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hle : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        have hsub : k - ℓ + 1 = k + 1 - ℓ := by omega
        rw [hsub]
      have h2 :
          ∑ ℓ ∈ range (k + 1),
              (Nat.choose k ℓ : ℤ) •
                ((T ^ (k - ℓ) * iterDeriv (k - ℓ) P) * padeScaledAngle T TA 1 (ℓ + 1)) =
            ∑ ℓ ∈ range (k + 2),
              (if ℓ = 0 then (0 : ℤ) else (Nat.choose k (ℓ - 1) : ℤ)) •
                ((T ^ (k + 1 - ℓ) * iterDeriv (k + 1 - ℓ) P) * padeScaledAngle T TA 1 ℓ) := by
        rw [Finset.sum_range_succ' _ (k + 1)]
        simp only [↓reduceIte, zero_smul, add_zero, Nat.succ_ne_zero, Nat.succ_sub_succ_eq_sub,
          Nat.sub_zero]
      rw [h1, h2, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      cases ℓ with
      | zero => simp
      | succ m =>
          simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, ← add_smul,
            Nat.choose_succ_succ]
          push_cast
          rw [add_comm (Nat.choose k m : ℤ)]

/-- Explicit integer Hasse derivative `(1 / m!) D^m P ∈ ℤ[X]`. -/
noncomputable def intHasseDeriv (m : ℕ) (P : Polynomial ℤ) : Polynomial ℤ :=
  ∑ n ∈ range (P.natDegree + 1), C (P.coeff n * (Nat.choose n m : ℤ)) * X ^ (n - m)

theorem factorial_mul_choose_mul_sub {m n : ℕ} (hmn : m < n) :
    Nat.factorial m * Nat.choose n m * (n - m) =
      Nat.factorial (m + 1) * Nat.choose n (m + 1) := by
  have h1 := Nat.choose_mul_factorial_mul_factorial (by omega : m ≤ n)
  have h2 := Nat.choose_mul_factorial_mul_factorial (by omega : m + 1 ≤ n)
  have hsub : n - m = (n - (m + 1)) + 1 := by omega
  have hfac_sub : Nat.factorial (n - m) = (n - m) * Nat.factorial (n - (m + 1)) := by
    rw [hsub, Nat.factorial_succ, ← hsub]
  rw [hfac_sub] at h1
  have heq :
      (Nat.factorial m * Nat.choose n m * (n - m)) * Nat.factorial (n - (m + 1)) =
        (Nat.factorial (m + 1) * Nat.choose n (m + 1)) * Nat.factorial (n - (m + 1)) := by
    calc (Nat.factorial m * Nat.choose n m * (n - m)) * Nat.factorial (n - (m + 1))
        = Nat.choose n m * Nat.factorial m * ((n - m) * Nat.factorial (n - (m + 1))) := by ring
      _ = Nat.factorial n := h1
      _ = Nat.choose n (m + 1) * Nat.factorial (m + 1) * Nat.factorial (n - (m + 1)) := h2.symm
      _ = (Nat.factorial (m + 1) * Nat.choose n (m + 1)) * Nat.factorial (n - (m + 1)) := by ring
  exact Nat.mul_right_cancel (Nat.factorial_pos _) heq

theorem iterDeriv_C_mul_X_pow (a : ℤ) (n : ℕ) :
    ∀ m : ℕ,
      iterDeriv m (C a * (X : Polynomial ℤ) ^ n) =
        C (a * ((Nat.factorial m * Nat.choose n m : ℕ) : ℤ)) * X ^ (n - m)
  | 0 => by simp [iterDeriv]
  | m + 1 => by
      rw [← iterDeriv_succ, iterDeriv_C_mul_X_pow a n m]
      by_cases hmn : m < n
      · have hsub : n - m = (n - (m + 1)) + 1 := by omega
        rw [hsub, derivative_mul, derivative_C, zero_mul, zero_add, derivative_pow, derivative_X,
          mul_one, Nat.add_sub_cancel, ← hsub]
        have hid := factorial_mul_choose_mul_sub hmn
        calc C (a * ((Nat.factorial m * Nat.choose n m : ℕ) : ℤ)) *
              (C (((n - m : ℕ) : ℤ)) * X ^ (n - (m + 1)))
            = C (a * (((Nat.factorial m * Nat.choose n m * (n - m) : ℕ) : ℤ))) *
                X ^ (n - (m + 1)) := by
              push_cast
              simp only [C_mul, mul_assoc]
          _ = C (a * ((Nat.factorial (m + 1) * Nat.choose n (m + 1) : ℕ) : ℤ)) *
                X ^ (n - (m + 1)) := by
              rw [hid]
      · have hle : n ≤ m := by omega
        have hsub0 : n - m = 0 := Nat.sub_eq_zero_of_le hle
        have hchoose0 : Nat.choose n (m + 1) = 0 := Nat.choose_eq_zero_of_lt (by omega)
        rw [hsub0, pow_zero, mul_one, derivative_C, hchoose0]
        simp

theorem iterDeriv_eq_factorial_smul_intHasseDeriv (m : ℕ) (P : Polynomial ℤ) :
    iterDeriv m P = (Nat.factorial m : ℤ) • intHasseDeriv m P := by
  have hsum_P : P = ∑ n ∈ range (P.natDegree + 1), C (P.coeff n) * X ^ n :=
    Polynomial.as_sum_range_C_mul_X_pow P
  have hiter_sum :
      ∀ (j : ℕ) (s : Finset ℕ) (f : ℕ → Polynomial ℤ),
        iterDeriv j (∑ n ∈ s, f n) = ∑ n ∈ s, iterDeriv j (f n) := by
    intro j
    induction j with
    | zero => simp [iterDeriv]
    | succ j ih =>
        intro s f
        rw [← iterDeriv_succ, ih, map_sum]
        refine Finset.sum_congr rfl fun n _ => iterDeriv_succ j (f n)
  conv_lhs => rw [hsum_P]
  rw [hiter_sum, intHasseDeriv, Finset.smul_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  rw [iterDeriv_C_mul_X_pow]
  push_cast
  simp only [zsmul_eq_mul, Int.cast_natCast, C_mul, C_eq_natCast]
  ring

/-- Leibniz decomposition of `padeAngle T TA P k` in `ℚ[X]`. -/
theorem padeAngle_leibniz (T TA P : Polynomial ℤ) (k : ℕ) :
    padeAngle T TA P k =
      ∑ ℓ ∈ range (k + 1),
        ((T ^ (k - ℓ) * intHasseDeriv (k - ℓ) P).map (Int.castRingHom ℚ)) *
          padeAngle T TA 1 ℓ := by
  unfold padeAngle
  rw [padeScaledAngle_leibniz, Polynomial.map_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  have hle : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
  rw [iterDeriv_eq_factorial_smul_intHasseDeriv (k - ℓ) P]
  have hchoose_fac :
      (Nat.choose k ℓ : ℚ) * (Nat.factorial (k - ℓ) : ℚ) * (Nat.factorial ℓ : ℚ) =
        (Nat.factorial k : ℚ) := by
    have hnat := Nat.choose_mul_factorial_mul_factorial hle
    have hQ : ((Nat.choose k ℓ * (k - ℓ).factorial * ℓ.factorial : ℕ) : ℚ) = (k.factorial : ℚ) := by
      exact_mod_cast (by simpa [mul_assoc, mul_comm, mul_left_comm] using hnat)
    push_cast at hQ
    linarith
  have hk0 : (Nat.factorial k : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero k)
  have hℓ0 : (Nat.factorial ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  have hscalar :
      ((1 : ℚ) / (Nat.factorial k : ℚ)) * ((Nat.choose k ℓ : ℚ) * (Nat.factorial (k - ℓ) : ℚ)) =
        (1 : ℚ) / (Nat.factorial ℓ : ℚ) := by
    field_simp [hk0, hℓ0]
    linarith
  simp only [Polynomial.smul_eq_C_mul, Polynomial.map_mul, Polynomial.map_C,
    apply_intCastRingHom, Int.cast_natCast]
  have hC : C (1 / (Nat.factorial k : ℚ)) * C (Nat.choose k ℓ : ℚ) * C (Nat.factorial (k - ℓ) : ℚ) =
      C (1 / (Nat.factorial ℓ : ℚ)) := by
    rw [← C_mul, ← C_mul, mul_assoc, hscalar]
  calc C (1 / (Nat.factorial k : ℚ)) *
        (C (Nat.choose k ℓ : ℚ) *
          (Polynomial.map (Int.castRingHom ℚ) (T ^ (k - ℓ)) *
              (C (Nat.factorial (k - ℓ) : ℚ) *
                Polynomial.map (Int.castRingHom ℚ) (intHasseDeriv (k - ℓ) P)) *
            Polynomial.map (Int.castRingHom ℚ) (padeScaledAngle T TA 1 ℓ)))
      = (C (1 / (Nat.factorial k : ℚ)) * C (Nat.choose k ℓ : ℚ) *
          C (Nat.factorial (k - ℓ) : ℚ)) *
          (Polynomial.map (Int.castRingHom ℚ) (T ^ (k - ℓ)) *
            Polynomial.map (Int.castRingHom ℚ) (intHasseDeriv (k - ℓ) P)) *
          Polynomial.map (Int.castRingHom ℚ) (padeScaledAngle T TA 1 ℓ) := by ring
    _ = (Polynomial.map (Int.castRingHom ℚ) (T ^ (k - ℓ)) *
          Polynomial.map (Int.castRingHom ℚ) (intHasseDeriv (k - ℓ) P)) *
          (C (1 / (Nat.factorial ℓ : ℚ)) *
            Polynomial.map (Int.castRingHom ℚ) (padeScaledAngle T TA 1 ℓ)) := by
        rw [hC]
        ring

theorem natDegree_padeScaledAngle_le (T TA P : Polynomial ℤ) (D M : ℕ) (hM : 1 ≤ M)
    (hT : T.natDegree ≤ M) (hTA : TA.natDegree ≤ M - 1) (hP : P.natDegree ≤ D) :
    ∀ k : ℕ, (padeScaledAngle T TA P k).natDegree ≤ D + k * M
  | 0 => by simpa [padeScaledAngle] using hP
  | k + 1 => by
      dsimp [padeScaledAngle]
      rw [add_one_mul]
      have hk := natDegree_padeScaledAngle_le T TA P D M hM hT hTA hP k
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · by_cases hderiv : derivative (padeScaledAngle T TA P k) = 0
        · simp [hderiv]
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have hdeg_pos : 1 ≤ (padeScaledAngle T TA P k).natDegree := by
            by_contra h0
            have hdeg0 : (padeScaledAngle T TA P k).natDegree = 0 := by omega
            exact hderiv (Polynomial.derivative_of_natDegree_zero hdeg0)
          have hd : (derivative (padeScaledAngle T TA P k)).natDegree ≤
              (padeScaledAngle T TA P k).natDegree - 1 := Polynomial.natDegree_derivative_le _
          omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        have hTA_sub : (TA - (k : ℤ) • derivative T).natDegree ≤ M - 1 := by
          refine (Polynomial.natDegree_sub_le _ _).trans (max_le hTA ?_)
          have hsmul : ((k : ℤ) • derivative T).natDegree ≤ (derivative T).natDegree :=
            Polynomial.natDegree_smul_le (k : ℤ) (derivative T)
          have hdT : (derivative T).natDegree ≤ M - 1 := by
            by_cases hT0 : T.natDegree = 0
            · rw [Polynomial.derivative_of_natDegree_zero hT0]
              simp
            · exact (Polynomial.natDegree_derivative_le T).trans (by omega)
          exact hsmul.trans hdT
        omega

theorem natDegree_map_intCast (Q : Polynomial ℤ) :
    (Q.map (Int.castRingHom ℚ)).natDegree = Q.natDegree := by
  by_cases hQ : Q = 0
  · subst hQ; simp
  · refine le_antisymm Polynomial.natDegree_map_le ?_
    refine Polynomial.le_natDegree_of_ne_zero ?_
    rw [Polynomial.coeff_map, apply_intCastRingHom]
    exact Int.cast_ne_zero.mpr (Polynomial.leadingCoeff_ne_zero.mpr hQ)

/-- **Sharp Nagata Integrality (`lemma51_nagata_radFactorial_integrality`)**:
`(radFactorial r k) • P_i^{⟨k⟩}(X) ∈ ℤ[X]` for every `k ≥ 0` and `B ≤ M`. -/
theorem lemma51_nagata_radFactorial_integrality {r B M : ℕ} (hr : 1 ≤ r) (hBM : B ≤ M)
    (P : Polynomial ℤ) (k : ℕ) :
    ∃ Q : Polynomial ℤ,
      ((radFactorial r k : ℕ) : ℚ) • padeAngle (polyT r M) (polyTA B M) P k =
        Q.map (Int.castRingHom ℚ) := by
  rw [padeAngle_leibniz, Finset.smul_sum]
  have hterm : ∀ ℓ ∈ range (k + 1),
      ∃ Q : Polynomial ℤ,
        ((radFactorial r k : ℕ) : ℚ) •
          (((polyT r M ^ (k - ℓ) * intHasseDeriv (k - ℓ) P).map (Int.castRingHom ℚ)) *
            padeAngle (polyT r M) (polyTA B M) 1 ℓ) =
          Q.map (Int.castRingHom ℚ) := by
    intro ℓ hℓ
    have hle : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    obtain ⟨G, hG⟩ := padeAngle_one_radFactorial_int hr hBM ℓ
    have hdvd : radFactorial r ℓ ∣ radFactorial r k := by
      have hmul_dvd := radFactorial_mul_dvd_add r (k - ℓ) ℓ
      rw [Nat.sub_add_cancel hle] at hmul_dvd
      exact dvd_trans (dvd_mul_left (radFactorial r ℓ) (radFactorial r (k - ℓ))) hmul_dvd
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨C (q : ℤ) * (polyT r M ^ (k - ℓ) * intHasseDeriv (k - ℓ) P) * G, ?_⟩
    have hcast : ((radFactorial r k : ℕ) : ℚ) = ((radFactorial r ℓ : ℕ) : ℚ) * (q : ℚ) := by
      rw [hq]; push_cast; ring
    rw [hcast]
    calc (((radFactorial r ℓ : ℕ) : ℚ) * (q : ℚ)) •
          (((polyT r M ^ (k - ℓ) * intHasseDeriv (k - ℓ) P).map (Int.castRingHom ℚ)) *
            padeAngle (polyT r M) (polyTA B M) 1 ℓ)
        = (q : ℚ) •
            (((polyT r M ^ (k - ℓ) * intHasseDeriv (k - ℓ) P).map (Int.castRingHom ℚ)) *
              (((radFactorial r ℓ : ℕ) : ℚ) • padeAngle (polyT r M) (polyTA B M) 1 ℓ)) := by
          simp only [Polynomial.smul_eq_C_mul, C_mul]
          ring
      _ = (q : ℚ) •
            (((polyT r M ^ (k - ℓ) * intHasseDeriv (k - ℓ) P).map (Int.castRingHom ℚ)) *
              G.map (Int.castRingHom ℚ)) := by rw [hG]
      _ = (C (q : ℤ) * (polyT r M ^ (k - ℓ) * intHasseDeriv (k - ℓ) P) * G).map
            (Int.castRingHom ℚ) := by
          simp [Polynomial.map_mul, Polynomial.smul_eq_C_mul, mul_assoc]
  choose Qf hQf using hterm
  refine ⟨∑ ℓ ∈ range (k + 1), if hℓ : ℓ ∈ range (k + 1) then Qf ℓ hℓ else 0, ?_⟩
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [hℓ, ↓reduceDIte]
  exact hQf ℓ hℓ

/-- **Lemma 5.1(1) (`lem:rank-angle`) — Nagata Integrality & Degree Bound**:
`r^k • P_i^{⟨k⟩}(X) ∈ ℤ[X]` and `natDegree ≤ D + k * M`. -/
theorem lemma51_nagata_integrality {r B M D : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) (hBM : B ≤ M)
    (P : Polynomial ℤ) (hP : P.natDegree ≤ D) (k : ℕ) :
    ∃ Q : Polynomial ℤ,
      ((r ^ k : ℕ) : ℚ) • padeAngle (polyT r M) (polyTA B M) P k =
        Q.map (Int.castRingHom ℚ) ∧
      Q.natDegree ≤ D + k * M := by
  obtain ⟨Q0, hQ0⟩ := lemma51_nagata_radFactorial_integrality hr hBM P k
  obtain ⟨q, hq⟩ := radFactorial_dvd_pow hr k
  let Q : Polynomial ℤ := C (q : ℤ) * Q0
  have hQ_eq : ((r ^ k : ℕ) : ℚ) • padeAngle (polyT r M) (polyTA B M) P k =
      Q.map (Int.castRingHom ℚ) := by
    have hcast : ((r ^ k : ℕ) : ℚ) = (q : ℚ) * ((radFactorial r k : ℕ) : ℚ) := by
      rw [hq]; push_cast; ring
    rw [hcast, ← smul_smul, hQ0]
    simp [Q, Polynomial.map_mul, Polynomial.smul_eq_C_mul]
  refine ⟨Q, hQ_eq, ?_⟩
  rw [← natDegree_map_intCast, ← hQ_eq]
  unfold padeAngle
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  refine (Polynomial.natDegree_smul_le _ _).trans ?_
  rw [natDegree_map_intCast]
  exact natDegree_padeScaledAngle_le (polyT r M) (polyTA B M) P D M hM
    (natDegree_polyT_le r M) (natDegree_polyTA_le hBM) hP k

/-- Evaluating any `Q ∈ ℤ[X]` of degree `≤ d` at `1 / n₀` has denominator dividing `n₀^d`. -/
theorem int_poly_eval_one_div_denom (Q : Polynomial ℤ) {d : ℕ} (hd : Q.natDegree ≤ d) (n₀ : ℕ)
    (hn₀ : 1 ≤ n₀) :
    ∃ z : ℤ, ((n₀ ^ d : ℕ) : ℚ) * (Q.map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) = z := by
  have hn0Q : (n₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hsum_Q : Q = ∑ m ∈ range (d + 1), C (Q.coeff m) * X ^ m := by
    conv_lhs => rw [Polynomial.as_sum_range' Q (d + 1) (Nat.lt_succ_of_le hd)]
    refine Finset.sum_congr rfl fun m _ => ?_
    rw [Polynomial.C_mul_X_pow_eq_monomial]
  refine ⟨∑ m ∈ range (d + 1), Q.coeff m * ((n₀ ^ (d - m) : ℕ) : ℤ), ?_⟩
  conv_lhs => rw [hsum_Q]
  rw [Polynomial.map_sum, poly_eval_sum, Finset.mul_sum, Int.cast_sum]
  refine Finset.sum_congr rfl fun m hm => ?_
  have hmle : m ≤ d := Nat.lt_succ_iff.mp (Finset.mem_range.mp hm)
  have hpow : (n₀ : ℚ) ^ d * (1 / (n₀ : ℚ)) ^ m = (n₀ : ℚ) ^ (d - m) := by
    have hsplit : d = (d - m) + m := (Nat.sub_add_cancel hmle).symm
    conv_lhs => rw [hsplit, pow_add]
    rw [mul_assoc, ← mul_pow, mul_one_div_cancel hn0Q, one_pow, mul_one]
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    apply_intCastRingHom, Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_pow,
    Polynomial.eval_X]
  push_cast
  calc (n₀ : ℚ) ^ d * ((Q.coeff m : ℚ) * (1 / (n₀ : ℚ)) ^ m)
      = (Q.coeff m : ℚ) * ((n₀ : ℚ) ^ d * (1 / (n₀ : ℚ)) ^ m) := by ring
    _ = (Q.coeff m : ℚ) * (n₀ : ℚ) ^ (d - m) := by rw [hpow]

/-- **Lemma 5.1(1)/(2) — Denominator of `P_i^{⟨k⟩}(1/n₀)` divides `r^k * n₀^{D + k * M}`**. -/
theorem lemma51_eval_denom {r B M D n₀ : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) (hBM : B ≤ M)
    (hn₀ : 1 ≤ n₀) (P : Polynomial ℤ) (hP : P.natDegree ≤ D) (k : ℕ) :
    ∃ z : ℤ,
      ((r ^ k * n₀ ^ (D + k * M) : ℕ) : ℚ) *
        (padeAngle (polyT r M) (polyTA B M) P k).eval (1 / (n₀ : ℚ)) = z := by
  obtain ⟨Q, hQ_eq, hQ_deg⟩ := lemma51_nagata_integrality hr hM hBM P hP k
  obtain ⟨z, hz⟩ := int_poly_eval_one_div_denom Q hQ_deg n₀ hn₀
  refine ⟨z, ?_⟩
  have heval := congr_arg (Polynomial.eval (1 / (n₀ : ℚ))) hQ_eq
  rw [Polynomial.eval_smul, smul_eq_mul] at heval
  calc ((r ^ k * n₀ ^ (D + k * M) : ℕ) : ℚ) *
        (padeAngle (polyT r M) (polyTA B M) P k).eval (1 / (n₀ : ℚ))
      = ((n₀ ^ (D + k * M) : ℕ) : ℚ) *
          (((r ^ k : ℕ) : ℚ) *
            (padeAngle (polyT r M) (polyTA B M) P k).eval (1 / (n₀ : ℚ))) := by
        push_cast; ring
    _ = ((n₀ ^ (D + k * M) : ℕ) : ℚ) * (Q.map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) := by
        rw [heval]
    _ = (z : ℚ) := hz

/-- **Proposition 2.4(2) — Common denominator `Z = r^{a+m} * n₀^{D + (a+m)*M}`**:
For all `k ≤ a + m`, `Z * P_i^{⟨k⟩}(1/n₀) ∈ ℤ`. -/
theorem prop24_common_denom_Z {r B M D n₀ a m k : ℕ} (hr : 1 ≤ r) (hM : 1 ≤ M) (hBM : B ≤ M)
    (hn₀ : 1 ≤ n₀) (P : Polynomial ℤ) (hP : P.natDegree ≤ D) (hk : k ≤ a + m) :
    ∃ z : ℤ,
      ((r ^ (a + m) * n₀ ^ (D + (a + m) * M) : ℕ) : ℚ) *
        (padeAngle (polyT r M) (polyTA B M) P k).eval (1 / (n₀ : ℚ)) = z := by
  obtain ⟨z0, hz0⟩ := lemma51_eval_denom hr hM hBM hn₀ P hP k
  let mult : ℕ := r ^ ((a + m) - k) * n₀ ^ (((a + m) - k) * M)
  refine ⟨(mult : ℤ) * z0, ?_⟩
  have hZ_split :
      r ^ (a + m) * n₀ ^ (D + (a + m) * M) =
        mult * (r ^ k * n₀ ^ (D + k * M)) := by
    dsimp [mult]
    have h1 : r ^ ((a + m) - k) * r ^ k = r ^ (a + m) := by
      rw [← pow_add, Nat.sub_add_cancel hk]
    have h2 : n₀ ^ (((a + m) - k) * M) * n₀ ^ (D + k * M) = n₀ ^ (D + (a + m) * M) := by
      rw [← pow_add]
      congr 1
      calc ((a + m) - k) * M + (D + k * M)
          = D + (((a + m) - k) * M + k * M) := by ring
        _ = D + ((a + m) - k + k) * M := by rw [← add_mul]
        _ = D + (a + m) * M := by rw [Nat.sub_add_cancel hk]
    calc r ^ (a + m) * n₀ ^ (D + (a + m) * M)
        = (r ^ ((a + m) - k) * r ^ k) * (n₀ ^ (((a + m) - k) * M) * n₀ ^ (D + k * M)) := by
          rw [h1, h2]
      _ = r ^ ((a + m) - k) * n₀ ^ (((a + m) - k) * M) * (r ^ k * n₀ ^ (D + k * M)) := by ring
  have hZ_Q :
      ((r ^ (a + m) * n₀ ^ (D + (a + m) * M) : ℕ) : ℚ) =
        (mult : ℚ) * ((r ^ k * n₀ ^ (D + k * M) : ℕ) : ℚ) := by
    rw [hZ_split]; push_cast; rfl
  rw [hZ_Q, mul_assoc, hz0]
  push_cast
  rfl

theorem eval_denomFactor_bounds {j n₀ : ℕ} (hjn : j ≤ n₀) (hn₀ : 1 ≤ n₀) :
    0 ≤ ((denomFactor j).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) ∧
      ((denomFactor j).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) ≤ 1 := by
  have hn0Q : (0 : ℚ) < (n₀ : ℚ) := Nat.cast_pos.mpr hn₀
  have hjQ : (j : ℚ) ≤ (n₀ : ℚ) := Nat.cast_le.mpr hjn
  simp only [denomFactor, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, apply_intCastRingHom, Int.cast_natCast,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  refine ⟨?_, ?_⟩
  · have hle1 : (j : ℚ) * (1 / (n₀ : ℚ)) ≤ 1 := by
      rw [mul_one_div, div_le_one hn0Q]
      exact hjQ
    linarith
  · have hnn : 0 ≤ (j : ℚ) * (1 / (n₀ : ℚ)) := by positivity
    linarith

theorem eval_denomProd_bounds {a b n₀ : ℕ} (hbn : b ≤ n₀ + 1) (hn₀ : 1 ≤ n₀) :
    0 ≤ ((denomProd a b).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) ∧
      ((denomProd a b).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) ≤ 1 := by
  by_cases hab : a ≤ b
  · obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hab
    clear hab
    induction k with
    | zero => simp [denomProd]
    | succ k ih =>
        have hstep : denomProd a (a + (k + 1)) = denomProd a (a + k) * denomFactor (a + k) := by
          unfold denomProd
          have htop : a + (k + 1) = (a + k) + 1 := by omega
          rw [htop, Finset.prod_Ico_succ_top (by omega : a ≤ a + k)]
        rw [hstep, Polynomial.map_mul, Polynomial.eval_mul]
        obtain ⟨h1_0, h1_1⟩ := ih (by omega)
        obtain ⟨h2_0, h2_1⟩ := eval_denomFactor_bounds (by omega : a + k ≤ n₀) hn₀
        exact ⟨mul_nonneg h1_0 h2_0, by calc _ ≤ 1 * 1 := mul_le_mul h1_1 h2_1 h2_0 zero_le_one
          _ = 1 := one_mul 1⟩
  · have hEmpty : Ico a b = ∅ := Finset.Ico_eq_empty (by omega : ¬ a < b)
    simp [denomProd, hEmpty]

theorem eval_polyT_bounds {r M n₀ : ℕ} (hr : 1 ≤ r) (hMn : M ≤ n₀) (hn₀ : 1 ≤ n₀) :
    0 ≤ ((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) ∧
      ((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) ≤ (r : ℚ) := by
  unfold polyT
  simp only [Polynomial.map_mul, Polynomial.map_C, apply_intCastRingHom, Int.cast_natCast,
    Polynomial.eval_mul, Polynomial.eval_C]
  obtain ⟨h0, h1⟩ := eval_denomProd_bounds (by omega : M + 1 ≤ n₀ + 1) hn₀
  have hr0 : (0 : ℚ) ≤ (r : ℚ) := by positivity
  exact ⟨mul_nonneg hr0 h0, by calc (r : ℚ) * _ ≤ (r : ℚ) * 1 := mul_le_mul_of_nonneg_left h1 hr0
    _ = (r : ℚ) := mul_one _⟩

theorem padeAngle_one_eval_le_starsBars {r M n₀ : ℕ} (hr : 1 ≤ r) (hMn : M ≤ n₀) (hn₀ : 1 ≤ n₀) :
    ∀ {B : ℕ}, B ≤ M → ∀ ℓ : ℕ,
      0 ≤ (padeAngle (polyT r M) (polyTA B M) 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
        (padeAngle (polyT r M) (polyTA B M) 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
          ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars B ℓ : ℚ)
  | 0, _, 0 => by simp [polyTA_zero, padeAngle_zero_TA_one, starsBars]
  | 0, _, _ + 1 => by simp [polyTA_zero, padeAngle_zero_TA_one, starsBars]
  | B + 1, hBM, ℓ => by
      rw [polyTA_succ, padeAngle_add_TA, poly_eval_sum]
      have hsingle : ∀ s : ℕ,
          0 ≤ (padeAngle (polyT r M) (singleTA (B + 1) M) 1 s).eval (1 / (n₀ : ℚ)) ∧
            (padeAngle (polyT r M) (singleTA (B + 1) M) 1 s).eval (1 / (n₀ : ℚ)) ≤
              ((r : ℚ) * (M : ℚ)) ^ s := by
        intro s
        rw [padeAngle_singleTA hr (by omega : 1 ≤ B + 1) hBM s]
        simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.map_mul,
          Polynomial.eval_mul, smul_eq_mul]
        obtain ⟨hL0, hL1⟩ := eval_denomProd_bounds (by omega : B + 1 ≤ n₀ + 1) hn₀
        obtain ⟨hR0, hR1⟩ := eval_denomProd_bounds (by omega : M + 1 ≤ n₀ + 1) hn₀
        have hQ0 : 0 ≤ (((denomProd 1 (B + 1)).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) *
            ((denomProd (B + 2) (M + 1)).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))) ^ s :=
          pow_nonneg (mul_nonneg hL0 hR0) s
        have hQ1 : (((denomProd 1 (B + 1)).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) *
            ((denomProd (B + 2) (M + 1)).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))) ^ s ≤ 1 := by
          refine pow_le_one₀ (mul_nonneg hL0 hR0) ?_
          calc _ ≤ 1 * 1 := mul_le_mul hL1 hR1 hR0 zero_le_one
            _ = 1 := one_mul 1
        have hbin0 : 0 ≤ negInvBinom r s := negInvBinom_nonneg hr s
        have hbin1 : negInvBinom r s ≤ 1 := negInvBinom_le_one hr s
        refine ⟨by positivity, ?_⟩
        calc ((r : ℚ) ^ s * negInvBinom r s * ((B + 1 : ℕ) : ℚ) ^ s) * _
            ≤ ((r : ℚ) ^ s * 1 * (M : ℚ) ^ s) * 1 := by
              refine mul_le_mul ?_ hQ1 hQ0 (by positivity)
              refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hBM) s)
                (by positivity) (by positivity)
              exact mul_le_mul_of_nonneg_left hbin1 (by positivity)
          _ = ((r : ℚ) * (M : ℚ)) ^ s := by rw [mul_pow]; ring
      refine ⟨Finset.sum_nonneg fun s _ => ?_, ?_⟩
      · rw [Polynomial.eval_mul]
        exact mul_nonneg
          (padeAngle_one_eval_le_starsBars hr hMn hn₀ (by omega : B ≤ M) (ℓ - s)).1
          (hsingle s).1
      · calc ∑ s ∈ range (ℓ + 1),
              (padeAngle (polyT r M) (polyTA B M) 1 (ℓ - s) *
                padeAngle (polyT r M) (singleTA (B + 1) M) 1 s).eval (1 / (n₀ : ℚ))
            ≤ ∑ s ∈ range (ℓ + 1),
                (((r : ℚ) * (M : ℚ)) ^ (ℓ - s) * (starsBars B (ℓ - s) : ℚ)) *
                  ((r : ℚ) * (M : ℚ)) ^ s := by
              refine Finset.sum_le_sum fun s _ => ?_
              rw [Polynomial.eval_mul]
              exact mul_le_mul
                (padeAngle_one_eval_le_starsBars hr hMn hn₀ (by omega : B ≤ M) (ℓ - s)).2
                (hsingle s).2 (hsingle s).1 (by positivity)
          _ = ∑ s ∈ range (ℓ + 1), ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars B (ℓ - s) : ℚ) := by
              refine Finset.sum_congr rfl fun s hs => ?_
              have hsle : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
              calc (((r : ℚ) * (M : ℚ)) ^ (ℓ - s) * (starsBars B (ℓ - s) : ℚ)) *
                    ((r : ℚ) * (M : ℚ)) ^ s
                  = (((r : ℚ) * (M : ℚ)) ^ (ℓ - s) * ((r : ℚ) * (M : ℚ)) ^ s) *
                      (starsBars B (ℓ - s) : ℚ) := by ring
                _ = ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars B (ℓ - s) : ℚ) := by
                    rw [← pow_add, Nat.sub_add_cancel hsle]
          _ = ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars (B + 1) ℓ : ℚ) := by
              dsimp [starsBars]
              push_cast
              rw [Finset.mul_sum]

/-- **Section 3.4 — Self-contained proof of BPZ Lemma 6.4 bound**:
`0 ≤ (T(1/n₀)^ℓ / ℓ!) * (ω_i^{(ℓ)}(1/n₀) / ω_i(1/n₀)) ≤ 2^M * (2 * r * M)^ℓ`. -/
theorem lemma51_omega_norm_deriv_bound {r B M n₀ : ℕ} (hr : 1 ≤ r) (hBM : B ≤ M)
    (hMn : M ≤ n₀) (hn₀ : 1 ≤ n₀) (ℓ : ℕ) :
    0 ≤ (padeAngle (polyT r M) (polyTA B M) 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
      (padeAngle (polyT r M) (polyTA B M) 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
        (2 : ℚ) ^ M * (2 * (r : ℚ) * (M : ℚ)) ^ ℓ := by
  obtain ⟨h0, h1⟩ := padeAngle_one_eval_le_starsBars hr hMn hn₀ hBM ℓ
  refine ⟨h0, ?_⟩
  calc (padeAngle (polyT r M) (polyTA B M) 1 ℓ).eval (1 / (n₀ : ℚ))
      ≤ ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars B ℓ : ℚ) := h1
    _ ≤ ((r : ℚ) * (M : ℚ)) ^ ℓ * ((2 ^ (ℓ + B) : ℕ) : ℚ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast starsBars_le_two_pow B ℓ
    _ ≤ ((r : ℚ) * (M : ℚ)) ^ ℓ * ((2 ^ (ℓ + M) : ℕ) : ℚ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by decide) (by omega : ℓ + B ≤ ℓ + M)
    _ = (2 : ℚ) ^ M * (2 * (r : ℚ) * (M : ℚ)) ^ ℓ := by
        push_cast
        rw [pow_add, mul_pow, mul_pow]
        ring

theorem nat_choose_le_two_pow (n m : ℕ) : Nat.choose n m ≤ 2 ^ n := by
  have hsum : ∑ k ∈ range (n + 1), Nat.choose n k = 2 ^ n := Nat.sum_range_choose n
  by_cases hmn : m ≤ n
  · rw [← hsum]
    exact Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_range.mpr (by omega))
  · rw [Nat.choose_eq_zero_of_lt (by omega : n < m)]
    exact Nat.zero_le _

theorem geom_half_sum_le_two : ∀ L : ℕ, ∑ n ∈ range L, ((1 : ℚ) / 2) ^ n ≤ 2
  | 0 => by norm_num
  | L + 1 => by
      have hgeom : ∀ m : ℕ, ∑ n ∈ range m, ((1 : ℚ) / 2) ^ n = 2 - 2 * ((1 : ℚ) / 2) ^ m := by
        intro m
        induction m with
        | zero => norm_num
        | succ m ih =>
            rw [Finset.sum_range_succ, ih, pow_succ]
            ring
      rw [hgeom (L + 1)]
      have hnn : 0 ≤ 2 * ((1 : ℚ) / 2) ^ (L + 1) := by positivity
      linarith

theorem two_mul_succ_mul_two_pow_le_four_pow :
    ∀ k : ℕ, 2 * (k + 1) * 2 ^ k ≤ 4 ^ (k + 1)
  | 0 => by decide
  | k + 1 => by
      have hk1 : ∀ m : ℕ, m + 1 ≤ 2 ^ m := by
        intro m
        induction m with
        | zero => decide
        | succ m ih =>
            rw [pow_succ']
            omega
      have hle := hk1 (k + 1)
      have hpow : 4 ^ (k + 1 + 1) = 2 * (2 * 2 ^ (k + 1) * 2 ^ (k + 1)) := by
        have h4 : 4 ^ (k + 1) = (2 * 2) ^ (k + 1) := rfl
        rw [pow_succ, h4, mul_pow]
        ring
      have h1 : 2 * (k + 2) * 2 ^ (k + 1) ≤ 2 * 2 ^ (k + 1) * 2 ^ (k + 1) :=
        Nat.mul_le_mul_right (2 ^ (k + 1)) (Nat.mul_le_mul_left 2 hle)
      calc 2 * (k + 1 + 1) * 2 ^ (k + 1)
          ≤ 2 * 2 ^ (k + 1) * 2 ^ (k + 1) := h1
        _ ≤ 2 * (2 * 2 ^ (k + 1) * 2 ^ (k + 1)) := Nat.le_mul_of_pos_left _ (by decide)
        _ = 4 ^ (k + 1 + 1) := hpow.symm

theorem eval_intHasseDeriv (m : ℕ) (P : Polynomial ℤ) (x : ℚ) :
    ((intHasseDeriv m P).map (Int.castRingHom ℚ)).eval x =
      ∑ n ∈ range (P.natDegree + 1),
        (P.coeff n : ℚ) * (Nat.choose n m : ℚ) * x ^ (n - m) := by
  unfold intHasseDeriv
  rw [Polynomial.map_sum, poly_eval_sum]
  refine Finset.sum_congr rfl fun n _ => ?_
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_pow, Polynomial.map_X,
    apply_intCastRingHom, Int.cast_mul, Int.cast_natCast, Polynomial.eval_mul,
    Polynomial.eval_C, Polynomial.eval_pow, Polynomial.eval_X]

/-- **Lemma 5.1(4) (`lem:rank-angle`) — Explicit evaluation bound**:
`|P_i^{⟨k⟩}(1/n₀)| ≤ (4 * r * N_cal)^{k + 1} * 2^M * B₀` whenever `8 * M ≤ N_cal ≤ n₀ < 2 * N_cal`
and `|coeff v P| ≤ B₀ * (2 * M)^v`. -/
theorem lemma51_eval_upper_bound {r B M D N_cal n₀ : ℕ}
    (hr : 1 ≤ r) (hM : 1 ≤ M) (hBM : B ≤ M)
    (hMN : 8 * M ≤ N_cal) (hn_low : N_cal ≤ n₀) (hn_high : n₀ < 2 * N_cal)
    (P : Polynomial ℤ) (_hP_deg : P.natDegree ≤ D)
    (B₀ : ℚ) (hB₀ : 0 ≤ B₀)
    (hP_coeff : ∀ v : ℕ, |(P.coeff v : ℚ)| ≤ B₀ * (2 * (M : ℚ)) ^ v)
    (k : ℕ) :
    |(padeAngle (polyT r M) (polyTA B M) P k).eval (1 / (n₀ : ℚ))| ≤
      (4 * (r : ℚ) * (N_cal : ℚ)) ^ (k + 1) * (2 : ℚ) ^ M * B₀ := by
  have hn₀1 : 1 ≤ n₀ := by omega
  have hMn : M ≤ n₀ := by omega
  have hn0Q_pos : (0 : ℚ) < (n₀ : ℚ) := Nat.cast_pos.mpr hn₀1
  have h4M_half : (4 * (M : ℚ)) / (n₀ : ℚ) ≤ (1 : ℚ) / 2 := by
    rw [div_le_div_iff₀ hn0Q_pos (by norm_num : (0 : ℚ) < 2)]
    have : 8 * M ≤ n₀ := by omega
    have hQ : (8 * (M : ℚ)) ≤ (n₀ : ℚ) := by exact_mod_cast this
    linarith
  have hhasse_bound : ∀ m : ℕ,
      |((intHasseDeriv m P).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))| ≤
        2 * (2 * (N_cal : ℚ)) ^ m * B₀ := by
    intro m
    rw [eval_intHasseDeriv]
    calc |∑ n ∈ range (P.natDegree + 1),
            (P.coeff n : ℚ) * (Nat.choose n m : ℚ) * (1 / (n₀ : ℚ)) ^ (n - m)|
        ≤ ∑ n ∈ range (P.natDegree + 1),
            |(P.coeff n : ℚ) * (Nat.choose n m : ℚ) * (1 / (n₀ : ℚ)) ^ (n - m)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ range (P.natDegree + 1),
            (n₀ : ℚ) ^ m * B₀ * ((1 : ℚ) / 2) ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          rw [abs_mul, abs_mul]
          by_cases hmn : m ≤ n
          · have hpow_x : |(1 / (n₀ : ℚ)) ^ (n - m)| = (n₀ : ℚ) ^ m / (n₀ : ℚ) ^ n := by
              rw [abs_of_nonneg (by positivity)]
              have hsplit : n = (n - m) + m := (Nat.sub_add_cancel hmn).symm
              rw [one_div_pow]
              field_simp [ne_of_gt hn0Q_pos]
              rw [← pow_add, Nat.sub_add_cancel hmn]
            have hch : |(Nat.choose n m : ℚ)| ≤ (2 : ℚ) ^ n := by
              rw [abs_of_nonneg (by positivity)]
              exact_mod_cast nat_choose_le_two_pow n m
            calc |(P.coeff n : ℚ)| * |(Nat.choose n m : ℚ)| * |(1 / (n₀ : ℚ)) ^ (n - m)|
                ≤ (B₀ * (2 * (M : ℚ)) ^ n) * (2 : ℚ) ^ n * ((n₀ : ℚ) ^ m / (n₀ : ℚ) ^ n) := by
                  rw [hpow_x]
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact mul_le_mul (hP_coeff n) hch (abs_nonneg _) (by positivity)
              _ = (n₀ : ℚ) ^ m * B₀ * ((4 * (M : ℚ)) / (n₀ : ℚ)) ^ n := by
                  rw [div_pow, mul_assoc B₀, ← mul_pow]
                  have h22 : (2 * (M : ℚ) * 2) = 4 * (M : ℚ) := by ring
                  rw [h22]
                  field_simp [ne_of_gt hn0Q_pos]
              _ ≤ (n₀ : ℚ) ^ m * B₀ * ((1 : ℚ) / 2) ^ n := by
                  refine mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity) h4M_half n) (by positivity)
          · have hch0 : Nat.choose n m = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [hch0]
            simp only [Nat.cast_zero, abs_zero, mul_zero, zero_mul]
            positivity
      _ = (n₀ : ℚ) ^ m * B₀ * (∑ n ∈ range (P.natDegree + 1), ((1 : ℚ) / 2) ^ n) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (N_cal : ℚ)) ^ m * B₀ * 2 := by
          have hn_le : (n₀ : ℚ) ≤ 2 * (N_cal : ℚ) := by
            exact_mod_cast (le_of_lt hn_high)
          refine mul_le_mul ?_ (geom_half_sum_le_two _) (Finset.sum_nonneg fun _ _ => by positivity)
            (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn_le m) hB₀
      _ = 2 * (2 * (N_cal : ℚ)) ^ m * B₀ := by ring
  rw [padeAngle_leibniz, poly_eval_sum]
  obtain ⟨hT0, hTr⟩ := eval_polyT_bounds hr hMn hn₀1
  calc |∑ ℓ ∈ range (k + 1),
          (((polyT r M ^ (k - ℓ) * intHasseDeriv (k - ℓ) P).map (Int.castRingHom ℚ)) *
            padeAngle (polyT r M) (polyTA B M) 1 ℓ).eval (1 / (n₀ : ℚ))|
      ≤ ∑ ℓ ∈ range (k + 1),
          |(((polyT r M ^ (k - ℓ) * intHasseDeriv (k - ℓ) P).map (Int.castRingHom ℚ)) *
            padeAngle (polyT r M) (polyTA B M) 1 ℓ).eval (1 / (n₀ : ℚ))| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ℓ ∈ range (k + 1),
          2 * (2 * (r : ℚ) * (N_cal : ℚ)) ^ k * (2 : ℚ) ^ M * B₀ := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hle : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
          Polynomial.eval_pow, abs_mul]
        obtain ⟨hG0, hG1⟩ := lemma51_omega_norm_deriv_bound hr hBM hMn hn₀1 ℓ
        have hT_pow : |(((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))) ^ (k - ℓ)| ≤
            (r : ℚ) ^ (k - ℓ) := by
          rw [abs_of_nonneg (pow_nonneg hT0 _)]
          exact pow_le_pow_left₀ hT0 hTr (k - ℓ)
        have hG_N : |(padeAngle (polyT r M) (polyTA B M) 1 ℓ).eval (1 / (n₀ : ℚ))| ≤
            (2 : ℚ) ^ M * (2 * (r : ℚ) * (N_cal : ℚ)) ^ ℓ := by
          rw [abs_of_nonneg hG0]
          refine hG1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          refine pow_le_pow_left₀ (by positivity) ?_ ℓ
          have hMN1 : (M : ℚ) ≤ (N_cal : ℚ) := by exact_mod_cast (by omega : M ≤ N_cal)
          nlinarith [ (by positivity : (0 : ℚ) ≤ (r : ℚ)) ]
        calc |(((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))) ^ (k - ℓ)| *
              |((intHasseDeriv (k - ℓ) P).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))| *
              |(padeAngle (polyT r M) (polyTA B M) 1 ℓ).eval (1 / (n₀ : ℚ))|
            ≤ ((r : ℚ) ^ (k - ℓ) * (2 * (2 * (N_cal : ℚ)) ^ (k - ℓ) * B₀)) *
                ((2 : ℚ) ^ M * (2 * (r : ℚ) * (N_cal : ℚ)) ^ ℓ) := by
              refine mul_le_mul (mul_le_mul hT_pow (hhasse_bound (k - ℓ)) (abs_nonneg _)
                (by positivity)) hG_N (abs_nonneg _) (by positivity)
          _ = 2 * ((2 * (r : ℚ) * (N_cal : ℚ)) ^ (k - ℓ) * (2 * (r : ℚ) * (N_cal : ℚ)) ^ ℓ) *
                (2 : ℚ) ^ M * B₀ := by
              rw [mul_pow, mul_pow]
              ring
          _ = 2 * (2 * (r : ℚ) * (N_cal : ℚ)) ^ k * (2 : ℚ) ^ M * B₀ := by
              rw [← pow_add, Nat.sub_add_cancel hle]
    _ = ((2 * (k + 1) * 2 ^ k : ℕ) : ℚ) * ((r : ℚ) * (N_cal : ℚ)) ^ k * (2 : ℚ) ^ M * B₀ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rw [mul_pow]
        ring
    _ ≤ ((4 ^ (k + 1) : ℕ) : ℚ) * ((r : ℚ) * (N_cal : ℚ)) ^ (k + 1) * (2 : ℚ) ^ M * B₀ := by
        have h4 : ((2 * (k + 1) * 2 ^ k : ℕ) : ℚ) ≤ ((4 ^ (k + 1) : ℕ) : ℚ) := by
          exact_mod_cast two_mul_succ_mul_two_pow_le_four_pow k
        have hrN1 : (1 : ℚ) ≤ (r : ℚ) * (N_cal : ℚ) := by
          have : 1 ≤ r * N_cal := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        have hpow_le : ((r : ℚ) * (N_cal : ℚ)) ^ k ≤ ((r : ℚ) * (N_cal : ℚ)) ^ (k + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (by positivity) hrN1
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul h4 hpow_le (by positivity) (by positivity))
            (by positivity))
          hB₀
    _ = (4 * (r : ℚ) * (N_cal : ℚ)) ^ (k + 1) * (2 : ℚ) ^ M * B₀ := by
        push_cast
        rw [mul_pow, mul_pow]
        ring

/-- **Lemma 5.1(2) (`lem:rank-angle`) — Formal power-series remainder identity**:
`∑_s P_{i_s}^{⟨k⟩}(X) ω_{i_s}(X) = (1 / k!) T(X)^k D^k (∑_s P_{i_s}(X) ω_{i_s}(X))`. -/
theorem lemma51_remainder_powerSeries {r M q : ℕ} (hr : 1 ≤ r)
    (B : Fin q → ℕ) (hBM : ∀ s, B s ≤ M) (P : Fin q → Polynomial ℤ) (k : ℕ) :
    ∑ s : Fin q,
        polyToPS (padeAngle (polyT r M) (polyTA (B s) M) (P s) k) * omegaSeries r (B s) =
      ((1 : ℚ) / (Nat.factorial k : ℚ)) •
        (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) ^ k *
          (PowerSeries.derivative^[k])
            (∑ s : Fin q, polyToPS ((P s).map (Int.castRingHom ℚ)) * omegaSeries r (B s))) := by
  have hiter_sum :
      ∀ (j : ℕ) (f : Fin q → PowerSeries ℚ),
        (PowerSeries.derivative^[j]) (∑ s : Fin q, f s) =
          ∑ s : Fin q, (PowerSeries.derivative^[j]) (f s) := by
    intro j
    induction j with
    | zero => simp
    | succ j ih =>
        intro f
        rw [← iterDeriv_ps_succ, ih, map_sum]
        refine Finset.sum_congr rfl fun s _ => iterDeriv_ps_succ j (f s)
  rw [hiter_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  unfold padeAngle
  rw [Polynomial.smul_eq_C_mul, map_mul, polyToPS_C, mul_assoc,
    padeScaledAngle_mul_omegaSeries hr (hBM s) (P s) k, PowerSeries.smul_eq_C_mul]

/-- **Proposition 2.4(4) — Remainder geometric tail bound**:
For any truncation level `L` of `R^{⟨k⟩}(1/n₀) = T(1/n₀)^k ∑_{v ≥ O+1} r_v binom(v, k) n₀^{-(v-k)}`
with `k ≤ a + m`, `8 * M ≤ N_cal ≤ n₀ < 2 * N_cal`, `|r_v| ≤ B₀ * (2 * M)^v`, and `3 * D ≤ O + 1`,
the absolute value is bounded by `2 * (2 * r * N_cal)^{a + m} * B₀ * (4 * M / N_cal)^{3 * D}`. -/
theorem prop24_remainder_partial_sum_bound {r M D O L N_cal n₀ a m k : ℕ}
    (hr : 1 ≤ r) (hM : 1 ≤ M) (hMN : 8 * M ≤ N_cal)
    (hn_low : N_cal ≤ n₀) (hn_high : n₀ < 2 * N_cal)
    (hk : k ≤ a + m) (hO : 3 * D ≤ O + 1) (hkO : k ≤ O + 1)
    (rCoeff : ℕ → ℚ) (B₀ : ℚ) (hB₀ : 0 ≤ B₀)
    (hrCoeff : ∀ v : ℕ, O + 1 ≤ v → |rCoeff v| ≤ B₀ * (2 * (M : ℚ)) ^ v) :
    |(((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))) ^ k *
        ∑ v ∈ Ico (O + 1) L,
          rCoeff v * (Nat.choose v k : ℚ) * (1 / (n₀ : ℚ)) ^ (v - k)| ≤
      2 * (2 * (r : ℚ) * (N_cal : ℚ)) ^ (a + m) * B₀ *
        ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (3 * D) := by
  have hn₀1 : 1 ≤ n₀ := by omega
  have hMn : M ≤ n₀ := by omega
  have hN1 : 1 ≤ N_cal := by omega
  have hn0Q_pos : (0 : ℚ) < (n₀ : ℚ) := Nat.cast_pos.mpr hn₀1
  have hNQ_pos : (0 : ℚ) < (N_cal : ℚ) := Nat.cast_pos.mpr hN1
  obtain ⟨hT0, hTr⟩ := eval_polyT_bounds hr hMn hn₀1
  have hT_pow :
      |(((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))) ^ k| ≤ (r : ℚ) ^ k := by
    rw [abs_of_nonneg (pow_nonneg hT0 k)]
    exact pow_le_pow_left₀ hT0 hTr k
  have h4M_half : (4 * (M : ℚ)) / (N_cal : ℚ) ≤ (1 : ℚ) / 2 := by
    rw [div_le_div_iff₀ hNQ_pos (by norm_num : (0 : ℚ) < 2)]
    have hQ : (8 * (M : ℚ)) ≤ (N_cal : ℚ) := by exact_mod_cast hMN
    linarith
  have h4M_le_one : (4 * (M : ℚ)) / (N_cal : ℚ) ≤ 1 := h4M_half.trans (by norm_num)
  by_cases hOL : O + 1 ≤ L
  · obtain ⟨t_len, rfl⟩ := Nat.exists_eq_add_of_le hOL
    clear hOL
    have hreindex :
        ∑ v ∈ Ico (O + 1) (O + 1 + t_len),
            |rCoeff v * (Nat.choose v k : ℚ) * (1 / (n₀ : ℚ)) ^ (v - k)| ≤
          (n₀ : ℚ) ^ k * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (O + 1) * 2 := by
      have hterm_le : ∀ v ∈ Ico (O + 1) (O + 1 + t_len),
          |rCoeff v * (Nat.choose v k : ℚ) * (1 / (n₀ : ℚ)) ^ (v - k)| ≤
            (n₀ : ℚ) ^ k * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (O + 1) *
              ((1 : ℚ) / 2) ^ (v - (O + 1)) := by
        intro v hv
        have hv_low : O + 1 ≤ v := (Finset.mem_Ico.mp hv).1
        have hkv : k ≤ v := hkO.trans hv_low
        rw [abs_mul, abs_mul]
        have hch : |(Nat.choose v k : ℚ)| ≤ (2 : ℚ) ^ v := by
          rw [abs_of_nonneg (by positivity)]
          exact_mod_cast nat_choose_le_two_pow v k
        have hpow_x : |(1 / (n₀ : ℚ)) ^ (v - k)| ≤ (n₀ : ℚ) ^ k / (N_cal : ℚ) ^ v := by
          rw [abs_of_nonneg (by positivity), one_div_pow]
          have hsplit : v = (v - k) + k := (Nat.sub_add_cancel hkv).symm
          have heq : (1 / (n₀ : ℚ) ^ (v - k)) = (n₀ : ℚ) ^ k / (n₀ : ℚ) ^ v := by
            field_simp [ne_of_gt hn0Q_pos]
            rw [← pow_add, Nat.sub_add_cancel hkv]
          rw [heq]
          have hN_le_n : (N_cal : ℚ) ^ v ≤ (n₀ : ℚ) ^ v :=
            pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn_low) v
          exact div_le_div_of_nonneg_left (by positivity) (pow_pos hNQ_pos v) hN_le_n
        calc |rCoeff v| * |(Nat.choose v k : ℚ)| * |(1 / (n₀ : ℚ)) ^ (v - k)|
            ≤ (B₀ * (2 * (M : ℚ)) ^ v) * (2 : ℚ) ^ v * ((n₀ : ℚ) ^ k / (N_cal : ℚ) ^ v) := by
              refine mul_le_mul (mul_le_mul (hrCoeff v hv_low) hch (abs_nonneg _) (by positivity))
                hpow_x (abs_nonneg _) (by positivity)
          _ = (n₀ : ℚ) ^ k * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ v := by
              rw [div_pow, mul_assoc B₀, ← mul_pow]
              have h22 : (2 * (M : ℚ) * 2) = 4 * (M : ℚ) := by ring
              rw [h22]
              field_simp [ne_of_gt hNQ_pos]
          _ = (n₀ : ℚ) ^ k * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (O + 1) *
                ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (v - (O + 1)) := by
              have hv_split : v = (O + 1) + (v - (O + 1)) := (Nat.add_sub_cancel' hv_low).symm
              conv_lhs => rw [hv_split, pow_add]
              ring
          _ ≤ (n₀ : ℚ) ^ k * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (O + 1) *
                ((1 : ℚ) / 2) ^ (v - (O + 1)) := by
              refine mul_le_mul_of_nonneg_left
                (pow_le_pow_left₀ (by positivity) h4M_half _) (by positivity)
      calc ∑ v ∈ Ico (O + 1) (O + 1 + t_len),
              |rCoeff v * (Nat.choose v k : ℚ) * (1 / (n₀ : ℚ)) ^ (v - k)|
          ≤ ∑ v ∈ Ico (O + 1) (O + 1 + t_len),
              (n₀ : ℚ) ^ k * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (O + 1) *
                ((1 : ℚ) / 2) ^ (v - (O + 1)) := Finset.sum_le_sum hterm_le
        _ = (n₀ : ℚ) ^ k * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (O + 1) *
              ∑ j ∈ range t_len, ((1 : ℚ) / 2) ^ j := by
            rw [← Finset.mul_sum, Finset.sum_Ico_eq_sum_range, Nat.add_sub_cancel_left]
            congr 1
            refine Finset.sum_congr rfl fun j _ => by simp
        _ ≤ (n₀ : ℚ) ^ k * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (O + 1) * 2 := by
            refine mul_le_mul_of_nonneg_left (geom_half_sum_le_two t_len) (by positivity)
    rw [abs_mul]
    have hsum_abs := (Finset.abs_sum_le_sum_abs _ _).trans hreindex
    have h2rN_k : (r : ℚ) ^ k * (n₀ : ℚ) ^ k ≤ (2 * (r : ℚ) * (N_cal : ℚ)) ^ (a + m) := by
      have hn_le : (n₀ : ℚ) ≤ 2 * (N_cal : ℚ) := by exact_mod_cast (le_of_lt hn_high)
      calc (r : ℚ) ^ k * (n₀ : ℚ) ^ k
          ≤ (r : ℚ) ^ k * (2 * (N_cal : ℚ)) ^ k :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (by positivity) hn_le k) (by positivity)
        _ = (2 * (r : ℚ) * (N_cal : ℚ)) ^ k := by rw [← mul_pow]; ring
        _ ≤ (2 * (r : ℚ) * (N_cal : ℚ)) ^ (a + m) := by
            have hbase1 : (1 : ℚ) ≤ 2 * (r : ℚ) * (N_cal : ℚ) := by
              have : 1 ≤ 2 * r * N_cal := Nat.mul_pos (Nat.mul_pos (by decide) hr) hN1
              exact_mod_cast this
            exact pow_le_pow_right₀ hbase1 hk
    have hexp_drop :
        ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (O + 1) ≤ ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (3 * D) := by
      obtain ⟨d_rem, hd_rem⟩ := Nat.exists_eq_add_of_le hO
      rw [hd_rem, pow_add]
      exact mul_le_of_le_one_right (by positivity) (pow_le_one₀ (by positivity) h4M_le_one)
    calc |(((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))) ^ k| *
          |∑ v ∈ Ico (O + 1) (O + 1 + t_len),
            rCoeff v * (Nat.choose v k : ℚ) * (1 / (n₀ : ℚ)) ^ (v - k)|
        ≤ (r : ℚ) ^ k *
            ((n₀ : ℚ) ^ k * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (O + 1) * 2) :=
          mul_le_mul hT_pow hsum_abs (abs_nonneg _) (by positivity)
      _ = 2 * ((r : ℚ) ^ k * (n₀ : ℚ) ^ k) * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (O + 1) := by
          ring
      _ ≤ 2 * (2 * (r : ℚ) * (N_cal : ℚ)) ^ (a + m) * B₀ *
            ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (3 * D) := by
          refine mul_le_mul ?_ hexp_drop (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ hB₀
          exact mul_le_mul_of_nonneg_left h2rN_k (by norm_num)
  · have hEmpty : Ico (O + 1) L = ∅ := Finset.Ico_eq_empty (by omega : ¬ O + 1 < L)
    rw [hEmpty]
    simp only [Finset.sum_empty, mul_zero, abs_zero]
    positivity

end PadeLean
