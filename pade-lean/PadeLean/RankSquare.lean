import PadeLean.TransitionMatrix
import Mathlib.Algebra.Polynomial.Roots
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Tactic

namespace PadeLean

open Finset Polynomial

theorem map_intCast_ne_zero {f : Polynomial ℤ} (hf : f ≠ 0) :
    Polynomial.map (Int.castRingHom ℚ) f ≠ 0 := by
  intro h0
  apply hf
  ext n
  have hn := congr_arg (fun p : Polynomial ℚ => p.coeff n) h0
  simp only [Polynomial.coeff_map, Polynomial.coeff_zero] at hn
  exact Int.cast_injective hn

theorem padeBracket_zero_poly (T TA : Polynomial ℤ) : ∀ k : ℕ, padeBracket T TA 0 k = 0
  | 0 => rfl
  | k + 1 => by simp [padeBracket, padeBracket_zero_poly T TA k]

theorem natDegree_padeBracket_le (T TA P : Polynomial ℤ) (D M : ℕ) (hM : 1 ≤ M)
    (hT : T.natDegree ≤ M) (hTA : TA.natDegree ≤ M - 1) (hP : P.natDegree ≤ D) :
    ∀ k : ℕ, (padeBracket T TA P k).natDegree ≤ D + k * M
  | 0 => by simpa [padeBracket] using hP
  | k + 1 => by
      dsimp [padeBracket]
      rw [add_one_mul]
      have hk := natDegree_padeBracket_le T TA P D M hM hT hTA hP k
      refine (Polynomial.natDegree_add_le _ _).trans (max_le ?_ ?_)
      · by_cases hderiv : derivative (padeBracket T TA P k) = 0
        · simp [hderiv]
        · refine (Polynomial.natDegree_mul_le).trans ?_
          have hdeg_pos : 1 ≤ (padeBracket T TA P k).natDegree := by
            by_contra h0
            have hdeg0 : (padeBracket T TA P k).natDegree = 0 := by omega
            exact hderiv (Polynomial.derivative_of_natDegree_zero hdeg0)
          have hd : (derivative (padeBracket T TA P k)).natDegree ≤
              (padeBracket T TA P k).natDegree - 1 := Polynomial.natDegree_derivative_le _
          omega
      · refine (Polynomial.natDegree_mul_le).trans ?_
        omega

/-- Support-restricted `q × q` determinant polynomial `Δ̃_S(X) ∈ ℤ[X]`. -/
noncomputable def deltaTilde {q : ℕ} (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ) :
    Polynomial ℤ :=
  (Matrix.of fun (k : Fin q) (s : Fin q) => padeBracket T (TA s) (P s) (k : ℕ)).det

noncomputable def coeffM {q : ℕ} (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ)
    (t : Fin q) : ℕ → ℕ → Polynomial ℤ
  | 0, ℓ =>
      if h : ℓ < q then
        (Matrix.of fun (k : Fin q) (s : Fin q) =>
          padeBracket T (TA s) (P s) (k : ℕ)).adjugate t ⟨ℓ, h⟩
      else 0
  | J + 1, 0 => T * derivative (coeffM T TA P t J 0)
  | J + 1, ℓ + 1 =>
      T * derivative (coeffM T TA P t J (ℓ + 1)) + coeffM T TA P t J ℓ

theorem coeffM_eq_zero_of_ge {q : ℕ} (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ)
    (t : Fin q) : ∀ J ℓ : ℕ, J + q ≤ ℓ → coeffM T TA P t J ℓ = 0
  | 0, ℓ, h => by
      have hnot : ¬ ℓ < q := by omega
      simp [coeffM, hnot]
  | J + 1, 0, h => by
      have h0 : J + q ≤ 0 := by omega
      simp [coeffM, coeffM_eq_zero_of_ge T TA P t J 0 h0]
  | J + 1, ℓ + 1, h => by
      have h1 : J + q ≤ ℓ := by omega
      have h2 : J + q ≤ ℓ + 1 := by omega
      simp [coeffM, coeffM_eq_zero_of_ge T TA P t J ℓ h1,
        coeffM_eq_zero_of_ge T TA P t J (ℓ + 1) h2]

theorem coeffM_succ {q : ℕ} (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ)
    (t : Fin q) (J ℓ : ℕ) :
    coeffM T TA P t (J + 1) ℓ =
      T * derivative (coeffM T TA P t J ℓ) +
        (if ℓ = 0 then 0 else coeffM T TA P t J (ℓ - 1)) := by
  cases ℓ with
  | zero => simp [coeffM]
  | succ m => simp [coeffM]

noncomputable def coeffQ {q : ℕ} (T : Polynomial ℤ) (TA : Fin q → Polynomial ℤ)
    (t : Fin q) : ℕ → ℕ → Polynomial ℤ
  | 0, _ => 0
  | J + 1, j =>
      if j < J then
        T * (if j = 0 then 0 else coeffQ T TA t J (j - 1)) +
          T * derivative (coeffQ T TA t J j) +
          TA t * coeffQ T TA t J j
      else if j = J then
        T * (if J = 0 then 0 else coeffQ T TA t J (J - 1)) +
          (J : ℤ) • (T ^ J * derivative T) +
          T ^ J * TA t
      else 0

noncomputable def iterDeriv {R : Type*} [CommSemiring R] (j : ℕ) (f : Polynomial R) :
    Polynomial R :=
  (Polynomial.derivative^[j]) f

theorem iterDeriv_zero {R : Type*} [CommSemiring R] (f : Polynomial R) :
    iterDeriv 0 f = f := rfl

theorem iterDeriv_succ {R : Type*} [CommSemiring R] (j : ℕ) (f : Polynomial R) :
    derivative (iterDeriv j f) = iterDeriv (j + 1) f := by
  unfold iterDeriv
  rw [← Function.iterate_succ_apply' Polynomial.derivative j f]

theorem iterDeriv_succ_right {R : Type*} [CommSemiring R] (j : ℕ) (f : Polynomial R) :
    iterDeriv (j + 1) f = iterDeriv j (derivative f) := by
  unfold iterDeriv
  exact Function.iterate_succ_apply Polynomial.derivative j f

theorem iterDeriv_map {R S : Type*} [CommSemiring R] [CommSemiring S]
    (φ : R →+* S) (j : ℕ) (f : Polynomial R) :
    Polynomial.map φ (iterDeriv j f) = iterDeriv j (Polynomial.map φ f) := by
  induction j generalizing f with
  | zero => rfl
  | succ j ih =>
      rw [iterDeriv_succ_right, ih, ← Polynomial.derivative_map, ← iterDeriv_succ_right]

theorem eval_iterDeriv_eq_zero_of_pow_dvd (α : ℚ) :
    ∀ (n : ℕ) (f : Polynomial ℚ),
      (X - C α) ^ n ∣ f → ∀ j < n, (iterDeriv j f).eval α = 0
  | 0, _, _, j, hj => False.elim (Nat.not_lt_zero j hj)
  | n + 1, f, ⟨g, hf⟩, 0, _ => by
      subst hf
      simp [iterDeriv]
  | n + 1, f, ⟨g, hf⟩, j + 1, hj => by
      rw [iterDeriv_succ_right]
      refine eval_iterDeriv_eq_zero_of_pow_dvd α n (derivative f) ?_ j (Nat.lt_of_succ_lt_succ hj)
      subst hf
      rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero, mul_one]
      simp only [Nat.add_sub_cancel]
      refine ⟨C ((n + 1 : ℕ) : ℚ) * g + (X - C α) * derivative g, ?_⟩
      rw [pow_succ]
      ring

theorem eval_iterDeriv_pow_mul (α : ℚ) :
    ∀ (a : ℕ) (g : Polynomial ℚ),
      (iterDeriv a ((X - C α) ^ a * g)).eval α = (Nat.factorial a : ℚ) * g.eval α
  | 0, g => by simp [iterDeriv]
  | a + 1, g => by
      rw [iterDeriv_succ_right]
      have hderiv :
          derivative ((X - C α) ^ (a + 1) * g) =
            (X - C α) ^ a * (C ((a + 1 : ℕ) : ℚ) * g + (X - C α) * derivative g) := by
        rw [derivative_mul, derivative_pow, derivative_sub, derivative_X, derivative_C, sub_zero,
          mul_one, pow_succ]
        simp only [Nat.add_sub_cancel]
        ring
      rw [hderiv, eval_iterDeriv_pow_mul α a]
      simp [Nat.factorial_succ]
      ring

theorem eval_iterDeriv_rootMultiplicity {Δ : Polynomial ℚ} (hΔ : Δ ≠ 0) (α : ℚ) :
    (∀ j < Δ.rootMultiplicity α, (iterDeriv j Δ).eval α = 0) ∧
      (iterDeriv (Δ.rootMultiplicity α) Δ).eval α ≠ 0 := by
  set a := Δ.rootMultiplicity α with ha_def
  have hdvd : (X - C α) ^ a ∣ Δ := Polynomial.pow_rootMultiplicity_dvd Δ α
  refine ⟨fun j hj => eval_iterDeriv_eq_zero_of_pow_dvd α a Δ hdvd j hj, ?_⟩
  obtain ⟨g, hg⟩ := hdvd
  have hg_ne : g.eval α ≠ 0 := by
    intro hg0
    have hroot : (X - C α) ∣ g := Polynomial.dvd_iff_isRoot.mpr hg0
    obtain ⟨h, rfl⟩ := hroot
    have hdvd1 : (X - C α) ^ (a + 1) ∣ Δ := by
      refine ⟨h, ?_⟩
      rw [hg, pow_succ]
      ring
    rw [ha_def] at hdvd1
    exact (Polynomial.pow_rootMultiplicity_not_dvd hΔ α) hdvd1
  have heval_eq : (iterDeriv a Δ).eval α = (Nat.factorial a : ℚ) * g.eval α := by
    rw [hg, eval_iterDeriv_pow_mul α a g]
  rw [heval_eq]
  exact mul_ne_zero (Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero a)) hg_ne

/-- Pure `ℤ[X]` Cramer + `J`-induction identity of Lemma 4.3 (`lem:rank-square`). -/
theorem rank_square_poly_identity {q : ℕ} (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ)
    (t s : Fin q) :
    ∀ J : ℕ,
      ∑ ℓ ∈ range (J + q), coeffM T TA P t J ℓ * padeBracket T (TA s) (P s) ℓ =
        if t = s then
          T ^ J * iterDeriv J (deltaTilde T TA P) +
            ∑ j ∈ range J, iterDeriv j (deltaTilde T TA P) * coeffQ T TA t J j
        else 0
  | 0 => by
      let A : Matrix (Fin q) (Fin q) (Polynomial ℤ) :=
        Matrix.of fun k s1 => padeBracket T (TA s1) (P s1) (k : ℕ)
      have hadj := congr_fun (congr_fun (Matrix.adjugate_mul A) t) s
      simp only [Matrix.mul_apply, Matrix.smul_apply, Matrix.one_apply, smul_eq_mul,
        mul_ite, mul_one, mul_zero] at hadj
      rw [zero_add, ← Fin.sum_univ_eq_sum_range]
      have hlhs :
          (∑ ℓ : Fin q, coeffM T TA P t 0 (ℓ : ℕ) * padeBracket T (TA s) (P s) (ℓ : ℕ)) =
            ∑ ℓ : Fin q, A.adjugate t ℓ * A ℓ s := by
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        simp [coeffM, ℓ.isLt, A]
      rw [hlhs, hadj]
      by_cases hts : t = s
      · simp [hts, deltaTilde, A, iterDeriv]
      · simp [hts]
  | J + 1 => by
      have ih := rank_square_poly_identity T TA P t s J
      let Ls : Polynomial ℤ → Polynomial ℤ := fun g => T * derivative g + TA s * g
      have hLs := congr_arg Ls ih
      have hlhs :
          Ls (∑ ℓ ∈ range (J + q), coeffM T TA P t J ℓ * padeBracket T (TA s) (P s) ℓ) =
            ∑ ℓ ∈ range (J + 1 + q), coeffM T TA P t (J + 1) ℓ * padeBracket T (TA s) (P s) ℓ := by
        dsimp [Ls]
        rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
        have hsplit :
            ∑ ℓ ∈ range (J + q),
                (T * derivative (coeffM T TA P t J ℓ * padeBracket T (TA s) (P s) ℓ) +
                  TA s * (coeffM T TA P t J ℓ * padeBracket T (TA s) (P s) ℓ)) =
              ∑ ℓ ∈ range (J + q),
                (T * derivative (coeffM T TA P t J ℓ)) * padeBracket T (TA s) (P s) ℓ +
              ∑ ℓ ∈ range (J + q),
                coeffM T TA P t J ℓ * padeBracket T (TA s) (P s) (ℓ + 1) := by
          rw [← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun ℓ _ => ?_
          rw [derivative_mul]
          dsimp [padeBracket]
          ring
        rw [hsplit]
        have h1 :
            ∑ ℓ ∈ range (J + q),
                (T * derivative (coeffM T TA P t J ℓ)) * padeBracket T (TA s) (P s) ℓ =
              ∑ ℓ ∈ range (J + 1 + q),
                (T * derivative (coeffM T TA P t J ℓ)) * padeBracket T (TA s) (P s) ℓ := by
          have hlen : J + 1 + q = (J + q) + 1 := by omega
          rw [hlen, Finset.sum_range_succ]
          simp [coeffM_eq_zero_of_ge T TA P t J (J + q) (le_refl _)]
        have h2 :
            ∑ ℓ ∈ range (J + q), coeffM T TA P t J ℓ * padeBracket T (TA s) (P s) (ℓ + 1) =
              ∑ ℓ ∈ range (J + 1 + q),
                (if ℓ = 0 then 0 else coeffM T TA P t J (ℓ - 1)) *
                  padeBracket T (TA s) (P s) ℓ := by
          have hlen : J + 1 + q = (J + q) + 1 := by omega
          rw [hlen, Finset.sum_range_succ' _ (J + q)]
          simp
        rw [h1, h2, ← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [coeffM_succ]
        ring
      rw [hlhs] at hLs
      rw [hLs]
      by_cases hts : t = s
      · subst hts
        simp only [↓reduceIte]
        dsimp [Ls]
        have hlead :
            T * derivative (T ^ J * iterDeriv J (deltaTilde T TA P)) +
                TA t * (T ^ J * iterDeriv J (deltaTilde T TA P)) =
              T ^ (J + 1) * iterDeriv (J + 1) (deltaTilde T TA P) +
                iterDeriv J (deltaTilde T TA P) *
                  ((J : ℤ) • (T ^ J * derivative T) + T ^ J * TA t) := by
          cases J with
          | zero =>
              simp [iterDeriv_succ]
              ring
          | succ m =>
              rw [derivative_mul, derivative_pow, iterDeriv_succ]
              simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one,
                map_natCast, zsmul_eq_mul, Int.cast_add, Int.cast_natCast, Int.cast_one, pow_succ]
              ring
        have hsum :
            T * derivative (∑ j ∈ range J, iterDeriv j (deltaTilde T TA P) * coeffQ T TA t J j) +
                TA t * (∑ j ∈ range J, iterDeriv j (deltaTilde T TA P) * coeffQ T TA t J j) =
              ∑ j ∈ range J,
                iterDeriv j (deltaTilde T TA P) *
                  (T * derivative (coeffQ T TA t J j) + TA t * coeffQ T TA t J j) +
              ∑ j ∈ range J,
                iterDeriv (j + 1) (deltaTilde T TA P) * (T * coeffQ T TA t J j) := by
          rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib,
            ← Finset.sum_add_distrib]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [derivative_mul, iterDeriv_succ]
          ring
        have hshift :
            ∑ j ∈ range J, iterDeriv (j + 1) (deltaTilde T TA P) * (T * coeffQ T TA t J j) =
              ∑ j ∈ range J,
                iterDeriv j (deltaTilde T TA P) *
                  (T * (if j = 0 then 0 else coeffQ T TA t J (j - 1))) +
              iterDeriv J (deltaTilde T TA P) *
                (T * (if J = 0 then 0 else coeffQ T TA t J (J - 1))) := by
          cases J with
          | zero => simp
          | succ m =>
              have hss := Finset.sum_range_succ'
                (fun j => iterDeriv j (deltaTilde T TA P) *
                  (T * (if j = 0 then 0 else coeffQ T TA t (m + 1) (j - 1)))) (m + 1)
              simp only [Nat.succ_ne_zero, ↓reduceIte, Nat.add_sub_cancel, mul_zero,
                add_zero] at hss
              rw [Finset.sum_range_succ] at hss
              simpa [Nat.succ_ne_zero, Nat.add_sub_cancel, ite_mul, mul_ite, mul_zero] using hss.symm
        calc T * derivative (T ^ J * iterDeriv J (deltaTilde T TA P) +
                ∑ j ∈ range J, iterDeriv j (deltaTilde T TA P) * coeffQ T TA t J j) +
              TA t * (T ^ J * iterDeriv J (deltaTilde T TA P) +
                ∑ j ∈ range J, iterDeriv j (deltaTilde T TA P) * coeffQ T TA t J j)
            = (T * derivative (T ^ J * iterDeriv J (deltaTilde T TA P)) +
                TA t * (T ^ J * iterDeriv J (deltaTilde T TA P))) +
              (T * derivative (∑ j ∈ range J, iterDeriv j (deltaTilde T TA P) * coeffQ T TA t J j) +
                TA t * (∑ j ∈ range J, iterDeriv j (deltaTilde T TA P) * coeffQ T TA t J j)) := by
              rw [derivative_add]
              ring
          _ = T ^ (J + 1) * iterDeriv (J + 1) (deltaTilde T TA P) +
              ((∑ j ∈ range J,
                  iterDeriv j (deltaTilde T TA P) *
                    (T * (if j = 0 then 0 else coeffQ T TA t J (j - 1)) +
                      T * derivative (coeffQ T TA t J j) +
                      TA t * coeffQ T TA t J j)) +
                iterDeriv J (deltaTilde T TA P) *
                  (T * (if J = 0 then 0 else coeffQ T TA t J (J - 1)) +
                    (J : ℤ) • (T ^ J * derivative T) + T ^ J * TA t)) := by
              rw [hlead, hsum, hshift]
              have hcomb :
                  ∑ j ∈ range J,
                      iterDeriv j (deltaTilde T TA P) *
                        (T * derivative (coeffQ T TA t J j) + TA t * coeffQ T TA t J j) +
                    ∑ j ∈ range J,
                      iterDeriv j (deltaTilde T TA P) *
                        (T * (if j = 0 then 0 else coeffQ T TA t J (j - 1))) =
                  ∑ j ∈ range J,
                    iterDeriv j (deltaTilde T TA P) *
                      (T * (if j = 0 then 0 else coeffQ T TA t J (j - 1)) +
                        T * derivative (coeffQ T TA t J j) +
                        TA t * coeffQ T TA t J j) := by
                rw [← Finset.sum_add_distrib]
                refine Finset.sum_congr rfl fun j _ => by ring
              linear_combination hcomb
          _ = T ^ (J + 1) * iterDeriv (J + 1) (deltaTilde T TA P) +
                ∑ j ∈ range (J + 1), iterDeriv j (deltaTilde T TA P) * coeffQ T TA t (J + 1) j := by
              rw [Finset.sum_range_succ]
              congr 1
              congr 1
              · refine Finset.sum_congr rfl fun j hj => ?_
                have hjlt : j < J := Finset.mem_range.mp hj
                simp [coeffQ, hjlt]
              · simp [coeffQ]
      · simp [hts, Ls]

/-- **Lemma 4.3 (`lem:rank-square`) — Explicit left inverse of `(P_{i_s}^{[k]}(α))_{0 ≤ k < a+q, s}`**:
Whenever `Δ̃_S ≠ 0` and `T(α) ≠ 0`, setting `a = rootMultiplicity α Δ̃_S`, the `(a + q) × q`
evaluation matrix `(P_{i_s}^{[k]}(α))` has an explicit `ℚ`-left-inverse `L_inv * B = 1`. -/
theorem lemma43_rank_square_left_inverse {q : ℕ}
    (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ)
    (hΔ : deltaTilde T TA P ≠ 0) (α : ℚ)
    (hTα : T.eval₂ (Int.castRingHom ℚ) α ≠ 0) :
    let ΔQ := Polynomial.map (Int.castRingHom ℚ) (deltaTilde T TA P)
    let a := ΔQ.rootMultiplicity α
    ∃ L_inv : Matrix (Fin q) (Fin (a + q)) ℚ,
      L_inv *
        (Matrix.of fun (k : Fin (a + q)) (s : Fin q) =>
          (padeBracket T (TA s) (P s) (k : ℕ)).eval₂ (Int.castRingHom ℚ) α) = 1 := by
  intro ΔQ a
  have hΔQ : ΔQ ≠ 0 := map_intCast_ne_zero hΔ
  obtain ⟨hlow, hhigh⟩ := eval_iterDeriv_rootMultiplicity hΔQ α
  let denom : ℚ := (T.eval₂ (Int.castRingHom ℚ) α) ^ a * (iterDeriv a ΔQ).eval α
  have hdenom : denom ≠ 0 := mul_ne_zero (pow_ne_zero a hTα) hhigh
  refine ⟨Matrix.of fun t ℓ =>
    ((coeffM T TA P t a (ℓ : ℕ)).eval₂ (Int.castRingHom ℚ) α) / denom, ?_⟩
  ext t s
  simp only [Matrix.mul_apply, Matrix.of_apply, Matrix.one_apply]
  have hid := congr_arg (fun f : Polynomial ℤ => (Polynomial.map (Int.castRingHom ℚ) f).eval α)
    (rank_square_poly_identity T TA P t s a)
  have hlhs_eval :
      (Polynomial.map (Int.castRingHom ℚ)
        (∑ ℓ ∈ range (a + q), coeffM T TA P t a ℓ * padeBracket T (TA s) (P s) ℓ)).eval α =
      ∑ x : Fin (a + q),
        (coeffM T TA P t a (x : ℕ)).eval₂ (Int.castRingHom ℚ) α *
          (padeBracket T (TA s) (P s) (x : ℕ)).eval₂ (Int.castRingHom ℚ) α := by
    simp only [Polynomial.map_sum, poly_eval_sum, Polynomial.map_mul,
      Polynomial.eval_mul, Polynomial.eval_map]
    rw [← Fin.sum_univ_eq_sum_range]
  rw [hlhs_eval] at hid
  have hdiv :
      (∑ x : Fin (a + q),
          (coeffM T TA P t a (x : ℕ)).eval₂ (Int.castRingHom ℚ) α / denom *
            (padeBracket T (TA s) (P s) (x : ℕ)).eval₂ (Int.castRingHom ℚ) α) =
        (∑ x : Fin (a + q),
          (coeffM T TA P t a (x : ℕ)).eval₂ (Int.castRingHom ℚ) α *
            (padeBracket T (TA s) (P s) (x : ℕ)).eval₂ (Int.castRingHom ℚ) α) / denom := by
    rw [Finset.sum_div]
    refine Finset.sum_congr rfl fun x _ => by ring
  rw [hdiv, hid]
  by_cases hts : t = s
  · simp only [hts, ↓reduceIte]
    simp only [Polynomial.map_add, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_sum,
      Polynomial.eval_add, Polynomial.eval_mul, Polynomial.eval_pow, poly_eval_sum, iterDeriv_map]
    have hzero_sum :
        ∑ j ∈ range a, (iterDeriv j ΔQ).eval α *
            (Polynomial.map (Int.castRingHom ℚ) (coeffQ T TA s a j)).eval α = 0 := by
      refine Finset.sum_congr rfl (fun _ _ => rfl) |>.trans ?_
      refine Finset.sum_eq_zero fun j hj => ?_
      rw [hlow j (Finset.mem_range.mp hj), zero_mul]
    rw [hzero_sum, add_zero, Polynomial.eval_map]
    exact div_self hdenom
  · simp [hts]

/-- **Lemma 5.1(3) + Prop 2.4(1) (`lemma51_full_rank_submatrix`)**:
Combining Lemma 4.3, `TransitionMatrix.rank_transfer_left_inverse`, and Schur-complement row
extraction yields `q` strictly increasing derivative orders `0 ≤ k_0 < ... < k_{q-1} < a + q`
whose `q × q` Nagata-Padé evaluation matrix `P_{s, j} = P_{i_s}^{⟨k_j⟩}(α)` has `det ≠ 0`! -/
theorem lemma51_full_rank_submatrix {q : ℕ}
    (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ)
    (hΔ : deltaTilde T TA P ≠ 0) (α : ℚ)
    (hTα : T.eval₂ (Int.castRingHom ℚ) α ≠ 0) :
    let ΔQ := Polynomial.map (Int.castRingHom ℚ) (deltaTilde T TA P)
    let a := ΔQ.rootMultiplicity α
    ∃ k : Fin q → Fin (a + q),
      StrictMono k ∧
        (Matrix.of fun (s j : Fin q) =>
          (padeAngle T (TA s) (P s) (k j : ℕ)).eval α).det ≠ 0 := by
  intro ΔQ a
  obtain ⟨L_inv, hleft⟩ := lemma43_rank_square_left_inverse T TA P hΔ α hTα
  have hangle_left := rank_transfer_left_inverse T TA P α L_inv hleft
  obtain ⟨k, hstrict, hdet⟩ :=
    exists_submatrix_det_ne_zero_of_left_inverse (L_inv * transitionMatrix T α (a + q))
      (Matrix.of fun (ℓ : Fin (a + q)) (s : Fin q) => (padeAngle T (TA s) (P s) (ℓ : ℕ)).eval α)
      hangle_left
  refine ⟨k, hstrict, ?_⟩
  rw [← Matrix.det_transpose] at hdet
  have hmat_eq :
      (Matrix.of fun (s j : Fin q) => (padeAngle T (TA s) (P s) (k j : ℕ)).eval α) =
        ((Matrix.of fun (ℓ : Fin (a + q)) (s : Fin q) =>
          (padeAngle T (TA s) (P s) (ℓ : ℕ)).eval α).submatrix k id).transpose := by
    ext s j
    rfl
  rw [hmat_eq]
  exact hdet

end PadeLean
