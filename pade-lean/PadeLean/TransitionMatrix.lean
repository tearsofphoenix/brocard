import Mathlib.Algebra.Polynomial.Derivative
import Mathlib.Algebra.Polynomial.Eval.Defs
import Mathlib.LinearAlgebra.Matrix.Block
import Mathlib.LinearAlgebra.Matrix.Adjugate
import Mathlib.Data.Fin.Tuple.Sort
import Mathlib.Tactic

namespace PadeLean

open Finset Polynomial

theorem poly_eval_sum {R : Type*} [CommSemiring R] {ι : Type*} (s : Finset ι)
    (f : ι → Polynomial R) (x : R) :
    (∑ i ∈ s, f i).eval x = ∑ i ∈ s, (f i).eval x := by
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s1 ha ih => simp [Finset.sum_insert ha, ih]

/-- `P_i^{[k]} = (T (d/dx + A_i))^k P_i ∈ ℤ[X]`. -/
noncomputable def padeBracket (T TA P : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => P
  | k + 1 => T * derivative (padeBracket T TA P k) + TA * padeBracket T TA P k

/-- `F_k = k! P_i^{⟨k⟩} = T^k (d/dx + A_i)^k P_i ∈ ℤ[X]`, satisfying
`F_{k+1} = T F'_k + (TA - k T') F_k`. -/
noncomputable def padeScaledAngle (T TA P : Polynomial ℤ) : ℕ → Polynomial ℤ
  | 0 => P
  | k + 1 =>
      T * derivative (padeScaledAngle T TA P k) +
        (TA - (k : ℤ) • derivative T) * padeScaledAngle T TA P k

/-- Nagata's alternate Padé polynomial `P_i^{⟨k⟩} = (1 / k!) F_k ∈ ℚ[X]`. -/
noncomputable def padeAngle (T TA P : Polynomial ℤ) (k : ℕ) : Polynomial ℚ :=
  ((1 : ℚ) / (Nat.factorial k : ℚ)) • Polynomial.map (Int.castRingHom ℚ) (padeScaledAngle T TA P k)

/-- Lower-triangular transition polynomial `c_{k,ℓ}(X) ∈ ℤ[X]` depending ONLY on `T`:
`(T (d/dx + A))^k = ∑_{ℓ=0}^k c_{k,ℓ} T^ℓ (d/dx + A)^ℓ`. -/
noncomputable def transCoeff (T : Polynomial ℤ) : ℕ → ℕ → Polynomial ℤ
  | 0, 0 => 1
  | 0, _ + 1 => 0
  | k + 1, 0 => T * derivative (transCoeff T k 0)
  | k + 1, ℓ + 1 =>
      T * derivative (transCoeff T k (ℓ + 1)) +
        (((ℓ + 1 : ℕ) : ℤ) • derivative T) * transCoeff T k (ℓ + 1) +
        transCoeff T k ℓ

theorem transCoeff_eq_zero_of_lt (T : Polynomial ℤ) :
    ∀ {k ℓ : ℕ}, k < ℓ → transCoeff T k ℓ = 0
  | 0, _ + 1, _ => rfl
  | k + 1, ℓ + 1, h => by
      have hkℓ : k < ℓ := Nat.lt_of_succ_lt_succ h
      have hkℓ1 : k < ℓ + 1 := Nat.lt_trans hkℓ (Nat.lt_succ_self ℓ)
      simp [transCoeff, transCoeff_eq_zero_of_lt T hkℓ, transCoeff_eq_zero_of_lt T hkℓ1]

theorem transCoeff_diag (T : Polynomial ℤ) : ∀ k : ℕ, transCoeff T k k = 1
  | 0 => rfl
  | k + 1 => by
      have hlt : k < k + 1 := Nat.lt_succ_self k
      simp [transCoeff, transCoeff_eq_zero_of_lt T hlt, transCoeff_diag T k]

theorem transCoeff_succ (T : Polynomial ℤ) (k ℓ : ℕ) :
    transCoeff T (k + 1) ℓ =
      T * derivative (transCoeff T k ℓ) +
        ((ℓ : ℤ) • derivative T) * transCoeff T k ℓ +
        (if ℓ = 0 then 0 else transCoeff T k (ℓ - 1)) := by
  cases ℓ with
  | zero => simp [transCoeff]
  | succ m => simp [transCoeff]

/-- Exact operator transition identity in `ℤ[X]`:
`P_i^{[k]} = ∑_{ℓ=0}^k c_{k,ℓ} (ℓ! P_i^{⟨ℓ⟩})`. -/
theorem padeBracket_eq_sum_transCoeff_mul_scaled (T TA P : Polynomial ℤ) :
    ∀ k : ℕ, padeBracket T TA P k = ∑ ℓ ∈ range (k + 1), transCoeff T k ℓ * padeScaledAngle T TA P ℓ
  | 0 => by simp [padeBracket, transCoeff, padeScaledAngle]
  | k + 1 => by
      rw [padeBracket, padeBracket_eq_sum_transCoeff_mul_scaled T TA P k]
      rw [map_sum, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_add_distrib]
      have hstep :
          ∑ ℓ ∈ range (k + 1),
              (T * derivative (transCoeff T k ℓ * padeScaledAngle T TA P ℓ) +
                TA * (transCoeff T k ℓ * padeScaledAngle T TA P ℓ)) =
            ∑ ℓ ∈ range (k + 1),
              (T * derivative (transCoeff T k ℓ) + ((ℓ : ℤ) • derivative T) * transCoeff T k ℓ) *
                padeScaledAngle T TA P ℓ +
            ∑ ℓ ∈ range (k + 1),
              transCoeff T k ℓ * padeScaledAngle T TA P (ℓ + 1) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [derivative_mul]
        dsimp [padeScaledAngle]
        simp only [zsmul_eq_mul]
        ring
      rw [hstep]
      have hfirst :
          ∑ ℓ ∈ range (k + 1),
              (T * derivative (transCoeff T k ℓ) + ((ℓ : ℤ) • derivative T) * transCoeff T k ℓ) *
                padeScaledAngle T TA P ℓ =
            ∑ ℓ ∈ range (k + 2),
              (T * derivative (transCoeff T k ℓ) + ((ℓ : ℤ) • derivative T) * transCoeff T k ℓ) *
                padeScaledAngle T TA P ℓ := by
        rw [Finset.sum_range_succ _ (k + 1)]
        have hzero : transCoeff T k (k + 1) = 0 := transCoeff_eq_zero_of_lt T (Nat.lt_succ_self k)
        rw [hzero]
        simp
      have hsecond :
          ∑ ℓ ∈ range (k + 1), transCoeff T k ℓ * padeScaledAngle T TA P (ℓ + 1) =
            ∑ ℓ ∈ range (k + 2),
              (if ℓ = 0 then 0 else transCoeff T k (ℓ - 1)) * padeScaledAngle T TA P ℓ := by
        rw [Finset.sum_range_succ' _ (k + 1)]
        simp
      rw [hfirst, hsecond, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun ℓ _ => ?_
      rw [transCoeff_succ T k ℓ]
      ring

theorem factorial_smul_padeAngle (T TA P : Polynomial ℤ) (ℓ : ℕ) :
    ((Nat.factorial ℓ : ℚ)) • padeAngle T TA P ℓ =
      Polynomial.map (Int.castRingHom ℚ) (padeScaledAngle T TA P ℓ) := by
  unfold padeAngle
  rw [smul_smul]
  have hfac : (Nat.factorial ℓ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero ℓ)
  rw [mul_one_div_cancel hfac, one_smul]

theorem padeBracket_map_eq_sum_padeAngle (T TA P : Polynomial ℤ) (k : ℕ) :
    Polynomial.map (Int.castRingHom ℚ) (padeBracket T TA P k) =
      ∑ ℓ ∈ range (k + 1),
        (((Nat.factorial ℓ : ℚ)) • Polynomial.map (Int.castRingHom ℚ) (transCoeff T k ℓ)) *
          padeAngle T TA P ℓ := by
  rw [padeBracket_eq_sum_transCoeff_mul_scaled, Polynomial.map_sum]
  refine Finset.sum_congr rfl fun ℓ _ => ?_
  rw [Polynomial.map_mul, ← factorial_smul_padeAngle T TA P ℓ, Algebra.mul_smul_comm,
    Algebra.smul_mul_assoc]

/-- Evaluated `L × L` transition matrix `M_{k,ℓ}(α) = ℓ! * c_{k,ℓ}(α)` (`L = a + q`). -/
noncomputable def transitionMatrix (T : Polynomial ℤ) (α : ℚ) (L : ℕ) :
    Matrix (Fin L) (Fin L) ℚ :=
  Matrix.of fun k ℓ =>
    (Nat.factorial (ℓ : ℕ) : ℚ) * ((transCoeff T (k : ℕ) (ℓ : ℕ)).eval₂ (Int.castRingHom ℚ) α)

theorem transitionMatrix_lowerTriangular (T : Polynomial ℤ) (α : ℚ) (L : ℕ) :
    (transitionMatrix T α L).BlockTriangular OrderDual.toDual := by
  intro k ℓ hlt
  have hkℓ : (k : ℕ) < (ℓ : ℕ) := hlt
  simp [transitionMatrix, transCoeff_eq_zero_of_lt T hkℓ]

theorem transitionMatrix_det (T : Polynomial ℤ) (α : ℚ) (L : ℕ) :
    (transitionMatrix T α L).det = ∏ ℓ : Fin L, (Nat.factorial (ℓ : ℕ) : ℚ) := by
  rw [Matrix.det_of_isLowerTriangular (transitionMatrix T α L)
    (transitionMatrix_lowerTriangular T α L)]
  refine Finset.prod_congr rfl fun ℓ _ => ?_
  simp [transitionMatrix, transCoeff_diag]

theorem transitionMatrix_det_ne_zero (T : Polynomial ℤ) (α : ℚ) (L : ℕ) :
    (transitionMatrix T α L).det ≠ 0 := by
  rw [transitionMatrix_det]
  refine Finset.prod_ne_zero_iff.mpr fun ℓ _ => ?_
  exact Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero (ℓ : ℕ))

theorem bracketEvalMatrix_eq_transitionMatrix_mul {q : ℕ}
    (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ) (α : ℚ) (L : ℕ) :
    (Matrix.of fun (k : Fin L) (s : Fin q) =>
        (padeBracket T (TA s) (P s) (k : ℕ)).eval₂ (Int.castRingHom ℚ) α) =
      transitionMatrix T α L *
        (Matrix.of fun (ℓ : Fin L) (s : Fin q) => (padeAngle T (TA s) (P s) (ℓ : ℕ)).eval α) := by
  ext k s
  simp only [Matrix.of_apply, Matrix.mul_apply, transitionMatrix]
  have hpoly := congr_arg (Polynomial.eval α) (padeBracket_map_eq_sum_padeAngle T (TA s) (P s) (k : ℕ))
  rw [Polynomial.eval_map] at hpoly
  rw [hpoly, poly_eval_sum]
  have hkL : (k : ℕ) + 1 ≤ L := k.isLt
  calc ∑ ℓ ∈ range ((k : ℕ) + 1),
        (((Nat.factorial ℓ : ℚ) • Polynomial.map (Int.castRingHom ℚ) (transCoeff T (k : ℕ) ℓ)) *
          padeAngle T (TA s) (P s) ℓ).eval α
      = ∑ ℓ ∈ range L,
          (Nat.factorial ℓ : ℚ) * (transCoeff T (k : ℕ) ℓ).eval₂ (Int.castRingHom ℚ) α *
            (padeAngle T (TA s) (P s) ℓ).eval α := by
        refine (Finset.sum_subset (Finset.range_mono hkL) fun ℓ _ hnot => ?_).trans ?_
        · have hkℓ : (k : ℕ) < ℓ := by
            simp only [Finset.mem_range, not_lt] at hnot
            omega
          simp [transCoeff_eq_zero_of_lt T hkℓ]
        · refine Finset.sum_congr rfl fun ℓ _ => ?_
          simp only [Polynomial.eval_mul, Polynomial.eval_smul, Polynomial.eval_map, smul_eq_mul]
    _ = ∑ ℓ : Fin L,
          (Nat.factorial (ℓ : ℕ) : ℚ) *
            (transCoeff T (k : ℕ) (ℓ : ℕ)).eval₂ (Int.castRingHom ℚ) α *
            (padeAngle T (TA s) (P s) (ℓ : ℕ)).eval α := by
        rw [← Fin.sum_univ_eq_sum_range]

theorem rank_transfer_left_inverse {q L : ℕ}
    (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ) (α : ℚ)
    (L_inv : Matrix (Fin q) (Fin L) ℚ)
    (hleft : L_inv *
      (Matrix.of fun (k : Fin L) (s : Fin q) =>
        (padeBracket T (TA s) (P s) (k : ℕ)).eval₂ (Int.castRingHom ℚ) α) = 1) :
    (L_inv * transitionMatrix T α L) *
      (Matrix.of fun (ℓ : Fin L) (s : Fin q) => (padeAngle T (TA s) (P s) (ℓ : ℕ)).eval α) = 1 := by
  rw [Matrix.mul_assoc, ← bracketEvalMatrix_eq_transitionMatrix_mul, hleft]

/-- Schur-complement extraction of `q` strictly increasing rows `0 ≤ k₀ < ... < k_{q-1} < L`
giving an invertible `q × q` submatrix whenever `A * B = 1`. -/
theorem exists_submatrix_det_ne_zero_of_left_inverse :
    ∀ {q L : ℕ} (A : Matrix (Fin q) (Fin L) ℚ) (B : Matrix (Fin L) (Fin q) ℚ),
      A * B = 1 → ∃ k : Fin q → Fin L, StrictMono k ∧ (B.submatrix k id).det ≠ 0
  | 0, L, _, B, _ => ⟨Fin.elim0, fun i => Fin.elim0 i, by simp⟩
  | q + 1, L, A, B, hAB => by
      have h00 : ∑ ℓ : Fin L, A 0 ℓ * B ℓ 0 = 1 := by
        simpa [Matrix.mul_apply] using congr_fun (congr_fun hAB 0) 0
      have hex0 : ∃ ℓ₀ : Fin L, B ℓ₀ 0 ≠ 0 := by
        by_contra hnone
        simp only [not_exists, not_ne_iff] at hnone
        simp [hnone] at h00
      obtain ⟨ℓ₀, hℓ₀⟩ := hex0
      let B1 : Matrix (Fin L) (Fin q) ℚ :=
        Matrix.of fun ℓ j => B ℓ j.succ - (B ℓ 0 / B ℓ₀ 0) * B ℓ₀ j.succ
      let A1 : Matrix (Fin q) (Fin L) ℚ :=
        Matrix.of fun i ℓ => A i.succ ℓ
      have hA1B1 : A1 * B1 = 1 := by
        ext i j
        have hij := congr_fun (congr_fun hAB i.succ) j.succ
        have hi0 := congr_fun (congr_fun hAB i.succ) 0
        simp only [Matrix.mul_apply, Matrix.one_apply, Fin.succ_inj, Fin.succ_ne_zero,
          ↓reduceIte] at hij hi0
        simp only [Matrix.mul_apply, Matrix.one_apply, A1, B1, Matrix.of_apply]
        have hcalc :
            ∑ ℓ : Fin L, A i.succ ℓ * (B ℓ j.succ - B ℓ 0 / B ℓ₀ 0 * B ℓ₀ j.succ) =
              (∑ ℓ : Fin L, A i.succ ℓ * B ℓ j.succ) -
                (∑ ℓ : Fin L, A i.succ ℓ * B ℓ 0) * (B ℓ₀ j.succ / B ℓ₀ 0) := by
          rw [Finset.sum_mul, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun ℓ _ => by ring
        rw [hcalc, hij, hi0, zero_mul, sub_zero]
      obtain ⟨k1, _, hk1_det⟩ := exists_submatrix_det_ne_zero_of_left_inverse A1 B1 hA1B1
      let k0 : Fin (q + 1) → Fin L := Fin.cons ℓ₀ k1
      let U : Matrix (Fin (q + 1)) (Fin (q + 1)) ℚ :=
        Matrix.of <| Fin.cases
          (Fin.cases 1 (fun _ => 0))
          (fun i => Fin.cases (- (B (k1 i) 0 / B ℓ₀ 0)) (fun j => if i = j then 1 else 0))
      have hU_lower : U.BlockTriangular OrderDual.toDual := by
        intro a b
        refine Fin.cases ?_ (fun i => ?_) a
        · refine Fin.cases ?_ (fun j => ?_) b
          · intro hlt
            exact False.elim (lt_irrefl (0 : Fin (q + 1)) hlt)
          · intro _
            simp [U]
        · refine Fin.cases ?_ (fun j => ?_) b
          · intro hlt
            have hab : (i.succ : ℕ) < 0 := hlt
            omega
          · intro hlt
            have hij : i ≠ j := by
              intro heq
              subst heq
              exact lt_irrefl i.succ hlt
            simp [U, hij]
      have hU_det : U.det = 1 := by
        rw [Matrix.det_of_isLowerTriangular U hU_lower]
        refine Finset.prod_eq_one fun a _ => ?_
        refine Fin.cases ?_ (fun i => ?_) a <;> simp [U]
      let M_prod : Matrix (Fin (q + 1)) (Fin (q + 1)) ℚ := U * B.submatrix k0 id
      have hM_col0 : ∀ i : Fin q, M_prod i.succ 0 = 0 := by
        intro i
        simp only [M_prod, Matrix.mul_apply, Fin.sum_univ_succ, U, k0, Matrix.of_apply,
          Matrix.submatrix_apply, id_eq, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
          Fin.cons_succ]
        have hsum :
            ∑ x : Fin q, (if i = x then (1 : ℚ) else 0) * B (k1 x) 0 = B (k1 i) 0 := by
          simp
        rw [hsum]
        field_simp [hℓ₀]
        ring
      have hM_sub :
          (Matrix.of fun (i j : Fin q) => M_prod i.succ j.succ) = B1.submatrix k1 id := by
        ext i j
        simp only [M_prod, Matrix.mul_apply, Fin.sum_univ_succ, U, k0, B1, Matrix.of_apply,
          Matrix.submatrix_apply, id_eq, Fin.cases_zero, Fin.cases_succ, Fin.cons_zero,
          Fin.cons_succ]
        have hsum :
            ∑ x : Fin q, (if i = x then (1 : ℚ) else 0) * B (k1 x) j.succ = B (k1 i) j.succ := by
          simp
        rw [hsum]
        ring
      have hM_det : M_prod.det = B ℓ₀ 0 * (B1.submatrix k1 id).det := by
        rw [Matrix.det_succ_column_zero]
        rw [Fin.sum_univ_succ]
        have htail :
            ∑ i : Fin q, (-1 : ℚ) ^ (i.succ : ℕ) * M_prod i.succ 0 *
                (M_prod.submatrix i.succ.succAbove Fin.succ).det = 0 := by
          refine Finset.sum_eq_zero fun i _ => ?_
          simp [hM_col0 i]
        rw [htail, add_zero]
        have h00M : M_prod 0 0 = B ℓ₀ 0 := by
          simp [M_prod, Matrix.mul_apply, Fin.sum_univ_succ, U, k0]
        have hsub0 : M_prod.submatrix (Fin.succAbove 0) Fin.succ = B1.submatrix k1 id := by
          ext i j
          simpa [Fin.succAbove_zero] using congr_fun (congr_fun hM_sub i) j
        rw [h00M, hsub0]
        simp
      have hk0_det : (B.submatrix k0 id).det ≠ 0 := by
        have hdet_eq : M_prod.det = U.det * (B.submatrix k0 id).det := Matrix.det_mul _ _
        rw [hU_det, one_mul] at hdet_eq
        rw [← hdet_eq, hM_det]
        exact mul_ne_zero hℓ₀ hk1_det
      have hk0_inj : Function.Injective k0 := by
        intro a b hab
        by_contra hne
        refine hk0_det ?_
        refine Matrix.det_zero_of_row_eq hne ?_
        ext j
        simp [hab]
      let σ : Fin (q + 1) ≃ Fin (q + 1) := Tuple.sort k0
      let k_sorted : Fin (q + 1) → Fin L := k0 ∘ σ
      have hmono : Monotone k_sorted := Tuple.monotone_sort k0
      have hinj : Function.Injective k_sorted := hk0_inj.comp σ.injective
      have hstrict : StrictMono k_sorted := hmono.strictMono_of_injective hinj
      have hsorted_det : (B.submatrix k_sorted id).det ≠ 0 := by
        have hsub_eq : B.submatrix k_sorted id = (B.submatrix k0 id).submatrix σ id := rfl
        rw [hsub_eq, Matrix.det_permute]
        have hsign : ((Equiv.Perm.sign σ : ℤ) : ℚ) ≠ 0 := by
          cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
          | inl h1 => simp [h1]
          | inr hm1 => simp [hm1]
        exact mul_ne_zero hsign hk0_det
      exact ⟨k_sorted, hstrict, hsorted_det⟩

end PadeLean
