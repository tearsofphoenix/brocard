import PadeLean.LinearIndependence
import PadeLean.RankSquare
import Mathlib.Tactic

namespace PadeLean

open Finset Polynomial

/-- Wronskian determinant `det (D^k y_s)_{0 ≤ k, s < q}` in `PowerSeries ℚ`. -/
noncomputable def wronskian {q : ℕ} (y : Fin q → PowerSeries ℚ) : PowerSeries ℚ :=
  (Matrix.of fun (k s : Fin q) => (PowerSeries.derivative^[k]) (y s)).det

theorem coeff_X_pow_mul :
    ∀ (d n : ℕ) (u : PowerSeries ℚ),
      PowerSeries.coeff n (PowerSeries.X ^ d * u) =
        if d ≤ n then PowerSeries.coeff (n - d) u else 0
  | 0, n, u => by simp
  | d + 1, 0, u => by
      rw [pow_succ', mul_assoc, PowerSeries.coeff_zero_X_mul]
      simp
  | d + 1, m + 1, u => by
      rw [pow_succ', mul_assoc, PowerSeries.coeff_succ_X_mul, coeff_X_pow_mul d m u]
      by_cases hdm : d ≤ m
      · have h1 : d + 1 ≤ m + 1 := Nat.succ_le_succ hdm
        simp [hdm, h1, Nat.succ_sub_succ]
      · have h1 : ¬ d + 1 ≤ m + 1 := by omega
        simp [hdm, h1]

theorem X_pow_mul_eq_zero_imp (d : ℕ) {g : PowerSeries ℚ}
    (h : PowerSeries.X ^ d * g = 0) : g = 0 := by
  ext n
  have hn := congr_arg (PowerSeries.coeff (n + d)) h
  have hle : d ≤ n + d := Nat.le_add_left d n
  simp only [coeff_X_pow_mul, hle, ↓reduceIte, Nat.add_sub_cancel, map_zero] at hn
  exact hn

/-- Every nonzero formal power series over `ℚ` factors as `X^d * u` with `u` invertible. -/
theorem exists_X_pow_mul_unit {f : PowerSeries ℚ} (hf : f ≠ 0) :
    ∃ (d : ℕ) (u : PowerSeries ℚ), IsUnit u ∧ f = PowerSeries.X ^ d * u := by
  classical
  have hex : ∃ n : ℕ, PowerSeries.coeff n f ≠ 0 := by
    by_contra hnone
    simp only [not_exists, not_ne_iff] at hnone
    apply hf
    ext n
    simpa using hnone n
  let d := Nat.find hex
  have hd : PowerSeries.coeff d f ≠ 0 := Nat.find_spec hex
  have hmin : ∀ m < d, PowerSeries.coeff m f = 0 := by
    intro m hm
    have := Nat.find_min hex hm
    simpa using this
  let u : PowerSeries ℚ := PowerSeries.mk fun n => PowerSeries.coeff (n + d) f
  have hu_unit : IsUnit u := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have h0 : PowerSeries.constantCoeff u = PowerSeries.coeff d f := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff]
      simp [u]
    rw [h0]
    exact IsUnit.mk0 _ hd
  refine ⟨d, u, hu_unit, ?_⟩
  ext n
  rw [coeff_X_pow_mul]
  by_cases hdn : d ≤ n
  · simp [hdn, u, Nat.sub_add_cancel hdn]
  · simp [hdn, hmin n (by omega)]

theorem iterDeriv_ps_succ (k : ℕ) (f : PowerSeries ℚ) :
    PowerSeries.derivative ((PowerSeries.derivative^[k]) f) =
      (PowerSeries.derivative^[k + 1]) f := by
  rw [← Function.iterate_succ_apply' PowerSeries.derivative k f]

/-- Iterated Leibniz rule for `PowerSeries.derivative`. -/
theorem iterDeriv_ps_mul (v f : PowerSeries ℚ) :
    ∀ k : ℕ,
      (PowerSeries.derivative^[k]) (v * f) =
        ∑ ℓ ∈ range (k + 1),
          ((Nat.choose k ℓ : ℚ) •
            ((PowerSeries.derivative^[k - ℓ]) v * (PowerSeries.derivative^[ℓ]) f))
  | 0 => by simp
  | k + 1 => by
      rw [← iterDeriv_ps_succ, iterDeriv_ps_mul v f k, map_sum]
      have hsplit :
          ∑ ℓ ∈ range (k + 1),
              PowerSeries.derivative
                ((Nat.choose k ℓ : ℚ) •
                  ((PowerSeries.derivative^[k - ℓ]) v * (PowerSeries.derivative^[ℓ]) f)) =
            ∑ ℓ ∈ range (k + 1),
              (Nat.choose k ℓ : ℚ) •
                ((PowerSeries.derivative^[k - ℓ + 1]) v * (PowerSeries.derivative^[ℓ]) f) +
            ∑ ℓ ∈ range (k + 1),
              (Nat.choose k ℓ : ℚ) •
                ((PowerSeries.derivative^[k - ℓ]) v * (PowerSeries.derivative^[ℓ + 1]) f) := by
        rw [← Finset.sum_add_distrib]
        refine Finset.sum_congr rfl fun ℓ _ => ?_
        rw [Derivation.map_smul, Derivation.leibniz PowerSeries.derivative]
        simp only [PowerSeries.smul_eq_C_mul, iterDeriv_ps_succ, smul_eq_mul]
        ring
      rw [hsplit]
      have h1 :
          ∑ ℓ ∈ range (k + 1),
              (Nat.choose k ℓ : ℚ) •
                ((PowerSeries.derivative^[k - ℓ + 1]) v * (PowerSeries.derivative^[ℓ]) f) =
            ∑ ℓ ∈ range (k + 2),
              (Nat.choose k ℓ : ℚ) •
                ((PowerSeries.derivative^[k + 1 - ℓ]) v * (PowerSeries.derivative^[ℓ]) f) := by
        rw [Finset.sum_range_succ _ (k + 1), Nat.choose_eq_zero_of_lt (Nat.lt_succ_self k)]
        simp only [Nat.cast_zero, zero_smul, add_zero]
        refine Finset.sum_congr rfl fun ℓ hℓ => ?_
        have hle : ℓ ≤ k := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        have hsub : k - ℓ + 1 = k + 1 - ℓ := by omega
        rw [hsub]
      have h2 :
          ∑ ℓ ∈ range (k + 1),
              (Nat.choose k ℓ : ℚ) •
                ((PowerSeries.derivative^[k - ℓ]) v * (PowerSeries.derivative^[ℓ + 1]) f) =
            ∑ ℓ ∈ range (k + 2),
              (if ℓ = 0 then (0 : ℚ) else (Nat.choose k (ℓ - 1) : ℚ)) •
                ((PowerSeries.derivative^[k + 1 - ℓ]) v * (PowerSeries.derivative^[ℓ]) f) := by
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
          rw [add_comm (Nat.choose k m : ℚ)]

theorem wronskian_mul_left {q : ℕ} (v : PowerSeries ℚ) (y : Fin q → PowerSeries ℚ) :
    wronskian (fun s => v * y s) = v ^ q * wronskian y := by
  let L : Matrix (Fin q) (Fin q) (PowerSeries ℚ) :=
    Matrix.of fun k ℓ =>
      if (ℓ : ℕ) ≤ (k : ℕ) then
        (Nat.choose (k : ℕ) (ℓ : ℕ) : ℚ) • (PowerSeries.derivative^[(k : ℕ) - (ℓ : ℕ)]) v
      else 0
  have hL_lower : L.BlockTriangular OrderDual.toDual := by
    intro k ℓ hlt
    have hkℓ : ¬ (ℓ : ℕ) ≤ (k : ℕ) := not_le.mpr hlt
    dsimp [L]
    simp only [hkℓ, ↓reduceIte]
  have hL_det : L.det = v ^ q := by
    rw [Matrix.det_of_isLowerTriangular L hL_lower]
    have hdiag : ∀ k : Fin q, L k k = v := fun k => by simp [L]
    simp [hdiag]
  have hmat :
      (Matrix.of fun (k s : Fin q) => (PowerSeries.derivative^[k]) (v * y s)) =
        L * (Matrix.of fun (ℓ s : Fin q) => (PowerSeries.derivative^[ℓ]) (y s)) := by
    apply Matrix.ext
    intro k s
    simp only [Matrix.of_apply, Matrix.mul_apply, L]
    rw [iterDeriv_ps_mul]
    have hk_le : (k : ℕ) + 1 ≤ q := k.isLt
    rw [Fin.sum_univ_eq_sum_range (fun ℓ =>
      (if ℓ ≤ (k : ℕ) then (Nat.choose (k : ℕ) ℓ : ℚ) • (PowerSeries.derivative^[(k : ℕ) - ℓ]) v
      else 0) * (PowerSeries.derivative^[ℓ]) (y s)) q]
    rw [← Finset.sum_subset (Finset.range_mono hk_le)]
    · refine Finset.sum_congr rfl fun ℓ hℓ => ?_
      have hle : ℓ ≤ (k : ℕ) := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
      simp [hle, PowerSeries.smul_eq_C_mul, mul_assoc]
    · intro ℓ _ hnot
      have hgt : ¬ ℓ ≤ (k : ℕ) := by
        simp only [Finset.mem_range, not_lt] at hnot
        omega
      simp [hgt]
  unfold wronskian
  rw [hmat, Matrix.det_mul, hL_det]

theorem derivative_ps_X : PowerSeries.derivative (PowerSeries.X : PowerSeries ℚ) = 1 := by
  rw [← polyToPS_X, derivative_polyToPS, Polynomial.derivative_X, map_one]

theorem derivative_ps_X_pow :
    ∀ d : ℕ,
      PowerSeries.X * PowerSeries.derivative ((PowerSeries.X : PowerSeries ℚ) ^ d) -
        (d : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ d) = 0
  | 0 => by simp
  | d + 1 => by
      have hd :
          PowerSeries.derivative ((PowerSeries.X : PowerSeries ℚ) ^ (d + 1)) =
            ((d + 1 : ℕ) : ℚ) • ((PowerSeries.X : PowerSeries ℚ) ^ d) := by
        rw [← polyToPS_X, ← map_pow, derivative_polyToPS, Polynomial.derivative_X_pow]
        simp only [map_mul, map_natCast, map_pow, polyToPS_X, PowerSeries.smul_eq_C_mul]
        push_cast
        simp
      rw [hd]
      simp only [PowerSeries.smul_eq_C_mul]
      push_cast
      rw [pow_succ']
      ring

theorem iterDeriv_X_mul_deriv_sub (d : ℕ) (f : PowerSeries ℚ) :
    ∀ k : ℕ,
      (PowerSeries.derivative^[k])
          (PowerSeries.X * PowerSeries.derivative f - (d : ℚ) • f) =
        PowerSeries.X * (PowerSeries.derivative^[k + 1]) f +
          ((k : ℚ) - (d : ℚ)) • (PowerSeries.derivative^[k]) f
  | 0 => by simp [sub_eq_add_neg]
  | k + 1 => by
      rw [← iterDeriv_ps_succ, iterDeriv_X_mul_deriv_sub d f k, map_add,
        Derivation.leibniz PowerSeries.derivative, Derivation.map_smul, derivative_ps_X]
      simp only [PowerSeries.smul_eq_C_mul, iterDeriv_ps_succ, map_sub, map_natCast, smul_eq_mul]
      push_cast
      ring

theorem euler_diff_eq_zero_iff (d : ℕ) (g : PowerSeries ℚ)
    (h : PowerSeries.X * PowerSeries.derivative g - (d : ℚ) • g = 0) :
    g = (PowerSeries.coeff d g) • (PowerSeries.X ^ d) := by
  have hcoeff : ∀ n : ℕ, n ≠ d → PowerSeries.coeff n g = 0 := by
    intro n hnd
    have hn := congr_arg (PowerSeries.coeff n) h
    cases n with
    | zero =>
        simp only [map_sub, PowerSeries.coeff_zero_X_mul, zero_sub,
          PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul, map_zero] at hn
        have hd0 : (d : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Ne.symm hnd)
        have : (d : ℚ) * PowerSeries.coeff 0 g = 0 := by linarith
        exact (mul_eq_zero.mp this).resolve_left hd0
    | succ m =>
        simp only [map_sub, PowerSeries.coeff_succ_X_mul, PowerSeries.coeff_derivative,
          PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul, map_zero] at hn
        have hdiff_ne : ((m : ℚ) + 1 - (d : ℚ)) ≠ 0 := by
          intro heq
          have : ((m + 1 : ℕ) : ℚ) = (d : ℚ) := by push_cast; linarith
          exact hnd (Nat.cast_injective this)
        have hfac : ((m : ℚ) + 1 - (d : ℚ)) * PowerSeries.coeff (m + 1) g = 0 := by
          linarith
        exact (mul_eq_zero.mp hfac).resolve_left hdiff_ne
  ext n
  rw [PowerSeries.smul_eq_C_mul, PowerSeries.coeff_C_mul, ← mul_one (PowerSeries.X ^ d),
    coeff_X_pow_mul]
  by_cases hnd : n = d
  · subst hnd
    simp
  · rw [hcoeff n hnd]
    by_cases hle : d ≤ n
    · have hsub_ne : n - d ≠ 0 := by omega
      have h0 : PowerSeries.coeff (n - d) (1 : PowerSeries ℚ) = 0 := by
        rcases Nat.exists_eq_succ_of_ne_zero hsub_ne with ⟨m, hm⟩
        rw [hm]
        simp
      simp only [hle, ↓reduceIte, h0, mul_zero]
    · simp only [hle, ↓reduceIte, mul_zero]

/-- **Wronskian Linear Dependence Theorem over `PowerSeries ℚ`**:
If `wronskian y = 0` for `y : Fin q → PowerSeries ℚ`, then `y_0, ..., y_{q-1}` satisfy a
nontrivial `ℚ`-linear relation `∑ s, c s • y s = 0`. -/
theorem wronskian_eq_zero_imp_linear_dep :
    ∀ {q : ℕ} (y : Fin q → PowerSeries ℚ),
      wronskian y = 0 → ∃ c : Fin q → ℚ, (∃ s, c s ≠ 0) ∧ ∑ s : Fin q, c s • y s = 0
  | 0, y, hw => by
      simp [wronskian] at hw
  | q + 1, y, hw => by
      by_cases hy0 : y 0 = 0
      · refine ⟨Fin.cons 1 (fun _ => 0), ⟨0, by simp⟩, ?_⟩
        rw [Fin.sum_univ_succ]
        simp [hy0]
      · obtain ⟨d, u, hu_unit, hy0_eq⟩ := exists_X_pow_mul_unit hy0
        obtain ⟨u_u, rfl⟩ := hu_unit
        let u_inv : PowerSeries ℚ := ↑u_u⁻¹
        let z : Fin (q + 1) → PowerSeries ℚ := fun s => u_inv * y s
        have hz0 : z 0 = PowerSeries.X ^ d := by
          dsimp [z, u_inv]
          rw [hy0_eq, ← mul_assoc, mul_comm (↑u_u⁻¹ : PowerSeries ℚ) (PowerSeries.X ^ d),
            mul_assoc, Units.inv_mul, mul_one]
        have hw_z : wronskian z = 0 := by
          dsimp [z]
          rw [wronskian_mul_left, hw, mul_zero]
        let w : Fin q → PowerSeries ℚ := fun j =>
          PowerSeries.X * PowerSeries.derivative (z j.succ) - (d : ℚ) • z j.succ
        let E : Matrix (Fin (q + 1)) (Fin (q + 1)) (PowerSeries ℚ) :=
          Matrix.of <| Fin.cases
            (Fin.cases 1 (fun _ => 0))
            (fun k => fun c =>
              if (c : ℕ) = (k : ℕ) then ((k : ℚ) - (d : ℚ)) • (1 : PowerSeries ℚ)
              else if c = k.succ then PowerSeries.X
              else 0)
        have hE_lower : E.BlockTriangular OrderDual.toDual := by
          intro a b
          refine Fin.cases ?_ (fun k => ?_) a
          · refine Fin.cases ?_ (fun j => ?_) b
            · intro hlt; exact False.elim (lt_irrefl (0 : Fin (q + 1)) hlt)
            · intro _; simp [E]
          · intro hlt
            have hkb : (k.succ : ℕ) < (b : ℕ) := hlt
            rw [Fin.val_succ] at hkb
            have hne1 : (b : ℕ) ≠ (k : ℕ) := by omega
            have hne2 : b ≠ k.succ := fun h => by subst h; rw [Fin.val_succ] at hkb; omega
            simp [E, hne1, hne2]
        have hE_det : E.det = PowerSeries.X ^ q := by
          rw [Matrix.det_of_isLowerTriangular E hE_lower, Fin.prod_univ_succ]
          have h00 : E 0 0 = 1 := by simp [E]
          have hsucc : ∀ k : Fin q, E k.succ k.succ = PowerSeries.X := by
            intro k
            simp [E]
          simp [h00, hsucc]
        let Mz : Matrix (Fin (q + 1)) (Fin (q + 1)) (PowerSeries ℚ) :=
          Matrix.of fun k s => (PowerSeries.derivative^[k]) (z s)
        let P_mat : Matrix (Fin (q + 1)) (Fin (q + 1)) (PowerSeries ℚ) := E * Mz
        have hP_row0 : ∀ s : Fin (q + 1), P_mat 0 s = z s := by
          intro s
          simp [P_mat, Matrix.mul_apply, Fin.sum_univ_succ, E, Mz]
        have hP_succ : ∀ (k : Fin q) (s : Fin (q + 1)),
            P_mat k.succ s =
              (PowerSeries.derivative^[k])
                (PowerSeries.X * PowerSeries.derivative (z s) - (d : ℚ) • z s) := by
          intro k s
          rw [iterDeriv_X_mul_deriv_sub]
          simp only [P_mat, Matrix.mul_apply, E, Mz, Matrix.of_apply, Fin.cases_succ]
          have hsum_split :
              ∑ x : Fin (q + 1),
                  (if (x : ℕ) = (k : ℕ) then ((k : ℚ) - (d : ℚ)) • (1 : PowerSeries ℚ)
                   else if x = k.succ then PowerSeries.X else 0) *
                    (PowerSeries.derivative^[x]) (z s) =
                (((k : ℚ) - (d : ℚ)) • (1 : PowerSeries ℚ)) *
                  (PowerSeries.derivative^[k.castSucc]) (z s) +
                PowerSeries.X * (PowerSeries.derivative^[k.succ]) (z s) := by
            have hk_ne : k.castSucc ≠ k.succ := by
              intro h
              have hv := congr_arg Fin.val h
              simp at hv
            rw [← Finset.add_sum_erase _ _ (Finset.mem_univ k.castSucc)]
            rw [← Finset.add_sum_erase _ _ (Finset.mem_erase.mpr ⟨hk_ne.symm, Finset.mem_univ k.succ⟩)]
            have hrest :
                ∑ x ∈ (Finset.univ.erase k.castSucc).erase k.succ,
                  (if (x : ℕ) = (k : ℕ) then ((k : ℚ) - (d : ℚ)) • (1 : PowerSeries ℚ)
                   else if x = k.succ then PowerSeries.X else 0) *
                    (PowerSeries.derivative^[x]) (z s) = 0 := by
              refine Finset.sum_eq_zero fun x hx => ?_
              have hx1 : x ≠ k.succ := (Finset.mem_erase.mp hx).1
              have hx2 : x ≠ k.castSucc := (Finset.mem_erase.mp (Finset.mem_erase.mp hx).2).1
              have hxv : (x : ℕ) ≠ (k : ℕ) := fun hv => hx2 (Fin.ext hv)
              simp [hxv, hx1]
            rw [hrest, add_zero]
            simp
          rw [hsum_split]
          simp only [Fin.val_castSucc, Fin.val_succ, PowerSeries.smul_eq_C_mul, mul_one]
          ring
        have hP_det : P_mat.det = PowerSeries.X ^ d * wronskian w := by
          rw [Matrix.det_succ_column_zero, Fin.sum_univ_succ]
          have hcol0 :
              ∑ k : Fin q,
                (-1 : PowerSeries ℚ) ^ (k.succ : ℕ) * P_mat k.succ 0 *
                  (P_mat.submatrix k.succ.succAbove Fin.succ).det = 0 := by
            refine Finset.sum_eq_zero fun k _ => ?_
            rw [hP_succ k 0, hz0, derivative_ps_X_pow d]
            have h0iter : (PowerSeries.derivative^[k]) (0 : PowerSeries ℚ) = 0 := by
              induction (k : ℕ) with
              | zero => rfl
              | succ m ihm => rw [← iterDeriv_ps_succ, ihm, map_zero]
            rw [h0iter]
            simp
          rw [hcol0, add_zero, hP_row0 0, hz0]
          have hsub :
              P_mat.submatrix (Fin.succAbove 0) Fin.succ =
                Matrix.of fun (k j : Fin q) => (PowerSeries.derivative^[k]) (w j) := by
            apply Matrix.ext
            intro k j
            simpa [Fin.succAbove_zero, w] using hP_succ k j.succ
          rw [hsub]
          simp [wronskian]
        have hw_w : wronskian w = 0 := by
          have hdet_mul : P_mat.det = E.det * wronskian z := Matrix.det_mul E Mz
          rw [hw_z, mul_zero, hP_det] at hdet_mul
          exact X_pow_mul_eq_zero_imp d hdet_mul
        obtain ⟨c', ⟨j₀, hj₀⟩, hsum_w⟩ := wronskian_eq_zero_imp_linear_dep w hw_w
        let g : PowerSeries ℚ := ∑ j : Fin q, c' j • z j.succ
        have hg_euler : PowerSeries.X * PowerSeries.derivative g - (d : ℚ) • g = 0 := by
          dsimp [g]
          rw [map_sum, Finset.mul_sum, Finset.smul_sum, ← Finset.sum_sub_distrib, ← hsum_w]
          refine Finset.sum_congr rfl fun j _ => ?_
          rw [Derivation.map_smul]
          simp only [w, PowerSeries.smul_eq_C_mul]
          ring
        set c0 := PowerSeries.coeff d g
        have hg_eq : g = c0 • z 0 := by
          rw [hz0]
          exact euler_diff_eq_zero_iff d g hg_euler
        let c : Fin (q + 1) → ℚ := Fin.cons (- c0) c'
        refine ⟨c, ⟨j₀.succ, by simpa [c] using hj₀⟩, ?_⟩
        have hz_rel : ∑ s : Fin (q + 1), c s • z s = 0 := by
          rw [Fin.sum_univ_succ]
          change (- c0) • z 0 + g = 0
          rw [hg_eq, neg_smul, neg_add_cancel]
        have hy_rel : (↑u_u : PowerSeries ℚ) * (∑ s : Fin (q + 1), c s • z s) = 0 := by
          rw [hz_rel, mul_zero]
        rw [Finset.mul_sum] at hy_rel
        rw [← hy_rel]
        refine Finset.sum_congr rfl fun s _ => ?_
        dsimp [z, u_inv]
        simp only [PowerSeries.smul_eq_C_mul]
        calc PowerSeries.C (c s) * y s
            = PowerSeries.C (c s) * ((↑u_u * ↑u_u⁻¹ : PowerSeries ℚ) * y s) := by
              rw [Units.mul_inv, one_mul]
          _ = (↑u_u : PowerSeries ℚ) * (PowerSeries.C (c s) * (↑u_u⁻¹ * y s)) := by ring

theorem deltaTilde_eq_det_padeScaledAngle {q : ℕ}
    (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ) :
    deltaTilde T TA P =
      (Matrix.of fun (k s : Fin q) => padeScaledAngle T (TA s) (P s) (k : ℕ)).det := by
  let Cmat : Matrix (Fin q) (Fin q) (Polynomial ℤ) :=
    Matrix.of fun k ℓ => transCoeff T (k : ℕ) (ℓ : ℕ)
  have hC_lower : Cmat.BlockTriangular OrderDual.toDual := by
    intro k ℓ hlt
    have hkℓ : (k : ℕ) < (ℓ : ℕ) := hlt
    simp [Cmat, transCoeff_eq_zero_of_lt T hkℓ]
  have hC_det : Cmat.det = 1 := by
    rw [Matrix.det_of_isLowerTriangular Cmat hC_lower]
    refine Finset.prod_eq_one fun k _ => ?_
    simp [Cmat, transCoeff_diag]
  have hmul :
      (Matrix.of fun (k s : Fin q) => padeBracket T (TA s) (P s) (k : ℕ)) =
        Cmat * (Matrix.of fun (ℓ s : Fin q) => padeScaledAngle T (TA s) (P s) (ℓ : ℕ)) := by
    apply Matrix.ext
    intro k s
    simp only [Matrix.of_apply, Matrix.mul_apply, Cmat]
    rw [padeBracket_eq_sum_transCoeff_mul_scaled,
      Fin.sum_univ_eq_sum_range (fun ℓ => transCoeff T (k : ℕ) ℓ * padeScaledAngle T (TA s) (P s) ℓ) q]
    have hk_le : (k : ℕ) + 1 ≤ q := k.isLt
    rw [← Finset.sum_subset (Finset.range_mono hk_le)]
    intro ℓ _ hnot
    have hkℓ : (k : ℕ) < ℓ := by
      simp only [Finset.mem_range, not_lt] at hnot
      omega
    simp [transCoeff_eq_zero_of_lt T hkℓ]
  unfold deltaTilde
  rw [hmul, Matrix.det_mul, hC_det, one_mul]

theorem polyToPS_T_deriv_step (T TA F : Polynomial ℤ) (ω : PowerSeries ℚ)
    (hode : polyToPS (T.map (Int.castRingHom ℚ)) * PowerSeries.derivative ω =
      polyToPS (TA.map (Int.castRingHom ℚ)) * ω) :
    polyToPS (T.map (Int.castRingHom ℚ)) *
        PowerSeries.derivative (polyToPS (F.map (Int.castRingHom ℚ)) * ω) =
      polyToPS ((T * derivative F + TA * F).map (Int.castRingHom ℚ)) * ω := by
  have hleib :
      PowerSeries.derivative (polyToPS (F.map (Int.castRingHom ℚ)) * ω) =
        polyToPS (F.map (Int.castRingHom ℚ)) * PowerSeries.derivative ω +
          ω * PowerSeries.derivative (polyToPS (F.map (Int.castRingHom ℚ))) := by
    simp [PowerSeries.derivative.leibniz, smul_eq_mul]
  rw [hleib, derivative_polyToPS, Polynomial.derivative_map]
  have hmap :
      polyToPS ((T * derivative F + TA * F).map (Int.castRingHom ℚ)) =
        polyToPS (T.map (Int.castRingHom ℚ)) * polyToPS ((derivative F).map (Int.castRingHom ℚ)) +
          polyToPS (TA.map (Int.castRingHom ℚ)) * polyToPS (F.map (Int.castRingHom ℚ)) := by
    simp [Polynomial.map_add, Polynomial.map_mul, map_add, map_mul]
  rw [hmap]
  calc polyToPS (T.map (Int.castRingHom ℚ)) *
        (polyToPS (F.map (Int.castRingHom ℚ)) * PowerSeries.derivative ω +
          ω * polyToPS ((derivative F).map (Int.castRingHom ℚ)))
      = polyToPS (F.map (Int.castRingHom ℚ)) *
          (polyToPS (T.map (Int.castRingHom ℚ)) * PowerSeries.derivative ω) +
          polyToPS (T.map (Int.castRingHom ℚ)) *
            polyToPS ((derivative F).map (Int.castRingHom ℚ)) * ω := by ring
    _ = polyToPS (F.map (Int.castRingHom ℚ)) * (polyToPS (TA.map (Int.castRingHom ℚ)) * ω) +
          polyToPS (T.map (Int.castRingHom ℚ)) *
            polyToPS ((derivative F).map (Int.castRingHom ℚ)) * ω := by rw [hode]
    _ = (polyToPS (T.map (Int.castRingHom ℚ)) * polyToPS ((derivative F).map (Int.castRingHom ℚ)) +
          polyToPS (TA.map (Int.castRingHom ℚ)) * polyToPS (F.map (Int.castRingHom ℚ))) * ω := by
        ring

theorem polyToPS_T_pow_deriv (T : Polynomial ℤ) :
    ∀ k : ℕ,
      polyToPS (T.map (Int.castRingHom ℚ)) *
          PowerSeries.derivative (polyToPS (T.map (Int.castRingHom ℚ)) ^ k) =
        polyToPS (((k : ℤ) • derivative T).map (Int.castRingHom ℚ)) *
          polyToPS (T.map (Int.castRingHom ℚ)) ^ k
  | 0 => by simp
  | m + 1 => by
      have h1 : polyToPS (T.map (Int.castRingHom ℚ)) ^ (m + 1) =
          polyToPS ((T ^ (m + 1)).map (Int.castRingHom ℚ)) := by
        simp [Polynomial.map_pow, map_pow]
      have h2 :
          derivative (T ^ (m + 1)) = ((m + 1 : ℕ) : ℤ) • (T ^ m * derivative T) := by
        rw [Polynomial.derivative_pow]
        simp only [Nat.add_sub_cancel, Nat.cast_add, Nat.cast_one, map_add, map_one,
          map_natCast, zsmul_eq_mul, Int.cast_add, Int.cast_natCast, Int.cast_one]
        ring
      rw [h1, derivative_polyToPS, Polynomial.derivative_map, h2]
      simp only [zsmul_eq_mul, Polynomial.map_mul, Polynomial.map_pow, Polynomial.map_intCast,
        map_mul, map_pow, map_intCast, pow_succ']
      ring

/-- Abstract power-series operator identity: whenever `T * D(ω) = TA * ω`,
`F_k(X) * ω = T(X)^k * D^k(P(X) * ω)` in `PowerSeries ℚ`. -/
theorem padeScaledAngle_mul_omega_of_ode (T TA P : Polynomial ℤ) (ω : PowerSeries ℚ)
    (hode : polyToPS (T.map (Int.castRingHom ℚ)) * PowerSeries.derivative ω =
      polyToPS (TA.map (Int.castRingHom ℚ)) * ω) :
    ∀ k : ℕ,
      polyToPS ((padeScaledAngle T TA P k).map (Int.castRingHom ℚ)) * ω =
        polyToPS (T.map (Int.castRingHom ℚ)) ^ k *
          (PowerSeries.derivative^[k]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω)
  | 0 => by simp [padeScaledAngle]
  | k + 1 => by
      have ih := padeScaledAngle_mul_omega_of_ode T TA P ω hode k
      have hdiff := congr_arg (fun g => polyToPS (T.map (Int.castRingHom ℚ)) * PowerSeries.derivative g) ih
      rw [polyToPS_T_deriv_step T TA (padeScaledAngle T TA P k) ω hode] at hdiff
      have hrhs :
          polyToPS (T.map (Int.castRingHom ℚ)) *
              PowerSeries.derivative
                (polyToPS (T.map (Int.castRingHom ℚ)) ^ k *
                  (PowerSeries.derivative^[k]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω)) =
            polyToPS (((k : ℤ) • derivative T * padeScaledAngle T TA P k).map (Int.castRingHom ℚ)) * ω +
              polyToPS (T.map (Int.castRingHom ℚ)) ^ (k + 1) *
                (PowerSeries.derivative^[k + 1]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω) := by
        have hleib :
            PowerSeries.derivative
              (polyToPS (T.map (Int.castRingHom ℚ)) ^ k *
                (PowerSeries.derivative^[k]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω)) =
              polyToPS (T.map (Int.castRingHom ℚ)) ^ k *
                  PowerSeries.derivative
                    ((PowerSeries.derivative^[k]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω)) +
                (PowerSeries.derivative^[k]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω) *
                  PowerSeries.derivative (polyToPS (T.map (Int.castRingHom ℚ)) ^ k) := by
          simp [PowerSeries.derivative.leibniz, smul_eq_mul]
        rw [hleib, iterDeriv_ps_succ, mul_add]
        have hk_part :
            polyToPS (T.map (Int.castRingHom ℚ)) *
                ((PowerSeries.derivative^[k]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω) *
                  PowerSeries.derivative (polyToPS (T.map (Int.castRingHom ℚ)) ^ k)) =
              polyToPS (((k : ℤ) • derivative T * padeScaledAngle T TA P k).map (Int.castRingHom ℚ)) * ω := by
          calc polyToPS (T.map (Int.castRingHom ℚ)) *
                ((PowerSeries.derivative^[k]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω) *
                  PowerSeries.derivative (polyToPS (T.map (Int.castRingHom ℚ)) ^ k))
              = (polyToPS (T.map (Int.castRingHom ℚ)) *
                  PowerSeries.derivative (polyToPS (T.map (Int.castRingHom ℚ)) ^ k)) *
                  (PowerSeries.derivative^[k]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω) := by ring
            _ = polyToPS (((k : ℤ) • derivative T).map (Int.castRingHom ℚ)) *
                  (polyToPS (T.map (Int.castRingHom ℚ)) ^ k *
                    (PowerSeries.derivative^[k]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω)) := by
                rw [polyToPS_T_pow_deriv T k]
                ring
            _ = polyToPS (((k : ℤ) • derivative T).map (Int.castRingHom ℚ)) *
                  (polyToPS ((padeScaledAngle T TA P k).map (Int.castRingHom ℚ)) * ω) := by
                rw [← ih]
            _ = polyToPS (((k : ℤ) • derivative T * padeScaledAngle T TA P k).map (Int.castRingHom ℚ)) * ω := by
                simp [Polynomial.map_mul, map_mul, mul_assoc]
        rw [hk_part, pow_succ']
        ring
      rw [hrhs] at hdiff
      rw [padeScaledAngle]
      have hpoly_eq :
          T * derivative (padeScaledAngle T TA P k) +
              (TA - (k : ℤ) • derivative T) * padeScaledAngle T TA P k =
            (T * derivative (padeScaledAngle T TA P k) + TA * padeScaledAngle T TA P k) -
              ((k : ℤ) • derivative T * padeScaledAngle T TA P k) := by ring
      rw [hpoly_eq, Polynomial.map_sub, map_sub, sub_mul, hdiff, add_sub_cancel_left]

theorem padeScaledAngle_mul_omegaSeries {r B M : ℕ} (hr : 1 ≤ r) (hBM : B ≤ M)
    (P : Polynomial ℤ) (k : ℕ) :
    polyToPS ((padeScaledAngle (polyT r M) (polyTA B M) P k).map (Int.castRingHom ℚ)) *
        omegaSeries r B =
      polyToPS ((polyT r M).map (Int.castRingHom ℚ)) ^ k *
        (PowerSeries.derivative^[k])
          (polyToPS (P.map (Int.castRingHom ℚ)) * omegaSeries r B) :=
  padeScaledAngle_mul_omega_of_ode (polyT r M) (polyTA B M) P (omegaSeries r B)
    (polyT_mul_derivative_omegaSeries hr M hBM) k

/-- **Lemma 4.2 (`lem:det-nonzero`) — Nonvanishing of `Δ̃_S`**:
For `r ≥ 2`, strictly increasing exponents `B : Fin q → ℕ` (`B s = β_{i_s} - 1 ≤ M`),
and active support polynomials `P s ≠ 0` (`∀ s`), `deltaTilde` is not identically zero! -/
theorem deltaTilde_ne_zero {r M q : ℕ} (hr : 2 ≤ r)
    (B : Fin q → ℕ) (hB_inj : Function.Injective B) (hBM : ∀ s, B s ≤ M)
    (P : Fin q → Polynomial ℤ) (hP : ∀ s, P s ≠ 0) :
    deltaTilde (polyT r M) (fun s => polyTA (B s) M) P ≠ 0 := by
  intro hΔ0
  have hr1 : 1 ≤ r := by omega
  let T := polyT r M
  let TA : Fin q → Polynomial ℤ := fun s => polyTA (B s) M
  let TPS := polyToPS (T.map (Int.castRingHom ℚ))
  let y : Fin q → PowerSeries ℚ := fun s =>
    polyToPS ((P s).map (Int.castRingHom ℚ)) * omegaSeries r (B s)
  have hmat_eq :
      (Matrix.of fun (k s : Fin q) =>
          polyToPS ((padeScaledAngle T (TA s) (P s) (k : ℕ)).map (Int.castRingHom ℚ))) *
        Matrix.diagonal (fun s : Fin q => omegaSeries r (B s)) =
      Matrix.diagonal (fun k : Fin q => TPS ^ (k : ℕ)) *
        (Matrix.of fun (k s : Fin q) => (PowerSeries.derivative^[k]) (y s)) := by
    apply Matrix.ext
    intro k s
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply]
    exact padeScaledAngle_mul_omegaSeries hr1 (hBM s) (P s) (k : ℕ)
  have hdet_ps := congr_arg Matrix.det hmat_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hdet_ps
  have hdet_lhs :
      (Matrix.of fun (k s : Fin q) =>
          polyToPS ((padeScaledAngle T (TA s) (P s) (k : ℕ)).map (Int.castRingHom ℚ))).det =
        polyToPS ((deltaTilde T TA P).map (Int.castRingHom ℚ)) := by
    rw [deltaTilde_eq_det_padeScaledAngle]
    let φ : Polynomial ℤ →+* PowerSeries ℚ := polyToPS.comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have hmap := (RingHom.map_det φ
      (Matrix.of fun (k s : Fin q) => padeScaledAngle T (TA s) (P s) (k : ℕ))).symm
    refine Eq.trans ?_ hmap
    congr 1
  rw [hdet_lhs, hΔ0, Polynomial.map_zero, map_zero, zero_mul] at hdet_ps
  have hTPS_unit : IsUnit TPS := by
    rw [PowerSeries.isUnit_iff_constantCoeff]
    have hc0 : PowerSeries.constantCoeff TPS = (r : ℚ) := by
      rw [← PowerSeries.coeff_zero_eq_constantCoeff, coeff_polyToPS,
        Polynomial.coeff_zero_eq_eval_zero]
      dsimp [T]
      unfold polyT denomProd denomFactor
      simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod, Polynomial.map_sub,
        Polynomial.map_one, Polynomial.map_X, apply_intCastRingHom, Int.cast_natCast,
        Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
      have hp1 : ∏ x ∈ Ico 1 (M + 1), ((1 : Polynomial ℚ) - C (x : ℚ) * X).eval 0 = 1 :=
        Finset.prod_eq_one fun x _ => by simp
      rw [hp1, mul_one]
    rw [hc0]
    exact IsUnit.mk0 (r : ℚ) (Nat.cast_ne_zero.mpr (by omega))
  have hprod_unit : IsUnit (∏ k : Fin q, TPS ^ (k : ℕ)) :=
    Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
      (fun k _ => hTPS_unit.pow (k : ℕ))
  obtain ⟨uT, huT⟩ := hprod_unit
  have hw0 : wronskian y = 0 := by
    change 0 = (∏ k : Fin q, TPS ^ (k : ℕ)) * wronskian y at hdet_ps
    rw [← huT] at hdet_ps
    have := congr_arg (fun g => (↑uT⁻¹ : PowerSeries ℚ) * g) hdet_ps.symm
    simpa [← mul_assoc] using this
  obtain ⟨c, ⟨s₀, hs₀⟩, hrel⟩ := wronskian_eq_zero_imp_linear_dep y hw0
  have hpoly_rel :
      ∑ s : Fin q, polyToPS (C (c s) * (P s).map (Int.castRingHom ℚ)) * omegaSeries r (B s) = 0 := by
    rw [← hrel]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [y]
    simp only [PowerSeries.smul_eq_C_mul, map_mul, polyToPS_C, mul_assoc]
  have hall0 := linear_independent_omegaSeries hr B hB_inj
    (fun s => C (c s) * (P s).map (Int.castRingHom ℚ)) hpoly_rel
  have hs₀_eq := hall0 s₀
  have hC_ne : (C (c s₀) : Polynomial ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hs₀
  have hPs₀_ne : (P s₀).map (Int.castRingHom ℚ) ≠ 0 := map_intCast_ne_zero (hP s₀)
  exact mul_ne_zero hC_ne hPs₀_ne hs₀_eq

/-- **Lemma 4.2 (`lem:det-nonzero`) — Degree bound on `Δ̃_S`**:
`natDegree Δ̃_S ≤ q * D + (∑_{k < q} k) * M`. -/
theorem natDegree_deltaTilde_le {q : ℕ} (T : Polynomial ℤ) (TA P : Fin q → Polynomial ℤ)
    (D M : ℕ) (hM : 1 ≤ M) (hT : T.natDegree ≤ M)
    (hTA : ∀ s, (TA s).natDegree ≤ M - 1) (hP : ∀ s, (P s).natDegree ≤ D) :
    (deltaTilde T TA P).natDegree ≤ q * D + (∑ k : Fin q, (k : ℕ)) * M := by
  unfold deltaTilde
  rw [Matrix.det_apply']
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun σ _ => ?_⟩
  dsimp only [Function.comp_apply, Matrix.of_apply]
  have hunit_deg :
      ((↑↑(Equiv.Perm.sign σ) : Polynomial ℤ) *
        ∏ i : Fin q, padeBracket T (TA i) (P i) (σ i : ℕ)).natDegree ≤
      (∏ i : Fin q, padeBracket T (TA i) (P i) (σ i : ℕ)).natDegree := by
    cases Int.units_eq_one_or (Equiv.Perm.sign σ) with
    | inl h1 => simp [h1]
    | inr hm1 => simp [hm1]
  refine hunit_deg.trans ?_
  have hprod_deg :
      ∀ (s : Finset (Fin q)),
        (∏ i ∈ s, padeBracket T (TA i) (P i) (σ i : ℕ)).natDegree ≤
          ∑ i ∈ s, (D + (σ i : ℕ) * M) := by
    intro s
    classical
    induction s using Finset.induction_on with
    | empty => simp
    | @insert a s1 ha ih =>
        rw [Finset.prod_insert ha, Finset.sum_insert ha]
        refine (Polynomial.natDegree_mul_le).trans ?_
        exact Nat.add_le_add
          (natDegree_padeBracket_le T (TA a) (P a) D M hM hT (hTA a) (hP a) (σ a : ℕ))
          ih
  refine (hprod_deg Finset.univ).trans ?_
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    smul_eq_mul, ← Finset.sum_mul]
  have hperm_sum : ∑ i : Fin q, (σ i : ℕ) = ∑ k : Fin q, (k : ℕ) :=
    Equiv.sum_comp σ (fun k : Fin q => (k : ℕ))
  rw [hperm_sum]

end PadeLean
