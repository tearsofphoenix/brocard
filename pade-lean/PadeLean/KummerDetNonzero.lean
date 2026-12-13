import PadeLean.JetKummerBreakthrough

namespace PadeLean

open Finset Polynomial

/-!
# Support-Restricted Kummer Wronskian Nonvanishing, Degree Bound, and Full Rank

Statement-first skeleton for **Lemma 2.4 (`lem:kummer-wronskian`)** of `paper_jet_kummer.tex`
(lines 355–378), connecting `kummer_monomial_lin_indep` (`JetKummerBreakthrough.lean`) with
`deltaTilde` and `lemma51_full_rank_submatrix` (`DetNonzero.lean`, `RankSquare.lean`).
-/

private theorem sum_fin_val_eq_half (q : ℕ) :
    ∑ u : Fin q, (u : ℕ) = q * (q - 1) / 2 := by
  rw [Fin.sum_univ_eq_sum_range (fun u => u) q]
  have h2 := Finset.sum_range_id_mul_two q
  omega

/-- Degree bound `deg (T A_e) ≤ M - 1` for the cleared Kummer logarithmic derivative
`kummerPolyTA B M e` (`paper_jet_kummer.tex` line 364). -/
theorem natDegree_kummerPolyTA_le {k M : ℕ} (hM : 1 ≤ M)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M) (e : Fin k → ℕ) :
    (kummerPolyTA B M e).natDegree ≤ M - 1 := by
  have _ := hM
  unfold kummerPolyTA
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  rw [Finset.fold_max_le]
  refine ⟨Nat.zero_le _, fun i _ => ?_⟩
  dsimp only [Function.comp_apply]
  rw [Polynomial.smul_eq_C_mul]
  refine (Polynomial.natDegree_mul_le).trans ?_
  simp only [Polynomial.natDegree_C, zero_add]
  exact natDegree_polyTA_le (hBM i)

/-- Iterated scaled Nagata operator identity on `kummerSeries r B e`
(`paper_jet_kummer.tex` lines 368, 401):
`u! P_e^{⟨u⟩}(X) Φ_e(X) = T(X)^u D^u (P_e(X) Φ_e(X))` in `PowerSeries ℚ`. -/
theorem padeScaledAngle_mul_kummerSeries {r M k : ℕ} (hr : 1 ≤ r)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M)
    (P : Polynomial ℤ) (e : Fin k → ℕ) (u : ℕ) :
    polyToPS
        ((padeScaledAngle (polyT r M) (kummerPolyTA B M e) P u).map (Int.castRingHom ℚ)) *
      kummerSeries r B e =
    polyToPS ((polyT r M).map (Int.castRingHom ℚ)) ^ u *
      (PowerSeries.derivative^[u])
        (polyToPS (P.map (Int.castRingHom ℚ)) * kummerSeries r B e) :=
  padeScaledAngle_mul_omega_of_ode (polyT r M) (kummerPolyTA B M e) P (kummerSeries r B e)
    (polyT_mul_derivative_kummerSeries hr B hBM e) u

/-- **Lemma 2.4(a) Nonvanishing (`lem:kummer-wronskian`(a), `paper_jet_kummer.tex` lines 358, 368–372)**:
For `r ≥ 2`, injective positive shifts `B : Fin k → ℕ` (`1 ≤ B i ≤ M`), injective exponent
vectors `E : Fin q → (Fin k → ℕ)` (`E s i < r`), and nonzero polynomials `P s ≠ 0`,
the support-restricted Wronskian polynomial `Δ̃_S` is not identically zero. -/
theorem kummer_deltaTilde_ne_zero {r M k q : ℕ} (hr : 2 ≤ r)
    (B : Fin k → ℕ) (hB_inj : Function.Injective B)
    (hB_pos : ∀ i : Fin k, 1 ≤ B i) (hBM : ∀ i : Fin k, B i ≤ M)
    (E : Fin q → (Fin k → ℕ)) (hE_inj : Function.Injective E)
    (hE_lt : ∀ (s : Fin q) (i : Fin k), E s i < r)
    (P : Fin q → Polynomial ℤ) (hP : ∀ s : Fin q, P s ≠ 0) :
    deltaTilde (polyT r M) (fun s => kummerPolyTA B M (E s)) P ≠ 0 := by
  intro hΔ0
  have hr1 : 1 ≤ r := by omega
  let T := polyT r M
  let TA : Fin q → Polynomial ℤ := fun s => kummerPolyTA B M (E s)
  let TPS := polyToPS (T.map (Int.castRingHom ℚ))
  let y : Fin q → PowerSeries ℚ := fun s =>
    polyToPS ((P s).map (Int.castRingHom ℚ)) * kummerSeries r B (E s)
  have hmat_eq :
      (Matrix.of fun (u s : Fin q) =>
          polyToPS ((padeScaledAngle T (TA s) (P s) (u : ℕ)).map (Int.castRingHom ℚ))) *
        Matrix.diagonal (fun s : Fin q => kummerSeries r B (E s)) =
      Matrix.diagonal (fun u : Fin q => TPS ^ (u : ℕ)) *
        (Matrix.of fun (u s : Fin q) => (PowerSeries.derivative^[u]) (y s)) := by
    apply Matrix.ext
    intro u s
    rw [Matrix.mul_diagonal, Matrix.diagonal_mul]
    simp only [Matrix.of_apply]
    exact padeScaledAngle_mul_kummerSeries hr1 B hBM (P s) (E s) (u : ℕ)
  have hdet_ps := congr_arg Matrix.det hmat_eq
  rw [Matrix.det_mul, Matrix.det_mul, Matrix.det_diagonal, Matrix.det_diagonal] at hdet_ps
  have hdet_lhs :
      (Matrix.of fun (u s : Fin q) =>
          polyToPS ((padeScaledAngle T (TA s) (P s) (u : ℕ)).map (Int.castRingHom ℚ))).det =
        polyToPS ((deltaTilde T TA P).map (Int.castRingHom ℚ)) := by
    rw [deltaTilde_eq_det_padeScaledAngle]
    let φ : Polynomial ℤ →+* PowerSeries ℚ := polyToPS.comp (Polynomial.mapRingHom (Int.castRingHom ℚ))
    have hmap := (RingHom.map_det φ
      (Matrix.of fun (u s : Fin q) => padeScaledAngle T (TA s) (P s) (u : ℕ))).symm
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
  have hprod_unit : IsUnit (∏ u : Fin q, TPS ^ (u : ℕ)) :=
    Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
      (fun u _ => hTPS_unit.pow (u : ℕ))
  obtain ⟨uT, huT⟩ := hprod_unit
  have hw0 : wronskian y = 0 := by
    change 0 = (∏ u : Fin q, TPS ^ (u : ℕ)) * wronskian y at hdet_ps
    rw [← huT] at hdet_ps
    have := congr_arg (fun g => (↑uT⁻¹ : PowerSeries ℚ) * g) hdet_ps.symm
    simpa [← mul_assoc] using this
  obtain ⟨c, ⟨s₀, hs₀⟩, hrel⟩ := wronskian_eq_zero_imp_linear_dep y hw0
  have hpoly_rel :
      ∑ s : Fin q,
        polyToPS (C (c s) * (P s).map (Int.castRingHom ℚ)) * kummerSeries r B (E s) = 0 := by
    rw [← hrel]
    refine Finset.sum_congr rfl fun s _ => ?_
    dsimp [y]
    simp only [PowerSeries.smul_eq_C_mul, map_mul, polyToPS_C, mul_assoc]
  have hall0 := kummer_monomial_lin_indep hr B hB_inj hB_pos E hE_inj hE_lt
    (fun s => C (c s) * (P s).map (Int.castRingHom ℚ)) hpoly_rel
  have hs₀_eq := hall0 s₀
  have hC_ne : (C (c s₀) : Polynomial ℚ) ≠ 0 := Polynomial.C_ne_zero.mpr hs₀
  have hPs₀_ne : (P s₀).map (Int.castRingHom ℚ) ≠ 0 := map_intCast_ne_zero (hP s₀)
  exact mul_ne_zero hC_ne hPs₀_ne hs₀_eq

/-- **Lemma 2.4(a) Degree Bound (`lem:kummer-wronskian`(a), `paper_jet_kummer.tex` lines 358, 364, 601)**:
`deg Δ̃_S ≤ q * D + (q * (q - 1) / 2) * M` (giving `≤ 20 D + 190 M` for `q ≤ 20`). -/
theorem kummer_natDegree_deltaTilde_le {r M D k q : ℕ} (hM : 1 ≤ M)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M)
    (E : Fin q → (Fin k → ℕ))
    (P : Fin q → Polynomial ℤ) (hP_deg : ∀ s : Fin q, (P s).natDegree ≤ D) :
    (deltaTilde (polyT r M) (fun s => kummerPolyTA B M (E s)) P).natDegree ≤
      q * D + (q * (q - 1) / 2) * M := by
  have hdeg := natDegree_deltaTilde_le (polyT r M) (fun s => kummerPolyTA B M (E s)) P D M hM
    (natDegree_polyT_le r M) (fun s => natDegree_kummerPolyTA_le hM B hBM (E s)) hP_deg
  rwa [sum_fin_val_eq_half q] at hdeg

/-- **Lemma 2.4(b) Full Column Rank (`lem:kummer-wronskian`(b), `paper_jet_kummer.tex` lines 359, 374–378)**:
At `α = 1 / n₀` with `M < n₀` (so `T(1 / n₀) ≠ 0`), letting `a := ord_{1/n₀} Δ̃_S`,
there exist `q` strictly increasing derivative orders `0 ≤ u_0 < ... < u_{q-1} < a + q`
whose `q × q` Nagata evaluation matrix `(P_{E_s}^{⟨u_j⟩}(1 / n₀))_{s, j}` is nonsingular. -/
theorem kummer_wronskian_full_rank_submatrix {r M n₀ k q : ℕ} (hr : 2 ≤ r) (hM : 1 ≤ M)
    (hMn₀ : M < n₀)
    (B : Fin k → ℕ) (hB_inj : Function.Injective B)
    (hB_pos : ∀ i : Fin k, 1 ≤ B i) (hBM : ∀ i : Fin k, B i ≤ M)
    (E : Fin q → (Fin k → ℕ)) (hE_inj : Function.Injective E)
    (hE_lt : ∀ (s : Fin q) (i : Fin k), E s i < r)
    (P : Fin q → Polynomial ℤ) (hP : ∀ s : Fin q, P s ≠ 0) :
    let ΔQ := (deltaTilde (polyT r M) (fun s => kummerPolyTA B M (E s)) P).map (Int.castRingHom ℚ)
    let a := ΔQ.rootMultiplicity (1 / (n₀ : ℚ))
    ∃ u_idx : Fin q → Fin (a + q),
      StrictMono u_idx ∧
        (Matrix.of fun (s j : Fin q) =>
          (padeAngle (polyT r M) (kummerPolyTA B M (E s)) (P s) (u_idx j : ℕ)).eval
            (1 / (n₀ : ℚ))).det ≠ 0 := by
  have _ := hM
  have hΔ : deltaTilde (polyT r M) (fun s => kummerPolyTA B M (E s)) P ≠ 0 :=
    kummer_deltaTilde_ne_zero hr B hB_inj hB_pos hBM E hE_inj hE_lt P hP
  have hTα : (polyT r M).eval₂ (Int.castRingHom ℚ) (1 / (n₀ : ℚ)) ≠ 0 :=
    polyT_eval_one_div_ne_zero (by omega : 1 ≤ r) hMn₀
  exact lemma51_full_rank_submatrix (polyT r M) (fun s => kummerPolyTA B M (E s)) P hΔ
    (1 / (n₀ : ℚ)) hTα

end PadeLean
