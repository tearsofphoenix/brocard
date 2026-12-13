import PadeLean.JetKummerBreakthrough

namespace PadeLean

open Finset Polynomial

/-!
# Kummer Monomial Taylor Integrality, Coefficient Bounds, and Analytic Evaluation

Statement-first skeleton for **Lemma 2.3 (`lem:kummer-taylor`)** of `paper_jet_kummer.tex`
(lines 298–311) together with the real evaluation bridge on `0 ≤ x < 1 / (2 M)` (lines 387, 416).
-/

/-- Multivariate binomial coefficient `binom(e, ν) = ∏_{i : Fin k} Nat.choose (e i) (ν i)`.
Automatically vanishes whenever `e i < ν i` for some coordinate `i`. -/
def multiBinom {k : ℕ} (e ν : Fin k → ℕ) : ℕ :=
  ∏ i : Fin k, Nat.choose (e i) (ν i)

/-- Real Kummer shift-evaluation vector `(ω_{B_0}(x), ..., ω_{B_{k-1}}(x)) ∈ ℝ^k`. -/
noncomputable def kummerRealVec (r : ℕ) {k : ℕ} (B : Fin k → ℕ) (x : ℝ) : Fin k → ℝ :=
  fun i => omegaReal r (B i) x

private def PSRSqNat (r : ℕ) (F : PowerSeries ℚ) : Prop :=
  ∀ ℓ : ℕ, ∃ z : ℕ, ((r ^ (2 * ℓ) : ℕ) : ℚ) * PowerSeries.coeff ℓ F = (z : ℚ)

private theorem psRSqNat_one (r : ℕ) : PSRSqNat r 1 := by
  intro ℓ
  cases ℓ with
  | zero => exact ⟨1, by simp⟩
  | succ m => exact ⟨0, by simp⟩

private theorem psRSqNat_mul {r : ℕ} {F G : PowerSeries ℚ}
    (hF : PSRSqNat r F) (hG : PSRSqNat r G) : PSRSqNat r (F * G) := by
  intro ℓ
  choose zF hzF using hF
  choose zG hzG using hG
  refine ⟨∑ uv ∈ Finset.antidiagonal ℓ, zF uv.1 * zG uv.2, ?_⟩
  rw [PowerSeries.coeff_mul, Finset.mul_sum, Nat.cast_sum]
  refine Finset.sum_congr rfl fun uv huv => ?_
  have hsum : uv.1 + uv.2 = ℓ := Finset.mem_antidiagonal.mp huv
  have hr_split :
      ((r ^ (2 * ℓ) : ℕ) : ℚ) =
        ((r ^ (2 * uv.1) : ℕ) : ℚ) * ((r ^ (2 * uv.2) : ℕ) : ℚ) := by
    have hnat : r ^ (2 * ℓ) = r ^ (2 * uv.1) * r ^ (2 * uv.2) := by
      rw [← pow_add, ← mul_add, hsum]
    exact_mod_cast hnat
  rw [hr_split]
  calc (((r ^ (2 * uv.1) : ℕ) : ℚ) * ((r ^ (2 * uv.2) : ℕ) : ℚ)) *
        (PowerSeries.coeff uv.1 F * PowerSeries.coeff uv.2 G)
      = (((r ^ (2 * uv.1) : ℕ) : ℚ) * PowerSeries.coeff uv.1 F) *
          (((r ^ (2 * uv.2) : ℕ) : ℚ) * PowerSeries.coeff uv.2 G) := by ring
    _ = (zF uv.1 : ℚ) * (zG uv.2 : ℚ) := by rw [hzF uv.1, hzG uv.2]
    _ = ((zF uv.1 * zG uv.2 : ℕ) : ℚ) := by push_cast; ring

private theorem psRSqNat_pow {r : ℕ} {F : PowerSeries ℚ} (hF : PSRSqNat r F) :
    ∀ n : ℕ, PSRSqNat r (F ^ n)
  | 0 => by simpa using psRSqNat_one r
  | n + 1 => by
      rw [pow_succ]
      exact psRSqNat_mul (psRSqNat_pow hF n) hF

private theorem psRSqNat_prod {ι : Type*} (r : ℕ) (s : Finset ι) (f : ι → PowerSeries ℚ)
    (hf : ∀ i ∈ s, PSRSqNat r (f i)) : PSRSqNat r (∏ i ∈ s, f i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psRSqNat_one r
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact psRSqNat_mul (hf a (Finset.mem_insert_self a s))
        (ih fun i hi => hf i (Finset.mem_insert_of_mem hi))

private theorem psRSqNat_omegaSeries {r : ℕ} (hr : 1 ≤ r) (B : ℕ) :
    PSRSqNat r (omegaSeries r B) := by
  intro ℓ
  obtain ⟨z, hz⟩ := lemma31_taylor_denom_r_two_ell hr B ℓ
  have hz_nonneg : 0 ≤ z := by
    have hzQ : (0 : ℚ) ≤ (z : ℚ) := by
      rw [← hz]
      exact mul_nonneg (by positivity) (taylorCoeff_nonneg hr B ℓ)
    exact_mod_cast hzQ
  refine ⟨z.toNat, ?_⟩
  have htoNat : (z.toNat : ℚ) = (z : ℚ) := by
    exact_mod_cast Int.toNat_of_nonneg hz_nonneg
  rw [htoNat]
  exact hz

private def PSNonnegMajor (F G : PowerSeries ℚ) : Prop :=
  ∀ m : ℕ, 0 ≤ PowerSeries.coeff m F ∧ PowerSeries.coeff m F ≤ PowerSeries.coeff m G

private def geomM (M : ℕ) : PowerSeries ℚ :=
  PowerSeries.mk fun n => (M : ℚ) ^ n

private theorem psNonnegMajor_one_one : PSNonnegMajor 1 1 := by
  intro m
  cases m with
  | zero => simp
  | succ n => simp

private theorem psNonnegMajor_one_geomM (M : ℕ) : PSNonnegMajor 1 (geomM M) := by
  intro m
  cases m with
  | zero => simp [geomM]
  | succ n =>
      simp only [PowerSeries.coeff_one, Nat.succ_ne_zero, ↓reduceIte, geomM,
        PowerSeries.coeff_mk, le_refl, true_and]
      positivity

private theorem psNonnegMajor_geomM_self (M : ℕ) : PSNonnegMajor (geomM M) (geomM M) := by
  intro m
  refine ⟨?_, le_rfl⟩
  simp only [geomM, PowerSeries.coeff_mk]
  positivity

private theorem psNonnegMajor_trans {F G H : PowerSeries ℚ}
    (hFG : PSNonnegMajor F G) (hGH : PSNonnegMajor G H) : PSNonnegMajor F H :=
  fun m => ⟨(hFG m).1, (hFG m).2.trans (hGH m).2⟩

private theorem psNonnegMajor_mul {F₁ G₁ F₂ G₂ : PowerSeries ℚ}
    (h1 : PSNonnegMajor F₁ G₁) (h2 : PSNonnegMajor F₂ G₂) :
    PSNonnegMajor (F₁ * F₂) (G₁ * G₂) := by
  intro m
  rw [PowerSeries.coeff_mul, PowerSeries.coeff_mul]
  refine ⟨Finset.sum_nonneg fun uv _ => mul_nonneg (h1 uv.1).1 (h2 uv.2).1, ?_⟩
  refine Finset.sum_le_sum fun uv _ => ?_
  exact mul_le_mul (h1 uv.1).2 (h2 uv.2).2 (h2 uv.2).1 ((h1 uv.1).1.trans (h1 uv.1).2)

private theorem psNonnegMajor_pow {F G : PowerSeries ℚ} (h : PSNonnegMajor F G) :
    ∀ n : ℕ, PSNonnegMajor (F ^ n) (G ^ n)
  | 0 => by simpa using psNonnegMajor_one_one
  | n + 1 => by
      rw [pow_succ, pow_succ]
      exact psNonnegMajor_mul (psNonnegMajor_pow h n) h

private theorem psNonnegMajor_prod {ι : Type*} (s : Finset ι) (F G : ι → PowerSeries ℚ)
    (h : ∀ i ∈ s, PSNonnegMajor (F i) (G i)) :
    PSNonnegMajor (∏ i ∈ s, F i) (∏ i ∈ s, G i) := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psNonnegMajor_one_one
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      exact psNonnegMajor_mul (h a (Finset.mem_insert_self a s))
        (ih fun i hi => h i (Finset.mem_insert_of_mem hi))

private theorem psNonnegMajor_geomM_pow_mono (M : ℕ) {A B : ℕ} (hAB : A ≤ B) :
    PSNonnegMajor ((geomM M) ^ A) ((geomM M) ^ B) := by
  obtain ⟨d, rfl⟩ := Nat.exists_eq_add_of_le hAB
  have hmul := psNonnegMajor_mul
    (psNonnegMajor_pow (psNonnegMajor_geomM_self M) A)
    (psNonnegMajor_pow (psNonnegMajor_one_geomM M) d)
  simpa [pow_add] using hmul

private theorem coeff_geomM_pow (M : ℕ) :
    ∀ N ℓ : ℕ, PowerSeries.coeff ℓ ((geomM M) ^ N) = (M : ℚ) ^ ℓ * (starsBars N ℓ : ℚ)
  | 0, 0 => by simp [starsBars]
  | 0, _ + 1 => by simp [starsBars]
  | N + 1, ℓ => by
      rw [pow_succ, PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk,
        ← Finset.sum_flip]
      dsimp [starsBars]
      push_cast
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun s hs => ?_
      have hsle : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
      rw [Nat.sub_sub_self hsle, coeff_geomM_pow M N (ℓ - s)]
      simp only [geomM, PowerSeries.coeff_mk]
      calc ((M : ℚ) ^ (ℓ - s) * (starsBars N (ℓ - s) : ℚ)) * (M : ℚ) ^ s
          = ((M : ℚ) ^ (ℓ - s) * (M : ℚ) ^ s) * (starsBars N (ℓ - s) : ℚ) := by ring
        _ = (M : ℚ) ^ ℓ * (starsBars N (ℓ - s) : ℚ) := by
            rw [← pow_add, Nat.sub_add_cancel hsle]

private theorem coeff_geomM_pow_le (M N ℓ : ℕ) :
    PowerSeries.coeff ℓ ((geomM M) ^ N) ≤ (2 : ℚ) ^ N * (2 * (M : ℚ)) ^ ℓ := by
  rw [coeff_geomM_pow]
  calc (M : ℚ) ^ ℓ * (starsBars N ℓ : ℚ)
      ≤ (M : ℚ) ^ ℓ * ((2 ^ (ℓ + N) : ℕ) : ℚ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast starsBars_le_two_pow N ℓ
    _ = (2 : ℚ) ^ N * (2 * (M : ℚ)) ^ ℓ := by
        push_cast
        rw [pow_add, mul_pow]
        ring

private theorem psNonnegMajor_omegaSeries_geomM_pow {r B M : ℕ} (hr : 1 ≤ r) (hBM : B ≤ M) :
    PSNonnegMajor (omegaSeries r B) ((geomM M) ^ M) := by
  refine psNonnegMajor_trans ?_ (psNonnegMajor_geomM_pow_mono M hBM)
  intro m
  refine ⟨taylorCoeff_nonneg hr B m, ?_⟩
  rw [coeff_geomM_pow]
  exact taylorCoeff_le_pow_mul_starsBars hr B M m hBM

private theorem psSummable_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℚ) (x : ℝ)
    (hF : ∀ i ∈ s, psSummable (F i) x) :
    psSummable (∏ i ∈ s, F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psSummable_one x
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha]
      exact psSummable_mul (hF a (Finset.mem_insert_self a s))
        (ih fun i hi => hF i (Finset.mem_insert_of_mem hi))

private theorem psEval_prod {ι : Type*} (s : Finset ι) (F : ι → PowerSeries ℚ) (x : ℝ)
    (hF : ∀ i ∈ s, psSummable (F i) x) :
    psEval (∏ i ∈ s, F i) x = ∏ i ∈ s, psEval (F i) x := by
  classical
  induction s using Finset.induction_on with
  | empty => simpa using psEval_one x
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.prod_insert ha]
      have haS := hF a (Finset.mem_insert_self a s)
      have hsS : ∀ i ∈ s, psSummable (F i) x :=
        fun i hi => hF i (Finset.mem_insert_of_mem hi)
      rw [psEval_mul haS (psSummable_prod s F x hsS), ih hsS]

/-- Single-shift Taylor coefficient integrality and bound (`paper_jet_kummer.tex` lines 306–310):
for `r ≥ 1` and `B ≤ M`, every Taylor coefficient `b_ℓ = [z^ℓ] ω_B(z)` satisfies
`r^{2ℓ} b_ℓ ∈ ℤ_{≥ 0}` and `0 ≤ b_ℓ ≤ 2^M (2 M)^ℓ`. -/
theorem omegaSeries_coeff_r_sq_int_and_bound {r B M : ℕ} (hr : 1 ≤ r) (hBM : B ≤ M) (ℓ : ℕ) :
    (∃ z : ℕ, ((r ^ (2 * ℓ) : ℕ) : ℚ) * PowerSeries.coeff ℓ (omegaSeries r B) = (z : ℚ)) ∧
    0 ≤ PowerSeries.coeff ℓ (omegaSeries r B) ∧
    PowerSeries.coeff ℓ (omegaSeries r B) ≤ (2 : ℚ) ^ M * (2 * (M : ℚ)) ^ ℓ := by
  have hmaj := psNonnegMajor_omegaSeries_geomM_pow hr hBM ℓ
  exact ⟨psRSqNat_omegaSeries hr B ℓ, hmaj.1, hmaj.2.trans (coeff_geomM_pow_le M M ℓ)⟩

/-- **Lemma 2.3 (`lem:kummer-taylor`, `eq:kummer-taylor-bound`, `paper_jet_kummer.tex` lines 298–311)**:
For `r ≥ 1`, `B : Fin k → ℕ` with `∀ i, B i ≤ M`, and `e : Fin k → ℕ` with `∑ i, e i ≤ L`,
the Taylor coefficients `φ_{e, ℓ} = [z^ℓ] Φ_e(z)` of `kummerSeries r B e` satisfy
`r^{2ℓ} φ_{e, ℓ} ∈ ℤ_{≥ 0}` and `0 ≤ φ_{e, ℓ} ≤ 2^{L M} (2 M)^ℓ` for all `ℓ ≥ 0`. -/
theorem kummer_taylor_coeff_int_and_bound {r M k L : ℕ} (hr : 1 ≤ r)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M)
    (e : Fin k → ℕ) (heL : ∑ i : Fin k, e i ≤ L) (ℓ : ℕ) :
    (∃ z : ℕ, ((r ^ (2 * ℓ) : ℕ) : ℚ) * PowerSeries.coeff ℓ (kummerSeries r B e) = (z : ℚ)) ∧
    0 ≤ PowerSeries.coeff ℓ (kummerSeries r B e) ∧
    PowerSeries.coeff ℓ (kummerSeries r B e) ≤ (2 : ℚ) ^ (L * M) * (2 * (M : ℚ)) ^ ℓ := by
  have hint : PSRSqNat r (kummerSeries r B e) := by
    unfold kummerSeries
    exact psRSqNat_prod r Finset.univ (fun i => (omegaSeries r (B i)) ^ (e i))
      (fun i _ => psRSqNat_pow (psRSqNat_omegaSeries hr (B i)) (e i))
  have hmaj_prod :
      PSNonnegMajor (kummerSeries r B e) (∏ i : Fin k, ((geomM M) ^ M) ^ (e i)) := by
    unfold kummerSeries
    exact psNonnegMajor_prod Finset.univ
      (fun i => (omegaSeries r (B i)) ^ (e i))
      (fun i => ((geomM M) ^ M) ^ (e i))
      (fun i _ => psNonnegMajor_pow (psNonnegMajor_omegaSeries_geomM_pow hr (hBM i)) (e i))
  have hprod_eq :
      (∏ i : Fin k, ((geomM M) ^ M) ^ (e i)) = (geomM M) ^ ((∑ i : Fin k, e i) * M) := by
    calc (∏ i : Fin k, ((geomM M) ^ M) ^ (e i))
        = ∏ i : Fin k, (geomM M) ^ (e i * M) := by
            refine Finset.prod_congr rfl fun i _ => ?_
            rw [← pow_mul, mul_comm]
      _ = (geomM M) ^ (∑ i : Fin k, e i * M) := Finset.prod_pow_eq_pow_sum _ _ _
      _ = (geomM M) ^ ((∑ i : Fin k, e i) * M) := by rw [Finset.sum_mul]
  rw [hprod_eq] at hmaj_prod
  have hmaj_LM : PSNonnegMajor (kummerSeries r B e) ((geomM M) ^ (L * M)) :=
    psNonnegMajor_trans hmaj_prod
      (psNonnegMajor_geomM_pow_mono M (Nat.mul_le_mul_right M heL))
  have hℓ := hmaj_LM ℓ
  exact ⟨hint ℓ, hℓ.1, hℓ.2.trans (coeff_geomM_pow_le M (L * M) ℓ)⟩

/-- Analytic summability, product evaluation, and `≥ 1` lower bound for `kummerSeries r B e`
on `0 ≤ x` with `2 * M * x < 1` (`paper_jet_kummer.tex` lines 295, 387, 416). -/
theorem psSummable_kummerSeries_and_eval_eq {r M k : ℕ} (hr : 1 ≤ r)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M) (e : Fin k → ℕ)
    {x : ℝ} (hx0 : 0 ≤ x) (hxM : 2 * (M : ℝ) * x < 1) :
    psSummable (kummerSeries r B e) x ∧
    psEval (kummerSeries r B e) x = ∏ i : Fin k, (omegaReal r (B i) x) ^ (e i) ∧
    1 ≤ psEval (kummerSeries r B e) x := by
  have hBx : ∀ i : Fin k, ((B i : ℕ) : ℝ) * x < 1 := by
    intro i
    have hBiM : ((B i : ℕ) : ℝ) * x ≤ (M : ℝ) * x :=
      mul_le_mul_of_nonneg_right (Nat.cast_le.mpr (hBM i)) hx0
    have hMx0 : 0 ≤ (M : ℝ) * x := mul_nonneg (Nat.cast_nonneg M) hx0
    linarith only [hBiM, hMx0, hxM]
  have hsum_i : ∀ i : Fin k, psSummable ((omegaSeries r (B i)) ^ (e i)) x :=
    fun i => psSummable_pow (psSummable_omegaSeries hr (B i) hx0 (hBx i)) (e i)
  have hsum : psSummable (kummerSeries r B e) x :=
    psSummable_prod Finset.univ (fun i => (omegaSeries r (B i)) ^ (e i)) x (fun i _ => hsum_i i)
  have heval : psEval (kummerSeries r B e) x = ∏ i : Fin k, (omegaReal r (B i) x) ^ (e i) := by
    unfold kummerSeries
    rw [psEval_prod Finset.univ (fun i => (omegaSeries r (B i)) ^ (e i)) x (fun i _ => hsum_i i)]
    refine Finset.prod_congr rfl fun i _ => ?_
    rw [psEval_pow (psSummable_omegaSeries hr (B i) hx0 (hBx i)) (e i)]
    rfl
  refine ⟨hsum, heval, ?_⟩
  rw [heval]
  exact Finset.prod_induction _ (fun y : ℝ => 1 ≤ y)
    (fun _ _ ha hb => by nlinarith only [ha, hb]) le_rfl
    (fun i _ => one_le_pow₀ (one_le_omegaReal hr (B i) hx0 (hBx i)))

end PadeLean
