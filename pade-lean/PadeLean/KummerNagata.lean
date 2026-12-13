import PadeLean.KummerTaylor
import PadeLean.KummerDetNonzero

namespace PadeLean

open Finset Polynomial

/-!
# Kummer Nagata Integrality and Exact Leibniz Jet-Nagata Commutation

Statement-first skeleton for **Lemma 2.5 (`lem:jet-nagata`)** of `paper_jet_kummer.tex`
(lines 380–417):
- Part (a): `r^u P_e^{⟨u⟩}(z) ∈ ℤ[z]`, common denominator clearing at `z = 1 / n₀`, and
  `|P_e^{⟨u⟩}(1 / n₀)| ≤ (4 r N_cal)^{u + 1} 2^{L M} B₀` (`eq:kummer-nagata-bound`, line 385).
- Part (b): Exact divided-power Leibniz Jet-Nagata commutation (`eq:leibniz-commutation`, line 389)
  and evaluation remainder bound (`eq:leibniz-eval-bound`, line 393).
-/

/-- Formal divided-power jet series `R_{|ν|, ν}(z) = (1 / ν!) (∂_Y^ν F)(z, ω(z)) ∈ ℚ⟦z⟧`
(`paper_jet_kummer.tex` lines 387, 519, 528). -/
noncomputable def kummerJetSeries (r : ℕ) {k q : ℕ}
    (B : Fin k → ℕ) (E : Fin q → (Fin k → ℕ)) (P : Fin q → Polynomial ℤ)
    (ν : Fin k → ℕ) : PowerSeries ℚ :=
  ∑ s : Fin q,
    (multiBinom (E s) ν : ℚ) •
      (polyToPS ((P s).map (Int.castRingHom ℚ)) *
        kummerSeries r B (fun i => E s i - ν i))

/-- `u`-th Nagata divided-power jet series `(1 / ν!) (∂_Y^ν F^{⟨u⟩})(z, ω(z)) ∈ ℚ⟦z⟧`
(`paper_jet_kummer.tex` line 389). -/
noncomputable def kummerNagataJetSeries (r M : ℕ) {k q : ℕ}
    (B : Fin k → ℕ) (E : Fin q → (Fin k → ℕ)) (P : Fin q → Polynomial ℤ)
    (u : ℕ) (ν : Fin k → ℕ) : PowerSeries ℚ :=
  ∑ s : Fin q,
    (multiBinom (E s) ν : ℚ) •
      (polyToPS (padeAngle (polyT r M) (kummerPolyTA B M (E s)) (P s) u) *
        kummerSeries r B (fun i => E s i - ν i))

/-- Real divided-power partial derivative `(1 / ν!) (∂_Y^ν F)(Y) = ∑_s binom(E_s, ν) c_s Y^{E_s - ν}`
(`paper_jet_kummer.tex` lines 353, 393, 612–617). At `ν = 0`, equals `F(Y) = ∑_s c_s Y^{E_s}`. -/
def kummerDividedPartial {k q : ℕ}
    (E : Fin q → (Fin k → ℕ)) (c : Fin q → ℝ)
    (ν : Fin k → ℕ) (Y : Fin k → ℝ) : ℝ :=
  ∑ s : Fin q,
    (multiBinom (E s) ν : ℝ) * c s * ∏ i : Fin k, (Y i) ^ (E s i - ν i)

/-! ### Private Helpers for Kummer `P = 1` Nagata Integrality and Stars-and-Bars Evaluation -/

private theorem padeAngle_zero_radFactorial_int {r M : ℕ} :
    ∀ ℓ : ℕ,
      ∃ G : Polynomial ℤ,
        ((radFactorial r ℓ : ℕ) : ℚ) • padeAngle (polyT r M) 0 1 ℓ =
          G.map (Int.castRingHom ℚ) := by
  intro ℓ
  rw [padeAngle_zero_TA_one]
  split_ifs with h0
  · subst h0
    exact ⟨1, by simp⟩
  · exact ⟨0, by simp⟩

private theorem padeAngle_add_singleTA_radFactorial_int {r M j : ℕ}
    (hr : 1 ≤ r) (hj1 : 1 ≤ j) (hjM : j ≤ M) {TA : Polynomial ℤ}
    (hTA : ∀ ℓ : ℕ,
      ∃ G : Polynomial ℤ,
        ((radFactorial r ℓ : ℕ) : ℚ) • padeAngle (polyT r M) TA 1 ℓ =
          G.map (Int.castRingHom ℚ)) :
    ∀ ℓ : ℕ,
      ∃ G : Polynomial ℤ,
        ((radFactorial r ℓ : ℕ) : ℚ) • padeAngle (polyT r M) (TA + singleTA j M) 1 ℓ =
          G.map (Int.castRingHom ℚ) := by
  intro ℓ
  rw [padeAngle_add_TA, Finset.smul_sum]
  have hterm : ∀ s ∈ range (ℓ + 1),
      ∃ G : Polynomial ℤ,
        ((radFactorial r ℓ : ℕ) : ℚ) •
          (padeAngle (polyT r M) TA 1 (ℓ - s) *
            padeAngle (polyT r M) (singleTA j M) 1 s) =
          G.map (Int.castRingHom ℚ) := by
    intro s hs
    have hsle : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
    obtain ⟨G1, hG1⟩ := hTA (ℓ - s)
    obtain ⟨G2, hG2⟩ := padeAngle_singleTA_radFactorial_int hr hj1 hjM s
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
          (padeAngle (polyT r M) TA 1 (ℓ - s) *
            padeAngle (polyT r M) (singleTA j M) 1 s)
        = (q : ℚ) •
            ((((radFactorial r (ℓ - s) : ℕ) : ℚ) •
                padeAngle (polyT r M) TA 1 (ℓ - s)) *
              (((radFactorial r s : ℕ) : ℚ) •
                padeAngle (polyT r M) (singleTA j M) 1 s)) := by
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

private theorem padeAngle_add_polyTA_radFactorial_int {r M : ℕ} (hr : 1 ≤ r) :
    ∀ {b : ℕ}, b ≤ M → ∀ {TA : Polynomial ℤ},
      (∀ ℓ : ℕ,
        ∃ G : Polynomial ℤ,
          ((radFactorial r ℓ : ℕ) : ℚ) • padeAngle (polyT r M) TA 1 ℓ =
            G.map (Int.castRingHom ℚ)) →
      ∀ ℓ : ℕ,
        ∃ G : Polynomial ℤ,
          ((radFactorial r ℓ : ℕ) : ℚ) • padeAngle (polyT r M) (TA + polyTA b M) 1 ℓ =
            G.map (Int.castRingHom ℚ)
  | 0, _, TA, hTA => by
      intro ℓ
      rw [polyTA_zero, add_zero]
      exact hTA ℓ
  | b + 1, hbM, TA, hTA => by
      have h1 := padeAngle_add_polyTA_radFactorial_int hr (by omega : b ≤ M) hTA
      have h2 := padeAngle_add_singleTA_radFactorial_int hr (by omega : 1 ≤ b + 1) hbM h1
      intro ℓ
      rw [polyTA_succ, ← add_assoc]
      exact h2 ℓ

private theorem padeAngle_add_smul_polyTA_radFactorial_int {r M b : ℕ}
    (hr : 1 ≤ r) (hbM : b ≤ M) :
    ∀ (m : ℕ) {TA : Polynomial ℤ},
      (∀ ℓ : ℕ,
        ∃ G : Polynomial ℤ,
          ((radFactorial r ℓ : ℕ) : ℚ) • padeAngle (polyT r M) TA 1 ℓ =
            G.map (Int.castRingHom ℚ)) →
      ∀ ℓ : ℕ,
        ∃ G : Polynomial ℤ,
          ((radFactorial r ℓ : ℕ) : ℚ) •
            padeAngle (polyT r M) (TA + (m : ℤ) • polyTA b M) 1 ℓ =
            G.map (Int.castRingHom ℚ)
  | 0, _, hTA => by
      intro ℓ
      rw [Nat.cast_zero, zero_smul, add_zero]
      exact hTA ℓ
  | m + 1, TA, hTA => by
      have h1 := padeAngle_add_smul_polyTA_radFactorial_int hr hbM m hTA
      have h2 := padeAngle_add_polyTA_radFactorial_int hr hbM h1
      have hsplit : TA + ((m + 1 : ℕ) : ℤ) • polyTA b M =
          (TA + (m : ℤ) • polyTA b M) + polyTA b M := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      intro ℓ
      rw [hsplit]
      exact h2 ℓ

private theorem kummer_padeAngle_one_radFactorial_int {r M k : ℕ} (hr : 1 ≤ r)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M) (e : Fin k → ℕ) :
    ∀ ℓ : ℕ,
      ∃ G : Polynomial ℤ,
        ((radFactorial r ℓ : ℕ) : ℚ) • padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ =
          G.map (Int.castRingHom ℚ) := by
  unfold kummerPolyTA
  suffices hfin : ∀ s : Finset (Fin k),
      ∀ ℓ : ℕ,
        ∃ G : Polynomial ℤ,
          ((radFactorial r ℓ : ℕ) : ℚ) •
            padeAngle (polyT r M) (∑ i ∈ s, (e i : ℤ) • polyTA (B i) M) 1 ℓ =
            G.map (Int.castRingHom ℚ) by
    exact hfin Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro ℓ
      rw [Finset.sum_empty]
      exact padeAngle_zero_radFactorial_int ℓ
  | @insert a s ha ih =>
      have hstep := padeAngle_add_smul_polyTA_radFactorial_int hr (hBM a) (e a) ih
      intro ℓ
      rw [Finset.sum_insert ha, add_comm]
      exact hstep ℓ

private theorem padeAngle_zero_eval_starsBars {r M n₀ : ℕ} :
    ∀ ℓ : ℕ,
      0 ≤ (padeAngle (polyT r M) 0 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
        (padeAngle (polyT r M) 0 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
          ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars 0 ℓ : ℚ)
  | 0 => by simp [padeAngle_zero_TA_one, starsBars]
  | _ + 1 => by simp [padeAngle_zero_TA_one, starsBars]

private theorem padeAngle_add_singleTA_eval_starsBars {r M n₀ j F : ℕ}
    (hr : 1 ≤ r) (hMn₀ : M ≤ n₀) (hn₀ : 1 ≤ n₀) (hj1 : 1 ≤ j) (hjM : j ≤ M)
    {TA : Polynomial ℤ}
    (hTA : ∀ ℓ : ℕ,
      0 ≤ (padeAngle (polyT r M) TA 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
        (padeAngle (polyT r M) TA 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
          ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars F ℓ : ℚ)) :
    ∀ ℓ : ℕ,
      0 ≤ (padeAngle (polyT r M) (TA + singleTA j M) 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
        (padeAngle (polyT r M) (TA + singleTA j M) 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
          ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars (F + 1) ℓ : ℚ) := by
  intro ℓ
  rw [padeAngle_add_TA, poly_eval_sum]
  have hsingle : ∀ s : ℕ,
      0 ≤ (padeAngle (polyT r M) (singleTA j M) 1 s).eval (1 / (n₀ : ℚ)) ∧
        (padeAngle (polyT r M) (singleTA j M) 1 s).eval (1 / (n₀ : ℚ)) ≤
          ((r : ℚ) * (M : ℚ)) ^ s := by
    intro s
    rw [padeAngle_singleTA hr hj1 hjM s]
    simp only [Polynomial.eval_smul, Polynomial.eval_pow, Polynomial.map_mul,
      Polynomial.eval_mul, smul_eq_mul]
    obtain ⟨hL0, hL1⟩ := eval_denomProd_bounds (by omega : j ≤ n₀ + 1) hn₀
    obtain ⟨hR0, hR1⟩ := eval_denomProd_bounds (by omega : M + 1 ≤ n₀ + 1) hn₀
    have hQ0 : 0 ≤ (((denomProd 1 j).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) *
        ((denomProd (j + 1) (M + 1)).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))) ^ s :=
      pow_nonneg (mul_nonneg hL0 hR0) s
    have hQ1 : (((denomProd 1 j).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) *
        ((denomProd (j + 1) (M + 1)).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ))) ^ s ≤ 1 := by
      refine pow_le_one₀ (mul_nonneg hL0 hR0) ?_
      calc _ ≤ 1 * 1 := mul_le_mul hL1 hR1 hR0 zero_le_one
        _ = 1 := one_mul 1
    have hbin0 : 0 ≤ negInvBinom r s := negInvBinom_nonneg hr s
    have hbin1 : negInvBinom r s ≤ 1 := negInvBinom_le_one hr s
    refine ⟨by positivity, ?_⟩
    calc ((r : ℚ) ^ s * negInvBinom r s * (j : ℚ) ^ s) * _
        ≤ ((r : ℚ) ^ s * 1 * (M : ℚ) ^ s) * 1 := by
          refine mul_le_mul ?_ hQ1 hQ0 (by positivity)
          refine mul_le_mul ?_ (pow_le_pow_left₀ (by positivity) (by exact_mod_cast hjM) s)
            (by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_left hbin1 (by positivity)
      _ = ((r : ℚ) * (M : ℚ)) ^ s := by rw [mul_pow]; ring
  refine ⟨Finset.sum_nonneg fun s _ => ?_, ?_⟩
  · rw [Polynomial.eval_mul]
    exact mul_nonneg (hTA (ℓ - s)).1 (hsingle s).1
  · calc ∑ s ∈ range (ℓ + 1),
          (padeAngle (polyT r M) TA 1 (ℓ - s) *
            padeAngle (polyT r M) (singleTA j M) 1 s).eval (1 / (n₀ : ℚ))
        ≤ ∑ s ∈ range (ℓ + 1),
            (((r : ℚ) * (M : ℚ)) ^ (ℓ - s) * (starsBars F (ℓ - s) : ℚ)) *
              ((r : ℚ) * (M : ℚ)) ^ s := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [Polynomial.eval_mul]
          exact mul_le_mul (hTA (ℓ - s)).2 (hsingle s).2 (hsingle s).1 (by positivity)
      _ = ∑ s ∈ range (ℓ + 1), ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars F (ℓ - s) : ℚ) := by
          refine Finset.sum_congr rfl fun s hs => ?_
          have hsle : s ≤ ℓ := Nat.lt_succ_iff.mp (Finset.mem_range.mp hs)
          calc (((r : ℚ) * (M : ℚ)) ^ (ℓ - s) * (starsBars F (ℓ - s) : ℚ)) *
                ((r : ℚ) * (M : ℚ)) ^ s
              = (((r : ℚ) * (M : ℚ)) ^ (ℓ - s) * ((r : ℚ) * (M : ℚ)) ^ s) *
                  (starsBars F (ℓ - s) : ℚ) := by ring
            _ = ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars F (ℓ - s) : ℚ) := by
                rw [← pow_add, Nat.sub_add_cancel hsle]
      _ = ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars (F + 1) ℓ : ℚ) := by
          dsimp [starsBars]
          push_cast
          rw [Finset.mul_sum]

private theorem padeAngle_add_polyTA_eval_starsBars {r M n₀ : ℕ}
    (hr : 1 ≤ r) (hMn₀ : M ≤ n₀) (hn₀ : 1 ≤ n₀) :
    ∀ {b : ℕ}, b ≤ M → ∀ {TA : Polynomial ℤ} {F : ℕ},
      (∀ ℓ : ℕ,
        0 ≤ (padeAngle (polyT r M) TA 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
          (padeAngle (polyT r M) TA 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
            ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars F ℓ : ℚ)) →
      ∀ ℓ : ℕ,
        0 ≤ (padeAngle (polyT r M) (TA + polyTA b M) 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
          (padeAngle (polyT r M) (TA + polyTA b M) 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
            ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars (F + b) ℓ : ℚ)
  | 0, _, _, _, hTA => by
      intro ℓ
      rw [polyTA_zero, add_zero, Nat.add_zero]
      exact hTA ℓ
  | b + 1, hbM, TA, F, hTA => by
      have h1 := padeAngle_add_polyTA_eval_starsBars hr hMn₀ hn₀ (by omega : b ≤ M) hTA
      have h2 := padeAngle_add_singleTA_eval_starsBars hr hMn₀ hn₀ (by omega : 1 ≤ b + 1) hbM h1
      have hF : F + (b + 1) = (F + b) + 1 := by omega
      intro ℓ
      rw [polyTA_succ, ← add_assoc, hF]
      exact h2 ℓ

private theorem padeAngle_add_smul_polyTA_eval_starsBars {r M n₀ b : ℕ}
    (hr : 1 ≤ r) (hMn₀ : M ≤ n₀) (hn₀ : 1 ≤ n₀) (hbM : b ≤ M) :
    ∀ (m : ℕ) {TA : Polynomial ℤ} {F : ℕ},
      (∀ ℓ : ℕ,
        0 ≤ (padeAngle (polyT r M) TA 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
          (padeAngle (polyT r M) TA 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
            ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars F ℓ : ℚ)) →
      ∀ ℓ : ℕ,
        0 ≤ (padeAngle (polyT r M) (TA + (m : ℤ) • polyTA b M) 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
          (padeAngle (polyT r M) (TA + (m : ℤ) • polyTA b M) 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
            ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars (F + m * b) ℓ : ℚ)
  | 0, _, _, hTA => by
      intro ℓ
      rw [Nat.cast_zero, zero_smul, add_zero, Nat.zero_mul, Nat.add_zero]
      exact hTA ℓ
  | m + 1, TA, F, hTA => by
      have h1 := padeAngle_add_smul_polyTA_eval_starsBars hr hMn₀ hn₀ hbM m hTA
      have h2 := padeAngle_add_polyTA_eval_starsBars hr hMn₀ hn₀ hbM h1
      have hsplit : TA + ((m + 1 : ℕ) : ℤ) • polyTA b M =
          (TA + (m : ℤ) • polyTA b M) + polyTA b M := by
        push_cast
        rw [add_smul, one_smul, add_assoc]
      have hF : F + (m + 1) * b = (F + m * b) + b := by
        rw [Nat.succ_mul, add_assoc]
      intro ℓ
      rw [hsplit, hF]
      exact h2 ℓ

private theorem kummer_padeAngle_one_eval_starsBars {r M n₀ k : ℕ}
    (hr : 1 ≤ r) (hMn₀ : M ≤ n₀) (hn₀ : 1 ≤ n₀)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M) (e : Fin k → ℕ) :
    ∀ ℓ : ℕ,
      0 ≤ (padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
        (padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
          ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars (∑ i : Fin k, e i * B i) ℓ : ℚ) := by
  unfold kummerPolyTA
  suffices hfin : ∀ s : Finset (Fin k),
      ∀ ℓ : ℕ,
        0 ≤ (padeAngle (polyT r M) (∑ i ∈ s, (e i : ℤ) • polyTA (B i) M) 1 ℓ).eval
            (1 / (n₀ : ℚ)) ∧
          (padeAngle (polyT r M) (∑ i ∈ s, (e i : ℤ) • polyTA (B i) M) 1 ℓ).eval
            (1 / (n₀ : ℚ)) ≤
            ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars (∑ i ∈ s, e i * B i) ℓ : ℚ) by
    exact hfin Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty =>
      intro ℓ
      rw [Finset.sum_empty, Finset.sum_empty]
      exact padeAngle_zero_eval_starsBars ℓ
  | @insert a s ha ih =>
      have hstep := padeAngle_add_smul_polyTA_eval_starsBars hr hMn₀ hn₀ (hBM a) (e a) ih
      intro ℓ
      rw [Finset.sum_insert ha, Finset.sum_insert ha, add_comm ((e a : ℤ) • polyTA (B a) M),
        add_comm (e a * B a)]
      exact hstep ℓ

/-- Single-monomial `P = 1` Kummer Nagata helper `G_{e, ℓ}(z) = (T^ℓ / ℓ!) Φ_e^{(ℓ)}(z) / Φ_e(z)`
(`paper_jet_kummer.tex` lines 405–407): `r^ℓ G_{e, ℓ} ∈ ℤ[z]` and
`0 ≤ G_{e, ℓ}(1 / n₀) ≤ 2^{L M} (2 r M)^ℓ`. -/
theorem kummer_padeAngle_one_integrality_and_eval_bound {r M n₀ k L : ℕ}
    (hr : 1 ≤ r) (hM : 1 ≤ M) (hMn₀ : M ≤ n₀)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M)
    (e : Fin k → ℕ) (heL : ∑ i : Fin k, e i ≤ L) (ℓ : ℕ) :
    (∃ G : Polynomial ℤ,
      ((r ^ ℓ : ℕ) : ℚ) • padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ =
        G.map (Int.castRingHom ℚ)) ∧
    0 ≤ (padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ)) ∧
    (padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ)) ≤
      (2 : ℚ) ^ (L * M) * (2 * (r : ℚ) * (M : ℚ)) ^ ℓ := by
  have hn₀1 : 1 ≤ n₀ := le_trans hM hMn₀
  have hint : ∃ G : Polynomial ℤ,
      ((r ^ ℓ : ℕ) : ℚ) • padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ =
        G.map (Int.castRingHom ℚ) := by
    obtain ⟨G0, hG0⟩ := kummer_padeAngle_one_radFactorial_int hr B hBM e ℓ
    obtain ⟨q, hq⟩ := radFactorial_dvd_pow hr ℓ
    refine ⟨C (q : ℤ) * G0, ?_⟩
    have hcast : ((r ^ ℓ : ℕ) : ℚ) = (q : ℚ) * ((radFactorial r ℓ : ℕ) : ℚ) := by
      rw [hq]; push_cast; ring
    rw [hcast, ← smul_smul, hG0]
    simp [Polynomial.map_mul, Polynomial.smul_eq_C_mul]
  obtain ⟨heval0, heval1⟩ := kummer_padeAngle_one_eval_starsBars hr hMn₀ hn₀1 B hBM e ℓ
  have hF_le : ∑ i : Fin k, e i * B i ≤ L * M := by
    calc ∑ i : Fin k, e i * B i
        ≤ ∑ i : Fin k, e i * M :=
          Finset.sum_le_sum fun i _ => Nat.mul_le_mul_left (e i) (hBM i)
      _ = (∑ i : Fin k, e i) * M := (Finset.sum_mul _ _ _).symm
      _ ≤ L * M := Nat.mul_le_mul_right M heL
  refine ⟨hint, heval0, ?_⟩
  calc (padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ))
      ≤ ((r : ℚ) * (M : ℚ)) ^ ℓ * (starsBars (∑ i : Fin k, e i * B i) ℓ : ℚ) := heval1
    _ ≤ ((r : ℚ) * (M : ℚ)) ^ ℓ * ((2 ^ (ℓ + ∑ i : Fin k, e i * B i) : ℕ) : ℚ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast starsBars_le_two_pow _ ℓ
    _ ≤ ((r : ℚ) * (M : ℚ)) ^ ℓ * ((2 ^ (ℓ + L * M) : ℕ) : ℚ) := by
        refine mul_le_mul_of_nonneg_left ?_ (by positivity)
        exact_mod_cast Nat.pow_le_pow_right (by decide) (Nat.add_le_add_left hF_le ℓ)
    _ = (2 : ℚ) ^ (L * M) * (2 * (r : ℚ) * (M : ℚ)) ^ ℓ := by
        push_cast
        rw [pow_add, mul_pow, mul_pow]
        ring

/-! ### Private Helpers for Kummer Nagata Integrality, Degree, and Denominator Clearing -/

private theorem natDegree_kummerPolyTA_le_aux {k M : ℕ}
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M) (e : Fin k → ℕ) :
    (kummerPolyTA B M e).natDegree ≤ M - 1 := by
  unfold kummerPolyTA
  refine (Polynomial.natDegree_sum_le _ _).trans ?_
  refine Finset.sup_le fun i _ => ?_
  exact (Polynomial.natDegree_smul_le _ _).trans (natDegree_polyTA_le (hBM i))

private theorem kummer_nagata_radFactorial_integrality {r M k : ℕ} (hr : 1 ≤ r)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M)
    (e : Fin k → ℕ) (P : Polynomial ℤ) (u : ℕ) :
    ∃ Q : Polynomial ℤ,
      ((radFactorial r u : ℕ) : ℚ) • padeAngle (polyT r M) (kummerPolyTA B M e) P u =
        Q.map (Int.castRingHom ℚ) := by
  rw [padeAngle_leibniz, Finset.smul_sum]
  have hterm : ∀ ℓ ∈ range (u + 1),
      ∃ Q : Polynomial ℤ,
        ((radFactorial r u : ℕ) : ℚ) •
          (((polyT r M ^ (u - ℓ) * intHasseDeriv (u - ℓ) P).map (Int.castRingHom ℚ)) *
            padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ) =
          Q.map (Int.castRingHom ℚ) := by
    intro ℓ hℓ
    have hle : ℓ ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
    obtain ⟨G, hG⟩ := kummer_padeAngle_one_radFactorial_int hr B hBM e ℓ
    have hdvd : radFactorial r ℓ ∣ radFactorial r u := by
      have hmul_dvd := radFactorial_mul_dvd_add r (u - ℓ) ℓ
      rw [Nat.sub_add_cancel hle] at hmul_dvd
      exact dvd_trans (dvd_mul_left (radFactorial r ℓ) (radFactorial r (u - ℓ))) hmul_dvd
    obtain ⟨q, hq⟩ := hdvd
    refine ⟨C (q : ℤ) * (polyT r M ^ (u - ℓ) * intHasseDeriv (u - ℓ) P) * G, ?_⟩
    have hcast : ((radFactorial r u : ℕ) : ℚ) = ((radFactorial r ℓ : ℕ) : ℚ) * (q : ℚ) := by
      rw [hq]; push_cast; ring
    rw [hcast]
    calc (((radFactorial r ℓ : ℕ) : ℚ) * (q : ℚ)) •
          (((polyT r M ^ (u - ℓ) * intHasseDeriv (u - ℓ) P).map (Int.castRingHom ℚ)) *
            padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ)
        = (q : ℚ) •
            (((polyT r M ^ (u - ℓ) * intHasseDeriv (u - ℓ) P).map (Int.castRingHom ℚ)) *
              (((radFactorial r ℓ : ℕ) : ℚ) • padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ)) := by
          simp only [Polynomial.smul_eq_C_mul, C_mul]
          ring
      _ = (q : ℚ) •
            (((polyT r M ^ (u - ℓ) * intHasseDeriv (u - ℓ) P).map (Int.castRingHom ℚ)) *
              G.map (Int.castRingHom ℚ)) := by rw [hG]
      _ = (C (q : ℤ) * (polyT r M ^ (u - ℓ) * intHasseDeriv (u - ℓ) P) * G).map
            (Int.castRingHom ℚ) := by
          simp [Polynomial.map_mul, Polynomial.smul_eq_C_mul, mul_assoc]
  choose Qf hQf using hterm
  refine ⟨∑ ℓ ∈ range (u + 1), if hℓ : ℓ ∈ range (u + 1) then Qf ℓ hℓ else 0, ?_⟩
  rw [Polynomial.map_sum]
  refine Finset.sum_congr rfl fun ℓ hℓ => ?_
  simp only [hℓ, ↓reduceDIte]
  exact hQf ℓ hℓ

/-- **Lemma 2.5(a) Integrality & Denominator Clearing (`lem:jet-nagata`(a), `paper_jet_kummer.tex` lines 383, 605)**:
`r^u P_e^{⟨u⟩}(z) ∈ ℤ[z]` of degree `≤ D + u M`, and for all `u ≤ U_max`,
`r^{U_max} n₀^{D + U_max M} P_e^{⟨u⟩}(1 / n₀) ∈ ℤ`. -/
theorem kummer_nagata_integrality_and_denom {r M D n₀ k u U_max : ℕ}
    (hr : 1 ≤ r) (hM : 1 ≤ M) (hn₀ : 1 ≤ n₀)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M)
    (e : Fin k → ℕ) (P : Polynomial ℤ) (hP_deg : P.natDegree ≤ D)
    (hu : u ≤ U_max) :
    (∃ Q : Polynomial ℤ,
      ((r ^ u : ℕ) : ℚ) • padeAngle (polyT r M) (kummerPolyTA B M e) P u =
        Q.map (Int.castRingHom ℚ) ∧
      Q.natDegree ≤ D + u * M) ∧
    (∃ z : ℤ,
      ((r ^ U_max * n₀ ^ (D + U_max * M) : ℕ) : ℚ) *
        (padeAngle (polyT r M) (kummerPolyTA B M e) P u).eval (1 / (n₀ : ℚ)) = z) := by
  obtain ⟨Q0, hQ0⟩ := kummer_nagata_radFactorial_integrality hr B hBM e P u
  obtain ⟨q, hq⟩ := radFactorial_dvd_pow hr u
  let Q : Polynomial ℤ := C (q : ℤ) * Q0
  have hQ_eq : ((r ^ u : ℕ) : ℚ) • padeAngle (polyT r M) (kummerPolyTA B M e) P u =
      Q.map (Int.castRingHom ℚ) := by
    have hcast : ((r ^ u : ℕ) : ℚ) = (q : ℚ) * ((radFactorial r u : ℕ) : ℚ) := by
      rw [hq]; push_cast; ring
    rw [hcast, ← smul_smul, hQ0]
    simp [Q, Polynomial.map_mul, Polynomial.smul_eq_C_mul]
  have hQ_deg : Q.natDegree ≤ D + u * M := by
    rw [← natDegree_map_intCast, ← hQ_eq]
    unfold padeAngle
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    refine (Polynomial.natDegree_smul_le _ _).trans ?_
    rw [natDegree_map_intCast]
    exact natDegree_padeScaledAngle_le (polyT r M) (kummerPolyTA B M e) P D M hM
      (natDegree_polyT_le r M) (natDegree_kummerPolyTA_le_aux B hBM e) hP_deg u
  refine ⟨⟨Q, hQ_eq, hQ_deg⟩, ?_⟩
  obtain ⟨z0, hz0⟩ := int_poly_eval_one_div_denom Q hQ_deg n₀ hn₀
  have heval := congr_arg (Polynomial.eval (1 / (n₀ : ℚ))) hQ_eq
  rw [Polynomial.eval_smul, smul_eq_mul] at heval
  have hz_u :
      ((r ^ u * n₀ ^ (D + u * M) : ℕ) : ℚ) *
        (padeAngle (polyT r M) (kummerPolyTA B M e) P u).eval (1 / (n₀ : ℚ)) = (z0 : ℚ) := by
    calc ((r ^ u * n₀ ^ (D + u * M) : ℕ) : ℚ) *
          (padeAngle (polyT r M) (kummerPolyTA B M e) P u).eval (1 / (n₀ : ℚ))
        = ((n₀ ^ (D + u * M) : ℕ) : ℚ) *
            (((r ^ u : ℕ) : ℚ) *
              (padeAngle (polyT r M) (kummerPolyTA B M e) P u).eval (1 / (n₀ : ℚ))) := by
          push_cast; ring
      _ = ((n₀ ^ (D + u * M) : ℕ) : ℚ) * (Q.map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) := by
          rw [heval]
      _ = (z0 : ℚ) := hz0
  let mult : ℕ := r ^ (U_max - u) * n₀ ^ ((U_max - u) * M)
  refine ⟨(mult : ℤ) * z0, ?_⟩
  have hZ_split :
      r ^ U_max * n₀ ^ (D + U_max * M) =
        mult * (r ^ u * n₀ ^ (D + u * M)) := by
    dsimp [mult]
    have h1 : r ^ (U_max - u) * r ^ u = r ^ U_max := by
      rw [← pow_add, Nat.sub_add_cancel hu]
    have h2 : n₀ ^ ((U_max - u) * M) * n₀ ^ (D + u * M) = n₀ ^ (D + U_max * M) := by
      rw [← pow_add]
      congr 1
      calc (U_max - u) * M + (D + u * M)
          = D + ((U_max - u) * M + u * M) := by ring
        _ = D + (U_max - u + u) * M := by rw [← add_mul]
        _ = D + U_max * M := by rw [Nat.sub_add_cancel hu]
    calc r ^ U_max * n₀ ^ (D + U_max * M)
        = (r ^ (U_max - u) * r ^ u) * (n₀ ^ ((U_max - u) * M) * n₀ ^ (D + u * M)) := by
          rw [h1, h2]
      _ = r ^ (U_max - u) * n₀ ^ ((U_max - u) * M) * (r ^ u * n₀ ^ (D + u * M)) := by ring
  have hZ_Q :
      ((r ^ U_max * n₀ ^ (D + U_max * M) : ℕ) : ℚ) =
        (mult : ℚ) * ((r ^ u * n₀ ^ (D + u * M) : ℕ) : ℚ) := by
    rw [hZ_split]; push_cast; rfl
  rw [hZ_Q, mul_assoc, hz_u]
  push_cast
  rfl

/-! ### Lemma 2.5(a) Evaluation Upper Bound -/

private theorem geom_half_sum_le_two_real (K : ℕ) :
    ∑ n ∈ range K, ((1 : ℝ) / 2) ^ n ≤ 2 := by
  have hQ := geom_half_sum_le_two K
  have hR : ((∑ n ∈ range K, ((1 : ℚ) / 2) ^ n : ℚ) : ℝ) ≤ ((2 : ℚ) : ℝ) :=
    Rat.cast_le.mpr hQ
  simpa [Rat.cast_sum, Rat.cast_pow] using hR

/-- **Lemma 2.5(a) Evaluation Upper Bound (`eq:kummer-nagata-bound`, `paper_jet_kummer.tex` lines 385, 407)**:
When `M ≤ N / 8`, `N ≤ N_cal ≤ n₀ < 2 * N_cal`, `∑_i e_i ≤ L`, `deg P ≤ D`, and
`|[z^v] P| ≤ B₀ (2 M)^v`, we have `|P_e^{⟨u⟩}(1 / n₀)| ≤ (4 r N_cal)^{u + 1} 2^{L M} B₀`. -/
theorem kummer_nagata_eval_abs_bound {r M D N N_cal n₀ k L u : ℕ} {B₀ : ℝ}
    (hr : 1 ≤ r) (hM : 1 ≤ M) (hMN : 8 * M ≤ N)
    (hN_cal : N ≤ N_cal) (hn₀_low : N_cal ≤ n₀) (hn₀_high : n₀ < 2 * N_cal)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M)
    (e : Fin k → ℕ) (heL : ∑ i : Fin k, e i ≤ L)
    (P : Polynomial ℤ) (hP_deg : P.natDegree ≤ D)
    (hB₀ : 0 ≤ B₀)
    (hP_coeff : ∀ v ≤ D, |((P.coeff v : ℤ) : ℝ)| ≤ B₀ * (2 * (M : ℝ)) ^ v) :
    |(((padeAngle (polyT r M) (kummerPolyTA B M e) P u).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ)| ≤
      (4 * (r : ℝ) * (N_cal : ℝ)) ^ (u + 1) * (2 : ℝ) ^ (L * M) * B₀ := by
  have hn₀1 : 1 ≤ n₀ := by omega
  have hMn₀ : M ≤ n₀ := by omega
  have hn0R_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀1
  have h4M_half : (4 * (M : ℝ)) / (n₀ : ℝ) ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ hn0R_pos (by norm_num : (0 : ℝ) < 2)]
    have h8 : (8 * (M : ℝ)) ≤ (n₀ : ℝ) := by exact_mod_cast (by omega : 8 * M ≤ n₀)
    linarith only [h8]
  have hP_coeff_all : ∀ v : ℕ, |((P.coeff v : ℤ) : ℝ)| ≤ B₀ * (2 * (M : ℝ)) ^ v := by
    intro v
    by_cases hv : v ≤ D
    · exact hP_coeff v hv
    · have h0 : P.coeff v = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_deg (by omega))
      rw [h0]
      simp only [Int.cast_zero, abs_zero]
      positivity
  have hhasse_bound : ∀ m : ℕ,
      |((((intHasseDeriv m P).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ)| ≤
        2 * (2 * (N_cal : ℝ)) ^ m * B₀ := by
    intro m
    rw [eval_intHasseDeriv, Rat.cast_sum]
    calc |∑ n ∈ range (P.natDegree + 1),
            (((P.coeff n : ℚ) * (Nat.choose n m : ℚ) * (1 / (n₀ : ℚ)) ^ (n - m) : ℚ) : ℝ)|
        ≤ ∑ n ∈ range (P.natDegree + 1),
            |(((P.coeff n : ℚ) * (Nat.choose n m : ℚ) * (1 / (n₀ : ℚ)) ^ (n - m) : ℚ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ n ∈ range (P.natDegree + 1),
            (n₀ : ℝ) ^ m * B₀ * ((1 : ℝ) / 2) ^ n := by
          refine Finset.sum_le_sum fun n _ => ?_
          push_cast
          rw [abs_mul, abs_mul]
          by_cases hmn : m ≤ n
          · have hpow_x : |(1 / (n₀ : ℝ)) ^ (n - m)| = (n₀ : ℝ) ^ m / (n₀ : ℝ) ^ n := by
              rw [abs_of_nonneg (by positivity), one_div_pow]
              field_simp [ne_of_gt hn0R_pos]
              rw [← pow_add, Nat.sub_add_cancel hmn]
            have hch : |(Nat.choose n m : ℝ)| ≤ (2 : ℝ) ^ n := by
              rw [abs_of_nonneg (by positivity)]
              exact_mod_cast nat_choose_le_two_pow n m
            calc |((P.coeff n : ℤ) : ℝ)| * |(Nat.choose n m : ℝ)| * |(1 / (n₀ : ℝ)) ^ (n - m)|
                ≤ (B₀ * (2 * (M : ℝ)) ^ n) * (2 : ℝ) ^ n * ((n₀ : ℝ) ^ m / (n₀ : ℝ) ^ n) := by
                  rw [hpow_x]
                  refine mul_le_mul_of_nonneg_right ?_ (by positivity)
                  exact mul_le_mul (hP_coeff_all n) hch (abs_nonneg _) (by positivity)
              _ = (n₀ : ℝ) ^ m * B₀ * ((4 * (M : ℝ)) / (n₀ : ℝ)) ^ n := by
                  rw [div_pow, mul_assoc B₀, ← mul_pow]
                  have h22 : (2 * (M : ℝ) * 2) = 4 * (M : ℝ) := by ring
                  rw [h22]
                  field_simp [ne_of_gt hn0R_pos]
              _ ≤ (n₀ : ℝ) ^ m * B₀ * ((1 : ℝ) / 2) ^ n := by
                  refine mul_le_mul_of_nonneg_left
                    (pow_le_pow_left₀ (by positivity) h4M_half n) (by positivity)
          · have hch0 : Nat.choose n m = 0 := Nat.choose_eq_zero_of_lt (by omega)
            rw [hch0]
            simp only [Nat.cast_zero, abs_zero, mul_zero, zero_mul]
            positivity
      _ = (n₀ : ℝ) ^ m * B₀ * (∑ n ∈ range (P.natDegree + 1), ((1 : ℝ) / 2) ^ n) := by
          rw [← Finset.mul_sum]
      _ ≤ (2 * (N_cal : ℝ)) ^ m * B₀ * 2 := by
          have hn_le : (n₀ : ℝ) ≤ 2 * (N_cal : ℝ) := by exact_mod_cast (le_of_lt hn₀_high)
          refine mul_le_mul ?_ (geom_half_sum_le_two_real _)
            (Finset.sum_nonneg fun _ _ => by positivity) (by positivity)
          exact mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (by positivity) hn_le m) hB₀
      _ = 2 * (2 * (N_cal : ℝ)) ^ m * B₀ := by ring
  rw [padeAngle_leibniz, poly_eval_sum, Rat.cast_sum]
  obtain ⟨hT0Q, hTrQ⟩ := eval_polyT_bounds hr hMn₀ hn₀1
  have hT0 : (0 : ℝ) ≤ ((((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) := by
    exact_mod_cast hT0Q
  have hTr : ((((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) ≤ (r : ℝ) := by
    exact_mod_cast hTrQ
  calc |∑ ℓ ∈ range (u + 1),
          (((((polyT r M ^ (u - ℓ) * intHasseDeriv (u - ℓ) P).map (Int.castRingHom ℚ)) *
            padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ)|
      ≤ ∑ ℓ ∈ range (u + 1),
          |(((((polyT r M ^ (u - ℓ) * intHasseDeriv (u - ℓ) P).map (Int.castRingHom ℚ)) *
            padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ)| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ _ℓ ∈ range (u + 1),
          2 * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (L * M) * B₀ := by
        refine Finset.sum_le_sum fun ℓ hℓ => ?_
        have hle : ℓ ≤ u := Nat.lt_succ_iff.mp (Finset.mem_range.mp hℓ)
        simp only [Polynomial.map_mul, Polynomial.map_pow, Polynomial.eval_mul,
          Polynomial.eval_pow, Rat.cast_mul, Rat.cast_pow, abs_mul]
        obtain ⟨_, hG0Q, hG1Q⟩ :=
          kummer_padeAngle_one_integrality_and_eval_bound hr hM hMn₀ B hBM e heL ℓ
        have hG0 : (0 : ℝ) ≤
            (((padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) := by
          exact_mod_cast hG0Q
        have hG1 :
            (((padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) ≤
              (2 : ℝ) ^ (L * M) * (2 * (r : ℝ) * (M : ℝ)) ^ ℓ := by
          have hcast := Rat.cast_le (K := ℝ).mpr hG1Q
          simpa [Rat.cast_mul, Rat.cast_pow] using hcast
        have hT_pow :
            |((((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) ^ (u - ℓ)| ≤
              (r : ℝ) ^ (u - ℓ) := by
          rw [abs_of_nonneg (pow_nonneg hT0 _)]
          exact pow_le_pow_left₀ hT0 hTr (u - ℓ)
        have hG_N :
            |(((padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ)| ≤
              (2 : ℝ) ^ (L * M) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ ℓ := by
          rw [abs_of_nonneg hG0]
          refine hG1.trans (mul_le_mul_of_nonneg_left ?_ (by positivity))
          refine pow_le_pow_left₀ (by positivity) ?_ ℓ
          have hMN1 : (M : ℝ) ≤ (N_cal : ℝ) := by exact_mod_cast (by omega : M ≤ N_cal)
          have hr_nn : (0 : ℝ) ≤ (r : ℝ) := by positivity
          nlinarith only [hMN1, hr_nn]
        calc |((((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) ^ (u - ℓ)| *
              |((((intHasseDeriv (u - ℓ) P).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ)| *
              |(((padeAngle (polyT r M) (kummerPolyTA B M e) 1 ℓ).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ)|
            ≤ ((r : ℝ) ^ (u - ℓ) * (2 * (2 * (N_cal : ℝ)) ^ (u - ℓ) * B₀)) *
                ((2 : ℝ) ^ (L * M) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ ℓ) := by
              refine mul_le_mul (mul_le_mul hT_pow (hhasse_bound (u - ℓ)) (abs_nonneg _)
                (by positivity)) hG_N (abs_nonneg _) (by positivity)
          _ = 2 * ((2 * (r : ℝ) * (N_cal : ℝ)) ^ (u - ℓ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ ℓ) *
                (2 : ℝ) ^ (L * M) * B₀ := by
              rw [mul_pow, mul_pow]
              ring
          _ = 2 * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (L * M) * B₀ := by
              rw [← pow_add, Nat.sub_add_cancel hle]
    _ = ((2 * (u + 1) * 2 ^ u : ℕ) : ℝ) * ((r : ℝ) * (N_cal : ℝ)) ^ u *
          (2 : ℝ) ^ (L * M) * B₀ := by
        simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
        push_cast
        rw [mul_pow]
        ring
    _ ≤ ((4 ^ (u + 1) : ℕ) : ℝ) * ((r : ℝ) * (N_cal : ℝ)) ^ (u + 1) *
          (2 : ℝ) ^ (L * M) * B₀ := by
        have h4 : ((2 * (u + 1) * 2 ^ u : ℕ) : ℝ) ≤ ((4 ^ (u + 1) : ℕ) : ℝ) := by
          exact_mod_cast two_mul_succ_mul_two_pow_le_four_pow u
        have hrN1 : (1 : ℝ) ≤ (r : ℝ) * (N_cal : ℝ) := by
          have : 1 ≤ r * N_cal := Nat.mul_pos (by omega) (by omega)
          exact_mod_cast this
        have hpow_le : ((r : ℝ) * (N_cal : ℝ)) ^ u ≤ ((r : ℝ) * (N_cal : ℝ)) ^ (u + 1) := by
          rw [pow_succ]
          exact le_mul_of_one_le_right (by positivity) hrN1
        refine mul_le_mul_of_nonneg_right
          (mul_le_mul_of_nonneg_right
            (mul_le_mul h4 hpow_le (by positivity) (by positivity))
            (by positivity))
          hB₀
    _ = (4 * (r : ℝ) * (N_cal : ℝ)) ^ (u + 1) * (2 : ℝ) ^ (L * M) * B₀ := by
        push_cast
        rw [mul_pow, mul_pow]
        ring

/-! ### Private Helpers & Lemma 2.5(b) Divided-Power Leibniz Jet-Nagata Commutation -/

private theorem multiBinom_eq_zero_of_not_forall_le {k : ℕ} {e ν : Fin k → ℕ}
    (hnot : ¬ ∀ i : Fin k, ν i ≤ e i) :
    multiBinom e ν = 0 := by
  rw [not_forall] at hnot
  obtain ⟨i₀, hi₀⟩ := hnot
  unfold multiBinom
  exact Finset.prod_eq_zero (Finset.mem_univ i₀)
    (Nat.choose_eq_zero_of_lt (Nat.lt_of_not_ge hi₀))

private theorem kummerSeries_add (r : ℕ) {k : ℕ} (B : Fin k → ℕ) (a b : Fin k → ℕ) :
    kummerSeries r B a * kummerSeries r B b = kummerSeries r B (fun i => a i + b i) := by
  unfold kummerSeries
  rw [← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => (pow_add _ (a i) (b i)).symm

private theorem kummerSeries_mul_multiBinom_smul (r : ℕ) {k : ℕ}
    (B : Fin k → ℕ) (e ν : Fin k → ℕ) (F : PowerSeries ℚ) :
    kummerSeries r B ν *
        ((multiBinom e ν : ℚ) • (F * kummerSeries r B (fun i => e i - ν i))) =
      (multiBinom e ν : ℚ) • (F * kummerSeries r B e) := by
  by_cases hle : ∀ i : Fin k, ν i ≤ e i
  · have hadd : (fun i : Fin k => ν i + (e i - ν i)) = e := by
      funext i
      exact Nat.add_sub_of_le (hle i)
    have hmul : kummerSeries r B ν * kummerSeries r B (fun i => e i - ν i) = kummerSeries r B e := by
      rw [kummerSeries_add, hadd]
    calc kummerSeries r B ν *
          ((multiBinom e ν : ℚ) • (F * kummerSeries r B (fun i => e i - ν i)))
        = (multiBinom e ν : ℚ) •
            (F * (kummerSeries r B ν * kummerSeries r B (fun i => e i - ν i))) := by
          simp only [PowerSeries.smul_eq_C_mul]
          ring
      _ = (multiBinom e ν : ℚ) • (F * kummerSeries r B e) := by rw [hmul]
  · rw [multiBinom_eq_zero_of_not_forall_le hle]
    simp

/-- **Lemma 2.5(b) Exact Divided-Power Leibniz Jet-Nagata Commutation
(`eq:leibniz-commutation`, `paper_jet_kummer.tex` lines 389, 409–415)**:
In `PowerSeries ℚ`,
`Φ_ν(z) · (1 / ν!) (∂_Y^ν F^{⟨u⟩})(z, ω(z)) = (T(z)^u / u!) D^u (Φ_ν(z) R_{|ν|, ν}(z))`. -/
theorem kummer_leibniz_divided_commutation {r M k q : ℕ} (hr : 1 ≤ r)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M)
    (E : Fin q → (Fin k → ℕ)) (P : Fin q → Polynomial ℤ)
    (ν : Fin k → ℕ) (u : ℕ) :
    kummerSeries r B ν * kummerNagataJetSeries r M B E P u ν =
      ((1 : ℚ) / (Nat.factorial u : ℚ)) •
        (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) ^ u *
          (PowerSeries.derivative^[u])
            (kummerSeries r B ν * kummerJetSeries r B E P ν)) := by
  unfold kummerNagataJetSeries kummerJetSeries
  rw [Finset.mul_sum, Finset.mul_sum, iterDeriv_ps_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [kummerSeries_mul_multiBinom_smul, kummerSeries_mul_multiBinom_smul, iterDeriv_ps_smul]
  have hterm := padeAngle_mul_omega_of_ode (polyT r M) (kummerPolyTA B M (E s)) (P s)
    (kummerSeries r B (E s)) (polyT_mul_derivative_kummerSeries hr B hBM (E s)) u
  rw [hterm]
  simp only [PowerSeries.smul_eq_C_mul]
  ring

/-! ### Private Helpers & Lemma 2.5(b) Divided-Power Evaluation Remainder Bound -/

private theorem multiBinom_le_two_pow {k L : ℕ} {e : Fin k → ℕ}
    (heL : ∑ i : Fin k, e i ≤ L) (ν : Fin k → ℕ) :
    multiBinom e ν ≤ 2 ^ L := by
  unfold multiBinom
  calc ∏ i : Fin k, Nat.choose (e i) (ν i)
      ≤ ∏ i : Fin k, 2 ^ (e i) :=
        Finset.prod_le_prod fun i _ => nat_choose_le_two_pow (e i) (ν i)
    _ = 2 ^ (∑ i : Fin k, e i) := Finset.prod_pow_eq_pow_sum _ _ _
    _ ≤ 2 ^ L := Nat.pow_le_pow_right (by decide) heL

private theorem psSummable_smul_rat (c : ℚ) {F : PowerSeries ℚ} {x : ℝ}
    (hF : psSummable F x) :
    psSummable (c • F) x := by
  unfold psSummable
  have h := hF.mul_left ‖(c : ℝ)‖
  refine h.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
  have hterm : psTerm (c • F) x n = (c : ℝ) * psTerm F x n := by
    unfold psTerm
    rw [map_smul, smul_eq_mul, Rat.cast_mul, mul_assoc]
  rw [hterm, norm_mul]

private theorem psEval_smul_rat (c : ℚ) (F : PowerSeries ℚ) (x : ℝ) :
    psEval (c • F) x = (c : ℝ) * psEval F x := by
  unfold psEval
  have hterm : (fun n => psTerm (c • F) x n) = fun n => (c : ℝ) * psTerm F x n := by
    funext n
    unfold psTerm
    rw [map_smul, smul_eq_mul, Rat.cast_mul, mul_assoc]
  rw [hterm, tsum_mul_left]

private theorem rpow_le_rpow_of_le_one {q y z : ℝ}
    (hq_pos : 0 < q) (hq_le1 : q ≤ 1) (hyz : y ≤ z) :
    q ^ z ≤ q ^ y := by
  rw [Real.rpow_def_of_pos hq_pos, Real.rpow_def_of_pos hq_pos]
  refine Real.exp_le_exp.mpr ?_
  have hlog : Real.log q ≤ 0 := Real.log_nonpos (le_of_lt hq_pos) hq_le1
  exact mul_le_mul_of_nonpos_left hyz hlog

private theorem coeff_polyToPS_mul_eq_sum_range_deg {D : ℕ}
    (P : Polynomial ℤ) (hP_deg : P.natDegree ≤ D) (Φ : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m (polyToPS (P.map (Int.castRingHom ℚ)) * Φ) =
      ∑ v ∈ range (D + 1),
        if v ≤ m then ((P.coeff v : ℤ) : ℚ) * PowerSeries.coeff (m - v) Φ else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hlhs :
      (∑ v ∈ range (m + 1),
          PowerSeries.coeff v (polyToPS (P.map (Int.castRingHom ℚ))) *
            PowerSeries.coeff (m - v) Φ) =
        ∑ v ∈ range (m + 1), ((P.coeff v : ℤ) : ℚ) * PowerSeries.coeff (m - v) Φ := by
    refine Finset.sum_congr rfl fun v _ => ?_
    rw [coeff_polyToPS, Polynomial.coeff_map, apply_intCastRingHom]
  rw [hlhs]
  by_cases hmD : m ≤ D
  · refine (Finset.sum_congr rfl fun v hv => ?_).trans
      (Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ D + 1)) fun v _ hv_not => ?_)
    · have hvm : v ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
      simp [hvm]
    · have hnot : ¬ v ≤ m := by
        simp only [Finset.mem_range, not_lt] at hv_not
        omega
      simp [hnot]
  · symm
    refine (Finset.sum_congr rfl fun v hv => ?_).trans
      (Finset.sum_subset (Finset.range_mono (by omega : D + 1 ≤ m + 1)) fun v _ hv_not => ?_)
    · have hvm : v ≤ m := by
        have hvD : v ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
        omega
      simp [hvm]
    · have hgt : D < v := by
        simp only [Finset.mem_range, not_lt] at hv_not
        omega
      have h0 : P.coeff v = 0 :=
        Polynomial.coeff_eq_zero_of_natDegree_lt (lt_of_le_of_lt hP_deg hgt)
      simp [h0]

/-- **Lemma 2.5(b) Divided-Power Evaluation Remainder Bound (`0 ≤ w` Extension)**:
If `ord_0 R_{|ν|, ν} ≥ ⌊w D⌋ + 1` (`w ≥ 0`), then at `z = 1 / n₀` (`M ≤ N / 8`,
`N ≤ N_cal ≤ n₀ < 2 * N_cal`),
`|(1 / ν!) (∂_Y^ν F^{⟨u⟩})(1 / n₀, ω(1 / n₀))| ≤ 2^{L + 1} q (D + 1) (2 r N_cal)^u 2^{L M} B₀ (4 M / N_cal)^{w D}`. -/
theorem kummer_leibniz_divided_eval_bound_nonneg {r M D N N_cal n₀ k q L u : ℕ} {B₀ w : ℝ}
    (hr : 1 ≤ r) (hM : 1 ≤ M) (hMN : 8 * M ≤ N)
    (hN_cal : N ≤ N_cal) (hn₀_low : N_cal ≤ n₀) (hn₀_high : n₀ < 2 * N_cal)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M)
    (E : Fin q → (Fin k → ℕ)) (hEL : ∀ s : Fin q, ∑ i : Fin k, E s i ≤ L)
    (P : Fin q → Polynomial ℤ) (hP_deg : ∀ s : Fin q, (P s).natDegree ≤ D)
    (hB₀ : 0 ≤ B₀)
    (hP_coeff : ∀ (s : Fin q), ∀ v ≤ D, |(((P s).coeff v : ℤ) : ℝ)| ≤ B₀ * (2 * (M : ℝ)) ^ v)
    (ν : Fin k → ℕ) (hνL : ∑ i : Fin k, ν i ≤ L)
    (hw : 0 ≤ w)
    (hord : ∀ m < Nat.floor (w * (D : ℝ)) + 1,
      PowerSeries.coeff m (kummerJetSeries r B E P ν) = 0) :
    |kummerDividedPartial E
        (fun s =>
          (((padeAngle (polyT r M) (kummerPolyTA B M (E s)) (P s) u).eval
            (1 / (n₀ : ℚ)) : ℚ) : ℝ))
        ν (kummerRealVec r B (1 / (n₀ : ℝ)))| ≤
      (2 : ℝ) ^ (L + 1) * (q : ℝ) * ((D + 1 : ℕ) : ℝ) *
        (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (L * M) * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (w * (D : ℝ)) := by
  have _ := hνL
  have _ := hw
  have hn₀1 : 1 ≤ n₀ := by omega
  have hMn₀ : M ≤ n₀ := by omega
  have hN1 : 1 ≤ N_cal := by omega
  have hn0R_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀1
  have hNR_pos : (0 : ℝ) < (N_cal : ℝ) := Nat.cast_pos.mpr hN1
  let x : ℝ := 1 / (n₀ : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hcast_x : ((1 / (n₀ : ℚ) : ℚ) : ℝ) = x := by dsimp [x]; push_cast; rfl
  have hxM : 2 * (M : ℝ) * x < 1 := by
    dsimp [x]
    rw [mul_one_div, div_lt_one hn0R_pos]
    have h2M_lt : 2 * M < n₀ := by omega
    exact_mod_cast h2M_lt
  let q_ratio : ℝ := (4 * (M : ℝ)) / (N_cal : ℝ)
  have hq_pos : 0 < q_ratio := by dsimp [q_ratio]; positivity
  have hq_half : q_ratio ≤ (1 : ℝ) / 2 := by
    dsimp [q_ratio]
    rw [div_le_div_iff₀ hNR_pos (by norm_num : (0 : ℝ) < 2)]
    have h8 : (8 * (M : ℝ)) ≤ (N_cal : ℝ) := by exact_mod_cast (by omega : 8 * M ≤ N_cal)
    linarith only [h8]
  have hq_le1 : q_ratio ≤ 1 := hq_half.trans (by norm_num)
  -- Step 1: Bridge `kummerDividedPartial` to `psEval (kummerNagataJetSeries ...)` at `x = 1 / n₀`
  have hsum_kummer : ∀ e : Fin k → ℕ,
      psSummable (kummerSeries r B e) x ∧
      psEval (kummerSeries r B e) x = ∏ i : Fin k, (omegaReal r (B i) x) ^ (e i) ∧
      1 ≤ psEval (kummerSeries r B e) x :=
    fun e => psSummable_kummerSeries_and_eval_eq hr B hBM e hx0 hxM
  have hnag_summable : psSummable (kummerNagataJetSeries r M B E P u ν) x := by
    unfold kummerNagataJetSeries
    refine psSummable_sum Finset.univ _ x fun s _ => ?_
    exact psSummable_smul_rat _
      (psSummable_mul (psSummable_polyToPS _ x) (hsum_kummer _).1)
  have hnag_eval :
      psEval (kummerNagataJetSeries r M B E P u ν) x =
        kummerDividedPartial E
          (fun s =>
            (((padeAngle (polyT r M) (kummerPolyTA B M (E s)) (P s) u).eval
              (1 / (n₀ : ℚ)) : ℚ) : ℝ))
          ν (kummerRealVec r B x) := by
    unfold kummerNagataJetSeries kummerDividedPartial kummerRealVec
    rw [psEval_sum]
    · refine Finset.sum_congr rfl fun s _ => ?_
      rw [psEval_smul_rat, psEval_mul (psSummable_polyToPS _ x) (hsum_kummer _).1,
        ← hcast_x, psEval_polyToPS_rat, hcast_x, (hsum_kummer _).2.1]
      push_cast
      ring
    · intro s _
      exact psSummable_smul_rat _
        (psSummable_mul (psSummable_polyToPS _ x) (hsum_kummer _).1)
  -- Step 2: Multiply by `Φ_ν(x) ≥ 1` and apply `kummer_leibniz_divided_commutation`
  set G : PowerSeries ℚ := kummerSeries r B ν * kummerJetSeries r B E P ν
  set G_u : PowerSeries ℚ :=
    ((1 : ℚ) / (Nat.factorial u : ℚ)) • ((PowerSeries.derivative^[u]) G)
  let O_ord : ℕ := Nat.floor (w * (D : ℝ)) + 1
  have hG_vanish : ∀ m < O_ord, PowerSeries.coeff m G = 0 := by
    intro m hm
    dsimp [G]
    rw [PowerSeries.coeff_mul]
    refine Finset.sum_eq_zero fun kl hkl => ?_
    have hsum : kl.1 + kl.2 = m := Finset.mem_antidiagonal.mp hkl
    have hkl2 : kl.2 < O_ord := by omega
    rw [hord kl.2 hkl2, mul_zero]
  have hG_eq :
      G = ∑ s : Fin q,
        (multiBinom (E s) ν : ℚ) •
          (polyToPS ((P s).map (Int.castRingHom ℚ)) * kummerSeries r B (E s)) := by
    dsimp [G, kummerJetSeries]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => kummerSeries_mul_multiBinom_smul r B (E s) ν _
  let C_G : ℝ := (2 : ℝ) ^ L * (q : ℝ) * ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L * M) * B₀
  have hCG_nn : 0 ≤ C_G := by dsimp [C_G]; positivity
  -- Step 3: Bound every coefficient `[z^m] G` by `C_G * (2 * M)^m`
  have hG_coeff_bound : ∀ m : ℕ,
      |((PowerSeries.coeff m G : ℚ) : ℝ)| ≤ C_G * (2 * (M : ℝ)) ^ m := by
    intro m
    rw [hG_eq, map_sum, Rat.cast_sum]
    calc |∑ s : Fin q,
            ((PowerSeries.coeff m
              ((multiBinom (E s) ν : ℚ) •
                (polyToPS ((P s).map (Int.castRingHom ℚ)) * kummerSeries r B (E s))) : ℚ) : ℝ)|
        ≤ ∑ s : Fin q,
            |((PowerSeries.coeff m
              ((multiBinom (E s) ν : ℚ) •
                (polyToPS ((P s).map (Int.castRingHom ℚ)) * kummerSeries r B (E s))) : ℚ) : ℝ)| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _s : Fin q,
            (2 : ℝ) ^ L * (((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L * M) * B₀ * (2 * (M : ℝ)) ^ m) := by
          refine Finset.sum_le_sum fun s _ => ?_
          rw [map_smul, smul_eq_mul, Rat.cast_mul, abs_mul]
          have hmb_le : |((multiBinom (E s) ν : ℚ) : ℝ)| ≤ (2 : ℝ) ^ L := by
            push_cast
            rw [abs_of_nonneg (by positivity)]
            exact_mod_cast multiBinom_le_two_pow (hEL s) ν
          have hconv_le :
              |((PowerSeries.coeff m
                  (polyToPS ((P s).map (Int.castRingHom ℚ)) *
                    kummerSeries r B (E s)) : ℚ) : ℝ)| ≤
                ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L * M) * B₀ * (2 * (M : ℝ)) ^ m := by
            rw [coeff_polyToPS_mul_eq_sum_range_deg (P s) (hP_deg s) _ m, Rat.cast_sum]
            calc |∑ v ∈ range (D + 1),
                    (((if v ≤ m then
                        (((P s).coeff v : ℤ) : ℚ) *
                          PowerSeries.coeff (m - v) (kummerSeries r B (E s))
                      else 0) : ℚ) : ℝ)|
                ≤ ∑ v ∈ range (D + 1),
                    |(((if v ≤ m then
                        (((P s).coeff v : ℤ) : ℚ) *
                          PowerSeries.coeff (m - v) (kummerSeries r B (E s))
                      else 0) : ℚ) : ℝ)| := Finset.abs_sum_le_sum_abs _ _
              _ ≤ ∑ _v ∈ range (D + 1),
                    (2 : ℝ) ^ (L * M) * B₀ * (2 * (M : ℝ)) ^ m := by
                  refine Finset.sum_le_sum fun v hv => ?_
                  have hvD : v ≤ D := Nat.lt_succ_iff.mp (Finset.mem_range.mp hv)
                  split_ifs with hvm
                  · push_cast
                    rw [abs_mul]
                    obtain ⟨_, hφ0Q, hφ1Q⟩ :=
                      kummer_taylor_coeff_int_and_bound hr B hBM (E s) (hEL s) (m - v)
                    have hφ0 : (0 : ℝ) ≤
                        ((PowerSeries.coeff (m - v) (kummerSeries r B (E s)) : ℚ) : ℝ) := by
                      exact_mod_cast hφ0Q
                    have hφ1 :
                        ((PowerSeries.coeff (m - v) (kummerSeries r B (E s)) : ℚ) : ℝ) ≤
                          (2 : ℝ) ^ (L * M) * (2 * (M : ℝ)) ^ (m - v) := by
                      have hcast := Rat.cast_le (K := ℝ).mpr hφ1Q
                      simpa [Rat.cast_mul, Rat.cast_pow] using hcast
                    rw [abs_of_nonneg hφ0]
                    calc |(((P s).coeff v : ℤ) : ℝ)| *
                          ((PowerSeries.coeff (m - v) (kummerSeries r B (E s)) : ℚ) : ℝ)
                        ≤ (B₀ * (2 * (M : ℝ)) ^ v) *
                            ((2 : ℝ) ^ (L * M) * (2 * (M : ℝ)) ^ (m - v)) :=
                          mul_le_mul (hP_coeff s v hvD) hφ1 hφ0 (by positivity)
                      _ = (2 : ℝ) ^ (L * M) * B₀ *
                            ((2 * (M : ℝ)) ^ v * (2 * (M : ℝ)) ^ (m - v)) := by ring
                      _ = (2 : ℝ) ^ (L * M) * B₀ * (2 * (M : ℝ)) ^ m := by
                          rw [← pow_add, Nat.add_sub_cancel' hvm]
                  · simp only [Rat.cast_zero, abs_zero]
                    positivity
              _ = ((D + 1 : ℕ) : ℝ) * (2 : ℝ) ^ (L * M) * B₀ * (2 * (M : ℝ)) ^ m := by
                  simp only [Finset.sum_const, Finset.card_range, nsmul_eq_mul]
                  ring
          exact mul_le_mul hmb_le hconv_le (abs_nonneg _) (by positivity)
      _ = C_G * (2 * (M : ℝ)) ^ m := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          dsimp [C_G]
          ring
  -- Step 4: Termwise bound and summability of `G_u` at `x = 1 / n₀`
  have hcoeff_Gu : ∀ n : ℕ,
      PowerSeries.coeff n G_u =
        (Nat.choose (n + u) u : ℚ) * PowerSeries.coeff (n + u) G := by
    intro n
    change (1 / (Nat.factorial u : ℚ)) *
      PowerSeries.coeff n ((PowerSeries.derivative^[u]) G) = _
    rw [coeff_iterDeriv_ps]
    have hfac_ne : (Nat.factorial u : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.factorial_ne_zero u)
    field_simp [hfac_ne]
  have hGu_term_bound : ∀ n : ℕ,
      |psTerm G_u x n| ≤
        if n + u < O_ord then 0
        else (2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ (n + u) := by
    intro n
    unfold psTerm
    rw [hcoeff_Gu n]
    split_ifs with hlow
    · rw [hG_vanish (n + u) hlow]
      simp
    · rw [Rat.cast_mul, Rat.cast_natCast, abs_mul, abs_mul, abs_of_nonneg (pow_nonneg hx0 n)]
      have hch_bound : |(Nat.choose (n + u) u : ℝ)| ≤ (2 : ℝ) ^ (n + u) := by
        rw [abs_of_nonneg (by positivity)]
        exact_mod_cast nat_choose_le_two_pow (n + u) u
      have hpow_x : x ^ n ≤ (2 * (N_cal : ℝ)) ^ u / (N_cal : ℝ) ^ (n + u) := by
        dsimp [x]
        have heq : (1 / (n₀ : ℝ)) ^ n = (n₀ : ℝ) ^ u / (n₀ : ℝ) ^ (n + u) := by
          rw [one_div_pow]
          field_simp [ne_of_gt hn0R_pos]
          rw [pow_add]
        rw [heq]
        have hn_high_le : (n₀ : ℝ) ^ u ≤ (2 * (N_cal : ℝ)) ^ u :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast (le_of_lt hn₀_high)) u
        have hn_low_le : (N_cal : ℝ) ^ (n + u) ≤ (n₀ : ℝ) ^ (n + u) :=
          pow_le_pow_left₀ (by positivity) (by exact_mod_cast hn₀_low) (n + u)
        calc (n₀ : ℝ) ^ u / (n₀ : ℝ) ^ (n + u)
            ≤ (2 * (N_cal : ℝ)) ^ u / (n₀ : ℝ) ^ (n + u) :=
              div_le_div_of_nonneg_right hn_high_le (by positivity)
          _ ≤ (2 * (N_cal : ℝ)) ^ u / (N_cal : ℝ) ^ (n + u) :=
              div_le_div_of_nonneg_left (by positivity) (pow_pos hNR_pos _) hn_low_le
      calc |(Nat.choose (n + u) u : ℝ)| * |((PowerSeries.coeff (n + u) G : ℚ) : ℝ)| * x ^ n
          ≤ (2 : ℝ) ^ (n + u) * (C_G * (2 * (M : ℝ)) ^ (n + u)) *
              ((2 * (N_cal : ℝ)) ^ u / (N_cal : ℝ) ^ (n + u)) := by
            refine mul_le_mul (mul_le_mul hch_bound (hG_coeff_bound (n + u))
              (abs_nonneg _) (by positivity)) hpow_x (pow_nonneg hx0 n) (by positivity)
        _ = (2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ (n + u) := by
            dsimp [q_ratio]
            rw [div_pow, ← mul_assoc, mul_comm ((2 : ℝ) ^ (n + u)) C_G, mul_assoc C_G, ← mul_pow]
            have h4 : (2 * (2 * (M : ℝ))) = 4 * (M : ℝ) := by ring
            rw [h4]
            field_simp [ne_of_gt hNR_pos]
  have hGu_summable : psSummable G_u x := by
    unfold psSummable
    have hgeom : Summable (fun n : ℕ =>
        ((2 * (N_cal : ℝ)) ^ u * C_G * ((1 : ℝ) / 2) ^ u) * ((1 : ℝ) / 2) ^ n) :=
      (summable_geometric_of_lt_one (by norm_num) (by norm_num : (1 : ℝ) / 2 < 1)).mul_left _
    refine hgeom.of_nonneg_of_le (fun _ => norm_nonneg _) fun n => ?_
    rw [Real.norm_eq_abs]
    have htb := hGu_term_bound n
    split_ifs at htb with hlow
    · exact htb.trans (by positivity)
    · refine htb.trans ?_
      calc (2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ (n + u)
          ≤ (2 * (N_cal : ℝ)) ^ u * C_G * ((1 : ℝ) / 2) ^ (n + u) :=
            mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (le_of_lt hq_pos) hq_half _)
              (by positivity)
        _ = ((2 * (N_cal : ℝ)) ^ u * C_G * ((1 : ℝ) / 2) ^ u) * ((1 : ℝ) / 2) ^ n := by
            rw [pow_add]; ring
  -- Step 5: Connect `kummerDividedPartial` to `(T(1 / n₀)^u) * psEval G_u x / Φ_ν(x)`
  have hcomm := kummer_leibniz_divided_commutation hr B hBM E P ν u
  have hrhs_ps :
      ((1 : ℚ) / (Nat.factorial u : ℚ)) •
          (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) ^ u *
            (PowerSeries.derivative^[u]) G) =
        polyToPS (((polyT r M).map (Int.castRingHom ℚ)) ^ u) * G_u := by
    dsimp [G_u]
    rw [map_pow, mul_smul_comm]
  change kummerSeries r B ν * kummerNagataJetSeries r M B E P u ν =
    ((1 : ℚ) / (Nat.factorial u : ℚ)) •
      (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) ^ u *
        (PowerSeries.derivative^[u]) G) at hcomm
  rw [hrhs_ps] at hcomm
  set Tval : ℝ := ((((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) ^ u : ℚ) : ℝ)
  have heval_comm :
      psEval (kummerSeries r B ν) x *
        kummerDividedPartial E
          (fun s =>
            (((padeAngle (polyT r M) (kummerPolyTA B M (E s)) (P s) u).eval
              (1 / (n₀ : ℚ)) : ℚ) : ℝ))
          ν (kummerRealVec r B x) =
      Tval * psEval G_u x := by
    rw [← hnag_eval, ← psEval_mul (hsum_kummer ν).1 hnag_summable, hcomm,
      psEval_mul (psSummable_polyToPS _ x) hGu_summable,
      ← hcast_x, psEval_polyToPS_rat, Polynomial.eval_pow]
  have hΦ_ge1 : 1 ≤ psEval (kummerSeries r B ν) x := (hsum_kummer ν).2.2
  have hΦ_abs : |psEval (kummerSeries r B ν) x| = psEval (kummerSeries r B ν) x :=
    abs_of_nonneg (by linarith only [hΦ_ge1])
  have hdiv_le :
      |kummerDividedPartial E
          (fun s =>
            (((padeAngle (polyT r M) (kummerPolyTA B M (E s)) (P s) u).eval
              (1 / (n₀ : ℚ)) : ℚ) : ℝ))
          ν (kummerRealVec r B x)| ≤ |Tval * psEval G_u x| := by
    rw [← heval_comm, abs_mul, hΦ_abs]
    exact le_mul_of_one_le_left (abs_nonneg _) hΦ_ge1
  refine hdiv_le.trans ?_
  -- Step 6: Bound `|Tval * psEval G_u x|` via partial sums and geometric series
  obtain ⟨hT0Q, hTrQ⟩ := eval_polyT_bounds hr hMn₀ hn₀1
  have hT_abs : |Tval| ≤ (r : ℝ) ^ u := by
    dsimp [Tval]
    rw [Rat.cast_pow]
    have hT0 : (0 : ℝ) ≤ ((((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) := by
      exact_mod_cast hT0Q
    have hTr : ((((polyT r M).map (Int.castRingHom ℚ)).eval (1 / (n₀ : ℚ)) : ℚ) : ℝ) ≤ (r : ℝ) := by
      exact_mod_cast hTrQ
    rw [abs_of_nonneg (pow_nonneg hT0 u)]
    exact pow_le_pow_left₀ hT0 hTr u
  have hGu_eval_le :
      |psEval G_u x| ≤ 2 * (2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ O_ord := by
    have hhasSum : HasSum (fun n => psTerm G_u x n) (psEval G_u x) :=
      hGu_summable.of_norm.hasSum
    have hhasSum_abs :
        Filter.Tendsto (fun N_trunc : ℕ => |∑ n ∈ range N_trunc, psTerm G_u x n|)
          Filter.atTop (nhds |psEval G_u x|) :=
      (continuous_abs.tendsto _).comp hhasSum.tendsto_sum_nat
    refine le_of_tendsto hhasSum_abs (Filter.Eventually.of_forall fun N_trunc => ?_)
    refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
    let n_start : ℕ := O_ord - u
    by_cases hN_le : N_trunc ≤ n_start
    · have hzero : ∑ n ∈ range N_trunc, |psTerm G_u x n| = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn_lt : n < N_trunc := Finset.mem_range.mp hn
        have hlow : n + u < O_ord := by omega
        have htb := hGu_term_bound n
        simp only [hlow, ↓reduceIte] at htb
        exact le_antisymm htb (abs_nonneg _)
      rw [hzero]
      positivity
    · have hle_N : n_start ≤ N_trunc := by omega
      obtain ⟨t_len, rfl⟩ := Nat.exists_eq_add_of_le hle_N
      rw [Finset.sum_range_add]
      have hzero_head : ∑ n ∈ range n_start, |psTerm G_u x n| = 0 := by
        refine Finset.sum_eq_zero fun n hn => ?_
        have hn_lt : n < n_start := Finset.mem_range.mp hn
        have hlow : n + u < O_ord := by omega
        have htb := hGu_term_bound n
        simp only [hlow, ↓reduceIte] at htb
        exact le_antisymm htb (abs_nonneg _)
      rw [hzero_head, zero_add]
      calc ∑ j ∈ range t_len, |psTerm G_u x (n_start + j)|
          ≤ ∑ j ∈ range t_len,
              ((2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ O_ord) * ((1 : ℝ) / 2) ^ j := by
            refine Finset.sum_le_sum fun j _ => ?_
            have hnot_low : ¬ (n_start + j + u < O_ord) := by omega
            have htb := hGu_term_bound (n_start + j)
            simp only [hnot_low, ↓reduceIte] at htb
            refine htb.trans ?_
            have hexp_ge : O_ord + j ≤ n_start + j + u := by omega
            obtain ⟨d_extra, hd_extra⟩ := Nat.exists_eq_add_of_le hexp_ge
            have hq_pow : q_ratio ^ (n_start + j + u) ≤ q_ratio ^ O_ord * ((1 : ℝ) / 2) ^ j := by
              rw [hd_extra, pow_add, pow_add]
              have hd1 : q_ratio ^ d_extra ≤ 1 := pow_le_one₀ (le_of_lt hq_pos) hq_le1
              have hj_half : q_ratio ^ j ≤ ((1 : ℝ) / 2) ^ j :=
                pow_le_pow_left₀ (le_of_lt hq_pos) hq_half j
              calc q_ratio ^ O_ord * q_ratio ^ j * q_ratio ^ d_extra
                  ≤ q_ratio ^ O_ord * q_ratio ^ j * 1 :=
                    mul_le_mul_of_nonneg_left hd1 (by positivity)
                _ = q_ratio ^ O_ord * q_ratio ^ j := mul_one _
                _ ≤ q_ratio ^ O_ord * ((1 : ℝ) / 2) ^ j :=
                    mul_le_mul_of_nonneg_left hj_half (by positivity)
            calc (2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ (n_start + j + u)
                ≤ (2 * (N_cal : ℝ)) ^ u * C_G * (q_ratio ^ O_ord * ((1 : ℝ) / 2) ^ j) :=
                  mul_le_mul_of_nonneg_left hq_pow (by positivity)
              _ = ((2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ O_ord) * ((1 : ℝ) / 2) ^ j := by ring
        _ = ((2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ O_ord) *
              ∑ j ∈ range t_len, ((1 : ℝ) / 2) ^ j := by
            rw [← Finset.mul_sum]
        _ ≤ ((2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ O_ord) * 2 :=
            mul_le_mul_of_nonneg_left (geom_half_sum_le_two_real t_len) (by positivity)
        _ = 2 * (2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ O_ord := by ring
  -- Step 7: Compare `q_ratio ^ O_ord` with `q_ratio ^ (w * D)` and assemble constants
  have hq_rpow : q_ratio ^ O_ord ≤ q_ratio ^ (w * (D : ℝ)) := by
    rw [← Real.rpow_natCast]
    refine rpow_le_rpow_of_le_one hq_pos hq_le1 ?_
    have hlt : w * (D : ℝ) < (Nat.floor (w * (D : ℝ)) : ℝ) + 1 := Nat.lt_floor_add_one _
    have hO_cast : ((O_ord : ℕ) : ℝ) = (Nat.floor (w * (D : ℝ)) : ℝ) + 1 := by
      dsimp [O_ord]; push_cast; rfl
    rw [hO_cast]
    exact le_of_lt hlt
  rw [abs_mul]
  calc |Tval| * |psEval G_u x|
      ≤ (r : ℝ) ^ u * (2 * (2 * (N_cal : ℝ)) ^ u * C_G * q_ratio ^ O_ord) :=
        mul_le_mul hT_abs hGu_eval_le (abs_nonneg _) (by positivity)
    _ = (2 * C_G * ((r : ℝ) ^ u * (2 * (N_cal : ℝ)) ^ u)) * q_ratio ^ O_ord := by ring
    _ ≤ (2 * C_G * ((r : ℝ) ^ u * (2 * (N_cal : ℝ)) ^ u)) * q_ratio ^ (w * (D : ℝ)) :=
        mul_le_mul_of_nonneg_left hq_rpow (by positivity)
    _ = (2 : ℝ) ^ (L + 1) * (q : ℝ) * ((D + 1 : ℕ) : ℝ) *
          (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (L * M) * B₀ *
          ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (w * (D : ℝ)) := by
        dsimp [C_G, q_ratio]
        rw [pow_succ', ← mul_pow]
        ring

/-- **Lemma 2.5(b) Divided-Power Evaluation Remainder Bound
(`eq:leibniz-eval-bound`, `paper_jet_kummer.tex` lines 391–394, 416)**:
If `ord_0 R_{|ν|, ν} ≥ ⌊w D⌋ + 1` (`w ≥ 1`), then at `z = 1 / n₀` (`M ≤ N / 8`,
`N ≤ N_cal ≤ n₀ < 2 * N_cal`),
`|(1 / ν!) (∂_Y^ν F^{⟨u⟩})(1 / n₀, ω(1 / n₀))| ≤ 2^{L + 1} q (D + 1) (2 r N_cal)^u 2^{L M} B₀ (4 M / N_cal)^{w D}`. -/
theorem kummer_leibniz_divided_eval_bound {r M D N N_cal n₀ k q L u : ℕ} {B₀ w : ℝ}
    (hr : 1 ≤ r) (hM : 1 ≤ M) (hMN : 8 * M ≤ N)
    (hN_cal : N ≤ N_cal) (hn₀_low : N_cal ≤ n₀) (hn₀_high : n₀ < 2 * N_cal)
    (B : Fin k → ℕ) (hBM : ∀ i : Fin k, B i ≤ M)
    (E : Fin q → (Fin k → ℕ)) (hEL : ∀ s : Fin q, ∑ i : Fin k, E s i ≤ L)
    (P : Fin q → Polynomial ℤ) (hP_deg : ∀ s : Fin q, (P s).natDegree ≤ D)
    (hB₀ : 0 ≤ B₀)
    (hP_coeff : ∀ (s : Fin q), ∀ v ≤ D, |(((P s).coeff v : ℤ) : ℝ)| ≤ B₀ * (2 * (M : ℝ)) ^ v)
    (ν : Fin k → ℕ) (hνL : ∑ i : Fin k, ν i ≤ L)
    (hw : 1 ≤ w)
    (hord : ∀ m < Nat.floor (w * (D : ℝ)) + 1,
      PowerSeries.coeff m (kummerJetSeries r B E P ν) = 0) :
    |kummerDividedPartial E
        (fun s =>
          (((padeAngle (polyT r M) (kummerPolyTA B M (E s)) (P s) u).eval
            (1 / (n₀ : ℚ)) : ℚ) : ℝ))
        ν (kummerRealVec r B (1 / (n₀ : ℝ)))| ≤
      (2 : ℝ) ^ (L + 1) * (q : ℝ) * ((D + 1 : ℕ) : ℝ) *
        (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (L * M) * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (w * (D : ℝ)) :=
  kummer_leibniz_divided_eval_bound_nonneg (u := u) hr hM hMN hN_cal hn₀_low hn₀_high
    B hBM E hEL P hP_deg hB₀ hP_coeff ν hνL (le_trans zero_le_one hw) hord

end PadeLean
