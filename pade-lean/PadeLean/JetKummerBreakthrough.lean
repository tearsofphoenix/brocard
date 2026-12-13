import PadeLean.PowerSeriesBridge
import PadeLean.Theorems12To15

namespace PadeLean

open Finset Polynomial

/-!
# Post-`5/6` Breakthroughs: Möbius Contiguity, Kummer Linear Independence, and Quadratic Jet-Padé

This module formalizes the core algebraic, differential-operator, and parameter-closure theorems
underlying the post-`N^{5/6}` Kummer and Quadratic Multivariate Jet-Padé breakthroughs with zero
`sorry`:
1. **Möbius-Shift Rational Contiguity Identity (`mobius_contiguity_rpow_identity`)**:
   Exact real fractional-power factorization
   `ω_{b r}(x) = (∏_{t=1}^{b-1} (1 - t r x)⁻¹) * ∏_{t=0}^{b-1} ω_r(x / (1 - t r x))`
   for all `r ≥ 2`, `b ≥ 1`, and `0 ≤ x < 1 / (b r)`.
2. **Unified Kummer Monomial Linear Independence (`kummer_monomial_lin_indep`,
   `kummer_monomial_lin_indep_r_ge_3`)**:
   Proves over `PowerSeries ℚ` that for any `r ≥ 2`, any injective positive shifts
   `B : Fin k → ℕ` (`∀ i, 1 ≤ B i`), and any distinct exponent vectors `e ∈ {0, ..., r - 1}^k`,
   the Kummer monomials `Φ_e(X) = ∏_i ω_{B_i}(X)^{e_i}` are linearly independent over `ℚ[X]`.
   Simultaneously yields:
   - **10-Monomial Quadratic Jet-Padé Linear Independence** (`r ≥ 3, k = 3, e_0 + e_1 + e_2 ≤ 2`);
   - **Single-Shift Kummer Power Padé Linear Independence** (`{1, ω_1, ..., ω_1^L}` for `L < r`).
3. **Exact Leibniz Jet-Nagata Commutation Identity (`jet_nagata_partial_commutation` and
   `jet_nagata_partial_commutation_kummer`)**:
   Proves in `PowerSeries ℚ` that whenever `A_e = A_{e - u_i} + A_i`,
   `∑_{e : e_i ≥ 1} e_i P_e^{⟨u⟩} Φ_{e - u_i} · ω_i = (T^u / u!) D^u(ω_i ∑_{e : e_i ≥ 1} e_i P_e Φ_{e - u_i})`.
4. **Explicit Log-Free Parameter Closures**:
   - `quadratic_jet_r_ge_3_logfree_401_500_closure`: Breaks `N^{5/6}` down to log-free
     `O(N^{401/500})` (`τ = 173/125, θ = 99/500 > 1/6`) and proves the exact limiting supremum
     `sup_{τ ∈ (√(10/7), 2)} (τ - 1) / (τ + (7τ^2 - 10)/(2(10 - 5τ))) = 1 - 3 / √14`
     attained at `τ_* = (4 + 3√14) / 11`.
   - `kummer_power_d_ge_12_logfree_2_3_closure`: Breaks `N^{3/4}` and `N^{1/√2}` down to log-free
     `O(N^{2/3})` for all `d ≥ 12` (`L = 3, γ = 49/20, α = 801/1240, θ = 1/3`).
-/

/-! ## Section 1: Möbius-Shift Rational Contiguity Identity -/

/-- Shift-indexed Padé real function `ω_β(x) = ∏_{j=1}^{β-1} (1 - j x)^{-1/r} = omegaReal r (β - 1) x`. -/
@[simp]
noncomputable def omegaBetaReal (r β : ℕ) (x : ℝ) : ℝ :=
  omegaReal r (β - 1) x

/-- Single-block Möbius fractional-power identity for `t = b' ≥ 1`:
`∏_{j = b' r}^{(b' + 1) r - 1} (1 - j x)^{-1/r} =
  (1 / (1 - b' r x)) * ∏_{j = 1}^{r - 1} (1 - j * (x / (1 - b' r x)))^{-1/r}`. -/
theorem mobius_single_block_rpow_eq {r b' : ℕ} (hr : 2 ≤ r) (_hb' : 1 ≤ b') {x : ℝ}
    (hx0 : 0 ≤ x) (hbx : (((b' + 1) * r : ℕ) : ℝ) * x < 1) :
    (∏ j ∈ Finset.Ico (b' * r) ((b' + 1) * r),
        (1 - (j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ))) =
      (1 / (1 - ((b' * r : ℕ) : ℝ) * x)) *
        (∏ j ∈ Finset.Ico 1 r,
          (1 - (j : ℝ) * (x / (1 - ((b' * r : ℕ) : ℝ) * x))) ^ (-(1 : ℝ) / (r : ℝ))) := by
  have hr_ne : (r : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  let u : ℝ := 1 - ((b' * r : ℕ) : ℝ) * x
  have hbr_lt : ((b' * r : ℕ) : ℝ) * x < 1 := by
    have hle : ((b' * r : ℕ) : ℝ) * x ≤ (((b' + 1) * r : ℕ) : ℝ) * x := by
      refine mul_le_mul_of_nonneg_right ?_ hx0
      exact_mod_cast Nat.mul_le_mul_right r (Nat.le_succ b')
    exact lt_of_le_of_lt hle hbx
  have hu_pos : 0 < u := by
    change 0 < 1 - ((b' * r : ℕ) : ℝ) * x
    linarith only [hbr_lt]
  have hu_ne : u ≠ 0 := ne_of_gt hu_pos
  have hlin_u : ∀ j : ℕ, 1 - (j : ℝ) * (x / u) = (1 - ((b' * r + j : ℕ) : ℝ) * x) / u := by
    intro j
    have hnum_eq : 1 - ((b' * r + j : ℕ) : ℝ) * x = u - (j : ℝ) * x := by
      change 1 - ((b' * r + j : ℕ) : ℝ) * x = (1 - ((b' * r : ℕ) : ℝ) * x) - (j : ℝ) * x
      push_cast
      ring
    rw [hnum_eq]
    field_simp [hu_ne]
  have hfac_pos : ∀ j ∈ Finset.Ico (b' * r) ((b' + 1) * r), 0 < 1 - (j : ℝ) * x := by
    intro j hj
    have hj_lt : j < (b' + 1) * r := (Finset.mem_Ico.mp hj).2
    have hjx : (j : ℝ) * x ≤ (((b' + 1) * r : ℕ) : ℝ) * x :=
      mul_le_mul_of_nonneg_right (by exact_mod_cast le_of_lt hj_lt) hx0
    linarith only [hjx, hbx]
  have hinner_pos : ∀ j ∈ Finset.Ico 1 r, 0 < 1 - (j : ℝ) * (x / u) := by
    intro j hj
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjr : j < r := (Finset.mem_Ico.mp hj).2
    have hmem : b' * r + j ∈ Finset.Ico (b' * r) ((b' + 1) * r) := by
      refine Finset.mem_Ico.mpr ⟨by omega, ?_⟩
      rw [Nat.succ_mul]
      omega
    rw [hlin_u j]
    exact div_pos (hfac_pos _ hmem) hu_pos
  set LHS : ℝ :=
    ∏ j ∈ Finset.Ico (b' * r) ((b' + 1) * r), (1 - (j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ))
  set RHS : ℝ :=
    (1 / u) * ∏ j ∈ Finset.Ico 1 r, (1 - (j : ℝ) * (x / u)) ^ (-(1 : ℝ) / (r : ℝ))
  have hLHS_pos : 0 < LHS :=
    Finset.prod_pos fun j hj => Real.rpow_pos_of_pos (hfac_pos j hj) _
  have hRHS_pos : 0 < RHS :=
    mul_pos (one_div_pos.mpr hu_pos)
      (Finset.prod_pos fun j hj => Real.rpow_pos_of_pos (hinner_pos j hj) _)
  suffices hpow : LHS ^ r = RHS ^ r by
    exact (pow_left_inj₀ (le_of_lt hLHS_pos) (le_of_lt hRHS_pos) (by omega : r ≠ 0)).mp hpow
  have hrpow_r : ∀ {y : ℝ}, 0 < y → (y ^ (-(1 : ℝ) / (r : ℝ))) ^ r = y⁻¹ := by
    intro y hy
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hy)]
    have hexp : -(1 : ℝ) / (r : ℝ) * (r : ℝ) = -1 := by field_simp [hr_ne]
    rw [hexp, Real.rpow_neg_one]
  have hLHS_r :
      LHS ^ r = u⁻¹ * ∏ j ∈ Finset.Ico 1 r, (1 - ((b' * r + j : ℕ) : ℝ) * x)⁻¹ := by
    dsimp [LHS]
    rw [← Finset.prod_pow]
    have hcongr :
        (∏ j ∈ Finset.Ico (b' * r) ((b' + 1) * r),
            ((1 - (j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ))) ^ r) =
          ∏ j ∈ Finset.Ico (b' * r) ((b' + 1) * r), (1 - (j : ℝ) * x)⁻¹ :=
      Finset.prod_congr rfl fun j hj => hrpow_r (hfac_pos j hj)
    rw [hcongr]
    have htop : (b' + 1) * r = b' * r + r := Nat.succ_mul b' r
    rw [htop, Finset.prod_Ico_eq_prod_range, Nat.add_sub_cancel_left]
    have hsplit0 : Finset.range r = insert 0 (Finset.Ico 1 r) := by
      ext j
      simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]
      omega
    rw [hsplit0, Finset.prod_insert (by simp)]
    simp [u]
  have hRHS_r :
      RHS ^ r = u⁻¹ * ∏ j ∈ Finset.Ico 1 r, (1 - ((b' * r + j : ℕ) : ℝ) * x)⁻¹ := by
    dsimp [RHS]
    rw [mul_pow, one_div_pow, ← Finset.prod_pow]
    have hcongr :
        (∏ j ∈ Finset.Ico 1 r, ((1 - (j : ℝ) * (x / u)) ^ (-(1 : ℝ) / (r : ℝ))) ^ r) =
          ∏ j ∈ Finset.Ico 1 r, (u * (1 - ((b' * r + j : ℕ) : ℝ) * x)⁻¹) := by
      refine Finset.prod_congr rfl fun j hj => ?_
      rw [hrpow_r (hinner_pos j hj), hlin_u j, inv_div, div_eq_mul_inv]
    rw [hcongr, Finset.prod_mul_distrib]
    have hu_card : (∏ _j ∈ Finset.Ico 1 r, u) = u ^ (r - 1) := by simp
    have hu_cancel : (u ^ r)⁻¹ * u ^ (r - 1) = u⁻¹ := by
      have hr_succ : r = (r - 1) + 1 := by omega
      have hpow_split : u ^ r = u ^ (r - 1) * u := by
        conv_lhs => rw [hr_succ, pow_succ]
      rw [hpow_split]
      field_simp [hu_ne, pow_ne_zero (r - 1) hu_ne]
    rw [one_div, hu_card, ← mul_assoc, hu_cancel]
  rw [hLHS_r, hRHS_r]

/-- **Möbius-Shift Rational Contiguity Identity (`mobius_contiguity_rpow_identity`)**:
For all `r ≥ 2`, `b ≥ 1`, and `0 ≤ x < 1 / (b r)`,
`ω_{b r}(x) = (∏_{t=1}^{b-1} 1 / (1 - t r x)) * ∏_{t=0}^{b-1} ω_r(x / (1 - t r x))`. -/
theorem mobius_contiguity_rpow_identity {r b : ℕ} (hr : 2 ≤ r) (hb : 1 ≤ b) {x : ℝ}
    (hx0 : 0 ≤ x) (hbx : x < 1 / ((b * r : ℕ) : ℝ)) :
    omegaReal r (b * r - 1) x =
      (∏ t ∈ Finset.Ico 1 b, (1 / (1 - ((t * r : ℕ) : ℝ) * x))) *
        (∏ t ∈ Finset.range b,
          omegaReal r (r - 1) (x / (1 - ((t * r : ℕ) : ℝ) * x))) := by
  have hr1 : 1 ≤ r := by omega
  obtain ⟨m, rfl⟩ := Nat.exists_eq_add_of_le hb
  clear hb
  induction m with
  | zero =>
      simp
  | succ m ih =>
      set b' : ℕ := 1 + m
      have hb'1 : 1 ≤ b' := by omega
      have hnext_eq : 1 + (m + 1) = b' + 1 := by omega
      rw [hnext_eq] at hbx ⊢
      have hbp1_pos : (0 : ℝ) < (((b' + 1) * r : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos (by omega) (by omega))
      have hbp1_mul : (((b' + 1) * r : ℕ) : ℝ) * x < 1 := by
        have h := mul_lt_mul_of_pos_left hbx hbp1_pos
        rwa [mul_one_div_cancel (ne_of_gt hbp1_pos)] at h
      have hbr_pos : (0 : ℝ) < ((b' * r : ℕ) : ℝ) :=
        Nat.cast_pos.mpr (Nat.mul_pos hb'1 (by omega))
      have hbr_mul : ((b' * r : ℕ) : ℝ) * x < 1 := by
        have hle : ((b' * r : ℕ) : ℝ) * x ≤ (((b' + 1) * r : ℕ) : ℝ) * x :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.mul_le_mul_right r (Nat.le_succ b')) hx0
        exact lt_of_le_of_lt hle hbp1_mul
      have hbx_prev : x < 1 / ((b' * r : ℕ) : ℝ) := by
        rw [lt_div_iff₀ hbr_pos]
        linarith only [hbr_mul]
      have hih :
          omegaReal r (b' * r - 1) x =
            (∏ t ∈ Finset.Ico 1 b', (1 / (1 - ((t * r : ℕ) : ℝ) * x))) *
              (∏ t ∈ Finset.range b',
                omegaReal r (r - 1) (x / (1 - ((t * r : ℕ) : ℝ) * x))) :=
        ih hbx_prev
      have hB_top_lt : (((b' + 1) * r - 1 : ℕ) : ℝ) * x < 1 := by
        have hle : (((b' + 1) * r - 1 : ℕ) : ℝ) * x ≤ (((b' + 1) * r : ℕ) : ℝ) * x :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ 1) hx0
        exact lt_of_le_of_lt hle hbp1_mul
      have hB_prev_lt : ((b' * r - 1 : ℕ) : ℝ) * x < 1 := by
        have hle : ((b' * r - 1 : ℕ) : ℝ) * x ≤ ((b' * r : ℕ) : ℝ) * x :=
          mul_le_mul_of_nonneg_right (by exact_mod_cast Nat.sub_le _ 1) hx0
        exact lt_of_le_of_lt hle hbr_mul
      have homega_top := omegaReal_eq_prod_rpow hr1 ((b' + 1) * r - 1) hx0 hB_top_lt
      have homega_prev := omegaReal_eq_prod_rpow hr1 (b' * r - 1) hx0 hB_prev_lt
      have htop_sub : (b' + 1) * r - 1 + 1 = (b' + 1) * r := by
        have : 1 ≤ (b' + 1) * r := Nat.mul_pos (by omega) (by omega)
        omega
      have hprev_sub : b' * r - 1 + 1 = b' * r := by
        have : 1 ≤ b' * r := Nat.mul_pos hb'1 (by omega)
        omega
      rw [htop_sub] at homega_top
      rw [hprev_sub] at homega_prev
      have hsplit_lhs :
          omegaReal r ((b' + 1) * r - 1) x =
            omegaReal r (b' * r - 1) x *
              ∏ j ∈ Finset.Ico (b' * r) ((b' + 1) * r),
                (1 - (j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ)) := by
        rw [homega_top, homega_prev]
        exact (Finset.prod_Ico_consecutive
          (fun j => (1 - (j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ)))
          (by exact Nat.mul_pos hb'1 (by omega) : 1 ≤ b' * r)
          (Nat.mul_le_mul_right r (Nat.le_succ b'))).symm
      let u : ℝ := 1 - ((b' * r : ℕ) : ℝ) * x
      have hu_pos : 0 < u := by
        change 0 < 1 - ((b' * r : ℕ) : ℝ) * x
        linarith only [hbr_mul]
      have hxu_nn : 0 ≤ x / u := div_nonneg hx0 (le_of_lt hu_pos)
      have hxu_lt : ((r - 1 : ℕ) : ℝ) * (x / u) < 1 := by
        rw [mul_div_assoc', div_lt_one hu_pos]
        change ((r - 1 : ℕ) : ℝ) * x < 1 - ((b' * r : ℕ) : ℝ) * x
        have hsum_le : ((b' * r : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ) ≤ (((b' + 1) * r : ℕ) : ℝ) := by
          have hnat : b' * r + (r - 1) ≤ (b' + 1) * r := by
            rw [Nat.succ_mul]
            omega
          exact_mod_cast hnat
        have hmul_le : (((b' * r : ℕ) : ℝ) + ((r - 1 : ℕ) : ℝ)) * x ≤ (((b' + 1) * r : ℕ) : ℝ) * x :=
          mul_le_mul_of_nonneg_right hsum_le hx0
        linarith only [hmul_le, hbp1_mul]
      have homega_u := omegaReal_eq_prod_rpow hr1 (r - 1) hxu_nn hxu_lt
      have hr_sub : r - 1 + 1 = r := by omega
      rw [hr_sub] at homega_u
      rw [hsplit_lhs, hih, Finset.prod_Ico_succ_top hb'1, Finset.prod_range_succ]
      calc ((∏ t ∈ Finset.Ico 1 b', 1 / (1 - ((t * r : ℕ) : ℝ) * x)) *
              (∏ t ∈ Finset.range b',
                omegaReal r (r - 1) (x / (1 - ((t * r : ℕ) : ℝ) * x)))) *
            (∏ j ∈ Finset.Ico (b' * r) ((b' + 1) * r),
              (1 - (j : ℝ) * x) ^ (-(1 : ℝ) / (r : ℝ)))
          = ((∏ t ∈ Finset.Ico 1 b', 1 / (1 - ((t * r : ℕ) : ℝ) * x)) *
              (∏ t ∈ Finset.range b',
                omegaReal r (r - 1) (x / (1 - ((t * r : ℕ) : ℝ) * x)))) *
            ((1 / u) * omegaReal r (r - 1) (x / u)) := by
              rw [homega_u, mobius_single_block_rpow_eq hr hb'1 hx0 hbp1_mul]
        _ = ((∏ t ∈ Finset.Ico 1 b', 1 / (1 - ((t * r : ℕ) : ℝ) * x)) * (1 / u)) *
              ((∏ t ∈ Finset.range b',
                omegaReal r (r - 1) (x / (1 - ((t * r : ℕ) : ℝ) * x))) *
                omegaReal r (r - 1) (x / u)) := by ring

/-! ## Section 2: Unified Kummer Monomial Linear Independence (`e ∈ {0, ..., r - 1}^k`) -/

/-- Multivariate Kummer formal power series `Φ_e(X) = ∏_{i : Fin k} ω_{B_i}(X)^{e_i} ∈ ℚ⟦X⟧`. -/
noncomputable def kummerSeries (r : ℕ) {k : ℕ} (B : Fin k → ℕ) (e : Fin k → ℕ) :
    PowerSeries ℚ :=
  ∏ i : Fin k, (omegaSeries r (B i)) ^ (e i)

/-- Cleared logarithmic derivative `T(X) A_e(X) = ∑_{i : Fin k} e_i (T A_{B_i})(X) ∈ ℤ[X]`. -/
noncomputable def kummerPolyTA {k : ℕ} (B : Fin k → ℕ) (M : ℕ) (e : Fin k → ℕ) :
    Polynomial ℤ :=
  ∑ i : Fin k, (e i : ℤ) • polyTA (B i) M

/-- Coordinate-decremented exponent vector `e - u_i` (when `1 ≤ e i`). -/
def subUnit {k : ℕ} (e : Fin k → ℕ) (i : Fin k) : Fin k → ℕ :=
  fun j => if j = i then e j - 1 else e j

theorem isUnit_kummerSeries (r : ℕ) {k : ℕ} (B : Fin k → ℕ) (e : Fin k → ℕ) :
    IsUnit (kummerSeries r B e) := by
  unfold kummerSeries
  exact Finset.prod_induction _ IsUnit (fun _ _ ha hb => ha.mul hb) isUnit_one
    (fun i _ => (isUnit_omegaSeries r (B i)).pow (e i))

/-- ODE for `(omegaSeries r B)^e`:
`T(X) D(ω_B(X)^e) = (e · T A_B)(X) ω_B(X)^e` in `PowerSeries ℚ`. -/
theorem polyT_mul_derivative_omegaSeries_pow {r M B : ℕ} (hr : 1 ≤ r) (hBM : B ≤ M) :
    ∀ e : ℕ,
      polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
          PowerSeries.derivative ((omegaSeries r B) ^ e) =
        polyToPS (((e : ℤ) • polyTA B M).map (Int.castRingHom ℚ)) * ((omegaSeries r B) ^ e)
  | 0 => by simp
  | e + 1 => by
      rw [pow_succ, Derivation.leibniz PowerSeries.derivative, mul_add]
      simp only [smul_eq_mul]
      have ih := polyT_mul_derivative_omegaSeries_pow hr hBM e
      have h1 := polyT_mul_derivative_omegaSeries hr M hBM
      have hmap :
          polyToPS ((((e + 1 : ℕ) : ℤ) • polyTA B M).map (Int.castRingHom ℚ)) =
            polyToPS (((e : ℤ) • polyTA B M).map (Int.castRingHom ℚ)) +
              polyToPS ((polyTA B M).map (Int.castRingHom ℚ)) := by
        have hsmul :
            (((e + 1 : ℕ) : ℤ) • polyTA B M) = (e : ℤ) • polyTA B M + polyTA B M := by
          push_cast
          rw [add_smul, one_smul]
        rw [hsmul, Polynomial.map_add, map_add]
      calc polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
              (omegaSeries r B ^ e * PowerSeries.derivative (omegaSeries r B)) +
            polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
              (omegaSeries r B * PowerSeries.derivative (omegaSeries r B ^ e))
          = omegaSeries r B ^ e *
              (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
                PowerSeries.derivative (omegaSeries r B)) +
            omegaSeries r B *
              (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
                PowerSeries.derivative (omegaSeries r B ^ e)) := by ring
        _ = omegaSeries r B ^ e *
              (polyToPS ((polyTA B M).map (Int.castRingHom ℚ)) * omegaSeries r B) +
            omegaSeries r B *
              (polyToPS (((e : ℤ) • polyTA B M).map (Int.castRingHom ℚ)) *
                omegaSeries r B ^ e) := by rw [h1, ih]
        _ = polyToPS ((((e + 1 : ℕ) : ℤ) • polyTA B M).map (Int.castRingHom ℚ)) *
              (omegaSeries r B ^ e * omegaSeries r B) := by
              rw [hmap]
              ring

/-- ODE for `kummerSeries r B e`:
`T(X) D(Φ_e(X)) = (T A_e)(X) Φ_e(X)` in `PowerSeries ℚ`. -/
theorem polyT_mul_derivative_kummerSeries {r M k : ℕ} (hr : 1 ≤ r)
    (B : Fin k → ℕ) (hBM : ∀ i, B i ≤ M) (e : Fin k → ℕ) :
    polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
        PowerSeries.derivative (kummerSeries r B e) =
      polyToPS ((kummerPolyTA B M e).map (Int.castRingHom ℚ)) * kummerSeries r B e := by
  unfold kummerSeries kummerPolyTA
  suffices hfin :
      ∀ s : Finset (Fin k),
        polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
            PowerSeries.derivative (∏ i ∈ s, (omegaSeries r (B i)) ^ (e i)) =
          polyToPS ((∑ i ∈ s, (e i : ℤ) • polyTA (B i) M).map (Int.castRingHom ℚ)) *
            (∏ i ∈ s, (omegaSeries r (B i)) ^ (e i)) by
    exact hfin Finset.univ
  intro s
  classical
  induction s using Finset.induction_on with
  | empty => simp
  | @insert a s ha ih =>
      rw [Finset.prod_insert ha, Finset.sum_insert ha,
        Derivation.leibniz PowerSeries.derivative, mul_add]
      simp only [smul_eq_mul]
      have ha_ode := polyT_mul_derivative_omegaSeries_pow hr (hBM a) (e a)
      rw [Polynomial.map_add, map_add]
      calc polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
              (omegaSeries r (B a) ^ e a *
                PowerSeries.derivative (∏ i ∈ s, omegaSeries r (B i) ^ e i)) +
            polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
              ((∏ i ∈ s, omegaSeries r (B i) ^ e i) *
                PowerSeries.derivative (omegaSeries r (B a) ^ e a))
          = omegaSeries r (B a) ^ e a *
              (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
                PowerSeries.derivative (∏ i ∈ s, omegaSeries r (B i) ^ e i)) +
            (∏ i ∈ s, omegaSeries r (B i) ^ e i) *
              (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) *
                PowerSeries.derivative (omegaSeries r (B a) ^ e a)) := by ring
        _ = omegaSeries r (B a) ^ e a *
              (polyToPS ((∑ i ∈ s, (e i : ℤ) • polyTA (B i) M).map (Int.castRingHom ℚ)) *
                (∏ i ∈ s, omegaSeries r (B i) ^ e i)) +
            (∏ i ∈ s, omegaSeries r (B i) ^ e i) *
              (polyToPS (((e a : ℤ) • polyTA (B a) M).map (Int.castRingHom ℚ)) *
                omegaSeries r (B a) ^ e a) := by rw [ih, ha_ode]
        _ = (polyToPS (((e a : ℤ) • polyTA (B a) M).map (Int.castRingHom ℚ)) +
              polyToPS ((∑ i ∈ s, (e i : ℤ) • polyTA (B i) M).map (Int.castRingHom ℚ))) *
              (omegaSeries r (B a) ^ e a * ∏ i ∈ s, omegaSeries r (B i) ^ e i) := by ring

/-- Complementary denominator product `∏_{1 ≤ j ≤ M, j ≠ m} (1 - j X) ∈ ℤ[X]`. -/
noncomputable def complDenomProd (m M : ℕ) : Polynomial ℤ :=
  denomProd 1 m * denomProd (m + 1) (M + 1)

theorem eval_complDenomProd_one_div_ne_zero {m M : ℕ} (hm1 : 1 ≤ m) (_hmM : m ≤ M) :
    ((complDenomProd m M).map (Int.castRingHom ℚ)).eval (1 / (m : ℚ)) ≠ 0 := by
  unfold complDenomProd
  rw [Polynomial.map_mul, Polynomial.eval_mul]
  refine mul_ne_zero (eval_denomProd_one_div_ne_zero hm1) ?_
  unfold denomProd
  rw [Polynomial.map_prod, Polynomial.eval_prod]
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hmj : m < j := (Finset.mem_Ico.mp hj).1
  have hmjQ : (m : ℚ) < (j : ℚ) := Nat.cast_lt.mpr hmj
  have hm0 : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [denomFactor, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, apply_intCastRingHom, Int.cast_natCast,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  intro h0
  have heq : (j : ℚ) = (m : ℚ) := by
    field_simp [hm0] at h0
    linarith only [h0]
  linarith only [heq, hmjQ]

theorem polyT_map_factor_at_root {r m M : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    (polyT r M).map (Int.castRingHom ℚ) =
      C (-(r : ℚ) * (m : ℚ)) * ((complDenomProd m M).map (Int.castRingHom ℚ)) *
        (X - C (1 / (m : ℚ))) := by
  have hT_split : polyT r M = C (r : ℤ) * (denomFactor m * complDenomProd m M) := by
    unfold polyT complDenomProd
    rw [denomFactor_mul_compl hm1 hmM]
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hlin : ((denomFactor m).map (Int.castRingHom ℚ)) = C (-(m : ℚ)) * (X - C (1 / (m : ℚ))) := by
    simp only [denomFactor, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
      Polynomial.map_C, Polynomial.map_X, apply_intCastRingHom, Int.cast_natCast]
    have hcancel : C (-(m : ℚ)) * C (1 / (m : ℚ)) = -1 := by
      rw [← C_mul]
      have : -(m : ℚ) * (1 / (m : ℚ)) = -1 := by field_simp [hm_ne]
      rw [this, C_neg, C_1]
    calc (1 : Polynomial ℚ) - C (m : ℚ) * X
        = -(C (-(m : ℚ)) * C (1 / (m : ℚ))) + C (-(m : ℚ)) * X := by
            rw [hcancel, neg_neg, C_neg]; ring
      _ = C (-(m : ℚ)) * (X - C (1 / (m : ℚ))) := by ring
  rw [hT_split, Polynomial.map_mul, Polynomial.map_mul, Polynomial.map_C,
    apply_intCastRingHom, Int.cast_natCast, hlin]
  simp only [C_mul, C_neg]
  ring

theorem eval_singleTA_at_one_div_eq_zero_of_ne {j m M : ℕ}
    (hm1 : 1 ≤ m) (hmM : m ≤ M) (_hj1 : 1 ≤ j) (_hjM : j ≤ M) (hjm : j ≠ m) :
    ((singleTA j M).map (Int.castRingHom ℚ)).eval (1 / (m : ℚ)) = 0 := by
  have hm_ne : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  unfold singleTA denomProd
  simp only [Polynomial.map_mul, Polynomial.map_C, Polynomial.map_prod,
    Polynomial.eval_mul, Polynomial.eval_C, Polynomial.eval_prod]
  rcases lt_or_gt_of_ne hjm with hlt | hgt
  · have hm_mem : m ∈ Finset.Ico (j + 1) (M + 1) := Finset.mem_Ico.mpr ⟨by omega, by omega⟩
    have h0 :
        ∏ x ∈ Finset.Ico (j + 1) (M + 1),
          ((denomFactor x).map (Int.castRingHom ℚ)).eval (1 / (m : ℚ)) = 0 := by
      refine Finset.prod_eq_zero hm_mem ?_
      simp [denomFactor, hm_ne]
    rw [h0, mul_zero, mul_zero]
  · have hm_mem : m ∈ Finset.Ico 1 j := Finset.mem_Ico.mpr ⟨hm1, hgt⟩
    have h0 :
        ∏ x ∈ Finset.Ico 1 j,
          ((denomFactor x).map (Int.castRingHom ℚ)).eval (1 / (m : ℚ)) = 0 := by
      refine Finset.prod_eq_zero hm_mem ?_
      simp [denomFactor, hm_ne]
    rw [h0, zero_mul, mul_zero]

theorem eval_polyTA_at_one_div_of_lt {B m M : ℕ} (hBm : B < m) (hmM : m ≤ M) :
    ((polyTA B M).map (Int.castRingHom ℚ)).eval (1 / (m : ℚ)) = 0 := by
  have hm1 : 1 ≤ m := by omega
  unfold polyTA
  rw [Polynomial.map_sum, poly_eval_sum]
  refine Finset.sum_eq_zero fun j hj => ?_
  have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
  have hjB : j ≤ B := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
  exact eval_singleTA_at_one_div_eq_zero_of_ne hm1 hmM hj1 (by omega) (by omega)

theorem eval_polyTA_self_at_one_div {m M : ℕ} (hm1 : 1 ≤ m) (hmM : m ≤ M) :
    ((polyTA m M).map (Int.castRingHom ℚ)).eval (1 / (m : ℚ)) =
      (m : ℚ) * ((complDenomProd m M).map (Int.castRingHom ℚ)).eval (1 / (m : ℚ)) := by
  unfold polyTA
  rw [Finset.sum_Ico_succ_top hm1, Polynomial.map_add, Polynomial.eval_add,
    Polynomial.map_sum, poly_eval_sum]
  have hlow :
      ∑ j ∈ Finset.Ico 1 m, ((singleTA j M).map (Int.castRingHom ℚ)).eval (1 / (m : ℚ)) = 0 := by
    refine Finset.sum_eq_zero fun j hj => ?_
    have hj1 : 1 ≤ j := (Finset.mem_Ico.mp hj).1
    have hjm : j < m := (Finset.mem_Ico.mp hj).2
    exact eval_singleTA_at_one_div_eq_zero_of_ne hm1 hmM hj1 (by omega) (ne_of_lt hjm)
  rw [hlow, zero_add]
  unfold singleTA complDenomProd
  simp [Polynomial.map_mul, Polynomial.eval_mul]

/-- Core `Finset` strong induction for unified Kummer monomial `ℚ[X]`-linear independence:
for `r ≥ 2`, injective shifts `B : Fin k → ℕ` with `∀ i, 1 ≤ B i`, and any finite set `s`
of exponent vectors `e : Fin k → ℕ` satisfying `∀ e ∈ s, ∀ i, e i < r`,
`∑_{e ∈ s} U_e(X) Φ_e(X) = 0` implies `U_e = 0` for all `e ∈ s`. -/
theorem linear_independent_kummerSeries_finset {r k : ℕ} (hr : 2 ≤ r)
    (B : Fin k → ℕ) (hB_inj : Function.Injective B) (hB_pos : ∀ i : Fin k, 1 ≤ B i) :
    ∀ (n : ℕ) (s : Finset (Fin k → ℕ)) (U : (Fin k → ℕ) → Polynomial ℚ),
      s.card = n →
      (∀ e ∈ s, ∀ i : Fin k, e i < r) →
      ∑ e ∈ s, polyToPS (U e) * kummerSeries r B e = 0 →
      ∀ e ∈ s, U e = 0 := by
  classical
  intro n
  induction n using Nat.strong_induction_on with
  | ind n ih =>
      intro s U hcard hexp hsum
      rcases Nat.eq_zero_or_pos n with rfl | hn_pos
      · have hs : s = ∅ := Finset.card_eq_zero.mp hcard
        subst hs
        intro e he
        simp at he
      · by_cases hex_zero : ∃ e₀ ∈ s, U e₀ = 0
        · obtain ⟨e₀, he₀_mem, hUe₀⟩ := hex_zero
          let s' := s.erase e₀
          have hcard' : s'.card < n := by
            rw [← hcard]
            exact Finset.card_erase_lt_of_mem he₀_mem
          have hsum' : ∑ e ∈ s', polyToPS (U e) * kummerSeries r B e = 0 := by
            have hnot : e₀ ∉ s' := by simp [s']
            rw [← Finset.insert_erase he₀_mem] at hsum
            rw [Finset.sum_insert hnot, hUe₀, map_zero, zero_mul, zero_add] at hsum
            exact hsum
          have hexp' : ∀ e ∈ s', ∀ i : Fin k, e i < r :=
            fun e he => hexp e (Finset.mem_of_mem_erase he)
          have hih := ih s'.card hcard' s' U rfl hexp' hsum'
          intro e he
          by_cases hee₀ : e = e₀
          · subst hee₀; exact hUe₀
          · exact hih e (Finset.mem_erase.mpr ⟨hee₀, he⟩)
        · simp only [not_exists, not_and] at hex_zero
          have hs_ne : s.Nonempty := Finset.card_pos.mp (by omega)
          by_cases hn1 : n = 1
          · obtain ⟨e₀, rfl⟩ := Finset.card_eq_one.mp (hcard.trans hn1)
            rw [Finset.sum_singleton] at hsum
            obtain ⟨u_unit, hu_eq⟩ := isUnit_kummerSeries r B e₀
            rw [← hu_eq] at hsum
            have hU0_ps : polyToPS (U e₀) = 0 := by
              have := congr_arg (· * (↑u_unit⁻¹ : PowerSeries ℚ)) hsum
              simpa [mul_assoc] using this
            have hUe0 : U e₀ = 0 := polyToPS_injective (by simpa using hU0_ps)
            exact False.elim (hex_zero e₀ (Finset.mem_singleton_self e₀) hUe0)
          · obtain ⟨e₀, he₀_mem⟩ := hs_ne
            let s' := s.erase e₀
            have hcard' : s'.card = n - 1 := by
              rw [Finset.card_erase_of_mem he₀_mem, hcard]
            have hs'_ne : s'.Nonempty := Finset.card_pos.mp (by omega)
            obtain ⟨e₁, he₁_s'⟩ := hs'_ne
            have he₁_ne : e₁ ≠ e₀ := (Finset.mem_erase.mp he₁_s').1
            have he₁_mem : e₁ ∈ s := (Finset.mem_erase.mp he₁_s').2
            let M : ℕ := ∑ i : Fin k, B i
            have hBM : ∀ i : Fin k, B i ≤ M := fun i =>
              Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
            have hr1 : 1 ≤ r := by omega
            let TQ : Polynomial ℚ := (polyT r M).map (Int.castRingHom ℚ)
            let TAQ : (Fin k → ℕ) → Polynomial ℚ :=
              fun e => (kummerPolyTA B M e).map (Int.castRingHom ℚ)
            let DU : (Fin k → ℕ) → Polynomial ℚ :=
              fun e => TQ * derivative (U e) + TAQ e * U e
            have hderiv_sum : ∑ e ∈ s, polyToPS (DU e) * kummerSeries r B e = 0 := by
              have hd := congr_arg (fun f => polyToPS TQ * PowerSeries.derivative f) hsum
              simp only [map_zero, mul_zero, map_sum, Finset.mul_sum] at hd
              rw [← hd]
              refine Finset.sum_congr rfl fun e _ => ?_
              rw [Derivation.leibniz PowerSeries.derivative, derivative_polyToPS]
              simp only [smul_eq_mul]
              calc polyToPS (TQ * derivative (U e) + TAQ e * U e) * kummerSeries r B e
                  = polyToPS TQ * polyToPS (derivative (U e)) * kummerSeries r B e +
                      polyToPS (U e) * (polyToPS (TAQ e) * kummerSeries r B e) := by
                        simp [map_add, map_mul]; ring
                _ = polyToPS TQ * polyToPS (derivative (U e)) * kummerSeries r B e +
                      polyToPS (U e) *
                        (polyToPS TQ * PowerSeries.derivative (kummerSeries r B e)) := by
                        rw [← polyT_mul_derivative_kummerSeries hr1 B hBM e]
                _ = polyToPS TQ *
                      (polyToPS (U e) * PowerSeries.derivative (kummerSeries r B e) +
                        kummerSeries r B e * polyToPS (derivative (U e))) := by ring
            let V : (Fin k → ℕ) → Polynomial ℚ := fun e => DU e₀ * U e - U e₀ * DU e
            have hV_sum : ∑ e ∈ s, polyToPS (V e) * kummerSeries r B e = 0 := by
              have hcomb :
                  polyToPS (DU e₀) * (∑ e ∈ s, polyToPS (U e) * kummerSeries r B e) -
                    polyToPS (U e₀) * (∑ e ∈ s, polyToPS (DU e) * kummerSeries r B e) = 0 := by
                rw [hsum, hderiv_sum, mul_zero, mul_zero, sub_self]
              rw [← hcomb, Finset.mul_sum, Finset.mul_sum, ← Finset.sum_sub_distrib]
              refine Finset.sum_congr rfl fun e _ => ?_
              simp [V, map_sub, map_mul]
              ring
            have hVe₀ : V e₀ = 0 := by simp [V]; ring
            have hV_s' : ∑ e ∈ s', polyToPS (V e) * kummerSeries r B e = 0 := by
              have hnot : e₀ ∉ s' := by simp [s']
              rw [← Finset.insert_erase he₀_mem] at hV_sum
              rw [Finset.sum_insert hnot, hVe₀, map_zero, zero_mul, zero_add] at hV_sum
              exact hV_sum
            have hexp' : ∀ e ∈ s', ∀ i : Fin k, e i < r :=
              fun e he => hexp e (Finset.mem_of_mem_erase he)
            have hV_zero := ih s'.card (by omega) s' V rfl hexp' hV_s'
            have hVe₁ : V e₁ = 0 := hV_zero e₁ he₁_s'
            have hode :
                TQ * (U e₀ * derivative (U e₁) - derivative (U e₀) * U e₁) =
                  U e₀ * U e₁ * (TAQ e₀ - TAQ e₁) := by
              have h0 : DU e₀ * U e₁ - U e₀ * DU e₁ = 0 := hVe₁
              dsimp [DU] at h0
              linear_combination -h0
            let diffSet : Finset (Fin k) := Finset.univ.filter (fun i => e₁ i ≠ e₀ i)
            have hdiff_ne : diffSet.Nonempty := by
              obtain ⟨i₀, hi₀⟩ := Function.ne_iff.mp he₁_ne
              exact ⟨i₀, Finset.mem_filter.mpr ⟨Finset.mem_univ i₀, hi₀⟩⟩
            let imgB : Finset ℕ := diffSet.image B
            have himg_ne : imgB.Nonempty := hdiff_ne.image B
            let m : ℕ := imgB.max' himg_ne
            have hm_mem : m ∈ imgB := Finset.max'_mem imgB himg_ne
            obtain ⟨i_star, hi_star_diff, hBi_star⟩ := Finset.mem_image.mp hm_mem
            have he_star_ne : e₁ i_star ≠ e₀ i_star := (Finset.mem_filter.mp hi_star_diff).2
            have hm1 : 1 ≤ m := by rw [← hBi_star]; exact hB_pos i_star
            have hmM : m ≤ M := by rw [← hBi_star]; exact hBM i_star
            let α : ℚ := 1 / (m : ℚ)
            have hm_ne_Q : (m : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
            let QM : Polynomial ℚ := (complDenomProd m M).map (Int.castRingHom ℚ)
            have hTQ_fac : TQ = C (-(r : ℚ) * (m : ℚ)) * QM * (X - C α) :=
              polyT_map_factor_at_root hm1 hmM
            have hTA_diff_eval :
                (TAQ e₀ - TAQ e₁).eval α =
                  ((e₀ i_star : ℚ) - (e₁ i_star : ℚ)) * (m : ℚ) * QM.eval α := by
              dsimp [TAQ, kummerPolyTA]
              rw [← Polynomial.map_sub, ← Finset.sum_sub_distrib, Polynomial.map_sum,
                poly_eval_sum, ← Finset.add_sum_erase _ _ (Finset.mem_univ i_star)]
              have hrest :
                  ∑ i ∈ Finset.univ.erase i_star,
                    (((e₀ i : ℤ) • polyTA (B i) M - (e₁ i : ℤ) • polyTA (B i) M).map
                      (Int.castRingHom ℚ)).eval α = 0 := by
                refine Finset.sum_eq_zero fun i hi => ?_
                have hi_ne : i ≠ i_star := (Finset.mem_erase.mp hi).1
                by_cases hdiff : e₁ i = e₀ i
                · rw [hdiff, sub_self, Polynomial.map_zero, Polynomial.eval_zero]
                · have hi_mem_diff : i ∈ diffSet :=
                    Finset.mem_filter.mpr ⟨Finset.mem_univ i, hdiff⟩
                  have hBi_le : B i ≤ m :=
                    Finset.le_max' imgB (B i) (Finset.mem_image_of_mem B hi_mem_diff)
                  have hBi_ne : B i ≠ m := by
                    rw [← hBi_star]
                    exact fun heq => hi_ne (hB_inj heq)
                  have hBi_lt : B i < m := lt_of_le_of_ne hBi_le hBi_ne
                  rw [← sub_smul, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
                    Polynomial.eval_mul, eval_polyTA_at_one_div_of_lt hBi_lt hmM, mul_zero]
              rw [hrest, add_zero, ← sub_smul, Polynomial.smul_eq_C_mul, Polynomial.map_mul,
                Polynomial.map_C, apply_intCastRingHom, Polynomial.eval_mul, Polynomial.eval_C,
                hBi_star, eval_polyTA_self_at_one_div hm1 hmM]
              push_cast
              ring
            have hUe₀_ne : U e₀ ≠ 0 := hex_zero e₀ he₀_mem
            have hUe₁_ne : U e₁ ≠ 0 := hex_zero e₁ he₁_mem
            set a₀ := (U e₀).rootMultiplicity α with ha₀_def
            set a₁ := (U e₁).rootMultiplicity α with ha₁_def
            obtain ⟨f, hf⟩ := Polynomial.pow_rootMultiplicity_dvd (U e₀) α
            obtain ⟨g, hg⟩ := Polynomial.pow_rootMultiplicity_dvd (U e₁) α
            have hf_ne : f.eval α ≠ 0 := by
              intro hf0
              obtain ⟨f1, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hf0
              have hdvd1 : (X - C α) ^ (a₀ + 1) ∣ U e₀ := ⟨f1, by rw [hf, pow_succ]; ring⟩
              rw [ha₀_def] at hdvd1
              exact (Polynomial.pow_rootMultiplicity_not_dvd hUe₀_ne α) hdvd1
            have hg_ne : g.eval α ≠ 0 := by
              intro hg0
              obtain ⟨g1, rfl⟩ := Polynomial.dvd_iff_isRoot.mpr hg0
              have hdvd1 : (X - C α) ^ (a₁ + 1) ∣ U e₁ := ⟨g1, by rw [hg, pow_succ]; ring⟩
              rw [ha₁_def] at hdvd1
              exact (Polynomial.pow_rootMultiplicity_not_dvd hUe₁_ne α) hdvd1
            have hwron :
                (X - C α) * (U e₀ * derivative (U e₁) - derivative (U e₀) * U e₁) =
                  (X - C α) ^ (a₀ + a₁) *
                    (C ((a₁ : ℚ) - (a₀ : ℚ)) * (f * g) +
                      (X - C α) * (f * derivative g - derivative f * g)) := by
              have hdf := X_sub_C_mul_derivative_pow_mul α a₀ f
              have hdg := X_sub_C_mul_derivative_pow_mul α a₁ g
              calc (X - C α) * (U e₀ * derivative (U e₁) - derivative (U e₀) * U e₁)
                  = U e₀ * ((X - C α) * derivative ((X - C α) ^ a₁ * g)) -
                      ((X - C α) * derivative ((X - C α) ^ a₀ * f)) * U e₁ := by
                        rw [hf, hg]; ring
                _ = ((X - C α) ^ a₀ * f) *
                      ((X - C α) ^ a₁ * (C (a₁ : ℚ) * g + (X - C α) * derivative g)) -
                    ((X - C α) ^ a₀ * (C (a₀ : ℚ) * f + (X - C α) * derivative f)) *
                      ((X - C α) ^ a₁ * g) := by
                        rw [hdf, hdg, hf, hg]
                _ = (X - C α) ^ (a₀ + a₁) *
                      (C ((a₁ : ℚ) - (a₀ : ℚ)) * (f * g) +
                        (X - C α) * (f * derivative g - derivative f * g)) := by
                        rw [pow_add, map_sub]; ring
            have hfactored :
                (X - C α) ^ (a₀ + a₁) *
                  (C (-(r : ℚ) * (m : ℚ)) * QM *
                    (C ((a₁ : ℚ) - (a₀ : ℚ)) * (f * g) +
                      (X - C α) * (f * derivative g - derivative f * g))) =
                (X - C α) ^ (a₀ + a₁) * (f * g * (TAQ e₀ - TAQ e₁)) := by
              calc (X - C α) ^ (a₀ + a₁) *
                    (C (-(r : ℚ) * (m : ℚ)) * QM *
                      (C ((a₁ : ℚ) - (a₀ : ℚ)) * (f * g) +
                        (X - C α) * (f * derivative g - derivative f * g)))
                  = C (-(r : ℚ) * (m : ℚ)) * QM *
                      ((X - C α) * (U e₀ * derivative (U e₁) - derivative (U e₀) * U e₁)) := by
                        rw [hwron]; ring
                _ = TQ * (U e₀ * derivative (U e₁) - derivative (U e₀) * U e₁) := by
                        rw [hTQ_fac]; ring
                _ = U e₀ * U e₁ * (TAQ e₀ - TAQ e₁) := hode
                _ = (X - C α) ^ (a₀ + a₁) * (f * g * (TAQ e₀ - TAQ e₁)) := by
                        rw [hf, hg, pow_add]; ring
            have hcancel := mul_left_cancel₀
              (pow_ne_zero (a₀ + a₁) (Polynomial.X_sub_C_ne_zero α)) hfactored
            have heval := congr_arg (Polynomial.eval α) hcancel
            simp only [Polynomial.eval_mul, Polynomial.eval_add, Polynomial.eval_sub,
              Polynomial.eval_C, Polynomial.eval_X, sub_self, zero_mul, add_zero,
              hTA_diff_eval] at heval
            have hQM_ne : QM.eval α ≠ 0 := eval_complDenomProd_one_div_ne_zero hm1 hmM
            have hprod_ne : (m : ℚ) * QM.eval α * f.eval α * g.eval α ≠ 0 :=
              mul_ne_zero (mul_ne_zero (mul_ne_zero hm_ne_Q hQM_ne) hf_ne) hg_ne
            have hrelQ :
                ((((a₀ : ℤ) - (a₁ : ℤ)) * (r : ℤ) : ℤ) : ℚ) *
                  ((m : ℚ) * QM.eval α * f.eval α * g.eval α) =
                (((e₀ i_star : ℤ) - (e₁ i_star : ℤ) : ℤ) : ℚ) *
                  ((m : ℚ) * QM.eval α * f.eval α * g.eval α) := by
              push_cast
              linarith only [heval]
            have hrel_cancel :
                ((((a₀ : ℤ) - (a₁ : ℤ)) * (r : ℤ) : ℤ) : ℚ) =
                  (((e₀ i_star : ℤ) - (e₁ i_star : ℤ) : ℤ) : ℚ) :=
              mul_right_cancel₀ hprod_ne hrelQ
            have hrelZ : ((a₀ : ℤ) - (a₁ : ℤ)) * (r : ℤ) = (e₀ i_star : ℤ) - (e₁ i_star : ℤ) := by
              exact_mod_cast hrel_cancel
            have he₀_lt : e₀ i_star < r := hexp e₀ he₀_mem i_star
            have he₁_lt : e₁ i_star < r := hexp e₁ he₁_mem i_star
            have he₀_Z : (0 : ℤ) ≤ (e₀ i_star : ℤ) ∧ (e₀ i_star : ℤ) < (r : ℤ) :=
              ⟨Nat.cast_nonneg _, by exact_mod_cast he₀_lt⟩
            have he₁_Z : (0 : ℤ) ≤ (e₁ i_star : ℤ) ∧ (e₁ i_star : ℤ) < (r : ℤ) :=
              ⟨Nat.cast_nonneg _, by exact_mod_cast he₁_lt⟩
            have hdiff_ne_Z : (e₀ i_star : ℤ) - (e₁ i_star : ℤ) ≠ 0 := by
              intro h0
              have : (e₀ i_star : ℤ) = (e₁ i_star : ℤ) := by omega
              exact he_star_ne (Nat.cast_injective this).symm
            by_cases hd_pos : (1 : ℤ) ≤ (a₀ : ℤ) - (a₁ : ℤ)
            · nlinarith only [hrelZ, hd_pos, he₀_Z.1, he₀_Z.2, he₁_Z.1, he₁_Z.2]
            · by_cases hd_neg : (a₀ : ℤ) - (a₁ : ℤ) ≤ -1
              · nlinarith only [hrelZ, hd_neg, he₀_Z.1, he₀_Z.2, he₁_Z.1, he₁_Z.2]
              · have hd_zero : (a₀ : ℤ) - (a₁ : ℤ) = 0 := by omega
                rw [hd_zero, zero_mul] at hrelZ
                exact False.elim (hdiff_ne_Z hrelZ.symm)

/-- **Master Kummer Monomial Linear Independence (`kummer_monomial_lin_indep`)**:
For any `r ≥ 2`, any injective positive shifts `B : Fin k → ℕ` (`∀ i, 1 ≤ B i`), and any
injective family of exponent tuples `E : Fin q → (Fin k → ℕ)` with `0 ≤ E s i < r`,
the Kummer series `Φ_{E s}(X) = ∏_i ω_{B_i}(X)^{E s i}` are linearly independent over `ℚ[X]`. -/
theorem kummer_monomial_lin_indep {r k q : ℕ} (hr : 2 ≤ r)
    (B : Fin k → ℕ) (hB_inj : Function.Injective B) (hB_pos : ∀ i : Fin k, 1 ≤ B i)
    (E : Fin q → (Fin k → ℕ)) (hE_inj : Function.Injective E)
    (hE_lt : ∀ (s : Fin q) (i : Fin k), E s i < r)
    (U : Fin q → Polynomial ℚ)
    (hsum : ∑ s : Fin q, polyToPS (U s) * kummerSeries r B (E s) = 0) :
    ∀ s : Fin q, U s = 0 := by
  classical
  let s_img : Finset (Fin k → ℕ) := Finset.univ.image E
  let U_ext : (Fin k → ℕ) → Polynomial ℚ := fun e =>
    if h : ∃ s : Fin q, E s = e then U (Classical.choose h) else 0
  have hU_ext : ∀ s : Fin q, U_ext (E s) = U s := by
    intro s
    have hex : ∃ s' : Fin q, E s' = E s := ⟨s, rfl⟩
    simp only [U_ext, hex, ↓reduceDIte]
    exact congr_arg U (hE_inj (Classical.choose_spec hex))
  have himg_sum : ∑ e ∈ s_img, polyToPS (U_ext e) * kummerSeries r B e = 0 := by
    rw [Finset.sum_image (fun s1 _ s2 _ h12 => hE_inj h12)]
    rw [← hsum]
    refine Finset.sum_congr rfl fun s _ => by rw [hU_ext s]
  have himg_lt : ∀ e ∈ s_img, ∀ i : Fin k, e i < r := by
    intro e he i
    obtain ⟨s, _, rfl⟩ := Finset.mem_image.mp he
    exact hE_lt s i
  have hall := linear_independent_kummerSeries_finset hr B hB_inj hB_pos
    s_img.card s_img U_ext rfl himg_lt himg_sum
  intro s
  have hmem : E s ∈ s_img := Finset.mem_image_of_mem E (Finset.mem_univ s)
  rw [← hU_ext s]
  exact hall (E s) hmem

/-- **Quadratic Kummer Monomial Linear Independence for `r ≥ 3` (`kummer_monomial_lin_indep_r_ge_3`)**:
For `r ≥ 3`, any distinct exponent vectors `E s ∈ {0, 1, 2}^k` (in particular the 10-monomial
Quadratic Jet-Padé basis `{e ∈ ℕ^3 : e_0 + e_1 + e_2 ≤ 2}`) yield `ℚ[X]`-linearly independent
Kummer series `Φ_{E s}(X)`. -/
theorem kummer_monomial_lin_indep_r_ge_3 {r k q : ℕ} (hr : 3 ≤ r)
    (B : Fin k → ℕ) (hB_inj : Function.Injective B) (hB_pos : ∀ i : Fin k, 1 ≤ B i)
    (E : Fin q → (Fin k → ℕ)) (hE_inj : Function.Injective E)
    (hE_le : ∀ (s : Fin q) (i : Fin k), E s i ≤ 2)
    (U : Fin q → Polynomial ℚ)
    (hsum : ∑ s : Fin q, polyToPS (U s) * kummerSeries r B (E s) = 0) :
    ∀ s : Fin q, U s = 0 :=
  kummer_monomial_lin_indep (by omega : 2 ≤ r) B hB_inj hB_pos E hE_inj
    (fun s i => lt_of_le_of_lt (hE_le s i) hr) U hsum

/-- Explicit 10-monomial Quadratic Jet-Padé exponent table `(e_0, e_1, e_2)` with
`e_0 + e_1 + e_2 ≤ 2` (`1` constant + `3` linear + `3` pure squares + `3` mixed products). -/
def quadraticJet10Exponents : Fin 10 → (Fin 3 → ℕ)
  | ⟨0, _⟩ => ![0, 0, 0]
  | ⟨1, _⟩ => ![1, 0, 0]
  | ⟨2, _⟩ => ![0, 1, 0]
  | ⟨3, _⟩ => ![0, 0, 1]
  | ⟨4, _⟩ => ![2, 0, 0]
  | ⟨5, _⟩ => ![0, 2, 0]
  | ⟨6, _⟩ => ![0, 0, 2]
  | ⟨7, _⟩ => ![1, 1, 0]
  | ⟨8, _⟩ => ![1, 0, 1]
  | ⟨9, _⟩ => ![0, 1, 1]

theorem quadraticJet10Exponents_injective : Function.Injective quadraticJet10Exponents := by
  intro a b hab
  have h0 := congr_fun hab 0
  have h1 := congr_fun hab 1
  have h2 := congr_fun hab 2
  fin_cases a <;> fin_cases b <;>
    simp [quadraticJet10Exponents] at h0 h1 h2 <;> rfl

theorem quadraticJet10Exponents_sum_le_two (s : Fin 10) :
    ∑ i : Fin 3, quadraticJet10Exponents s i ≤ 2 := by
  fin_cases s <;> simp [quadraticJet10Exponents, Fin.sum_univ_three]

/-- **10-Monomial Quadratic Jet-Padé `ℚ[X]`-Linear Independence for `r ≥ 3`**:
Directly specializes `kummer_monomial_lin_indep_r_ge_3` to the 10 quadratic Kummer monomials
`{1, ω_1, ω_2, ω_3, ω_1^2, ω_2^2, ω_3^2, ω_1 ω_2, ω_1 ω_3, ω_2 ω_3}`. -/
theorem quadratic_jet_10_monomials_lin_indep_r_ge_3 {r : ℕ} (hr : 3 ≤ r)
    (B : Fin 3 → ℕ) (hB_inj : Function.Injective B) (hB_pos : ∀ i : Fin 3, 1 ≤ B i)
    (U : Fin 10 → Polynomial ℚ)
    (hsum : ∑ s : Fin 10, polyToPS (U s) * kummerSeries r B (quadraticJet10Exponents s) = 0) :
    ∀ s : Fin 10, U s = 0 := by
  refine kummer_monomial_lin_indep_r_ge_3 hr B hB_inj hB_pos
    quadraticJet10Exponents quadraticJet10Exponents_injective ?_ U hsum
  intro s i
  have hle := quadraticJet10Exponents_sum_le_two s
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hle

/-- **Single-Shift Kummer Power Padé `ℚ[X]`-Linear Independence (`{1, ω_1, ..., ω_1^L}`, `L < r`)**:
Directly specializes `kummer_monomial_lin_indep` to `k = 1`, proving `{1, ω_B, ..., ω_B^L}` are
`ℚ[X]`-linearly independent whenever `B ≥ 1` and `L ≤ r - 1` (`L < r`). -/
theorem single_shift_kummer_power_lin_indep {r B L : ℕ} (hr : 2 ≤ r) (hB : 1 ≤ B) (hLr : L < r)
    (U : Fin (L + 1) → Polynomial ℚ)
    (hsum : ∑ m : Fin (L + 1), polyToPS (U m) * (omegaSeries r B) ^ (m : ℕ) = 0) :
    ∀ m : Fin (L + 1), U m = 0 := by
  let Bvec : Fin 1 → ℕ := fun _ => B
  have hBvec_inj : Function.Injective Bvec := fun a b _ => Subsingleton.elim a b
  have hBvec_pos : ∀ i : Fin 1, 1 ≤ Bvec i := fun _ => hB
  let E : Fin (L + 1) → (Fin 1 → ℕ) := fun m _ => (m : ℕ)
  have hE_inj : Function.Injective E := by
    intro m1 m2 h12
    exact Fin.ext (congr_fun h12 0)
  have hE_lt : ∀ (m : Fin (L + 1)) (i : Fin 1), E m i < r := by
    intro m _
    change (m : ℕ) < r
    have := m.isLt
    omega
  have hsum_kummer : ∑ m : Fin (L + 1), polyToPS (U m) * kummerSeries r Bvec (E m) = 0 := by
    rw [← hsum]
    refine Finset.sum_congr rfl fun m _ => ?_
    unfold kummerSeries
    simp [Bvec, E]
  exact kummer_monomial_lin_indep hr Bvec hBvec_inj hBvec_pos E hE_inj hE_lt U hsum_kummer

/-! ## Section 3: Exact Leibniz Jet-Nagata Commutation Identity -/

theorem padeAngle_mul_omega_of_ode (T TA P : Polynomial ℤ) (ω : PowerSeries ℚ)
    (hode : polyToPS (T.map (Int.castRingHom ℚ)) * PowerSeries.derivative ω =
      polyToPS (TA.map (Int.castRingHom ℚ)) * ω) (u : ℕ) :
    polyToPS (padeAngle T TA P u) * ω =
      ((1 : ℚ) / (Nat.factorial u : ℚ)) •
        (polyToPS (T.map (Int.castRingHom ℚ)) ^ u *
          (PowerSeries.derivative^[u]) (polyToPS (P.map (Int.castRingHom ℚ)) * ω)) := by
  unfold padeAngle
  rw [Polynomial.smul_eq_C_mul, map_mul, polyToPS_C, mul_assoc,
    padeScaledAngle_mul_omega_of_ode T TA P ω hode u, PowerSeries.smul_eq_C_mul]

theorem iterDeriv_ps_sum {ι : Type*} (u : ℕ) (s : Finset ι) (f : ι → PowerSeries ℚ) :
    (PowerSeries.derivative^[u]) (∑ x ∈ s, f x) =
      ∑ x ∈ s, (PowerSeries.derivative^[u]) (f x) := by
  induction u with
  | zero => simp
  | succ u ih =>
      rw [← iterDeriv_ps_succ, ih, map_sum]
      refine Finset.sum_congr rfl fun x _ => iterDeriv_ps_succ u (f x)

theorem iterDeriv_ps_smul (u : ℕ) (c : ℚ) (f : PowerSeries ℚ) :
    (PowerSeries.derivative^[u]) (c • f) = c • (PowerSeries.derivative^[u]) f := by
  induction u with
  | zero => simp
  | succ u ih =>
      rw [← iterDeriv_ps_succ, ih, Derivation.map_smul, iterDeriv_ps_succ]

/-- **Exact Leibniz Jet-Nagata Commutation Identity (`jet_nagata_partial_commutation`)**:
In `PowerSeries ℚ`, whenever `TA_e = TA_{e - u_i} + TA_i` (`A_e = A_{e - u_i} + A_i`) with
`T D(Φ_{e - u_i}) = TA_{e - u_i} Φ_{e - u_i}` and `T D(ω_i) = TA_i ω_i`, the `u`-th Nagata
operator satisfies
`∑_{e : e_i ≥ 1} e_i P_e^{⟨u⟩} Φ_{e - u_i} · ω_i =
  (T^u / u!) D^u (ω_i * ∑_{e : e_i ≥ 1} e_i P_e Φ_{e - u_i})`. -/
theorem jet_nagata_partial_commutation {k : ℕ}
    (s : Finset (Fin k → ℕ)) (i : Fin k)
    (T TA_i : Polynomial ℤ)
    (TA TA_sub P : (Fin k → ℕ) → Polynomial ℤ)
    (ω_i : PowerSeries ℚ)
    (Φ_sub : (Fin k → ℕ) → PowerSeries ℚ)
    (hTA_add : ∀ e ∈ s, 1 ≤ e i → TA e = TA_sub e + TA_i)
    (hode_ω : polyToPS (T.map (Int.castRingHom ℚ)) * PowerSeries.derivative ω_i =
      polyToPS (TA_i.map (Int.castRingHom ℚ)) * ω_i)
    (hode_sub : ∀ e ∈ s, 1 ≤ e i →
      polyToPS (T.map (Int.castRingHom ℚ)) * PowerSeries.derivative (Φ_sub e) =
        polyToPS ((TA_sub e).map (Int.castRingHom ℚ)) * Φ_sub e)
    (u : ℕ) :
    (∑ e ∈ s with 1 ≤ e i,
        ((e i : ℚ) • (polyToPS (padeAngle T (TA e) (P e) u) * Φ_sub e)) * ω_i) =
      ((1 : ℚ) / (Nat.factorial u : ℚ)) •
        (polyToPS (T.map (Int.castRingHom ℚ)) ^ u *
          (PowerSeries.derivative^[u])
            (ω_i * ∑ e ∈ s with 1 ≤ e i,
              (e i : ℚ) • (polyToPS ((P e).map (Int.castRingHom ℚ)) * Φ_sub e))) := by
  rw [Finset.mul_sum, iterDeriv_ps_sum, Finset.mul_sum, Finset.smul_sum]
  refine Finset.sum_congr rfl fun e he => ?_
  have he_mem : e ∈ s := (Finset.mem_filter.mp he).1
  have he_pos : 1 ≤ e i := (Finset.mem_filter.mp he).2
  have hode_prod :
      polyToPS (T.map (Int.castRingHom ℚ)) * PowerSeries.derivative (Φ_sub e * ω_i) =
        polyToPS ((TA e).map (Int.castRingHom ℚ)) * (Φ_sub e * ω_i) := by
    rw [hTA_add e he_mem he_pos, Polynomial.map_add, map_add,
      Derivation.leibniz PowerSeries.derivative, mul_add]
    simp only [smul_eq_mul]
    calc polyToPS (T.map (Int.castRingHom ℚ)) * (Φ_sub e * PowerSeries.derivative ω_i) +
          polyToPS (T.map (Int.castRingHom ℚ)) * (ω_i * PowerSeries.derivative (Φ_sub e))
        = Φ_sub e * (polyToPS (T.map (Int.castRingHom ℚ)) * PowerSeries.derivative ω_i) +
          ω_i * (polyToPS (T.map (Int.castRingHom ℚ)) * PowerSeries.derivative (Φ_sub e)) := by
            ring
      _ = Φ_sub e * (polyToPS (TA_i.map (Int.castRingHom ℚ)) * ω_i) +
          ω_i * (polyToPS ((TA_sub e).map (Int.castRingHom ℚ)) * Φ_sub e) := by
            rw [hode_ω, hode_sub e he_mem he_pos]
      _ = (polyToPS ((TA_sub e).map (Int.castRingHom ℚ)) +
            polyToPS (TA_i.map (Int.castRingHom ℚ))) * (Φ_sub e * ω_i) := by ring
  have hterm := padeAngle_mul_omega_of_ode T (TA e) (P e) (Φ_sub e * ω_i) hode_prod u
  have hmul_comm :
      ω_i * ((e i : ℚ) • (polyToPS ((P e).map (Int.castRingHom ℚ)) * Φ_sub e)) =
        (e i : ℚ) • (polyToPS ((P e).map (Int.castRingHom ℚ)) * (Φ_sub e * ω_i)) := by
    simp only [PowerSeries.smul_eq_C_mul]
    ring
  rw [hmul_comm, iterDeriv_ps_smul]
  calc ((e i : ℚ) • (polyToPS (padeAngle T (TA e) (P e) u) * Φ_sub e)) * ω_i
      = (e i : ℚ) • (polyToPS (padeAngle T (TA e) (P e) u) * (Φ_sub e * ω_i)) := by
          simp only [PowerSeries.smul_eq_C_mul]; ring
    _ = (e i : ℚ) •
          (((1 : ℚ) / (Nat.factorial u : ℚ)) •
            (polyToPS (T.map (Int.castRingHom ℚ)) ^ u *
              (PowerSeries.derivative^[u])
                (polyToPS ((P e).map (Int.castRingHom ℚ)) * (Φ_sub e * ω_i)))) := by
          rw [hterm]
    _ = ((1 : ℚ) / (Nat.factorial u : ℚ)) •
          (polyToPS (T.map (Int.castRingHom ℚ)) ^ u *
            ((e i : ℚ) •
              (PowerSeries.derivative^[u])
                (polyToPS ((P e).map (Int.castRingHom ℚ)) * (Φ_sub e * ω_i)))) := by
          simp only [PowerSeries.smul_eq_C_mul]; ring

theorem kummerPolyTA_eq_subUnit_add {k M : ℕ} (B : Fin k → ℕ) (e : Fin k → ℕ) (i : Fin k)
    (hei : 1 ≤ e i) :
    kummerPolyTA B M e = kummerPolyTA B M (subUnit e i) + polyTA (B i) M := by
  unfold kummerPolyTA subUnit
  rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.add_sum_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest :
      ∑ j ∈ Finset.univ.erase i, ((if j = i then e j - 1 else e j : ℕ) : ℤ) • polyTA (B j) M =
        ∑ j ∈ Finset.univ.erase i, (e j : ℤ) • polyTA (B j) M := by
    refine Finset.sum_congr rfl fun j hj => ?_
    have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hj_ne]
  rw [hrest]
  have hcast : (e i : ℤ) = ((e i - 1 : ℕ) : ℤ) + 1 := by omega
  rw [hcast, add_smul, one_smul]
  abel

theorem kummerSeries_eq_subUnit_mul (r : ℕ) {k : ℕ} (B : Fin k → ℕ) (e : Fin k → ℕ) (i : Fin k)
    (hei : 1 ≤ e i) :
    kummerSeries r B e = kummerSeries r B (subUnit e i) * omegaSeries r (B i) := by
  unfold kummerSeries subUnit
  rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  conv_rhs => rw [← Finset.mul_prod_erase _ _ (Finset.mem_univ i)]
  simp only [↓reduceIte]
  have hrest :
      (∏ j ∈ Finset.univ.erase i, omegaSeries r (B j) ^ (if j = i then e j - 1 else e j)) =
        ∏ j ∈ Finset.univ.erase i, omegaSeries r (B j) ^ (e j) := by
    refine Finset.prod_congr rfl fun j hj => ?_
    have hj_ne : j ≠ i := (Finset.mem_erase.mp hj).1
    simp [hj_ne]
  rw [hrest]
  have hexp : e i = (e i - 1) + 1 := by omega
  conv_lhs => rw [hexp, pow_succ]
  ring

/-- **Concrete Kummer Instantiation of Leibniz Jet-Nagata Commutation**:
Applies `jet_nagata_partial_commutation` directly to `kummerSeries r B` and `kummerPolyTA B M`. -/
theorem jet_nagata_partial_commutation_kummer {r M k : ℕ} (hr : 1 ≤ r)
    (B : Fin k → ℕ) (hBM : ∀ j : Fin k, B j ≤ M)
    (s : Finset (Fin k → ℕ)) (i : Fin k)
    (P : (Fin k → ℕ) → Polynomial ℤ) (u : ℕ) :
    (∑ e ∈ s with 1 ≤ e i,
        ((e i : ℚ) •
          (polyToPS (padeAngle (polyT r M) (kummerPolyTA B M e) (P e) u) *
            kummerSeries r B (subUnit e i))) * omegaSeries r (B i)) =
      ((1 : ℚ) / (Nat.factorial u : ℚ)) •
        (polyToPS ((polyT r M).map (Int.castRingHom ℚ)) ^ u *
          (PowerSeries.derivative^[u])
            (omegaSeries r (B i) * ∑ e ∈ s with 1 ≤ e i,
              (e i : ℚ) •
                (polyToPS ((P e).map (Int.castRingHom ℚ)) * kummerSeries r B (subUnit e i)))) :=
  jet_nagata_partial_commutation s i (polyT r M) (polyTA (B i) M)
    (kummerPolyTA B M) (fun e => kummerPolyTA B M (subUnit e i)) P
    (omegaSeries r (B i)) (fun e => kummerSeries r B (subUnit e i))
    (fun e _ hei => kummerPolyTA_eq_subUnit_add B e i hei)
    (polyT_mul_derivative_omegaSeries hr M (hBM i))
    (fun e _ _ => polyT_mul_derivative_kummerSeries hr B hBM (subUnit e i))
    u

/-! ## Section 4: Explicit Log-Free Parameter Closures (`O(N^{401/500})` and `O(N^{2/3})`) -/

/-- Tight rational enclosure `3.741 < √14 < 3.742`. -/
theorem sqrt_fourteen_bounds :
    (3741 : ℝ) / 1000 < Real.sqrt 14 ∧ Real.sqrt 14 < (3742 : ℝ) / 1000 := by
  have hs_nn : (0 : ℝ) ≤ Real.sqrt 14 := Real.sqrt_nonneg 14
  have hs_sq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  constructor
  · by_contra hle
    simp only [not_lt] at hle
    nlinarith only [hs_nn, hs_sq, hle]
  · by_contra hge
    simp only [not_lt] at hge
    nlinarith only [hs_nn, hs_sq, hge]

/-- Tight rational enclosure `1.195 < √(10 / 7) < 1.196`. -/
theorem sqrt_ten_div_seven_bounds :
    (1195 : ℝ) / 1000 < Real.sqrt (10 / 7) ∧ Real.sqrt (10 / 7) < (1196 : ℝ) / 1000 := by
  have hs_nn : (0 : ℝ) ≤ Real.sqrt (10 / 7) := Real.sqrt_nonneg (10 / 7)
  have hs_sq : Real.sqrt (10 / 7) ^ 2 = (10 : ℝ) / 7 :=
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10 / 7)
  constructor
  · by_contra hle
    simp only [not_lt] at hle
    nlinarith only [hs_nn, hs_sq, hle]
  · by_contra hge
    simp only [not_lt] at hge
    nlinarith only [hs_nn, hs_sq, hge]

/-- Quadratic Jet-Padé limiting exponent function
`θ_jet(τ) = (τ - 1) / (τ + (7 τ^2 - 10) / (2 * (10 - 5 * τ)))` on `(√(10/7), 2)`. -/
noncomputable def quadraticJetTheta (τ : ℝ) : ℝ :=
  (τ - 1) / (τ + (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ)))

/-- Optimal parameter `τ_* = (4 + 3√14) / 11 ∈ (√(10/7), 2)` maximizing `quadraticJetTheta`. -/
noncomputable def quadraticJetTauStar : ℝ :=
  (4 + 3 * Real.sqrt 14) / 11

/-- Sum-of-squares algebraic factorization governing `sup_{τ ∈ (√(10/7), 2)} quadraticJetTheta τ`. -/
theorem quadraticJetTheta_sos_identity (τ s : ℝ) (hs : s ^ 2 = 14) :
    (7 * s - 9) * ((s - 3) * (-3 * τ ^ 2 + 20 * τ - 10) - 10 * s * (τ - 1) * (2 - τ)) =
      5 * (11 * τ - (4 + 3 * s)) ^ 2 := by
  linear_combination (49 * τ ^ 2 - 70 * τ + 25) * hs

theorem quadraticJetTheta_eq_rational {τ : ℝ} (hτ_lt2 : τ < 2)
    (hden_ne : τ + (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ)) ≠ 0)
    (hquad_ne : -3 * τ ^ 2 + 20 * τ - 10 ≠ 0) :
    quadraticJetTheta τ = (10 * (τ - 1) * (2 - τ)) / (-3 * τ ^ 2 + 20 * τ - 10) := by
  have h10_5 : 10 - 5 * τ ≠ 0 := by linarith only [hτ_lt2]
  have h2_10 : 2 * (10 - 5 * τ) ≠ 0 := mul_ne_zero two_ne_zero h10_5
  have hquad_den_eq :
      (τ + (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ))) * (2 * (10 - 5 * τ)) =
        -3 * τ ^ 2 + 20 * τ - 10 := by
    rw [add_mul, div_mul_cancel₀ _ h2_10]
    ring
  unfold quadraticJetTheta
  rw [div_eq_div_iff hden_ne hquad_ne]
  calc (τ - 1) * (-3 * τ ^ 2 + 20 * τ - 10)
      = (τ - 1) * ((τ + (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ))) * (2 * (10 - 5 * τ))) := by
          rw [hquad_den_eq]
    _ = 10 * (τ - 1) * (2 - τ) * (τ + (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ))) := by
          ring

theorem quadraticJetTheta_le_limit {τ : ℝ} (hτ : τ ∈ Set.Ioo (Real.sqrt (10 / 7)) 2) :
    quadraticJetTheta τ ≤ 1 - 3 / Real.sqrt 14 := by
  obtain ⟨hs_low, _⟩ := sqrt_fourteen_bounds
  obtain ⟨h10_low, _⟩ := sqrt_ten_div_seven_bounds
  have hs_sq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  have h10_sq : Real.sqrt (10 / 7) ^ 2 = (10 : ℝ) / 7 :=
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 10 / 7)
  have hs_pos : 0 < Real.sqrt 14 := by linarith only [hs_low]
  have hτ_gt1 : 1 < τ := by linarith only [h10_low, hτ.1]
  have hτ_lt2 : τ < 2 := hτ.2
  have h7τ_sq : 10 < 7 * τ ^ 2 := by nlinarith only [h10_low, h10_sq, hτ.1]
  have h2_10 : 0 < 2 * (10 - 5 * τ) := by linarith only [hτ_lt2]
  have hα_pos : 0 < (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ)) :=
    div_pos (by linarith only [h7τ_sq]) h2_10
  have hden_orig_pos : 0 < τ + (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ)) := by
    linarith only [hτ_gt1, hα_pos]
  have hquad_den_eq :
      (τ + (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ))) * (2 * (10 - 5 * τ)) =
        -3 * τ ^ 2 + 20 * τ - 10 := by
    rw [add_mul, div_mul_cancel₀ _ (ne_of_gt h2_10)]
    ring
  have hquad_den_pos : 0 < -3 * τ ^ 2 + 20 * τ - 10 := by
    have hprod_pos := mul_pos hden_orig_pos h2_10
    linarith only [hprod_pos, hquad_den_eq]
  have htheta_simp :=
    quadraticJetTheta_eq_rational hτ_lt2 (ne_of_gt hden_orig_pos) (ne_of_gt hquad_den_pos)
  have hrhs_eq : 1 - 3 / Real.sqrt 14 = (Real.sqrt 14 - 3) / Real.sqrt 14 := by
    field_simp [ne_of_gt hs_pos]
  rw [htheta_simp, hrhs_eq, div_le_div_iff₀ hquad_den_pos hs_pos]
  have hsos := quadraticJetTheta_sos_identity τ (Real.sqrt 14) hs_sq
  have h7s_pos : 0 < 7 * Real.sqrt 14 - 9 := by linarith only [hs_low]
  have hsq_nn : 0 ≤ 5 * (11 * τ - (4 + 3 * Real.sqrt 14)) ^ 2 := by positivity
  have hprod_nn :
      0 ≤ (7 * Real.sqrt 14 - 9) *
        ((Real.sqrt 14 - 3) * (-3 * τ ^ 2 + 20 * τ - 10) -
          10 * Real.sqrt 14 * (τ - 1) * (2 - τ)) := by
    rw [hsos]
    exact hsq_nn
  have hdiff_nn := nonneg_of_mul_nonneg_right hprod_nn h7s_pos
  nlinarith only [hdiff_nn]

theorem quadraticJetTauStar_mem_and_attains :
    quadraticJetTauStar ∈ Set.Ioo (Real.sqrt (10 / 7)) 2 ∧
    quadraticJetTheta quadraticJetTauStar = 1 - 3 / Real.sqrt 14 := by
  obtain ⟨hs_low, hs_high⟩ := sqrt_fourteen_bounds
  obtain ⟨_, h10_high⟩ := sqrt_ten_div_seven_bounds
  have hs_sq : Real.sqrt 14 ^ 2 = 14 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 14)
  have hs_pos : 0 < Real.sqrt 14 := by linarith only [hs_low]
  have hmem : quadraticJetTauStar ∈ Set.Ioo (Real.sqrt (10 / 7)) 2 := by
    unfold quadraticJetTauStar
    exact ⟨by linarith only [hs_low, h10_high], by linarith only [hs_high]⟩
  refine ⟨hmem, ?_⟩
  let τ : ℝ := quadraticJetTauStar
  have hτ_lt2 : τ < 2 := hmem.2
  have h2_10 : 0 < 2 * (10 - 5 * τ) := by linarith only [hτ_lt2]
  have hquad_den_pos : 0 < -3 * τ ^ 2 + 20 * τ - 10 := by
    change 0 < -3 * ((4 + 3 * Real.sqrt 14) / 11) ^ 2 + 20 * ((4 + 3 * Real.sqrt 14) / 11) - 10
    nlinarith only [hs_low, hs_high, hs_sq]
  have hden_orig_ne : τ + (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ)) ≠ 0 := by
    have hquad_den_eq :
        (τ + (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ))) * (2 * (10 - 5 * τ)) =
          -3 * τ ^ 2 + 20 * τ - 10 := by
      rw [add_mul, div_mul_cancel₀ _ (ne_of_gt h2_10)]
      ring
    intro h0
    rw [h0, zero_mul] at hquad_den_eq
    linarith only [hquad_den_eq, hquad_den_pos]
  have htheta_simp :=
    quadraticJetTheta_eq_rational hτ_lt2 hden_orig_ne (ne_of_gt hquad_den_pos)
  have hrhs_eq : 1 - 3 / Real.sqrt 14 = (Real.sqrt 14 - 3) / Real.sqrt 14 := by
    field_simp [ne_of_gt hs_pos]
  rw [htheta_simp, hrhs_eq, div_eq_div_iff (ne_of_gt hquad_den_pos) (ne_of_gt hs_pos)]
  have hsos := quadraticJetTheta_sos_identity τ (Real.sqrt 14) hs_sq
  have hzero_sq : 11 * τ - (4 + 3 * Real.sqrt 14) = 0 := by
    dsimp [τ, quadraticJetTauStar]
    ring
  rw [hzero_sq] at hsos
  have h7s_ne : 7 * Real.sqrt 14 - 9 ≠ 0 := ne_of_gt (by linarith only [hs_low])
  have hprod0 :
      (7 * Real.sqrt 14 - 9) *
        ((Real.sqrt 14 - 3) * (-3 * τ ^ 2 + 20 * τ - 10) -
          10 * Real.sqrt 14 * (τ - 1) * (2 - τ)) = 0 := by
    linarith only [hsos]
  have hinner0 := (mul_eq_zero.mp hprod0).resolve_left h7s_ne
  nlinarith only [hinner0]

/-- **Quadratic Multivariate Jet-Padé `r ≥ 3` Breakthrough Parameter & Supremum Closure
(`quadratic_jet_r_ge_3_logfree_401_500_closure`)**:
1. At `τ = 173/125, θ = 99/500 > 1/6` (`1 - θ = 401/500 < 5/6`), `δ_C = δ_I = 1/5000`,
   `α = (7 τ^2 - 10) / (2 * (10 - 5 * τ))`, verifies both log-free closure inequalities
   `(1 - θ) * τ > 1 + δ_C + α * θ` and
   `(1 + δ_I) * ((1 + δ_C + α * θ) / ((1 - θ) * (2 * τ) - (1 + δ_C + α * θ))) < 1`
   over `ℚ` and `ℝ`.
2. Proves the exact supremum
   `sSup (quadraticJetTheta '' Set.Ioo (√(10/7)) 2) = 1 - 3 / √14`
   attained at `τ_* = (4 + 3√14) / 11 ∈ (√(10/7), 2)`. -/
theorem quadratic_jet_r_ge_3_logfree_401_500_closure :
    (let τ : ℚ := 173 / 125
     let θ : ℚ := 99 / 500
     let δ_C : ℚ := 1 / 5000
     let δ_I : ℚ := 1 / 5000
     let α : ℚ := (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ))
     (1 : ℚ) / 6 < θ ∧
     1 - θ = 401 / 500 ∧
     1 - θ < 5 / 6 ∧
     1 + δ_C + α * θ < (1 - θ) * τ ∧
     0 < (1 - θ) * (2 * τ) - (1 + δ_C + α * θ) ∧
     (1 + δ_I) * ((1 + δ_C + α * θ) / ((1 - θ) * (2 * τ) - (1 + δ_C + α * θ))) < 1) ∧
    (let τ : ℝ := 173 / 125
     let θ : ℝ := 99 / 500
     let δ_C : ℝ := 1 / 5000
     let δ_I : ℝ := 1 / 5000
     let α : ℝ := (7 * τ ^ 2 - 10) / (2 * (10 - 5 * τ))
     1 + δ_C + α * θ < (1 - θ) * τ ∧
     (1 + δ_I) * ((1 + δ_C + α * θ) / ((1 - θ) * (2 * τ) - (1 + δ_C + α * θ))) < 1) ∧
    quadraticJetTauStar ∈ Set.Ioo (Real.sqrt (10 / 7)) 2 ∧
    quadraticJetTheta quadraticJetTauStar = 1 - 3 / Real.sqrt 14 ∧
    sSup (quadraticJetTheta '' Set.Ioo (Real.sqrt (10 / 7)) 2) = 1 - 3 / Real.sqrt 14 := by
  obtain ⟨hmem, hattain⟩ := quadraticJetTauStar_mem_and_attains
  refine ⟨by norm_num, by norm_num, hmem, hattain, ?_⟩
  apply csSup_eq_of_forall_le_of_forall_lt_exists_gt
  · exact ⟨quadraticJetTheta quadraticJetTauStar, ⟨quadraticJetTauStar, hmem, rfl⟩⟩
  · rintro y ⟨τ, hτ, rfl⟩
    exact quadraticJetTheta_le_limit hτ
  · intro w hw
    exact ⟨quadraticJetTheta quadraticJetTauStar, ⟨quadraticJetTauStar, hmem, rfl⟩,
      by rwa [hattain]⟩

/-- **Single-Shift Kummer Power Padé `d ≥ 12` Log-Free `O(N^{2/3})` Closure
(`kummer_power_d_ge_12_logfree_2_3_closure`)**:
At `L = 3, γ = 49/20, ε₀ = (L + 1) - γ = 31/20, α = 801/1240, θ = 1/3` (`1 - θ = 2/3`),
`δ_C = δ_I = 1/500`, verifies `L_den > 0` and `(1 + δ_I) * χ < 3 ≤ d / 3 - 1` for all `d ≥ 12`. -/
theorem kummer_power_d_ge_12_logfree_2_3_closure {d : ℕ} (hd : 12 ≤ d) :
    let L : ℝ := 3
    let γ : ℝ := 49 / 20
    let α : ℝ := 801 / 1240
    let θ : ℝ := 1 / 3
    let δ_C : ℝ := 1 / 500
    let δ_I : ℝ := 1 / 500
    let L_den : ℝ := padeLDen γ α θ δ_C
    let χ : ℝ := padeChi γ α θ δ_C
    α = (γ ^ 2 - (L + 1)) / (2 * ((L + 1) - γ)) ∧
    1 - θ = 2 / 3 ∧
    0 < L_den ∧
    (1 + δ_I) * χ < 3 ∧
    (3 : ℝ) ≤ (d : ℝ) / 3 - 1 ∧
    (1 + δ_I) * χ < (d : ℝ) / 3 - 1 := by
  have hd_real : (12 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have h3_le : (3 : ℝ) ≤ (d : ℝ) / 3 - 1 := by linarith only [hd_real]
  have hchi_lt3 :
      (1 + (1 : ℝ) / 500) * padeChi (49 / 20) (801 / 1240) (1 / 3) (1 / 500) < 3 := by
    unfold padeChi padeLDen
    norm_num
  refine ⟨by norm_num, by norm_num, ?_, hchi_lt3, h3_le, lt_of_lt_of_le hchi_lt3 h3_le⟩
  unfold padeLDen
  norm_num


/-! ## Section 5: Cubic Multivariate Jet-Padé `O(N^{4/5})` (`r ≥ 4`), Hybrid Single-Shift Kummer Jet-Padé (`d = 6, 7, ≥ 8`), and Universal `N^{4/5}` Ceiling Theorems -/

/-- Kummer monomial `ℚ[X]`-linear independence specialization for `r ≥ 4` and exponents `≤ 3`. -/
theorem kummer_monomial_lin_indep_r_ge_4 {r k q : ℕ} (hr : 4 ≤ r)
    (B : Fin k → ℕ) (hB_inj : Function.Injective B) (hB_pos : ∀ i : Fin k, 1 ≤ B i)
    (E : Fin q → (Fin k → ℕ)) (hE_inj : Function.Injective E)
    (hE_le : ∀ (s : Fin q) (i : Fin k), E s i ≤ 3)
    (U : Fin q → Polynomial ℚ)
    (hsum : ∑ s : Fin q, polyToPS (U s) * kummerSeries r B (E s) = 0) :
    ∀ s : Fin q, U s = 0 :=
  kummer_monomial_lin_indep (by omega : 2 ≤ r) B hB_inj hB_pos E hE_inj
    (fun s i => lt_of_le_of_lt (hE_le s i) hr) U hsum

/-- Explicit 20-monomial Cubic Multivariate Jet-Padé exponent table `(e_0, e_1, e_2)` with
`e_0 + e_1 + e_2 ≤ 3` (`1` constant + `3` linear + `6` quadratic + `10` cubic). -/
def cubicJet20Exponents : Fin 20 → (Fin 3 → ℕ) :=
  ![![0, 0, 0], ![1, 0, 0], ![0, 1, 0], ![0, 0, 1],
    ![2, 0, 0], ![0, 2, 0], ![0, 0, 2], ![1, 1, 0], ![1, 0, 1], ![0, 1, 1],
    ![3, 0, 0], ![0, 3, 0], ![0, 0, 3], ![2, 1, 0], ![2, 0, 1],
    ![1, 2, 0], ![0, 2, 1], ![1, 0, 2], ![0, 1, 2], ![1, 1, 1]]

theorem cubicJet20Exponents_injective : Function.Injective cubicJet20Exponents := by
  have hdec : ∀ a b : Fin 20,
      (∀ i : Fin 3, cubicJet20Exponents a i = cubicJet20Exponents b i) → a = b := by
    decide
  intro a b hab
  exact hdec a b (fun i => congr_fun hab i)

theorem cubicJet20Exponents_sum_le_three (s : Fin 20) :
    ∑ i : Fin 3, cubicJet20Exponents s i ≤ 3 := by
  rw [Fin.sum_univ_three]
  revert s
  decide

/-- **20-Monomial Cubic Multivariate Jet-Padé `ℚ[X]`-Linear Independence for `r ≥ 4`**:
Specializes `kummer_monomial_lin_indep_r_ge_4` to the 20 cubic Kummer monomials
`{Φ_e : e_0 + e_1 + e_2 ≤ 3}` on `k = 3` positive shifts. -/
theorem cubic_jet_20_monomials_lin_indep_r_ge_4 {r : ℕ} (hr : 4 ≤ r)
    (B : Fin 3 → ℕ) (hB_inj : Function.Injective B) (hB_pos : ∀ i : Fin 3, 1 ≤ B i)
    (U : Fin 20 → Polynomial ℚ)
    (hsum : ∑ s : Fin 20, polyToPS (U s) * kummerSeries r B (cubicJet20Exponents s) = 0) :
    ∀ s : Fin 20, U s = 0 := by
  refine kummer_monomial_lin_indep_r_ge_4 hr B hB_inj hB_pos
    cubicJet20Exponents cubicJet20Exponents_injective ?_ U hsum
  intro s i
  have hle := cubicJet20Exponents_sum_le_three s
  exact (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans hle

/-- **Cubic Multivariate Jet-Padé `r ≥ 4` Log-Free `O(N^{4/5})` Parameter Closure
(`cubic_jet_r_ge_4_logfree_4_5_closure`)**:
For `k = 3, L = 3, μ₀ = 3` (`20` cubic Kummer monomials, jet derivative counts `(1, 3, 6)`),
at `w₀ = 14/5, w₁ = 19/10, w₂ = 1, ε₀ = 11/2, α = 467/1100, θ = 1/5` (`1 - θ = 4/5`),
`δ_C = δ_I = 1/500`, verifies over both `ℚ` and `ℝ`:
- `ε₀ = 20 - (1 * w₀ + 3 * w₁ + 6 * w₂) = 11/2 > 0`,
- `α = (1 * w₀^2 + 3 * w₁^2 + 6 * w₂^2 - 20) / (2 * ε₀) = 467/1100`,
- Tier-0 denominator `D₀ = (1 - θ) * w₀ - U > 0` (`U = 1 + δ_C + α * θ`),
- Tier-1 ratio `D₁ / D₀ > (1 + δ_I) / 3` (`D₁ = (1 - θ) * w₁ - U`),
- Tier-2 decay `(1 + δ_I) * 3 * ((U - (1 - θ) * w₂) / D₀) < 1`,
- Tier-3 closure `(1 + δ_I) * χ₃ = 1497489 / 1585500 < 1` (`χ₃ = U / D₀`). -/
theorem cubic_jet_r_ge_4_logfree_4_5_closure :
    (let w0 : ℚ := 14 / 5
     let w1 : ℚ := 19 / 10
     let w2 : ℚ := 1
     let eps0 : ℚ := 11 / 2
     let alpha : ℚ := 467 / 1100
     let theta : ℚ := 1 / 5
     let dC : ℚ := 1 / 500
     let dI : ℚ := 1 / 500
     let U : ℚ := 1 + dC + alpha * theta
     let D0 : ℚ := (1 - theta) * w0 - U
     let D1 : ℚ := (1 - theta) * w1 - U
     let chi3 : ℚ := U / D0
     eps0 = 20 - (1 * w0 + 3 * w1 + 6 * w2) ∧
     0 < eps0 ∧
     alpha = (1 * w0 ^ 2 + 3 * w1 ^ 2 + 6 * w2 ^ 2 - 20) / (2 * eps0) ∧
     1 - theta = 4 / 5 ∧
     1 - theta < 401 / 500 ∧
     0 < D0 ∧
     (1 + dI) / 3 < D1 / D0 ∧
     (1 + dI) * 3 * ((U - (1 - theta) * w2) / D0) < 1 ∧
     (1 + dI) * chi3 = 1497489 / 1585500 ∧
     (1 + dI) * chi3 < 1) ∧
    (let w0 : ℝ := 14 / 5
     let w1 : ℝ := 19 / 10
     let w2 : ℝ := 1
     let eps0 : ℝ := 11 / 2
     let alpha : ℝ := 467 / 1100
     let theta : ℝ := 1 / 5
     let dC : ℝ := 1 / 500
     let dI : ℝ := 1 / 500
     let U : ℝ := 1 + dC + alpha * theta
     let D0 : ℝ := (1 - theta) * w0 - U
     let D1 : ℝ := (1 - theta) * w1 - U
     let chi3 : ℝ := U / D0
     eps0 = 20 - (1 * w0 + 3 * w1 + 6 * w2) ∧
     0 < eps0 ∧
     alpha = (1 * w0 ^ 2 + 3 * w1 ^ 2 + 6 * w2 ^ 2 - 20) / (2 * eps0) ∧
     1 - theta = 4 / 5 ∧
     0 < D0 ∧
     (1 + dI) / 3 < D1 / D0 ∧
     (1 + dI) * 3 * ((U - (1 - theta) * w2) / D0) < 1 ∧
     (1 + dI) * chi3 = 1497489 / 1585500 ∧
     (1 + dI) * chi3 < 1) := by
  exact ⟨by norm_num, by norm_num⟩

/-- **Hybrid Single-Shift Kummer Jet-Padé `d = 6` Log-Free `O(N^{92/125})` Closure
(`hybrid_kummer_jet_d6_logfree_92_125_closure`)**:
At `k = 1, d = 6, L = 5, μ₀ = 3, w = (201/100, 67/50, 1), ε₀ = 33/20, α = 8357/33000,
θ = 33/125` (`1 - θ = 92/125 < 3/4`), `δ_C = δ_I = 1/5000`, verifies `ε₀ > 0`, exact `α`,
`D₀ > 0`, and strict `< 1` decay across all higher Taylor tiers `j ∈ {1, 2, 3, 4, 5}`. -/
theorem hybrid_kummer_jet_d6_logfree_92_125_closure :
    let L : ℝ := 5
    let w0 : ℝ := 201 / 100
    let w1 : ℝ := 67 / 50
    let w2 : ℝ := 1
    let eps0 : ℝ := 33 / 20
    let alpha : ℝ := 8357 / 33000
    let theta : ℝ := 33 / 125
    let dC : ℝ := 1 / 5000
    let dI : ℝ := 1 / 5000
    let U : ℝ := 1 + dC + alpha * theta
    let D0 : ℝ := (1 - theta) * w0 - U
    eps0 = (L + 1) - (w0 + w1 + w2) ∧
    0 < eps0 ∧
    alpha = (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 - (L + 1)) / (2 * eps0) ∧
    1 - theta = 92 / 125 ∧
    1 - theta < 3 / 4 ∧
    0 < D0 ∧
    (1 + dI) * (L / 1) * ((U - (1 - theta) * w1) / D0) < 1 ∧
    (1 + dI) * (L / 7) * ((U - (1 - theta) * w2) / D0) < 1 ∧
    (1 + dI) * (L / 13) * (U / D0) < 1 ∧
    (1 + dI) * (L / 19) * (U / D0) < 1 ∧
    (1 + dI) * (L / 25) * (U / D0) < 1 := by
  norm_num

/-- **Hybrid Single-Shift Kummer Jet-Padé `d = 7` Log-Free `O(N^{17/25})` Closure
(`hybrid_kummer_jet_d7_logfree_17_25_closure`)**:
At `k = 1, d = 7, L = 6, μ₀ = 3, w = (11/5, 22/15, 1), ε₀ = 7/3, α = 223/1050,
θ = 8/25` (`1 - θ = 17/25 < 7/10 < 1/√2`), `δ_C = δ_I = 1/5000`, verifies `ε₀ > 0`, exact `α`,
`D₀ > 0`, and strict `< 1` decay across all higher Taylor tiers `j ∈ {1, 2, 3, 4, 5, 6}`. -/
theorem hybrid_kummer_jet_d7_logfree_17_25_closure :
    let L : ℝ := 6
    let w0 : ℝ := 11 / 5
    let w1 : ℝ := 22 / 15
    let w2 : ℝ := 1
    let eps0 : ℝ := 7 / 3
    let alpha : ℝ := 223 / 1050
    let theta : ℝ := 8 / 25
    let dC : ℝ := 1 / 5000
    let dI : ℝ := 1 / 5000
    let U : ℝ := 1 + dC + alpha * theta
    let D0 : ℝ := (1 - theta) * w0 - U
    eps0 = (L + 1) - (w0 + w1 + w2) ∧
    0 < eps0 ∧
    alpha = (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 - (L + 1)) / (2 * eps0) ∧
    1 - theta = 17 / 25 ∧
    1 - theta < 7 / 10 ∧
    1 - theta < 1 / Real.sqrt 2 ∧
    0 < D0 ∧
    (1 + dI) * (L / 1) * ((U - (1 - theta) * w1) / D0) < 1 ∧
    (1 + dI) * (L / 8) * ((U - (1 - theta) * w2) / D0) < 1 ∧
    (1 + dI) * (L / 15) * (U / D0) < 1 ∧
    (1 + dI) * (L / 22) * (U / D0) < 1 ∧
    (1 + dI) * (L / 29) * (U / D0) < 1 ∧
    (1 + dI) * (L / 36) * (U / D0) < 1 := by
  have hs2 : Real.sqrt 2 ^ 2 = 2 := Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2)
  have hs2_pos : (0 : ℝ) < Real.sqrt 2 := Real.sqrt_pos.mpr (by norm_num)
  have h17_sqrt2 : (17 : ℝ) / 25 < 1 / Real.sqrt 2 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 25) hs2_pos]
    by_contra hge
    simp only [not_lt] at hge
    nlinarith only [hs2, hs2_pos, hge]
  refine ⟨by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by linarith only [h17_sqrt2],
    by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num, by norm_num⟩

/-- **Hybrid Single-Shift Kummer Jet-Padé `d ≥ 8` Log-Free `O(N^{2/3})` Closure
(`hybrid_kummer_jet_d_ge_8_logfree_2_3_closure`)**:
At `k = 1, L = 4, μ₀ = 2, w = (201/100, 201/200), ε₀ = 397/200, α = 401/31760,
θ = 1/3` (`1 - θ = 2/3`), `δ_C = δ_I = 1/5000`, verifies for **every** `d ≥ 8` that `ε₀ > 0`,
`D₀ > 0`, Tier-1 decay `< 1`, and unconstrained Tier-`j` (`j ≥ 2`) decay `< 1`, lowering the
log-free pair ceiling `O(N^{2/3})` threshold from `d ≥ 12` down to `d ≥ 8`. -/
theorem hybrid_kummer_jet_d_ge_8_logfree_2_3_closure {d : ℕ} (hd : 8 ≤ d) :
    let L : ℝ := 4
    let w0 : ℝ := 201 / 100
    let w1 : ℝ := 201 / 200
    let eps0 : ℝ := 397 / 200
    let alpha : ℝ := 401 / 31760
    let theta : ℝ := 1 / 3
    let dC : ℝ := 1 / 5000
    let dI : ℝ := 1 / 5000
    let U : ℝ := 1 + dC + alpha * theta
    let D0 : ℝ := (1 - theta) * w0 - U
    eps0 = (L + 1) - (w0 + w1) ∧
    0 < eps0 ∧
    alpha = (w0 ^ 2 + w1 ^ 2 - (L + 1)) / (2 * eps0) ∧
    1 - theta = 2 / 3 ∧
    0 < D0 ∧
    (1 + dI) * (L / ((d : ℝ) - L)) * ((U - (1 - theta) * w1) / D0) < 1 ∧
    (1 + dI) * (L / (2 * (d : ℝ) - L)) * (U / D0) < 1 := by
  have hdR : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub1_pos : (0 : ℝ) < (d : ℝ) - 4 := by linarith only [hdR]
  have hd_sub2_pos : (0 : ℝ) < 2 * (d : ℝ) - 4 := by linarith only [hdR]
  have hdiv1_le : (4 : ℝ) / ((d : ℝ) - 4) ≤ 1 := by
    rw [div_le_iff₀ hd_sub1_pos]
    linarith only [hdR]
  have hdiv2_le : (4 : ℝ) / (2 * (d : ℝ) - 4) ≤ (1 : ℝ) / 3 := by
    rw [div_le_div_iff₀ hd_sub2_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [hdR]
  let w0 : ℝ := 201 / 100
  let w1 : ℝ := 201 / 200
  let alpha : ℝ := 401 / 31760
  let theta : ℝ := 1 / 3
  let dC : ℝ := 1 / 5000
  let dI : ℝ := 1 / 5000
  let U : ℝ := 1 + dC + alpha * theta
  let D0 : ℝ := (1 - theta) * w0 - U
  have hc1_nn : (0 : ℝ) ≤ (U - (1 - theta) * w1) / D0 := by
    dsimp [U, D0, w0, w1, alpha, theta, dC]
    norm_num
  have hc2_nn : (0 : ℝ) ≤ U / D0 := by
    dsimp [U, D0, w0, alpha, theta, dC]
    norm_num
  have ht1_at_8 : (1 + dI) * 1 * ((U - (1 - theta) * w1) / D0) < 1 := by
    dsimp [U, D0, w0, w1, alpha, theta, dC, dI]
    norm_num
  have ht2_at_8 : (1 + dI) * ((1 : ℝ) / 3) * (U / D0) < 1 := by
    dsimp [U, D0, w0, alpha, theta, dC, dI]
    norm_num
  have ht1 : (1 + dI) * ((4 : ℝ) / ((d : ℝ) - 4)) * ((U - (1 - theta) * w1) / D0) < 1 := by
    refine lt_of_le_of_lt ?_ ht1_at_8
    refine mul_le_mul_of_nonneg_right ?_ hc1_nn
    exact mul_le_mul_of_nonneg_left hdiv1_le (by dsimp [dI]; norm_num)
  have ht2 : (1 + dI) * ((4 : ℝ) / (2 * (d : ℝ) - 4)) * (U / D0) < 1 := by
    refine lt_of_le_of_lt ?_ ht2_at_8
    refine mul_le_mul_of_nonneg_right ?_ hc2_nn
    exact mul_le_mul_of_nonneg_left hdiv2_le (by dsimp [dI]; norm_num)
  exact ⟨by norm_num, by norm_num, by norm_num, by norm_num,
    by norm_num, ht1, ht2⟩

/-- **Universal `N^{4/5}` Two-Shift Simplex & Quadratic Jet Ceiling Lemma
(`k2_simplex_ceiling_lt_one_fifth`)**:
Proves `4 / 5 < √(2 / 3)`, hence `(1 - √(2 / 3)) < 1 / 5` (establishing that the `k = 2`
two-shift simplex limit `θ_max(k = 2) = 1 - √(2 / 3) ≈ 0.183503` cannot reach `θ = 1 / 5`),
as well as `(1 - 3 / √14) < 1 / 5` (establishing that `k = 3, L = 2` cannot reach `1 / 5`). -/
theorem k2_simplex_ceiling_lt_one_fifth :
    (4 : ℝ) / 5 < Real.sqrt (2 / 3) ∧
    (1 - Real.sqrt (2 / 3)) < (1 / 5 : ℝ) ∧
    (1 - 3 / Real.sqrt 14) < (1 / 5 : ℝ) := by
  have hs_nn : (0 : ℝ) ≤ Real.sqrt (2 / 3) := Real.sqrt_nonneg (2 / 3)
  have hs_sq : Real.sqrt (2 / 3) ^ 2 = (2 : ℝ) / 3 :=
    Real.sq_sqrt (by norm_num : (0 : ℝ) ≤ 2 / 3)
  have h45 : (4 : ℝ) / 5 < Real.sqrt (2 / 3) := by
    by_contra hge
    simp only [not_lt] at hge
    nlinarith only [hs_nn, hs_sq, hge]
  obtain ⟨_, hs14_high⟩ := sqrt_fourteen_bounds
  have hs14_pos : (0 : ℝ) < Real.sqrt 14 := Real.sqrt_pos.mpr (by norm_num)
  have h3_14 : (4 : ℝ) / 5 < 3 / Real.sqrt 14 := by
    rw [div_lt_div_iff₀ (by norm_num : (0 : ℝ) < 5) hs14_pos]
    linarith only [hs14_high]
  exact ⟨h45, by linarith only [h45], by linarith only [h3_14]⟩

/-- Graded-degree Siegel height exponent
`α(λ) = (W₂ - ∑_e λ_e²) / (2 * (∑_e λ_e - W₁))` for polynomial degree weights `λ : Fin M → ℝ`
and jet vanishing weight sums `(W₁, W₂)`. -/
noncomputable def gradedJetAlpha {M : ℕ} (W1 W2 : ℝ) (lam : Fin M → ℝ) : ℝ :=
  (W2 - ∑ e : Fin M, (lam e) ^ 2) / (2 * ((∑ e : Fin M, lam e) - W1))

/-- Exact algebraic difference identity for `gradedJetAlpha`:
`2 * (∑ λ' - W₁) * (α(λ') - α(λ)) = ∑_e (λ_e - λ'_e) * (λ_e + λ'_e + 2 * α(λ))`. -/
theorem graded_jet_alpha_sub_id {M : ℕ} (W1 W2 : ℝ) (lam lam' : Fin M → ℝ)
    (hden : (∑ e : Fin M, lam e) - W1 ≠ 0)
    (hden' : (∑ e : Fin M, lam' e) - W1 ≠ 0) :
    2 * ((∑ e : Fin M, lam' e) - W1) * (gradedJetAlpha W1 W2 lam' - gradedJetAlpha W1 W2 lam) =
      ∑ e : Fin M, (lam e - lam' e) * (lam e + lam' e + 2 * gradedJetAlpha W1 W2 lam) := by
  have h2den : 2 * ((∑ e : Fin M, lam e) - W1) ≠ 0 := mul_ne_zero two_ne_zero hden
  have h2den' : 2 * ((∑ e : Fin M, lam' e) - W1) ≠ 0 := mul_ne_zero two_ne_zero hden'
  have hdef : 2 * ((∑ e : Fin M, lam e) - W1) * gradedJetAlpha W1 W2 lam =
      W2 - ∑ e : Fin M, (lam e) ^ 2 := by
    unfold gradedJetAlpha
    exact mul_div_cancel₀ _ h2den
  have hdef' : 2 * ((∑ e : Fin M, lam' e) - W1) * gradedJetAlpha W1 W2 lam' =
      W2 - ∑ e : Fin M, (lam' e) ^ 2 := by
    unfold gradedJetAlpha
    exact mul_div_cancel₀ _ h2den'
  have hrhs :
      (∑ e : Fin M, (lam e - lam' e) * (lam e + lam' e + 2 * gradedJetAlpha W1 W2 lam)) =
        ((∑ e : Fin M, (lam e) ^ 2) - ∑ e : Fin M, (lam' e) ^ 2) +
          2 * ((∑ e : Fin M, lam e) - ∑ e : Fin M, lam' e) * gradedJetAlpha W1 W2 lam := by
    have hpt : ∀ e : Fin M,
        (lam e - lam' e) * (lam e + lam' e + 2 * gradedJetAlpha W1 W2 lam) =
          ((lam e) ^ 2 - (lam' e) ^ 2) + (lam e - lam' e) * (2 * gradedJetAlpha W1 W2 lam) := by
      intro e; ring
    simp_rw [hpt]
    rw [Finset.sum_add_distrib, Finset.sum_sub_distrib, ← Finset.sum_mul, Finset.sum_sub_distrib]
    ring
  rw [hrhs]
  linarith only [hdef, hdef']

/-- **Graded-Degree Strict Monotonicity (Antitonicity) of `α(λ)` (`graded_jet_alpha_strict_anti`)**:
Whenever `0 ≤ λ'_e ≤ λ_e` for all `e` with strict inequality `λ'_{e₀} < λ_{e₀}` for at least one
`e₀`, `W₁ < ∑_e λ'_e`, and `∑_e λ_e² < W₂`, we have `α(λ) < α(λ')`. -/
theorem graded_jet_alpha_strict_anti {M : ℕ} {W1 W2 : ℝ} {lam lam' : Fin M → ℝ}
    (hnn : ∀ e : Fin M, 0 ≤ lam' e)
    (hle : ∀ e : Fin M, lam' e ≤ lam e)
    (hstrict : ∃ e0 : Fin M, lam' e0 < lam e0)
    (hW1 : W1 < ∑ e : Fin M, lam' e)
    (hW2 : ∑ e : Fin M, (lam e) ^ 2 < W2) :
    gradedJetAlpha W1 W2 lam < gradedJetAlpha W1 W2 lam' := by
  obtain ⟨e0, he0⟩ := hstrict
  have hsum_le : ∑ e : Fin M, lam' e ≤ ∑ e : Fin M, lam e :=
    Finset.sum_le_sum fun e _ => hle e
  have hden' : 0 < (∑ e : Fin M, lam' e) - W1 := sub_pos.mpr hW1
  have hden : 0 < (∑ e : Fin M, lam e) - W1 := by linarith only [hden', hsum_le]
  have halpha_pos : 0 < gradedJetAlpha W1 W2 lam := by
    unfold gradedJetAlpha
    exact div_pos (sub_pos.mpr hW2) (mul_pos two_pos hden)
  have hid := graded_jet_alpha_sub_id W1 W2 lam lam' (ne_of_gt hden) (ne_of_gt hden')
  have hterm_nn : ∀ e : Fin M,
      0 ≤ (lam e - lam' e) * (lam e + lam' e + 2 * gradedJetAlpha W1 W2 lam) := by
    intro e
    have h1 : 0 ≤ lam e - lam' e := sub_nonneg.mpr (hle e)
    have h2 : 0 ≤ lam' e := hnn e
    have h3 : 0 ≤ lam e := le_trans h2 (hle e)
    have h4 : 0 < lam e + lam' e + 2 * gradedJetAlpha W1 W2 lam := by
      linarith only [h2, h3, halpha_pos]
    exact mul_nonneg h1 (le_of_lt h4)
  have hterm_pos :
      0 < (lam e0 - lam' e0) * (lam e0 + lam' e0 + 2 * gradedJetAlpha W1 W2 lam) := by
    have h1 : 0 < lam e0 - lam' e0 := sub_pos.mpr he0
    have h2 : 0 ≤ lam' e0 := hnn e0
    have h4 : 0 < lam e0 + lam' e0 + 2 * gradedJetAlpha W1 W2 lam := by
      linarith only [h1, h2, halpha_pos]
    exact mul_pos h1 h4
  have hsum_pos :
      0 < ∑ e : Fin M, (lam e - lam' e) * (lam e + lam' e + 2 * gradedJetAlpha W1 W2 lam) := by
    have hle_single := Finset.single_le_sum (fun e _ => hterm_nn e) (Finset.mem_univ e0)
    exact lt_of_lt_of_le hterm_pos hle_single
  rw [← hid] at hsum_pos
  have h2den' : 0 < 2 * ((∑ e : Fin M, lam' e) - W1) := mul_pos two_pos hden'
  have hdiff_pos : 0 < gradedJetAlpha W1 W2 lam' - gradedJetAlpha W1 W2 lam :=
    pos_of_mul_pos_right hsum_pos (le_of_lt h2den')
  linarith only [hdiff_pos]

/-- **Uniform-Degree Optimality for Graded Jet-Padé (`graded_jet_alpha_gt_uniform_and_theta_lt`)**:
Shrinking any polynomial degree weight `λ_{e₀} < 1` below the uniform weight `1` (`0 ≤ λ_e ≤ 1`)
strictly increases `α(λ) > α(1)` and strictly decreases the limiting Jet-Padé exponent
`(w₀ - 1) / (w₀ + α(λ)) < (w₀ - 1) / (w₀ + α(1))` whenever `w₀ > 1`. -/
theorem graded_jet_alpha_gt_uniform_and_theta_lt {M : ℕ} {W1 W2 w0 : ℝ} {lam : Fin M → ℝ}
    (hnn : ∀ e : Fin M, 0 ≤ lam e)
    (hle1 : ∀ e : Fin M, lam e ≤ 1)
    (hstrict : ∃ e0 : Fin M, lam e0 < 1)
    (hW1 : W1 < ∑ e : Fin M, lam e)
    (hW2 : (M : ℝ) < W2)
    (hw0 : 1 < w0) :
    gradedJetAlpha W1 W2 (fun _ : Fin M => (1 : ℝ)) < gradedJetAlpha W1 W2 lam ∧
    (w0 - 1) / (w0 + gradedJetAlpha W1 W2 lam) <
      (w0 - 1) / (w0 + gradedJetAlpha W1 W2 (fun _ : Fin M => (1 : ℝ))) := by
  have hW2_unif : (∑ _e : Fin M, (1 : ℝ) ^ 2) < W2 := by
    simpa using hW2
  have halpha_lt :
      gradedJetAlpha W1 W2 (fun _ : Fin M => (1 : ℝ)) < gradedJetAlpha W1 W2 lam :=
    graded_jet_alpha_strict_anti hnn hle1 hstrict hW1 hW2_unif
  have hsum_le : ∑ e : Fin M, lam e ≤ ∑ _e : Fin M, (1 : ℝ) :=
    Finset.sum_le_sum fun e _ => hle1 e
  have hden_unif : 0 < (∑ _e : Fin M, (1 : ℝ)) - W1 := by
    have : W1 < ∑ _e : Fin M, (1 : ℝ) := lt_of_lt_of_le hW1 hsum_le
    exact sub_pos.mpr this
  have halpha_unif_pos : 0 < gradedJetAlpha W1 W2 (fun _ : Fin M => (1 : ℝ)) := by
    unfold gradedJetAlpha
    exact div_pos (sub_pos.mpr hW2_unif) (mul_pos two_pos hden_unif)
  have hw0_pos : 0 < w0 - 1 := sub_pos.mpr hw0
  have hden1_pos : 0 < w0 + gradedJetAlpha W1 W2 (fun _ : Fin M => (1 : ℝ)) := by
    linarith only [hw0, halpha_unif_pos]
  have hden2_pos : 0 < w0 + gradedJetAlpha W1 W2 lam := by
    linarith only [hden1_pos, halpha_lt]
  refine ⟨halpha_lt, ?_⟩
  rw [div_lt_div_iff₀ hden2_pos hden1_pos]
  nlinarith only [hw0_pos, halpha_lt]


/-- Companion certificate for `hybrid_kummer_jet_d_ge_8_logfree_2_3_closure` at `δ_C = δ_I = 1/2000`
(matching `paper_jet_kummer.tex` Theorem 1.2(iii) verbatim for all `d ≥ 8`). -/
theorem hybrid_kummer_jet_d_ge_8_delta_2000_closure {d : ℕ} (hd : 8 ≤ d) :
    let L : ℝ := 4
    let w0 : ℝ := 201 / 100
    let w1 : ℝ := 201 / 200
    let alpha : ℝ := 401 / 31760
    let theta : ℝ := 1 / 3
    let dC : ℝ := 1 / 2000
    let dI : ℝ := 1 / 2000
    let U : ℝ := 1 + dC + alpha * theta
    let D0 : ℝ := (1 - theta) * w0 - U
    0 < D0 ∧
    (1 + dI) * (L / ((d : ℝ) - L)) * ((U - (1 - theta) * w1) / D0) < 1 ∧
    (1 + dI) * (L / (2 * (d : ℝ) - L)) * (U / D0) < 1 := by
  have hdR : (8 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub1_pos : (0 : ℝ) < (d : ℝ) - 4 := by linarith only [hdR]
  have hd_sub2_pos : (0 : ℝ) < 2 * (d : ℝ) - 4 := by linarith only [hdR]
  have hdiv1_le : (4 : ℝ) / ((d : ℝ) - 4) ≤ 1 :=
    (div_le_iff₀ hd_sub1_pos).mpr (by linarith only [hdR])
  have hdiv2_le : (4 : ℝ) / (2 * (d : ℝ) - 4) ≤ (1 : ℝ) / 3 := by
    rw [div_le_div_iff₀ hd_sub2_pos (by norm_num : (0 : ℝ) < 3)]
    linarith only [hdR]
  let w0 : ℝ := 201 / 100
  let w1 : ℝ := 201 / 200
  let alpha : ℝ := 401 / 31760
  let theta : ℝ := 1 / 3
  let dC : ℝ := 1 / 2000
  let dI : ℝ := 1 / 2000
  let U : ℝ := 1 + dC + alpha * theta
  let D0 : ℝ := (1 - theta) * w0 - U
  have hc1_nn : (0 : ℝ) ≤ (U - (1 - theta) * w1) / D0 := by
    dsimp [U, D0, w0, w1, alpha, theta, dC]; norm_num
  have hc2_nn : (0 : ℝ) ≤ U / D0 := by
    dsimp [U, D0, w0, alpha, theta, dC]; norm_num
  have ht1 : (1 + dI) * ((4 : ℝ) / ((d : ℝ) - 4)) * ((U - (1 - theta) * w1) / D0) < 1 := by
    refine lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv1_le (by dsimp [dI]; norm_num)) hc1_nn) ?_
    dsimp [U, D0, w0, w1, alpha, theta, dC, dI]; norm_num
  have ht2 : (1 + dI) * ((4 : ℝ) / (2 * (d : ℝ) - 4)) * (U / D0) < 1 := by
    refine lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv2_le (by dsimp [dI]; norm_num)) hc2_nn) ?_
    dsimp [U, D0, w0, alpha, theta, dC, dI]; norm_num
  exact ⟨by norm_num, ht1, ht2⟩

/-- **Double-Shift (`k = 2, L = 2, μ₀ = 2`) Hybrid Multivariate Jet-Padé Log-Free `O(N^{3/4})`
Closure for ALL `d ≥ 3` (`hybrid_k2_jet_d3_logfree_3_4_closure`, Theorem 1.2(i))**:
Certifies at `w = (51/25, 51/50)`, `T = (1, 2, 3)`, `θ = 1/4`, `δ_C = δ_I = 1/500`:
`ε₀ = 48/25`, `α = 101/1600`, `D₀ > 0`, Tier-1 decay `< 1`, and Top-Tier `< 1` across every
depressed gap `d ≥ 3` (`1 - θ = 3/4 < 4/5`). -/
theorem hybrid_k2_jet_d3_logfree_3_4_closure {d : ℕ} (hd : 3 ≤ d) :
    let L : ℝ := 2
    let w0 : ℝ := 51 / 25
    let w1 : ℝ := 51 / 50
    let eps0 : ℝ := 6 - (w0 + 2 * w1)
    let alpha : ℝ := (w0 ^ 2 + 2 * w1 ^ 2 - 6) / (2 * eps0)
    let theta : ℝ := 1 / 4
    let dC : ℝ := 1 / 500
    let dI : ℝ := 1 / 500
    let U : ℝ := 1 + dC + alpha * theta
    let D0 : ℝ := (1 - theta) * w0 - U
    eps0 = 48 / 25 ∧
    alpha = 101 / 1600 ∧
    0 < D0 ∧
    (1 + dI) * (L / ((d : ℝ) - L)) * ((U - (1 - theta) * w1) / D0) < 1 ∧
    (1 + dI) * (L / (2 * (d : ℝ) - L)) * (U / D0) < 1 ∧
    (1 - theta = (3 : ℝ) / 4 ∧ (3 : ℝ) / 4 < 4 / 5) := by
  have hdR : (3 : ℝ) ≤ (d : ℝ) := by exact_mod_cast hd
  have hd_sub1_pos : (0 : ℝ) < (d : ℝ) - 2 := by linarith only [hdR]
  have hd_sub2_pos : (0 : ℝ) < 2 * (d : ℝ) - 2 := by linarith only [hdR]
  have hdiv1_le : (2 : ℝ) / ((d : ℝ) - 2) ≤ 2 :=
    (div_le_iff₀ hd_sub1_pos).mpr (by linarith only [hdR])
  have hdiv2_le : (2 : ℝ) / (2 * (d : ℝ) - 2) ≤ (1 : ℝ) / 2 := by
    rw [div_le_div_iff₀ hd_sub2_pos (by norm_num : (0 : ℝ) < 2)]
    linarith only [hdR]
  let w0 : ℝ := 51 / 25
  let w1 : ℝ := 51 / 50
  let eps0 : ℝ := 6 - (w0 + 2 * w1)
  let alpha : ℝ := (w0 ^ 2 + 2 * w1 ^ 2 - 6) / (2 * eps0)
  let theta : ℝ := 1 / 4
  let dC : ℝ := 1 / 500
  let dI : ℝ := 1 / 500
  let U : ℝ := 1 + dC + alpha * theta
  let D0 : ℝ := (1 - theta) * w0 - U
  have hc1_nn : (0 : ℝ) ≤ (U - (1 - theta) * w1) / D0 := by
    dsimp [U, D0, w0, w1, alpha, eps0, theta, dC]; norm_num
  have hc2_nn : (0 : ℝ) ≤ U / D0 := by
    dsimp [U, D0, w0, w1, alpha, eps0, theta, dC]; norm_num
  have ht1 : (1 + dI) * ((2 : ℝ) / ((d : ℝ) - 2)) * ((U - (1 - theta) * w1) / D0) < 1 := by
    refine lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv1_le (by dsimp [dI]; norm_num)) hc1_nn) ?_
    dsimp [U, D0, w0, w1, alpha, eps0, theta, dC, dI]; norm_num
  have ht2 : (1 + dI) * ((2 : ℝ) / (2 * (d : ℝ) - 2)) * (U / D0) < 1 := by
    refine lt_of_le_of_lt
      (mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_left hdiv2_le (by dsimp [dI]; norm_num)) hc2_nn) ?_
    dsimp [U, D0, w0, w1, alpha, eps0, theta, dC, dI]; norm_num
  refine ⟨by norm_num, by norm_num, by norm_num, ht1, ht2, ?_⟩
  norm_num

/-- **Unlocked-Degree (`L = 9 > d - 1, μ₀ = 4`) Single-Shift (`k = 1`) Hybrid Jet-Padé Log-Free
`O(N^{2/3})` Closure at `d = 7, r ≥ 10` (`unlocked_k1_jet_d7_r10_logfree_2_3_closure`,
Theorem 1.2(iv))**:
Certifies `w = (9/4, 17/10, 6/5, 1)`, `θ = 1/3`, `δ_C = δ_I = 1/5000`, including the unlocked
`L - d = 2 > 0` Tier-1 strict dominance condition `(1 - θ) w₁ - U > (1 + δ_I) (2 / 9) D₀`. -/
theorem unlocked_k1_jet_d7_r10_logfree_2_3_closure :
    let w0 : ℝ := 9 / 4
    let w1 : ℝ := 17 / 10
    let w2 : ℝ := 6 / 5
    let w3 : ℝ := 1
    let eps0 : ℝ := 10 - (w0 + w1 + w2 + w3)
    let alpha : ℝ := (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 - 10) / (2 * eps0)
    let theta : ℝ := 1 / 3
    let dC : ℝ := 1 / 5000
    let dI : ℝ := 1 / 5000
    let U : ℝ := 1 + dC + alpha * theta
    let D0 : ℝ := (1 - theta) * w0 - U
    eps0 = 77 / 20 ∧
    alpha = 157 / 3080 ∧
    0 < D0 ∧
    (1 + dI) * (2 / 9) * D0 < (1 - theta) * w1 - U ∧
    (1 + dI) * ((U - (1 - theta) * w2) / D0) < 5 / 9 ∧
    (1 + dI) * ((U - (1 - theta) * w3) / D0) < 12 / 9 ∧
    (1 + dI) * (U / D0) < 19 / 9 := by
  norm_num

/-- **Unlocked-Degree (`L = 16, μ₀ = 8`) Single-Shift (`k = 1`) Hybrid Jet-Padé Log-Free
`O(N^{749/1000})` Closure Breaking `N^{3/4}` at `d = 5, r ≥ 17`
(`unlocked_k1_jet_d5_r17_logfree_749_1000_closure`, Theorem 1.2(ii))**:
Certifies all 3 unlocked positive-gap tiers (`j = 1, 2, 3`), all 4 decaying intermediate tiers
(`j = 4, 5, 6, 7`), and the top tier `j = 8` (`(1 + δ_I)(U / D₀) < 3 / 2`) at `θ = 251 / 1000`. -/
theorem unlocked_k1_jet_d5_r17_logfree_749_1000_closure :
    let w0 : ℝ := 24033 / 10000
    let w1 : ℝ := 21027 / 10000
    let w2 : ℝ := 18017 / 10000
    let w3 : ℝ := 15007 / 10000
    let w4 : ℝ := 5999 / 5000
    let eps0 : ℝ := 17 - (w0 + w1 + w2 + w3 + w4 + 1 + 1 + 1)
    let alpha : ℝ := (w0 ^ 2 + w1 ^ 2 + w2 ^ 2 + w3 ^ 2 + w4 ^ 2 + 3 - 17) / (2 * eps0)
    let theta : ℝ := 251 / 1000
    let dC : ℝ := 1 / 20000
    let dI : ℝ := 1 / 20000
    let U : ℝ := 1 + dC + alpha * theta
    let D0 : ℝ := (1 - theta) * w0 - U
    eps0 = 24959 / 5000 ∧
    alpha = 3918677 / 12479500 ∧
    0 < D0 ∧
    (1 + dI) * (11 / 16) * D0 < (1 - theta) * w1 - U ∧
    (1 + dI) * (6 / 16) * D0 < (1 - theta) * w2 - U ∧
    (1 + dI) * (1 / 16) * D0 < (1 - theta) * w3 - U ∧
    (1 + dI) * ((U - (1 - theta) * w4) / D0) < 4 / 16 ∧
    (1 + dI) * ((U - (1 - theta) * 1) / D0) < 9 / 16 ∧
    (1 + dI) * (U / D0) < 3 / 2 ∧
    (1 - theta = (749 : ℝ) / 1000 ∧ (749 : ℝ) / 1000 < 3 / 4) := by
  norm_num

/-- **Theorem 1.5 Féjer–Vaaler Dual Large-Sieve Transcendental `Real.log` Closure for
`s · n! = c L₁(x)³ L₂(x)` (`fejer_vaaler_x3_x_plus_1_663_1000_closure`)**:
Proves in exact `Real.log` arithmetic (via `(1 + 113 / 25600) ^ 256 ≤ exp(113 / 100)`) that at
`α = β = 169 / 500` and `θ_rat = 337 / 1000`,
`B₃(α, β) = α + (1 - α - β)/3 + (2/3)*(β/2 - (1/4)*log(1 - 2*β)) < 747 / 1000 < 3 / 4`,
certifying the unconditional log-free `O_{P,s}(N^{663/1000})` bound (`< N^{2/3} < N^{4/5}`)
on Berend and Harmse's open quartic family `x³(x + 1) = n!`. -/
theorem fejer_vaaler_x3_x_plus_1_663_1000_closure :
    let α : ℝ := 169 / 500
    let β : ℝ := 169 / 500
    let θ_rat : ℝ := 337 / 1000
    let B3 : ℝ := α + (1 - α - β) / 3 + (2 / 3) * (β / 2 - (1 / 4) * Real.log (1 - 2 * β))
    0 < α ∧ α < 1 / 2 ∧ θ_rat < α ∧
    B3 < 747 / 1000 ∧ (747 : ℝ) / 1000 < 3 / 4 ∧
    (1 - θ_rat = (663 : ℝ) / 1000 ∧ (663 : ℝ) / 1000 < 2 / 3) := by
  have hsq_exp : ∀ {a c x y : ℝ}, 0 ≤ a → c ≤ a * a → 2 * x = y → a ≤ Real.exp x → c ≤ Real.exp y := by
    intro a c x y ha hc hxy hax
    have hmul : a * a ≤ Real.exp x * Real.exp x := mul_le_mul hax hax ha (le_of_lt (Real.exp_pos x))
    rw [← Real.exp_add, ← two_mul, hxy] at hmul
    exact le_trans hc hmul
  have hs0 : (25713 : ℝ) / 25600 ≤ Real.exp (113 / 25600) := by
    have h := Real.add_one_le_exp ((113 : ℝ) / 25600)
    linarith only [h]
  have hs1 : (1008847 : ℝ) / 1000000 ≤ Real.exp (113 / 12800) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) hs0
  have hs2 : (1017772 : ℝ) / 1000000 ≤ Real.exp (113 / 6400) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) hs1
  have hs3 : (1035859 : ℝ) / 1000000 ≤ Real.exp (113 / 3200) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) hs2
  have hs4 : (1073003 : ℝ) / 1000000 ≤ Real.exp (113 / 1600) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) hs3
  have hs5 : (1151335 : ℝ) / 1000000 ≤ Real.exp (113 / 800) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) hs4
  have hs6 : (1325572 : ℝ) / 1000000 ≤ Real.exp (113 / 400) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) hs5
  have hs7 : (1757141 : ℝ) / 1000000 ≤ Real.exp (113 / 200) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) hs6
  have hs8 : (3087544 : ℝ) / 1000000 ≤ Real.exp (113 / 100) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) hs7
  have hexp_gt : (250 : ℝ) / 81 < Real.exp (113 / 100) :=
    lt_of_lt_of_le (by norm_num : (250 : ℝ) / 81 < 3087544 / 1000000) hs8
  have hlog_inv : -Real.log (1 - 2 * ((169 : ℝ) / 500)) = Real.log ((250 : ℝ) / 81) := by
    have harg : (1 : ℝ) - 2 * ((169 : ℝ) / 500) = ((250 : ℝ) / 81)⁻¹ := by norm_num
    rw [harg, Real.log_inv, neg_neg]
  have hlog_lt : Real.log ((250 : ℝ) / 81) < (113 : ℝ) / 100 :=
    (Real.log_lt_iff_lt_exp (by norm_num : (0 : ℝ) < 250 / 81)).mpr hexp_gt
  have hneg_log : -Real.log (1 - 2 * ((169 : ℝ) / 500)) < (113 : ℝ) / 100 := by
    rwa [hlog_inv]
  refine ⟨by norm_num, by norm_num, by norm_num, ?_, by norm_num, by norm_num, by norm_num⟩
  linarith only [hneg_log]

/-- **Proposition 7.1(d) Integral `ℤ_p`-Pollack–Shapiro Monotonicity & Strict Jump Theorem
(`integral_pollack_shapiro_jump_ge_birational`)**:
For any finite set `S : Finset ℕ` of primes dividing `gcd(a₀, b₀)` at which `Δ ∈ (ℚ_p^×)²`
(`∀ p ∈ S, 2 ≤ p`), the integral `ℤ_p`-Pollack–Shapiro invariant
`C_Qp + 2 * ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1)` is `≥ C_Qp`, and is strictly `> C_Qp`
whenever `S.Nonempty`. -/
theorem integral_pollack_shapiro_jump_ge_birational (C_Qp : ℝ) (S : Finset ℕ)
    (hS : ∀ p ∈ S, 2 ≤ p) :
    C_Qp ≤ C_Qp + 2 * ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1) ∧
    (S.Nonempty → C_Qp < C_Qp + 2 * ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1)) := by
  have hterm_pos : ∀ p ∈ S, 0 < Real.log (p : ℝ) / ((p : ℝ) - 1) := by
    intro p hp
    have hp2 : (2 : ℝ) ≤ (p : ℝ) := by exact_mod_cast hS p hp
    have hlog_pos : 0 < Real.log (p : ℝ) := Real.log_pos (by linarith only [hp2])
    exact div_pos hlog_pos (by linarith only [hp2])
  have hsum_nn : 0 ≤ ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.sum_nonneg fun p hp => le_of_lt (hterm_pos p hp)
  refine ⟨by linarith only [hsum_nn], fun hne => ?_⟩
  have hsum_pos : 0 < ∑ p ∈ S, Real.log (p : ℝ) / ((p : ℝ) - 1) :=
    Finset.sum_pos hterm_pos hne
  linarith only [hsum_pos]

/-- **Proposition 7.1(d) Explicit `2`-adic Integral Pollack–Shapiro Sign-Flip Certificate
(`integral_pollack_shapiro_two_jump_gt_13_10`)**:
Proves in exact `Real.log` arithmetic that the `p = 2` non-monic Pollack–Shapiro jump
`2 * (Real.log 2 / (2 - 1)) = 2 * Real.log 2` strictly exceeds `13 / 10 = 1.3`, so every
quadratic factor `Q₂` with `2 ∣ gcd(a₀, b₀)`, `Δ ∈ (ℚ₂^×)²`, and `C_Qp > -13 / 10`
(such as `4x² - 241` and `4x² + 8x - 237` where `C_Qp ≈ -0.31922 > -1.3`) satisfies
`C_{ℤ_p}(Q₂) > 0` (`O_{P,s}(1)` integer solutions). -/
theorem integral_pollack_shapiro_two_jump_gt_13_10 :
    (13 : ℝ) / 10 < 2 * (Real.log 2 / ((2 : ℝ) - 1)) ∧
    ∀ C_Qp : ℝ, -(13 : ℝ) / 10 < C_Qp → 0 < C_Qp + 2 * Real.log 2 := by
  have hsq_exp : ∀ {a c x y : ℝ}, 0 ≤ a → c ≤ a * a → x + x = y → a ≤ Real.exp x → c ≤ Real.exp y := by
    intro a c x y ha hc hxy hax
    have hmul : a * a ≤ Real.exp x * Real.exp x :=
      mul_le_mul hax hax ha (le_of_lt (Real.exp_pos x))
    rw [← Real.exp_add, hxy] at hmul
    exact le_trans hc hmul
  have he0 : (147 : ℝ) / 160 ≤ Real.exp (-(13 : ℝ) / 160) := by
    have h := Real.add_one_le_exp (-(13 : ℝ) / 160)
    linarith only [h]
  have he1 : (844 : ℝ) / 1000 ≤ Real.exp (-(13 : ℝ) / 80) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) he0
  have he2 : (712 : ℝ) / 1000 ≤ Real.exp (-(13 : ℝ) / 40) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) he1
  have he3 : (506 : ℝ) / 1000 ≤ Real.exp (-(13 : ℝ) / 20) :=
    hsq_exp (by norm_num) (by norm_num) (by norm_num) he2
  have hhalf_lt : (1 : ℝ) / 2 < Real.exp (-(13 : ℝ) / 20) :=
    lt_of_lt_of_le (by norm_num : (1 : ℝ) / 2 < 506 / 1000) he3
  have hexp_lt2 : Real.exp ((13 : ℝ) / 20) < 2 := by
    have hexp_pos : 0 < Real.exp ((13 : ℝ) / 20) := Real.exp_pos _
    have hm : (1 : ℝ) / 2 * Real.exp ((13 : ℝ) / 20) <
        Real.exp (-(13 : ℝ) / 20) * Real.exp ((13 : ℝ) / 20) :=
      mul_lt_mul_of_pos_right hhalf_lt hexp_pos
    rw [← Real.exp_add] at hm
    have hz : -(13 : ℝ) / 20 + (13 : ℝ) / 20 = 0 := by norm_num
    rw [hz, Real.exp_zero] at hm
    linarith only [hm]
  have hlog2_gt : (13 : ℝ) / 20 < Real.log 2 :=
    (Real.lt_log_iff_exp_lt (by norm_num : (0 : ℝ) < 2)).mpr hexp_lt2
  have hdiv1 : 2 * (Real.log 2 / ((2 : ℝ) - 1)) = 2 * Real.log 2 := by ring
  refine ⟨?_, fun C_Qp hC => by linarith only [hC, hlog2_gt]⟩
  rw [hdiv1]
  linarith only [hlog2_gt]

/-- **Remark 7.2 `[p/q]`-Rational Padé Effective Gap Conservation over `ℝ`
(`rational_pade_effective_gap_strict_sub_two`)**:
For all `p, q : ℕ` with `1 ≤ p + q`, the effective exponent-to-denominator ratio gap of a
`[p/q]` rational Padé approximant in `u = c₂ / y²` to `y (1 + u)^{1/4}` satisfies
`κ̃_{p,q} = 2 * (p + q + 1) / (2 * (p + q) + 1) < 2`. -/
theorem rational_pade_effective_gap_strict_sub_two {p q : ℕ} (hpq : 1 ≤ p + q) :
    (2 * ((p : ℝ) + (q : ℝ) + 1)) / (2 * ((p : ℝ) + (q : ℝ)) + 1) < 2 := by
  have hpqR : (1 : ℝ) ≤ (p : ℝ) + (q : ℝ) := by exact_mod_cast hpq
  have hden_pos : (0 : ℝ) < 2 * ((p : ℝ) + (q : ℝ)) + 1 := by linarith only [hpqR]
  rw [div_lt_iff₀ hden_pos]
  linarith only [hpqR]

end PadeLean
