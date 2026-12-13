import PadeLean.SupportRestricted
import PadeLean.AsymptoticClosure
import PadeLean.PowerSeriesBridge

namespace PadeLean

open Finset Polynomial

/-- Admissible dyadic solutions `n ∈ [N, 2N)` to the depressed factorial inequality
`|s * n! - a * x^r| ≤ C₀ * x^{r - 2}` for some integer `x ≥ 1` (Proposition 2.1, `κ = 2`). -/
noncomputable def depressedSolutions (r s a : ℕ) (C₀ : ℝ) (N : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Ico N (2 * N)).filter fun n =>
    ∃ x : ℕ, 1 ≤ x ∧
      |(s : ℝ) * (Nat.factorial n : ℝ) - (a : ℝ) * (x : ℝ) ^ r| ≤ C₀ * (x : ℝ) ^ (r - 2)

/-- Elementary upper bound `n! ≤ n^n` for all `n ≥ 1`. -/
theorem factorial_le_pow_self : ∀ {n : ℕ}, 1 ≤ n → Nat.factorial n ≤ n ^ n
  | 0, h => by omega
  | 1, _ => by decide
  | n + 2, _ => by
      have ih := factorial_le_pow_self (by omega : 1 ≤ n + 1)
      rw [Nat.factorial_succ, pow_succ']
      refine Nat.mul_le_mul_left (n + 2) (ih.trans ?_)
      exact Nat.pow_le_pow_left (by omega) (n + 1)

/-- Elementary Stirling lower bound `n^n ≤ exp(n) * n!` in `ℝ` for all `n : ℕ`. -/
theorem pow_self_le_exp_mul_factorial :
    ∀ n : ℕ, (n : ℝ) ^ n ≤ Real.exp (n : ℝ) * (Nat.factorial n : ℝ)
  | 0 => by simp
  | 1 => by
      simp only [Nat.cast_one, one_pow, Nat.factorial_one, mul_one]
      exact Real.one_le_exp zero_le_one
  | n + 1 + 1 => by
      set m : ℕ := n + 1
      have hm1 : 1 ≤ m := by omega
      have hm_pos : (0 : ℝ) < (m : ℝ) := Nat.cast_pos.mpr hm1
      have hm_ne : (m : ℝ) ≠ 0 := ne_of_gt hm_pos
      have ih := pow_self_le_exp_mul_factorial m
      have hratio_exp : (1 + 1 / (m : ℝ)) ^ m ≤ Real.exp 1 := by
        have h1 : 1 + 1 / (m : ℝ) ≤ Real.exp (1 / (m : ℝ)) := by
          linarith [Real.add_one_le_exp (1 / (m : ℝ))]
        calc (1 + 1 / (m : ℝ)) ^ m
            ≤ (Real.exp (1 / (m : ℝ))) ^ m := pow_le_pow_left₀ (by positivity) h1 m
          _ = Real.exp ((m : ℝ) * (1 / (m : ℝ))) := (Real.exp_nat_mul (1 / (m : ℝ)) m).symm
          _ = Real.exp 1 := by rw [mul_one_div_cancel hm_ne]
      have hpow_id :
          (((m + 1 : ℕ) : ℝ)) ^ (m + 1) =
            ((m + 1 : ℕ) : ℝ) * (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m := by
        have hbase : ((m + 1 : ℕ) : ℝ) = (1 + 1 / (m : ℝ)) * (m : ℝ) := by
          push_cast
          field_simp [hm_ne]
        calc (((m + 1 : ℕ) : ℝ)) ^ (m + 1)
            = ((m + 1 : ℕ) : ℝ) * (((m + 1 : ℕ) : ℝ)) ^ m := pow_succ' _ m
          _ = ((m + 1 : ℕ) : ℝ) * ((1 + 1 / (m : ℝ)) * (m : ℝ)) ^ m := by rw [hbase]
          _ = ((m + 1 : ℕ) : ℝ) * (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m := by
              rw [mul_pow]; ring
      change (((m + 1 : ℕ) : ℝ)) ^ (m + 1) ≤
        Real.exp (((m + 1 : ℕ) : ℝ)) * (Nat.factorial (m + 1) : ℝ)
      rw [hpow_id, Nat.factorial_succ]
      have hexp_add : Real.exp (((m + 1 : ℕ) : ℝ)) = Real.exp 1 * Real.exp (m : ℝ) := by
        push_cast
        rw [add_comm, Real.exp_add]
      rw [hexp_add]
      push_cast
      have hmul :
          (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m ≤
            Real.exp 1 * (Real.exp (m : ℝ) * (Nat.factorial m : ℝ)) :=
        mul_le_mul hratio_exp ih (by positivity) (by positivity)
      calc ((m : ℝ) + 1) * (1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m
          = ((m : ℝ) + 1) * ((1 + 1 / (m : ℝ)) ^ m * (m : ℝ) ^ m) := by ring
        _ ≤ ((m : ℝ) + 1) * (Real.exp 1 * (Real.exp (m : ℝ) * (Nat.factorial m : ℝ))) :=
            mul_le_mul_of_nonneg_left hmul (by positivity)
        _ = Real.exp 1 * Real.exp (m : ℝ) * (((m : ℝ) + 1) * (Nat.factorial m : ℝ)) := by ring

theorem self_le_factorial : ∀ n : ℕ, n ≤ Nat.factorial n
  | 0 => by decide
  | n + 1 => by
      rw [Nat.factorial_succ]
      exact Nat.le_mul_of_pos_right (n + 1) (Nat.factorial_pos n)

theorem log_four_le_two : Real.log 4 ≤ 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have hexp2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      have : (2 : ℝ) = 1 + 1 := by norm_num
      rw [this, Real.exp_add]
    rw [hexp2]
    nlinarith
  have hlog := (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 4) (Real.exp_pos 2)).mpr h4
  rwa [Real.log_exp] at hlog

theorem log_two_le_one : Real.log 2 ≤ 1 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have hlog := (Real.log_le_log_iff (by norm_num : (0 : ℝ) < 2) (Real.exp_pos 1)).mpr h2
  rwa [Real.log_exp] at hlog

theorem exp_neg_two_lt_half : Real.exp (-2 : ℝ) < (1 : ℝ) / 2 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
  have h4 : (4 : ℝ) ≤ Real.exp 2 := by
    have hexp2 : Real.exp (2 : ℝ) = Real.exp 1 * Real.exp 1 := by
      have : (2 : ℝ) = 1 + 1 := by norm_num
      rw [this, Real.exp_add]
    rw [hexp2]
    nlinarith
  rw [Real.exp_neg]
  have hinv : (Real.exp 2)⁻¹ ≤ (1 : ℝ) / 4 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h4
  linarith

/-- Lower bound and magnitude sandwich of witnesses `x` for depressed factorial solutions
once `n > (a + C₀) * X_min^r` (`X_min > 2 * C₀ + 2`). -/
theorem depressed_witness_properties
    {r s a n : ℕ} (hr : 2 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    {X_min : ℕ} (hX_min : 2 * C₀ + 2 < (X_min : ℝ))
    (hn_large : ((a : ℝ) + C₀) * (X_min : ℝ) ^ r < (n : ℝ))
    {x : ℕ} (hx1 : 1 ≤ x)
    (hdep : |(s : ℝ) * (Nat.factorial n : ℝ) - (a : ℝ) * (x : ℝ) ^ r| ≤ C₀ * (x : ℝ) ^ (r - 2)) :
    X_min < x ∧
    ((a : ℝ) / 2) * (x : ℝ) ^ r ≤ (s : ℝ) * (Nat.factorial n : ℝ) ∧
    (s : ℝ) * (Nat.factorial n : ℝ) ≤ (3 * (a : ℝ) / 2) * (x : ℝ) ^ r := by
  have hx_min : X_min < x := by
    by_contra hle
    have hz_le : (x : ℝ) ≤ (X_min : ℝ) := by exact_mod_cast (not_lt.mp hle)
    have hn_le_sn : (n : ℝ) ≤ (s : ℝ) * (Nat.factorial n : ℝ) := by
      have h1 : (n : ℝ) ≤ (Nat.factorial n : ℝ) := by exact_mod_cast self_le_factorial n
      have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      nlinarith
    have hupper := (abs_le.mp hdep).2
    have hpow1 : (x : ℝ) ^ r ≤ (X_min : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hz_le r
    have hpow2 : (x : ℝ) ^ (r - 2) ≤ (x : ℝ) ^ r := by
      have hz1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
      exact pow_le_pow_right₀ hz1R (by omega)
    have hsn_le : (s : ℝ) * (Nat.factorial n : ℝ) ≤ ((a : ℝ) + C₀) * (X_min : ℝ) ^ r := by
      have : (a : ℝ) * (x : ℝ) ^ r + C₀ * (x : ℝ) ^ (r - 2) ≤
          (a : ℝ) * (X_min : ℝ) ^ r + C₀ * (X_min : ℝ) ^ r := by
        refine add_le_add (mul_le_mul_of_nonneg_left hpow1 (by positivity)) ?_
        exact mul_le_mul_of_nonneg_left (hpow2.trans hpow1) (le_of_lt hC₀)
      linarith
    linarith
  have hx_C₀ : 2 * C₀ < (a : ℝ) * (x : ℝ) := by
    have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
    have hxx : (X_min : ℝ) < (x : ℝ) := by exact_mod_cast hx_min
    nlinarith
  have herr_small : C₀ * (x : ℝ) ^ (r - 2) ≤ ((a : ℝ) / 2) * (x : ℝ) ^ r := by
    have hsplit : r = (r - 2) + 2 := by omega
    conv_rhs => rw [hsplit, pow_add]
    have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
    have hx_le_sq : (x : ℝ) ≤ (x : ℝ) ^ 2 := by nlinarith
    have h1 : C₀ ≤ ((a : ℝ) / 2) * (x : ℝ) ^ 2 := by nlinarith
    calc C₀ * (x : ℝ) ^ (r - 2)
        ≤ (((a : ℝ) / 2) * (x : ℝ) ^ 2) * (x : ℝ) ^ (r - 2) :=
          mul_le_mul_of_nonneg_right h1 (by positivity)
      _ = ((a : ℝ) / 2) * ((x : ℝ) ^ (r - 2) * (x : ℝ) ^ 2) := by ring
  have habs := abs_le.mp hdep
  exact ⟨hx_min, by linarith, by linarith⟩

/-- Monotonicity of depressed witnesses: if `m ≤ n` and `x_m, x_n` are witnesses for `m, n` with
`2 * C₀ + 2 < x_m`, then `x_m ≤ x_n`. -/
theorem depressed_witness_mono
    {r s a m n x_m x_n : ℕ} (hr : 2 ≤ r) (_hs : 1 ≤ s) (ha : 1 ≤ a)
    {C₀ : ℝ} (hC₀ : 0 < C₀) (hmn : m ≤ n)
    (hxm_large : 2 * C₀ + 2 < (x_m : ℝ)) (_hxn1 : 1 ≤ x_n)
    (hdepm : |(s : ℝ) * (Nat.factorial m : ℝ) - (a : ℝ) * (x_m : ℝ) ^ r| ≤ C₀ * (x_m : ℝ) ^ (r - 2))
    (hdepn : |(s : ℝ) * (Nat.factorial n : ℝ) - (a : ℝ) * (x_n : ℝ) ^ r| ≤ C₀ * (x_n : ℝ) ^ (r - 2)) :
    x_m ≤ x_n := by
  by_contra hgt
  have hlt : x_n < x_m := not_le.mp hgt
  have hr1 : 1 ≤ r := by omega
  have hxm_pos : (0 : ℝ) < (x_m : ℝ) := by linarith
  have huv1 : (1 : ℝ) ≤ (x_m : ℝ) - (x_n : ℝ) := by
    have : x_n + 1 ≤ x_m := hlt
    have hR : (x_n : ℝ) + 1 ≤ (x_m : ℝ) := by exact_mod_cast this
    linarith
  have hroot := lemma23_root_separation_bound hr1 hxm_pos (Nat.cast_nonneg x_n)
  have hle_R : (x_n : ℝ) ≤ (x_m : ℝ) := by exact_mod_cast (le_of_lt hlt)
  have hpow_ge : (x_n : ℝ) ^ r ≤ (x_m : ℝ) ^ r := pow_le_pow_left₀ (by positivity) hle_R r
  rw [abs_of_nonneg (by linarith), abs_of_nonneg (by linarith)] at hroot
  have hdiff_low : (x_m : ℝ) ^ (r - 1) ≤ (x_m : ℝ) ^ r - (x_n : ℝ) ^ r := by
    calc (x_m : ℝ) ^ (r - 1)
        = 1 * (x_m : ℝ) ^ (r - 1) := (one_mul _).symm
      _ ≤ ((x_m : ℝ) - (x_n : ℝ)) * (x_m : ℝ) ^ (r - 1) :=
          mul_le_mul_of_nonneg_right huv1 (by positivity)
      _ ≤ (x_m : ℝ) ^ r - (x_n : ℝ) ^ r := hroot
  have hfac_le : (s : ℝ) * (Nat.factorial m : ℝ) ≤ (s : ℝ) * (Nat.factorial n : ℝ) := by
    have hs0 : (0 : ℝ) ≤ (s : ℝ) := Nat.cast_nonneg s
    exact mul_le_mul_of_nonneg_left (by exact_mod_cast Nat.factorial_le hmn) hs0
  have hm_abs := abs_le.mp hdepm
  have hn_abs := abs_le.mp hdepn
  have hr2_le : (x_n : ℝ) ^ (r - 2) ≤ (x_m : ℝ) ^ (r - 2) :=
    pow_le_pow_left₀ (by positivity) hle_R (r - 2)
  have hdiff_high : (a : ℝ) * ((x_m : ℝ) ^ r - (x_n : ℝ) ^ r) ≤ 2 * C₀ * (x_m : ℝ) ^ (r - 2) := by
    have hC_le : C₀ * (x_n : ℝ) ^ (r - 2) ≤ C₀ * (x_m : ℝ) ^ (r - 2) :=
      mul_le_mul_of_nonneg_left hr2_le (le_of_lt hC₀)
    linarith
  have hcomb : (a : ℝ) * (x_m : ℝ) ^ (r - 1) ≤ 2 * C₀ * (x_m : ℝ) ^ (r - 2) :=
    (mul_le_mul_of_nonneg_left hdiff_low (by positivity)).trans hdiff_high
  have hsplit_r1 : r - 1 = (r - 2) + 1 := by omega
  rw [hsplit_r1, pow_succ] at hcomb
  have hxm_r2_pos : (0 : ℝ) < (x_m : ℝ) ^ (r - 2) := pow_pos hxm_pos (r - 2)
  have hax : (a : ℝ) * (x_m : ℝ) ≤ 2 * C₀ :=
    le_of_mul_le_mul_right (by linarith : ((a : ℝ) * (x_m : ℝ)) * (x_m : ℝ) ^ (r - 2) ≤ (2 * C₀) * (x_m : ℝ) ^ (r - 2))
      hxm_r2_pos
  have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
  nlinarith

/-- **Lemma 2.3 (`lem:simul-approx`) — Complete simultaneous rational approximation bound**:
If `n₀` and `n₀ - β` (`r ∣ β`, `r ≤ β ≤ M`, `n₀ < 4 * N`) have depressed witnesses `x₀` and `x_i`
with `x_i ≤ x₀`, then `p_i = n₀^{β / r} * x_i ≥ 1` satisfies
`|omegaReal r (β - 1) (1 / n₀) - p_i / x₀| ≤ (2 * C₀ / a) * (4 * N)^M / x₀^2`. -/
theorem lemma23_simultaneous_approx
    {r s a N M n₀ β x₀ x_i : ℕ}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hdvd : r ∣ β) (_hβ_low : r ≤ β) (hβ_high : β ≤ M)
    (hβn : β ≤ n₀) (hn_high : n₀ < 4 * N)
    (hx₀1 : 1 ≤ x₀) (hxi1 : 1 ≤ x_i) (hxi_le_x₀ : x_i ≤ x₀)
    (hdep₀ : |(s : ℝ) * (Nat.factorial n₀ : ℝ) - (a : ℝ) * (x₀ : ℝ) ^ r| ≤ C₀ * (x₀ : ℝ) ^ (r - 2))
    (hdepi : |(s : ℝ) * (Nat.factorial (n₀ - β) : ℝ) - (a : ℝ) * (x_i : ℝ) ^ r| ≤
      C₀ * (x_i : ℝ) ^ (r - 2)) :
    let p_i : ℕ := n₀ ^ (β / r) * x_i
    1 ≤ p_i ∧
    |omegaReal r (β - 1) (1 / (n₀ : ℝ)) - (p_i : ℝ) / (x₀ : ℝ)| ≤
      (2 * C₀ / (a : ℝ)) * (4 * (N : ℝ)) ^ M / (x₀ : ℝ) ^ 2 := by
  intro p_i
  have hr1 : 1 ≤ r := by omega
  have hn₀1 : 1 ≤ n₀ := by omega
  have hβ1 : 1 ≤ β := by
    rcases hdvd with ⟨k, rfl⟩
    have : 1 ≤ k := by
      rcases k with _ | k'
      · simp at _hβ_low; omega
      · omega
    exact Nat.mul_pos hr1 this
  have hp_pos : 1 ≤ p_i := Nat.mul_pos (Nat.one_le_pow _ n₀ hn₀1) hxi1
  refine ⟨hp_pos, ?_⟩
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀1
  have hx₀_pos : (0 : ℝ) < (x₀ : ℝ) := Nat.cast_pos.mpr hx₀1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hBx : ((β - 1 : ℕ) : ℝ) * (1 / (n₀ : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one hn₀_pos]
    have : β - 1 < n₀ := by omega
    exact_mod_cast this
  have homega_ge1 : 1 ≤ omegaReal r (β - 1) (1 / (n₀ : ℝ)) :=
    one_le_omegaReal hr1 (β - 1) (by positivity) hBx
  have homega_pow_ge1 : 1 ≤ (omegaReal r (β - 1) (1 / (n₀ : ℝ))) ^ (r - 1) :=
    one_le_pow₀ homega_ge1
  have hsep := lemma23_root_separation_bound hr1 (lt_of_lt_of_le zero_lt_one homega_ge1)
    (by positivity : (0 : ℝ) ≤ (p_i : ℝ) / (x₀ : ℝ))
  have homega_r := omegaReal_one_div_pow_r_eq_factorial_ratio hr1 hβ1 hβn
  have hp_pow : ((p_i : ℝ) / (x₀ : ℝ)) ^ r = (n₀ : ℝ) ^ β * (x_i : ℝ) ^ r / (x₀ : ℝ) ^ r := by
    dsimp [p_i]
    rw [div_pow]
    push_cast
    rw [mul_pow, ← pow_mul, Nat.div_mul_cancel hdvd]
  set U_i : ℝ := (s : ℝ) * (Nat.factorial (n₀ - β) : ℝ)
  set U₀ : ℝ := (s : ℝ) * (Nat.factorial n₀ : ℝ)
  set V_i : ℝ := (a : ℝ) * (x_i : ℝ) ^ r
  set V₀ : ℝ := (a : ℝ) * (x₀ : ℝ) ^ r
  have hU₀_pos : 0 < U₀ := mul_pos hs_pos (Nat.cast_pos.mpr (Nat.factorial_pos n₀))
  have hV₀_pos : 0 < V₀ := mul_pos ha_pos (pow_pos hx₀_pos r)
  have hUi_div_le1 : |U_i / U₀| ≤ 1 := by
    have hUi_nonneg : 0 ≤ U_i := by dsimp [U_i]; positivity
    have hUi_le_U0 : U_i ≤ U₀ := by
      dsimp [U_i, U₀]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hs_pos)
      exact_mod_cast Nat.factorial_le (by omega : n₀ - β ≤ n₀)
    rw [abs_of_nonneg (div_nonneg hUi_nonneg (le_of_lt hU₀_pos)), div_le_one hU₀_pos]
    exact hUi_le_U0
  have hratio_id :
      (n₀ : ℝ) ^ β * (Nat.factorial (n₀ - β) : ℝ) / (Nat.factorial n₀ : ℝ) -
          (n₀ : ℝ) ^ β * (x_i : ℝ) ^ r / (x₀ : ℝ) ^ r =
        (n₀ : ℝ) ^ β * ((U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀)) := by
    have h1 : (Nat.factorial (n₀ - β) : ℝ) / (Nat.factorial n₀ : ℝ) = U_i / U₀ := by
      dsimp [U_i, U₀]
      rw [mul_div_mul_left _ _ (ne_of_gt hs_pos)]
    have h2 : (x_i : ℝ) ^ r / (x₀ : ℝ) ^ r = V_i / V₀ := by
      dsimp [V_i, V₀]
      rw [mul_div_mul_left _ _ (ne_of_gt ha_pos)]
    calc (n₀ : ℝ) ^ β * (Nat.factorial (n₀ - β) : ℝ) / (Nat.factorial n₀ : ℝ) -
            (n₀ : ℝ) ^ β * (x_i : ℝ) ^ r / (x₀ : ℝ) ^ r
        = (n₀ : ℝ) ^ β *
            ((Nat.factorial (n₀ - β) : ℝ) / (Nat.factorial n₀ : ℝ) -
              (x_i : ℝ) ^ r / (x₀ : ℝ) ^ r) := by ring
      _ = (n₀ : ℝ) ^ β * (U_i / U₀ - V_i / V₀) := by rw [h1, h2]
      _ = (n₀ : ℝ) ^ β * ((U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀)) := by
          congr 1
          field_simp [ne_of_gt hU₀_pos, ne_of_gt hV₀_pos]
          ring
  have hxi_r2_le : (x_i : ℝ) ^ (r - 2) ≤ (x₀ : ℝ) ^ (r - 2) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hxi_le_x₀) (r - 2)
  have hinner_abs :
      |(U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀)| ≤
        (2 * C₀ / (a : ℝ)) / (x₀ : ℝ) ^ 2 := by
    have hterm1 : |(U_i - V_i) / V₀| ≤ C₀ * (x₀ : ℝ) ^ (r - 2) / V₀ := by
      rw [abs_div, abs_of_pos hV₀_pos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hV₀_pos)
      exact hdepi.trans (mul_le_mul_of_nonneg_left hxi_r2_le (le_of_lt hC₀))
    have hterm2 : |(U_i / U₀) * ((V₀ - U₀) / V₀)| ≤ C₀ * (x₀ : ℝ) ^ (r - 2) / V₀ := by
      have habs_V0 : |(V₀ - U₀) / V₀| = |U₀ - V₀| / V₀ := by
        rw [abs_div, abs_of_pos hV₀_pos, abs_sub_comm]
      rw [abs_mul, habs_V0]
      calc |U_i / U₀| * (|U₀ - V₀| / V₀)
          ≤ 1 * (|U₀ - V₀| / V₀) :=
            mul_le_mul_of_nonneg_right hUi_div_le1 (by positivity)
        _ = |U₀ - V₀| / V₀ := one_mul _
        _ ≤ C₀ * (x₀ : ℝ) ^ (r - 2) / V₀ :=
            div_le_div_of_nonneg_right hdep₀ (le_of_lt hV₀_pos)
    have hsimpl :
        2 * (C₀ * (x₀ : ℝ) ^ (r - 2) / V₀) = (2 * C₀ / (a : ℝ)) / (x₀ : ℝ) ^ 2 := by
      have hv0_split : V₀ = (a : ℝ) * (x₀ : ℝ) ^ (r - 2) * (x₀ : ℝ) ^ 2 := by
        dsimp [V₀]
        conv_lhs => rw [← Nat.sub_add_cancel hr, pow_add]
        ring
      rw [hv0_split]
      have hr2_ne : (x₀ : ℝ) ^ (r - 2) ≠ 0 := pow_ne_zero _ (ne_of_gt hx₀_pos)
      have hx2_ne : (x₀ : ℝ) ^ 2 ≠ 0 := pow_ne_zero _ (ne_of_gt hx₀_pos)
      field_simp [ne_of_gt ha_pos, hr2_ne, hx2_ne]
    calc |(U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀)|
        ≤ |(U_i - V_i) / V₀| + |(U_i / U₀) * ((V₀ - U₀) / V₀)| := abs_add_le _ _
      _ ≤ C₀ * (x₀ : ℝ) ^ (r - 2) / V₀ + C₀ * (x₀ : ℝ) ^ (r - 2) / V₀ :=
          add_le_add hterm1 hterm2
      _ = 2 * (C₀ * (x₀ : ℝ) ^ (r - 2) / V₀) := by ring
      _ = (2 * C₀ / (a : ℝ)) / (x₀ : ℝ) ^ 2 := hsimpl
  have hn₀_pow_le : (n₀ : ℝ) ^ β ≤ (4 * (N : ℝ)) ^ M := by
    have hn_le_4N : (n₀ : ℝ) ≤ 4 * (N : ℝ) := by
      exact_mod_cast (le_of_lt hn_high)
    have h4N1 : (1 : ℝ) ≤ 4 * (N : ℝ) := by
      have : 1 ≤ 4 * N := by omega
      exact_mod_cast this
    calc (n₀ : ℝ) ^ β ≤ (4 * (N : ℝ)) ^ β := pow_le_pow_left₀ (by positivity) hn_le_4N β
      _ ≤ (4 * (N : ℝ)) ^ M := pow_le_pow_right₀ h4N1 hβ_high
  calc |omegaReal r (β - 1) (1 / (n₀ : ℝ)) - (p_i : ℝ) / (x₀ : ℝ)|
      ≤ |omegaReal r (β - 1) (1 / (n₀ : ℝ)) - (p_i : ℝ) / (x₀ : ℝ)| *
          (omegaReal r (β - 1) (1 / (n₀ : ℝ))) ^ (r - 1) :=
        le_mul_of_one_le_right (abs_nonneg _) homega_pow_ge1
    _ ≤ |(omegaReal r (β - 1) (1 / (n₀ : ℝ))) ^ r - ((p_i : ℝ) / (x₀ : ℝ)) ^ r| := hsep
    _ = |(n₀ : ℝ) ^ β * ((U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀))| := by
        rw [homega_r, hp_pow, hratio_id]
    _ = (n₀ : ℝ) ^ β * |(U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (4 * (N : ℝ)) ^ M * ((2 * C₀ / (a : ℝ)) / (x₀ : ℝ) ^ 2) :=
        mul_le_mul hn₀_pow_le hinner_abs (abs_nonneg _) (by positivity)
    _ = (2 * C₀ / (a : ℝ)) * (4 * (N : ℝ)) ^ M / (x₀ : ℝ) ^ 2 := by ring

/-- **Proposition 2.2 Asymptotic Balance (`D = ⌊4 N_cal / (5 r)⌋`, `λ = 4 / 5 ∈ (151.5/197, 75/89)`)**:
Simultaneously establishes `4 * Z * x₀ * B_mat * ρ < 1 / 2` (dominant slope `-19 / (375 r)`) and
`Z * x₀ * E < 1 / 2` (dominant slope `-61 / (1500 r)`) for all explicitly large `N`. -/
theorem prop22_asymptotic_contradiction_m4
    {r s a N N_cal n₀ M D a_mult x₀ : ℕ}
    {C₀ B₀ Z B_mat E ρ : ℝ}
    (hr : 2 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hC₀ : 0 < C₀)
    (hM_low : 200 * r ≤ M)
    (hM_rpow : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6))
    (hN_cal_low : N ≤ N_cal) (hN_cal_high : N_cal < 2 * N)
    (hn₀_low : N_cal ≤ n₀)
    (hn₀_sub : (n₀ : ℝ) ≤ (101 : ℝ) / 100 * (N_cal : ℝ) + 2)
    (hn₀_high : n₀ < 2 * N_cal)
    (hD_def : D = (4 * N_cal) / (5 * r))
    (ha_mult : 100 * (a_mult * M) ≤ D)
    (hx₀1 : 1 ≤ x₀)
    (hx₀_low : ((a : ℝ) / 2) * (x₀ : ℝ) ^ r ≤ (s : ℝ) * (Nat.factorial n₀ : ℝ))
    (hx₀_high : (s : ℝ) * (Nat.factorial n₀ : ℝ) ≤ (3 * (a : ℝ) / 2) * (x₀ : ℝ) ^ r)
    (hN_log : 30 * (r : ℝ) *
      (122 + 20 * Real.log (8 * (r : ℝ)) + Real.log (3 * (a : ℝ)) +
        Real.log (2 * (s : ℝ)) + |Real.log (8 * C₀ / (a : ℝ))|) ≤ Real.log (N : ℝ))
    (hB₀_eq : B₀ = (4 : ℝ) ^ M * (r : ℝ) * (4 * (r : ℝ) ^ 6 * (M : ℝ)) ^ D)
    (hZ_eq : Z = (r : ℝ) ^ (a_mult + 4) * (n₀ : ℝ) ^ (D + (a_mult + 4) * M))
    (hBmat_eq : B_mat = (4 * (r : ℝ) * (N_cal : ℝ)) ^ (a_mult + 5) * (2 : ℝ) ^ M * B₀)
    (hE_eq : E = 2 * (2 * (r : ℝ) * (N_cal : ℝ)) ^ (a_mult + 4) * B₀ *
      ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (3 * D))
    (hρ_eq : ρ = (2 * C₀ / (a : ℝ)) * (4 * (N : ℝ)) ^ M / (x₀ : ℝ) ^ 2) :
    4 * Z * (x₀ : ℝ) * B_mat * ρ < (1 : ℝ) / 2 ∧
    Z * (x₀ : ℝ) * E < (1 : ℝ) / 2 := by
  have hr1 : 1 ≤ r := by omega
  have hM1 : 1 ≤ M := by omega
  have hM6_le_N : M ^ 6 ≤ N := by
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hpow6 : ((M : ℝ) ^ 6) ≤ (((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 6) :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) hM_rpow 6
    have hrpow6 : (((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 6) = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_nonneg]
      norm_num
    rw [hrpow6] at hpow6
    exact_mod_cast hpow6
  have hN1 : 1 ≤ N := by
    have : 1 ≤ M ^ 6 := Nat.one_le_pow 6 M hM1
    omega
  have hM_le_N : M ≤ N := by
    have : M * 1 ≤ M * M ^ 5 := Nat.mul_le_mul_left M (Nat.one_le_pow 5 M hM1)
    have h6 : M * M ^ 5 = M ^ 6 := by ring
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr1_R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hN_cal1 : 1 ≤ N_cal := by omega
  have hN_cal_pos : (0 : ℝ) < (N_cal : ℝ) := Nat.cast_pos.mpr hN_cal1
  have hn₀1 : 1 ≤ n₀ := by omega
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀1
  have hx₀_pos : (0 : ℝ) < (x₀ : ℝ) := Nat.cast_pos.mpr hx₀1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  set L : ℝ := Real.log (N : ℝ)
  set K_r : ℝ := Real.log (8 * (r : ℝ))
  have hKr_pos : 0 < K_r := by
    dsimp [K_r]
    refine Real.log_pos ?_
    have : (2 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
    linarith
  have hL_pos : 0 < L := by
    dsimp [L]
    refine Real.log_pos ?_
    have : 2 ≤ N := by
      have : 2 ^ 6 ≤ M ^ 6 := Nat.pow_le_pow_left (by omega) 6
      omega
    exact_mod_cast (by omega : 1 < N)
  -- Sublinear log bounds: `log M ≤ L / 6`, `L ≤ 6 * N`, `M * L ≤ 6 * N`
  have hlog_M : Real.log (M : ℝ) ≤ L / 6 := by
    have h1 := (Real.log_le_log_iff hM_pos (Real.rpow_pos_of_pos hN_pos _)).mpr hM_rpow
    rw [Real.log_rpow hN_pos] at h1
    dsimp [L]
    linarith
  have hL_le_rpow : L ≤ 6 * (N : ℝ) ^ ((1 : ℝ) / 6) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / 6))
    rw [Real.log_rpow hN_pos] at h1
    dsimp [L]
    linarith
  have hrpow2_le_N : ((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 ≤ (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    conv_rhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1_R (by norm_num)
  have hrpow1_le_N : (N : ℝ) ^ ((1 : ℝ) / 6) ≤ (N : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1_R (by norm_num)
  have hL_le_6N : L ≤ 6 * (N : ℝ) := by linarith
  have hML_le_6N : (M : ℝ) * L ≤ 6 * (N : ℝ) := by
    calc (M : ℝ) * L
        ≤ ((N : ℝ) ^ ((1 : ℝ) / 6)) * (6 * (N : ℝ) ^ ((1 : ℝ) / 6)) :=
          mul_le_mul hM_rpow hL_le_rpow (le_of_lt hL_pos) (by positivity)
      _ = 6 * ((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 2 := by ring
      _ ≤ 6 * (N : ℝ) := by linarith
  have hM_le_NR : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM_le_N
  -- Bounds on `D` and `a_mult`
  have hD_le_N : D ≤ N := by
    rw [hD_def]
    refine Nat.div_le_of_le_mul ?_
    calc 4 * N_cal ≤ 8 * N := by omega
      _ ≤ 5 * 2 * N := by omega
      _ ≤ 5 * r * N := Nat.mul_le_mul_right N (Nat.mul_le_mul_left 5 hr)
  have hD_le_NR : (D : ℝ) ≤ (N : ℝ) := by exact_mod_cast hD_le_N
  have hD_upper : (D : ℝ) ≤ 4 * (N_cal : ℝ) / (5 * (r : ℝ)) := by
    rw [hD_def, le_div_iff₀ (by positivity)]
    have hdiv := Nat.div_mul_le_self (4 * N_cal) (5 * r)
    exact_mod_cast hdiv
  have hD_lower : 4 * (N_cal : ℝ) / (5 * (r : ℝ)) - 1 ≤ (D : ℝ) := by
    rw [hD_def]
    have hmod := Nat.div_add_mod (4 * N_cal) (5 * r)
    have hlt := Nat.mod_lt (4 * N_cal) (by omega : 0 < 5 * r)
    have hnat : 4 * N_cal < ((4 * N_cal) / (5 * r) + 1) * (5 * r) := by
      calc 4 * N_cal = 5 * r * ((4 * N_cal) / (5 * r)) + (4 * N_cal) % (5 * r) := hmod.symm
        _ < 5 * r * ((4 * N_cal) / (5 * r)) + 5 * r := by omega
        _ = ((4 * N_cal) / (5 * r) + 1) * (5 * r) := by ring
    have hR : 4 * (N_cal : ℝ) ≤ (((4 * N_cal) / (5 * r) : ℕ) : ℝ) * (5 * (r : ℝ)) + 5 * (r : ℝ) := by
      have hcast : (4 * (N_cal : ℝ)) < ((((4 * N_cal) / (5 * r) : ℕ) : ℝ) + 1) * (5 * (r : ℝ)) := by
        exact_mod_cast hnat
      linarith
    have hdiv : 4 * (N_cal : ℝ) / (5 * (r : ℝ)) ≤ (((4 * N_cal) / (5 * r) : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith
    linarith
  have haM_le : ((a_mult * M : ℕ) : ℝ) ≤ (D : ℝ) / 100 := by
    have hR : (100 : ℝ) * ((a_mult * M : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast ha_mult
    linarith
  have ha_le : (a_mult : ℝ) ≤ (D : ℝ) / 100 := by
    have h1 : a_mult ≤ a_mult * M := Nat.le_mul_of_pos_right a_mult hM1
    have h1R : (a_mult : ℝ) ≤ ((a_mult * M : ℕ) : ℝ) := by exact_mod_cast h1
    linarith
  -- Bound 1: `Real.log B₀`
  have hB₀_pos : 0 < B₀ := by rw [hB₀_eq]; positivity
  have hlog_B₀ : Real.log B₀ ≤ (1 / 6 : ℝ) * (D : ℝ) * L + 8 * K_r * (N : ℝ) := by
    rw [hB₀_eq,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (ne_of_gt hr_pos),
      Real.log_pow, Real.log_pow,
      Real.log_mul (by positivity) (ne_of_gt hM_pos),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow]
    have hlog4_Kr : Real.log 4 ≤ K_r := by
      dsimp [K_r]
      exact (Real.log_le_log_iff (by norm_num) (by positivity)).mpr (by linarith)
    have hlogr_Kr : Real.log (r : ℝ) ≤ K_r := by
      dsimp [K_r]
      exact (Real.log_le_log_iff hr_pos (by positivity)).mpr (by linarith)
    have h1 : (M : ℝ) * Real.log 4 ≤ (N : ℝ) * K_r :=
      mul_le_mul hM_le_NR hlog4_Kr (Real.log_nonneg (by norm_num)) (by positivity)
    have h2 : Real.log (r : ℝ) ≤ (N : ℝ) * K_r := by
      calc Real.log (r : ℝ) ≤ 1 * K_r := by linarith
        _ ≤ (N : ℝ) * K_r := mul_le_mul_of_nonneg_right hN1_R (le_of_lt hKr_pos)
    have h3 : (D : ℝ) * (Real.log 4 + 6 * Real.log (r : ℝ)) ≤ 6 * K_r * (N : ℝ) := by
      have h4r6 : Real.log 4 + 6 * Real.log (r : ℝ) ≤ 6 * K_r := by
        have h4r6_eq : Real.log (4 * (r : ℝ) ^ 6) = Real.log 4 + 6 * Real.log (r : ℝ) := by
          rw [Real.log_mul (by norm_num) (by positivity), Real.log_pow]; push_cast; rfl
        have h6Kr_eq : 6 * K_r = Real.log ((8 * (r : ℝ)) ^ 6) := by
          dsimp [K_r]; rw [Real.log_pow]; push_cast; rfl
        rw [← h4r6_eq, h6Kr_eq]
        refine (Real.log_le_log_iff (by positivity) (by positivity)).mpr ?_
        rw [mul_pow]
        exact mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8 ^ 6) (by positivity)
      calc (D : ℝ) * (Real.log 4 + 6 * Real.log (r : ℝ))
          ≤ (D : ℝ) * (6 * K_r) := mul_le_mul_of_nonneg_left h4r6 (Nat.cast_nonneg D)
        _ ≤ (N : ℝ) * (6 * K_r) := mul_le_mul_of_nonneg_right hD_le_NR (by positivity)
        _ = 6 * K_r * (N : ℝ) := by ring
    have h4 : (D : ℝ) * Real.log (M : ℝ) ≤ (1 / 6 : ℝ) * (D : ℝ) * L := by
      have hm := mul_le_mul_of_nonneg_left hlog_M (Nat.cast_nonneg D)
      linarith only [hm]
    push_cast
    linarith only [h1, h2, h3, h4]
  -- Bound 2: `Real.log Z`
  have hZ_pos : 0 < Z := by rw [hZ_eq]; positivity
  have hlog_n₀ : Real.log (n₀ : ℝ) ≤ L + 2 := by
    have hn_le_4N : (n₀ : ℝ) ≤ 4 * (N : ℝ) := by
      exact_mod_cast (by omega : n₀ ≤ 4 * N)
    have h1 := (Real.log_le_log_iff hn₀_pos (by positivity)).mpr hn_le_4N
    rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)] at h1
    have h4 := log_four_le_two
    dsimp [L]
    linarith
  have hlog_Z : Real.log Z ≤ (101 / 100 : ℝ) * (D : ℝ) * L + (35 + 5 * K_r) * (N : ℝ) := by
    rw [hZ_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hlogr_Kr : Real.log (r : ℝ) ≤ K_r := by
      dsimp [K_r]
      exact (Real.log_le_log_iff hr_pos (by positivity)).mpr (by linarith)
    have h1 : ((a_mult + 4 : ℕ) : ℝ) * Real.log (r : ℝ) ≤ 5 * K_r * (N : ℝ) := by
      have ha4 : ((a_mult + 4 : ℕ) : ℝ) ≤ 5 * (N : ℝ) := by
        push_cast
        linarith
      calc ((a_mult + 4 : ℕ) : ℝ) * Real.log (r : ℝ)
          ≤ (5 * (N : ℝ)) * K_r :=
            mul_le_mul ha4 hlogr_Kr (Real.log_nonneg hr1_R) (by positivity)
        _ = 5 * K_r * (N : ℝ) := by ring
    have h2 :
        ((D + (a_mult + 4) * M : ℕ) : ℝ) * Real.log (n₀ : ℝ) ≤
          (101 / 100 : ℝ) * (D : ℝ) * L + 35 * (N : ℝ) := by
      have hexp_le : ((D + (a_mult + 4) * M : ℕ) : ℝ) ≤ (101 / 100 : ℝ) * (D : ℝ) + 4 * (M : ℝ) := by
        have hsplit : D + (a_mult + 4) * M = D + a_mult * M + 4 * M := by ring
        rw [hsplit]
        push_cast at haM_le ⊢
        linarith
      calc ((D + (a_mult + 4) * M : ℕ) : ℝ) * Real.log (n₀ : ℝ)
          ≤ ((101 / 100 : ℝ) * (D : ℝ) + 4 * (M : ℝ)) * (L + 2) :=
            mul_le_mul hexp_le hlog_n₀ (Real.log_nonneg (by exact_mod_cast hn₀1)) (by positivity)
        _ = (101 / 100 : ℝ) * (D : ℝ) * L + (202 / 100 : ℝ) * (D : ℝ) +
              4 * ((M : ℝ) * L) + 8 * (M : ℝ) := by ring
        _ ≤ (101 / 100 : ℝ) * (D : ℝ) * L + 35 * (N : ℝ) := by
            linarith only [hD_le_NR, hML_le_6N, hM_le_NR]
    linarith only [h1, h2]
  -- Bound 3: `Real.log B_mat`
  have hBmat_pos : 0 < B_mat := by rw [hBmat_eq]; positivity
  have hlog_Bmat :
      Real.log B_mat ≤ (106 / 600 : ℝ) * (D : ℝ) * L + (31 + 14 * K_r) * (N : ℝ) := by
    rw [hBmat_eq,
      Real.log_mul (by positivity) (ne_of_gt hB₀_pos),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    have hlog_4rN : Real.log (4 * (r : ℝ) * (N_cal : ℝ)) ≤ K_r + L := by
      have hle : 4 * (r : ℝ) * (N_cal : ℝ) ≤ (8 * (r : ℝ)) * (N : ℝ) := by
        have hNc : (N_cal : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (le_of_lt hN_cal_high)
        nlinarith only [hNc, hr_pos]
      have h1 := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hle
      rw [Real.log_mul (by positivity) (ne_of_gt hN_pos)] at h1
      exact h1
    have h1 :
        ((a_mult + 5 : ℕ) : ℝ) * Real.log (4 * (r : ℝ) * (N_cal : ℝ)) ≤
          (1 / 100 : ℝ) * (D : ℝ) * L + (30 + 6 * K_r) * (N : ℝ) := by
      have ha5 : ((a_mult + 5 : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * (D : ℝ) + 5 := by
        push_cast; linarith only [ha_le]
      have hpos_4rN : (1 : ℝ) ≤ 4 * (r : ℝ) * (N_cal : ℝ) := by
        have : 1 ≤ 4 * r * N_cal := Nat.mul_pos (Nat.mul_pos (by decide) hr1) hN_cal1
        exact_mod_cast this
      have hDKr : (D : ℝ) * K_r ≤ (N : ℝ) * K_r :=
        mul_le_mul_of_nonneg_right hD_le_NR (le_of_lt hKr_pos)
      have h5Kr : 5 * K_r ≤ 5 * ((N : ℝ) * K_r) := by nlinarith only [hN1_R, hKr_pos]
      calc ((a_mult + 5 : ℕ) : ℝ) * Real.log (4 * (r : ℝ) * (N_cal : ℝ))
          ≤ ((1 / 100 : ℝ) * (D : ℝ) + 5) * (K_r + L) :=
            mul_le_mul ha5 hlog_4rN (Real.log_nonneg hpos_4rN) (by positivity)
        _ = (1 / 100 : ℝ) * (D : ℝ) * L + (1 / 100 : ℝ) * ((D : ℝ) * K_r) + 5 * K_r + 5 * L := by
            ring
        _ ≤ (1 / 100 : ℝ) * (D : ℝ) * L + (30 + 6 * K_r) * (N : ℝ) := by
            linarith only [hDKr, h5Kr, hL_le_6N, hKr_pos, hN_pos]
    have h2 : (M : ℝ) * Real.log 2 ≤ (N : ℝ) := by
      have ht := log_two_le_one
      calc (M : ℝ) * Real.log 2 ≤ (M : ℝ) * 1 :=
            mul_le_mul_of_nonneg_left ht (Nat.cast_nonneg M)
        _ ≤ (N : ℝ) := by linarith only [hM_le_NR]
    linarith only [h1, h2, hlog_B₀]
  -- Bound 4: `Real.log E`
  have hE_pos : 0 < E := by rw [hE_eq]; positivity
  have hlog_E :
      Real.log E ≤ (-697 / 300 : ℝ) * (D : ℝ) * L + (31 + 13 * K_r) * (N : ℝ) := by
    rw [hE_eq,
      Real.log_mul (by positivity) (by positivity),
      Real.log_mul (by positivity) (ne_of_gt hB₀_pos),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow, Real.log_pow]
    have hlog_2rN : Real.log (2 * (r : ℝ) * (N_cal : ℝ)) ≤ K_r + L := by
      have hle : 2 * (r : ℝ) * (N_cal : ℝ) ≤ (8 * (r : ℝ)) * (N : ℝ) := by
        have hNc : (N_cal : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (le_of_lt hN_cal_high)
        nlinarith only [hNc, hr_pos, hN_pos]
      have h1 := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hle
      rw [Real.log_mul (by positivity) (ne_of_gt hN_pos)] at h1
      exact h1
    have h1 :
        Real.log 2 + ((a_mult + 4 : ℕ) : ℝ) * Real.log (2 * (r : ℝ) * (N_cal : ℝ)) ≤
          (1 / 100 : ℝ) * (D : ℝ) * L + (25 + 5 * K_r) * (N : ℝ) := by
      have ha4 : ((a_mult + 4 : ℕ) : ℝ) ≤ (1 / 100 : ℝ) * (D : ℝ) + 4 := by
        push_cast; linarith only [ha_le]
      have hpos_2rN : (1 : ℝ) ≤ 2 * (r : ℝ) * (N_cal : ℝ) := by
        have : 1 ≤ 2 * r * N_cal := Nat.mul_pos (Nat.mul_pos (by decide) hr1) hN_cal1
        exact_mod_cast this
      have hDKr : (D : ℝ) * K_r ≤ (N : ℝ) * K_r :=
        mul_le_mul_of_nonneg_right hD_le_NR (le_of_lt hKr_pos)
      have h4Kr : 4 * K_r ≤ 4 * ((N : ℝ) * K_r) := by nlinarith only [hN1_R, hKr_pos]
      have hlog2 := log_two_le_one
      calc Real.log 2 + ((a_mult + 4 : ℕ) : ℝ) * Real.log (2 * (r : ℝ) * (N_cal : ℝ))
          ≤ 1 + ((1 / 100 : ℝ) * (D : ℝ) + 4) * (K_r + L) :=
            add_le_add hlog2 (mul_le_mul ha4 hlog_2rN (Real.log_nonneg hpos_2rN) (by positivity))
        _ = (1 / 100 : ℝ) * (D : ℝ) * L + 1 + (1 / 100 : ℝ) * ((D : ℝ) * K_r) + 4 * K_r + 4 * L := by
            ring
        _ ≤ (1 / 100 : ℝ) * (D : ℝ) * L + (25 + 5 * K_r) * (N : ℝ) := by
            linarith only [hN1_R, hDKr, h4Kr, hL_le_6N, hKr_pos, hN_pos]
    have h2 :
        ((3 * D : ℕ) : ℝ) * Real.log ((4 * (M : ℝ)) / (N_cal : ℝ)) ≤
          (-5 / 2 : ℝ) * (D : ℝ) * L + 6 * (N : ℝ) := by
      have hratio_le : (4 * (M : ℝ)) / (N_cal : ℝ) ≤ (4 * (M : ℝ)) / (N : ℝ) :=
        div_le_div_of_nonneg_left (by positivity) hN_pos (by exact_mod_cast hN_cal_low)
      have hlog_ratio : Real.log ((4 * (M : ℝ)) / (N_cal : ℝ)) ≤ 2 - (5 / 6 : ℝ) * L := by
        have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hratio_le
        rw [Real.log_div (by positivity) (ne_of_gt hN_pos),
          Real.log_mul (by norm_num) (ne_of_gt hM_pos)] at hl
        have h4 := log_four_le_two
        dsimp [L] at hlog_M ⊢
        linarith only [hl, h4, hlog_M]
      push_cast
      calc 3 * (D : ℝ) * Real.log ((4 * (M : ℝ)) / (N_cal : ℝ))
          ≤ 3 * (D : ℝ) * (2 - (5 / 6 : ℝ) * L) :=
            mul_le_mul_of_nonneg_left hlog_ratio (by positivity)
        _ = (-5 / 2 : ℝ) * (D : ℝ) * L + 6 * (D : ℝ) := by ring
        _ ≤ (-5 / 2 : ℝ) * (D : ℝ) * L + 6 * (N : ℝ) := by linarith only [hD_le_NR]
    linarith only [h1, h2, hlog_B₀]
  -- Bound 5: Two-sided `Real.log x₀` bounds
  have hlog_x₀_low :
      ((N_cal : ℝ) / (r : ℝ)) * L - (2 + Real.log (3 * (a : ℝ))) * (N : ℝ) ≤
        Real.log (x₀ : ℝ) := by
    have hpow_low :
        (N : ℝ) ^ N_cal / ((3 * (a : ℝ)) * Real.exp (2 * (N : ℝ))) ≤ (x₀ : ℝ) ^ r := by
      have hfac1 : (Nat.factorial N_cal : ℝ) ≤ (s : ℝ) * (Nat.factorial n₀ : ℝ) := by
        have hs1 : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
        have hfn : (Nat.factorial N_cal : ℝ) ≤ (Nat.factorial n₀ : ℝ) := by
          exact_mod_cast Nat.factorial_le hn₀_low
        have hfn0 : (0 : ℝ) ≤ (Nat.factorial n₀ : ℝ) := Nat.cast_nonneg _
        nlinarith only [hs1, hfn, hfn0]
      have hstirl := pow_self_le_exp_mul_factorial N_cal
      have hNNc : (N : ℝ) ^ N_cal ≤ (N_cal : ℝ) ^ N_cal :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hN_cal_low) N_cal
      have hexp_le : Real.exp (N_cal : ℝ) ≤ Real.exp (2 * (N : ℝ)) := by
        refine Real.exp_le_exp.mpr ?_
        exact_mod_cast (le_of_lt hN_cal_high)
      have hfac_low :
          (N : ℝ) ^ N_cal ≤ Real.exp (2 * (N : ℝ)) * ((3 * (a : ℝ) / 2) * (x₀ : ℝ) ^ r) := by
        calc (N : ℝ) ^ N_cal ≤ (N_cal : ℝ) ^ N_cal := hNNc
          _ ≤ Real.exp (N_cal : ℝ) * (Nat.factorial N_cal : ℝ) := hstirl
          _ ≤ Real.exp (2 * (N : ℝ)) * ((s : ℝ) * (Nat.factorial n₀ : ℝ)) :=
              mul_le_mul hexp_le hfac1 (by positivity) (by positivity)
          _ ≤ Real.exp (2 * (N : ℝ)) * ((3 * (a : ℝ) / 2) * (x₀ : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left hx₀_high (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have hexp_p := Real.exp_pos (2 * (N : ℝ))
      have hpow_nn : (0 : ℝ) ≤ (x₀ : ℝ) ^ r := by positivity
      have hhalf_le : (3 * (a : ℝ) / 2) * (x₀ : ℝ) ^ r ≤ (3 * (a : ℝ)) * (x₀ : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right (by linarith only [ha_pos]) hpow_nn
      calc (N : ℝ) ^ N_cal
          ≤ Real.exp (2 * (N : ℝ)) * ((3 * (a : ℝ) / 2) * (x₀ : ℝ) ^ r) := hfac_low
        _ ≤ Real.exp (2 * (N : ℝ)) * ((3 * (a : ℝ)) * (x₀ : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left hhalf_le (le_of_lt hexp_p)
        _ = (x₀ : ℝ) ^ r * (3 * (a : ℝ) * Real.exp (2 * (N : ℝ))) := by ring
    have hlog_pow := (Real.log_le_log_iff (by positivity) (pow_pos hx₀_pos r)).mpr hpow_low
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by positivity) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at hlog_pow
    have hlog3a_nonneg : 0 ≤ Real.log (3 * (a : ℝ)) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      linarith
    have h3a_N : Real.log (3 * (a : ℝ)) ≤ Real.log (3 * (a : ℝ)) * (N : ℝ) :=
      le_mul_of_one_le_right hlog3a_nonneg hN1_R
    have hr_log : (N_cal : ℝ) * L - (2 + Real.log (3 * (a : ℝ))) * (N : ℝ) ≤
        (r : ℝ) * Real.log (x₀ : ℝ) := by
      dsimp [L] at hlog_pow ⊢
      linarith only [hlog_pow, h3a_N]
    have hdiv_r :
        ((N_cal : ℝ) * L - (2 + Real.log (3 * (a : ℝ))) * (N : ℝ)) / (r : ℝ) ≤
          Real.log (x₀ : ℝ) := by
      rw [div_le_iff₀ hr_pos]
      linarith only [hr_log]
    have herr_div :
        ((2 + Real.log (3 * (a : ℝ))) * (N : ℝ)) / (r : ℝ) ≤
          (2 + Real.log (3 * (a : ℝ))) * (N : ℝ) :=
      div_le_self (by positivity) hr1_R
    calc ((N_cal : ℝ) / (r : ℝ)) * L - (2 + Real.log (3 * (a : ℝ))) * (N : ℝ)
        ≤ ((N_cal : ℝ) * L - (2 + Real.log (3 * (a : ℝ))) * (N : ℝ)) / (r : ℝ) := by
          rw [sub_div, mul_div_right_comm]
          linarith only [herr_div]
      _ ≤ Real.log (x₀ : ℝ) := hdiv_r
  have hlog_x₀_high :
      Real.log (x₀ : ℝ) ≤
        (101 / 100 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L +
          (21 + Real.log (2 * (s : ℝ))) * (N : ℝ) := by
    have hpow_high : (x₀ : ℝ) ^ r ≤ (2 * (s : ℝ)) * (n₀ : ℝ) ^ n₀ := by
      have hfac_up : (Nat.factorial n₀ : ℝ) ≤ (n₀ : ℝ) ^ n₀ := by
        exact_mod_cast factorial_le_pow_self hn₀1
      have ha1 : (1 : ℝ) ≤ (a : ℝ) := by exact_mod_cast ha
      have h1 : ((a : ℝ) / 2) * (x₀ : ℝ) ^ r ≤ (s : ℝ) * (n₀ : ℝ) ^ n₀ :=
        hx₀_low.trans (mul_le_mul_of_nonneg_left hfac_up (by positivity))
      have h2 : (1 / 2 : ℝ) * (x₀ : ℝ) ^ r ≤ ((a : ℝ) / 2) * (x₀ : ℝ) ^ r :=
        mul_le_mul_of_nonneg_right (by linarith only [ha1]) (by positivity)
      linarith only [h1, h2]
    have hlog_pow := (Real.log_le_log_iff (pow_pos hx₀_pos r) (by positivity)).mpr hpow_high
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_pow
    have hlog2s_nonneg : 0 ≤ Real.log (2 * (s : ℝ)) := by
      refine Real.log_nonneg ?_
      have : (1 : ℝ) ≤ (s : ℝ) := by exact_mod_cast hs
      linarith
    have h2s_N : Real.log (2 * (s : ℝ)) ≤ Real.log (2 * (s : ℝ)) * (N : ℝ) :=
      le_mul_of_one_le_right hlog2s_nonneg hN1_R
    have hn₀_log_le :
        (n₀ : ℝ) * Real.log (n₀ : ℝ) ≤ (101 / 100 : ℝ) * (N_cal : ℝ) * L + 21 * (N : ℝ) := by
      have hNc_le : (N_cal : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (le_of_lt hN_cal_high)
      calc (n₀ : ℝ) * Real.log (n₀ : ℝ)
          ≤ ((101 / 100 : ℝ) * (N_cal : ℝ) + 2) * (L + 2) :=
            mul_le_mul hn₀_sub hlog_n₀ (Real.log_nonneg (by exact_mod_cast hn₀1)) (by positivity)
        _ = (101 / 100 : ℝ) * (N_cal : ℝ) * L + (202 / 100 : ℝ) * (N_cal : ℝ) + 2 * L + 4 := by
            ring
        _ ≤ (101 / 100 : ℝ) * (N_cal : ℝ) * L + 21 * (N : ℝ) := by
            linarith only [hNc_le, hL_le_6N, hN1_R]
    have hr_log :
        (r : ℝ) * Real.log (x₀ : ℝ) ≤
          (101 / 100 : ℝ) * (N_cal : ℝ) * L + (21 + Real.log (2 * (s : ℝ))) * (N : ℝ) := by
      linarith only [hlog_pow, h2s_N, hn₀_log_le]
    have hdiv_r :
        Real.log (x₀ : ℝ) ≤
          ((101 / 100 : ℝ) * (N_cal : ℝ) * L + (21 + Real.log (2 * (s : ℝ))) * (N : ℝ)) / (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]
      linarith only [hr_log]
    have herr_div :
        ((21 + Real.log (2 * (s : ℝ))) * (N : ℝ)) / (r : ℝ) ≤
          (21 + Real.log (2 * (s : ℝ))) * (N : ℝ) :=
      div_le_self (by positivity) hr1_R
    calc Real.log (x₀ : ℝ)
        ≤ ((101 / 100 : ℝ) * (N_cal : ℝ) * L + (21 + Real.log (2 * (s : ℝ))) * (N : ℝ)) / (r : ℝ) :=
          hdiv_r
      _ ≤ (101 / 100 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L +
            (21 + Real.log (2 * (s : ℝ))) * (N : ℝ) := by
          rw [add_div]
          have hfirst :
              ((101 / 100 : ℝ) * (N_cal : ℝ) * L) / (r : ℝ) =
                (101 / 100 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L := by ring
          rw [hfirst]
          linarith only [herr_div]
  -- Master constant and shared final threshold
  set C_master : ℝ :=
    120 + 20 * K_r + Real.log (3 * (a : ℝ)) + Real.log (2 * (s : ℝ)) + |Real.log (8 * C₀ / (a : ℝ))|
  have hlog3a_nn : 0 ≤ Real.log (3 * (a : ℝ)) :=
    Real.log_nonneg (by linarith only [ha_pos, (by exact_mod_cast ha : (1 : ℝ) ≤ (a : ℝ))])
  have hlog2s_nn : 0 ≤ Real.log (2 * (s : ℝ)) :=
    Real.log_nonneg (by linarith only [hs_pos, (by exact_mod_cast hs : (1 : ℝ) ≤ (s : ℝ))])
  have hNL_ge : 30 * (r : ℝ) * (C_master + 2) * (N : ℝ) ≤ (N : ℝ) * L := by
    have h1 : 30 * (r : ℝ) * (C_master + 2) ≤ L := by
      dsimp [C_master, K_r, L] at hN_log ⊢
      linarith only [hN_log]
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hN_pos)
    linarith only [hm]
  have hNc_ge_N : (N : ℝ) ≤ (N_cal : ℝ) := by exact_mod_cast hN_cal_low
  have hmain_decay :
      -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) + C_master * (N : ℝ) ≤ -2 * (N : ℝ) := by
    have hdiv := (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 30 * (r : ℝ))).mpr hNL_ge
    have hsimp :
        (30 * (r : ℝ) * (C_master + 2) * (N : ℝ)) / (30 * (r : ℝ)) = (C_master + 2) * (N : ℝ) := by
      field_simp [ne_of_gt hr_pos]
    rw [hsimp] at hdiv
    have hrw : -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) = -(((N : ℝ) * L) / (30 * (r : ℝ))) := by
      ring
    rw [hrw]
    linarith only [hdiv]
  -- Term 1: `4 * Z * x₀ * B_mat * ρ < 1 / 2`
  have hρ_pos : 0 < ρ := by rw [hρ_eq]; positivity
  have hT1_lt : 4 * Z * (x₀ : ℝ) * B_mat * ρ < (1 : ℝ) / 2 := by
    have hT1_pos : 0 < 4 * Z * (x₀ : ℝ) * B_mat * ρ := by positivity
    have hT1_rw :
        4 * Z * (x₀ : ℝ) * B_mat * ρ =
          Z * B_mat * ((8 * C₀ / (a : ℝ)) * (4 * (N : ℝ)) ^ M / (x₀ : ℝ)) := by
      rw [hρ_eq]
      field_simp [ne_of_gt hx₀_pos]
      ring
    have hlog_T1 : Real.log (4 * Z * (x₀ : ℝ) * B_mat * ρ) ≤ -2 := by
      rw [hT1_rw,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (ne_of_gt hZ_pos) (ne_of_gt hBmat_pos),
        Real.log_div (by positivity) (ne_of_gt hx₀_pos),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      have hlog_4N : (M : ℝ) * Real.log (4 * (N : ℝ)) ≤ 8 * (N : ℝ) := by
        rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)]
        have h4 := log_four_le_two
        dsimp [L] at hML_le_6N
        calc (M : ℝ) * (Real.log 4 + Real.log (N : ℝ))
            ≤ (M : ℝ) * (2 + Real.log (N : ℝ)) :=
              mul_le_mul_of_nonneg_left (by linarith) (Nat.cast_nonneg M)
          _ = 2 * (M : ℝ) + (M : ℝ) * L := by dsimp [L]; ring
          _ ≤ 8 * (N : ℝ) := by linarith only [hM_le_NR, hML_le_6N]
      have hlog_8C0 : Real.log (8 * C₀ / (a : ℝ)) ≤ |Real.log (8 * C₀ / (a : ℝ))| * (N : ℝ) := by
        calc Real.log (8 * C₀ / (a : ℝ)) ≤ |Real.log (8 * C₀ / (a : ℝ))| := le_abs_self _
          _ = |Real.log (8 * C₀ / (a : ℝ))| * 1 := (mul_one _).symm
          _ ≤ |Real.log (8 * C₀ / (a : ℝ))| * (N : ℝ) :=
              mul_le_mul_of_nonneg_left hN1_R (abs_nonneg _)
      have hD_slope1 :
          ((101 / 100 : ℝ) + (106 / 600 : ℝ)) * (D : ℝ) * L - ((N_cal : ℝ) / (r : ℝ)) * L ≤
            -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_upper (le_of_lt hL_pos)
        have hNc_mul : ((N : ℝ) / (r : ℝ)) * L ≤ ((N_cal : ℝ) / (r : ℝ)) * L :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNc_ge_N (le_of_lt hr_pos))
            (le_of_lt hL_pos)
        have h1 :
            ((101 / 100 : ℝ) + (106 / 600 : ℝ)) * (4 * (N_cal : ℝ) / (5 * (r : ℝ))) * L -
                ((N_cal : ℝ) / (r : ℝ)) * L =
              -(19 / 375 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) := by ring
        have h2 :
            -(19 / 375 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(19 / 375 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(19 / 375 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 30 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        linarith only [hD_mul, hNc_mul, h1, h2]
      have herr_le1 :
          (35 + 5 * K_r) * (N : ℝ) + (31 + 14 * K_r) * (N : ℝ) +
              |Real.log (8 * C₀ / (a : ℝ))| * (N : ℝ) + 8 * (N : ℝ) +
              (2 + Real.log (3 * (a : ℝ))) * (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            (35 + 5 * K_r) + (31 + 14 * K_r) + |Real.log (8 * C₀ / (a : ℝ))| + 8 +
              (2 + Real.log (3 * (a : ℝ))) ≤ C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog_Z, hlog_Bmat, hlog_8C0, hlog_4N, hlog_x₀_low, hD_slope1, herr_le1, hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T1
    rw [Real.exp_log hT1_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_two_lt_half
  -- Term 2: `Z * x₀ * E < 1 / 2`
  have hT2_lt : Z * (x₀ : ℝ) * E < (1 : ℝ) / 2 := by
    have hT2_pos : 0 < Z * (x₀ : ℝ) * E := by positivity
    have hlog_T2 : Real.log (Z * (x₀ : ℝ) * E) ≤ -2 := by
      rw [Real.log_mul (by positivity) (ne_of_gt hE_pos),
        Real.log_mul (ne_of_gt hZ_pos) (ne_of_gt hx₀_pos)]
      have hD_slope2 :
          (101 / 100 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L +
              ((101 / 100 : ℝ) + (-697 / 300 : ℝ)) * (D : ℝ) * L ≤
            -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) + 8 * (N : ℝ) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_lower (le_of_lt hL_pos)
        have hNc_mul : ((N : ℝ) / (r : ℝ)) * L ≤ ((N_cal : ℝ) / (r : ℝ)) * L :=
          mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNc_ge_N (le_of_lt hr_pos))
            (le_of_lt hL_pos)
        have h1 :
            (101 / 100 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L +
                ((101 / 100 : ℝ) + (-697 / 300 : ℝ)) * (4 * (N_cal : ℝ) / (5 * (r : ℝ)) - 1) * L =
              -(61 / 1500 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) + (197 / 150 : ℝ) * L := by ring
        have h2 :
            -(61 / 1500 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(61 / 1500 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(61 / 1500 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 30 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        have h197L : (197 / 150 : ℝ) * L ≤ 8 * (N : ℝ) := by linarith only [hL_le_6N, hN_pos]
        linarith only [hD_mul, hNc_mul, h1, h2, h197L]
      have herr_le2 :
          (35 + 5 * K_r) * (N : ℝ) + (21 + Real.log (2 * (s : ℝ))) * (N : ℝ) +
              (31 + 13 * K_r) * (N : ℝ) + 8 * (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            (35 + 5 * K_r) + (21 + Real.log (2 * (s : ℝ))) + (31 + 13 * K_r) + 8 ≤ C_master := by
          have habs_nn : 0 ≤ |Real.log (8 * C₀ / (a : ℝ))| := abs_nonneg _
          dsimp [C_master]
          linarith only [hKr_pos, hlog3a_nn, habs_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog_Z, hlog_x₀_high, hlog_E, hD_slope2, herr_le2, hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T2
    rw [Real.exp_log hT2_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_two_lt_half
  exact ⟨hT1_lt, hT2_lt⟩

/-- **Proposition 2.2 (`prop:repulsion`, `κ = 2, m = 4, M = ⌊N^{1/6}⌋`) — Subinterval Repulsion Bound**:
For any subinterval `[N_cal, N_cal + H)` (`N ≤ N_cal < 2N`, `H = (N + 99) / 100`) and any strictly
increasing 4-tuple of `r`-multiples `r ≤ β₀ < β₁ < β₂ < β₃ ≤ M`, the set `A` of `n₀` in the
subinterval such that `n₀` and all `n₀ - β_i` belong to `depressedSolutions r s a C₀ N` has
cardinality at most `600 * N / M^5`. -/
theorem prop22_repulsion_card_bound_m4
    {r s a N N_cal M : ℕ}
    {C₀ : ℝ} (hr : 2 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a) (hC₀ : 0 < C₀)
    {X_min : ℕ} (hX_min : 2 * C₀ + 2 < (X_min : ℝ))
    (hN_Xmin : ((a : ℝ) + C₀) * (X_min : ℝ) ^ r < (N : ℝ))
    (hM_low : 200 * r ≤ M)
    (hM_rpow : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6))
    (hN_log : 30 * (r : ℝ) *
      (122 + 20 * Real.log (8 * (r : ℝ)) + Real.log (3 * (a : ℝ)) +
        Real.log (2 * (s : ℝ)) + |Real.log (8 * C₀ / (a : ℝ))|) ≤ Real.log (N : ℝ))
    (hN_cal_low : N ≤ N_cal) (hN_cal_high : N_cal < 2 * N)
    (β : Fin 4 → ℕ) (hβ_strict : StrictMono β)
    (hβ_prop : ∀ i : Fin 4, r ∣ β i ∧ r ≤ β i ∧ β i ≤ M)
    (A : Finset ℕ)
    (hA_sub : ∀ n ∈ A,
      N_cal ≤ n ∧ n < N_cal + (N + 99) / 100 ∧
      n ∈ depressedSolutions r s a C₀ N ∧
      ∀ i : Fin 4, n - β i ∈ depressedSolutions r s a C₀ N) :
    (A.card : ℝ) ≤ (600 * (N : ℝ)) / ((M : ℝ) ^ 5) := by
  classical
  by_contra hgt
  have hgt_R : (600 * (N : ℝ)) / ((M : ℝ) ^ 5) < (A.card : ℝ) := not_le.mp hgt
  have hgt_Q : (600 * (N : ℚ)) / ((M : ℚ) ^ 5) < (A.card : ℚ) := by
    have hcast : (((600 * (N : ℚ)) / ((M : ℚ) ^ 5) : ℚ) : ℝ) < ((A.card : ℚ) : ℝ) := by
      simpa using hgt_R
    exact Rat.cast_lt.mp hcast
  -- Numeric bounds on `M`, `N`, `N_cal`, and `D = (4 * N_cal) / (5 * r)`
  have hM1 : 1 ≤ M := by omega
  have hM400 : 400 ≤ M := by omega
  have hM6_le_N : M ^ 6 ≤ N := by
    have hN_nonneg : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hpow6 : ((M : ℝ) ^ 6) ≤ (((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 6) :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) hM_rpow 6
    have hrpow6 : (((N : ℝ) ^ ((1 : ℝ) / 6)) ^ 6) = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_nonneg]
      norm_num
    rw [hrpow6] at hpow6
    exact_mod_cast hpow6
  have hrM_le_N : 200 * r * 100 * M ≤ N_cal := by
    have h1 : 100 ≤ M ^ 4 := by
      calc 100 ≤ 400 ^ 1 := by decide
        _ ≤ M ^ 1 := Nat.pow_le_pow_left hM400 1
        _ ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
    have h2 : 200 * r * 100 * M ≤ M * M ^ 4 * M := by
      calc 200 * r * 100 * M = (200 * r) * 100 * M := by ring
        _ ≤ M * M ^ 4 * M := Nat.mul_le_mul_right M (Nat.mul_le_mul hM_low h1)
    have h3 : M * M ^ 4 * M = M ^ 6 := by ring
    omega
  set D : ℕ := (4 * N_cal) / (5 * r)
  have h10M_le_D : 10 * M ≤ D := by
    dsimp [D]
    have h1 : 10 * M * (5 * r) ≤ 4 * N_cal := by
      calc 10 * M * (5 * r) = 50 * (r * M) := by ring
        _ ≤ 80000 * (r * M) := Nat.mul_le_mul_right _ (by decide)
        _ = 4 * (200 * r * 100 * M) := by ring
        _ ≤ 4 * N_cal := Nat.mul_le_mul_left 4 hrM_le_N
    exact (Nat.le_div_iff_mul_le (by omega : 0 < 5 * r)).mpr h1
  have h13_le_D : 13 ≤ D := by omega
  have h8M_le_Ncal : 8 * M ≤ N_cal := by
    have : 8 * M ≤ 200 * r * 100 * M := by
      calc 8 * M ≤ 200 * 2 * 100 * M := by omega
        _ ≤ 200 * r * 100 * M :=
            Nat.mul_le_mul_right M (Nat.mul_le_mul_right 100 (Nat.mul_le_mul_left 200 hr))
    omega
  have hA_range : ∀ n ∈ A, N_cal ≤ n ∧ n < 2 * N_cal := by
    intro n hn
    obtain ⟨h1, h2, _, _⟩ := hA_sub n hn
    have hN400 : 400 ≤ N := by
      have : 400 ≤ M ^ 6 := le_trans hM400 (Nat.le_self_pow (by decide) M)
      omega
    exact ⟨h1, by omega⟩
  -- Step 1: Construct initial Padé polynomials via Lemma 3.2
  have hβ_low2 : ∀ i : Fin 4, 2 ≤ β i := fun i => le_trans hr (hβ_prop i).2.1
  have hβ_highM : ∀ i : Fin 4, β i ≤ M := fun i => (hβ_prop i).2.2
  let B_full : Fin 5 → ℕ := Fin.cases 0 (fun i => β i - 1)
  let B₀ : ℚ := ((4 ^ M * r * (4 * r ^ 6 * M) ^ D : ℕ) : ℚ)
  obtain ⟨P_full, hP_deg, ⟨i_nz, hi_nz⟩, hP_coeff, hvanish, hrCoeff, _⟩ :=
    lemma32_exists_initial_pade_m4 hr (by omega : r ≤ M) h13_le_D β hβ_low2 hβ_highM
  -- Step 2: Restrict to active nonzero support `S_finset ⊆ Fin 5` (`1 ≤ q ≤ 5`)
  let S_finset : Finset (Fin 5) := Finset.univ.filter fun i => P_full i ≠ 0
  set q : ℕ := S_finset.card
  have hq_pos : 1 ≤ q := by
    have hmem : i_nz.succ ∈ S_finset :=
      Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi_nz⟩
    exact Finset.card_pos.mpr ⟨i_nz.succ, hmem⟩
  have hq_le : q ≤ 5 :=
    (Finset.card_le_univ S_finset).trans (by simp)
  let emb : Fin q ↪o Fin 5 := S_finset.orderEmbOfFin rfl
  let B_sub : Fin q → ℕ := fun s_idx => B_full (emb s_idx)
  let P_sub : Fin q → Polynomial ℤ := fun s_idx => P_full (emb s_idx)
  have hBfull_inj : Function.Injective B_full := by
    intro u v
    refine Fin.cases ?_ (fun i => ?_) u
    · refine Fin.cases (fun _ => rfl) (fun j huv => ?_) v
      dsimp [B_full] at huv
      have := hβ_low2 j
      omega
    · refine Fin.cases (fun huv => ?_) (fun j huv => ?_) v
      · dsimp [B_full] at huv
        have := hβ_low2 i
        omega
      · dsimp [B_full] at huv
        have hbi := hβ_low2 i
        have hbj := hβ_low2 j
        have heq_β : β i = β j := by omega
        exact congr_arg Fin.succ (hβ_strict.injective heq_β)
  have hBsub_inj : Function.Injective B_sub := hBfull_inj.comp emb.injective
  have hBsub_le_M : ∀ s_idx : Fin q, B_sub s_idx ≤ M := by
    intro s_idx
    dsimp [B_sub]
    refine Fin.cases (Nat.zero_le M) (fun i => ?_) (emb s_idx)
    simp only [B_full, Fin.cases_succ]
    have := hβ_highM i
    omega
  have hPsub_ne : ∀ s_idx : Fin q, P_sub s_idx ≠ 0 := by
    intro s_idx
    have hmem := Finset.orderEmbOfFin_mem S_finset rfl s_idx
    exact (Finset.mem_filter.mp hmem).2
  have hR_sub_eq :
      (∑ s_idx : Fin q,
        polyToPS ((P_sub s_idx).map (Int.castRingHom ℚ)) * omegaSeries r (B_sub s_idx)) =
      ∑ i : Fin 5,
        polyToPS ((P_full i).map (Int.castRingHom ℚ)) * omegaSeries r (B_full i) := by
    have hbij :
        (∑ s_idx : Fin q,
          polyToPS ((P_sub s_idx).map (Int.castRingHom ℚ)) * omegaSeries r (B_sub s_idx)) =
        ∑ i ∈ S_finset,
          polyToPS ((P_full i).map (Int.castRingHom ℚ)) * omegaSeries r (B_full i) := by
      refine Finset.sum_bij (fun s_idx _ => emb s_idx) ?_ ?_ ?_ ?_
      · intro s_idx _
        exact Finset.orderEmbOfFin_mem S_finset rfl s_idx
      · intro s1 _ s2 _ h12
        exact emb.injective h12
      · intro i hi
        have hrange : (Set.range emb) = (S_finset : Set (Fin 5)) :=
          Finset.range_orderEmbOfFin S_finset rfl
        have hi_range : i ∈ Set.range emb := by rwa [hrange]
        obtain ⟨s_idx, rfl⟩ := hi_range
        exact ⟨s_idx, Finset.mem_univ s_idx, rfl⟩
      · intro s_idx _
        rfl
    rw [hbij]
    refine Finset.sum_subset (Finset.subset_univ _) fun i _ hi_not => ?_
    have hP0 : P_full i = 0 := by
      simpa [S_finset] using hi_not
    simp [hP0]
  -- Step 3: Apply Proposition 2.4 (`prop24_good_rationals_algebraic_core`)
  obtain ⟨n₀, hn₀_mem, ha_mult_bound, k_sel, _hk_strict, hk_det, hk_denom, hk_upper⟩ :=
    prop24_good_rationals_algebraic_core hr hM1 hq_pos hq_le h10M_le_D hM6_le_N h8M_le_Ncal
      B_sub hBsub_inj hBsub_le_M P_sub hPsub_ne (fun s_idx => hP_deg (emb s_idx))
      B₀ (by dsimp [B₀]; positivity) (fun s_idx v => hP_coeff (emb s_idx) v)
      A hA_range hgt_Q
  generalize ((deltaTilde (polyT r M) (fun s_idx => polyTA (B_sub s_idx) M) P_sub).map (Int.castRingHom ℚ)).rootMultiplicity (1 / (n₀ : ℚ)) = a_mult at ha_mult_bound k_sel _hk_strict hk_det hk_denom hk_upper
  let Pmat : Matrix (Fin q) (Fin q) ℚ :=
    Matrix.of fun s_idx j =>
      (padeAngle (polyT r M) (polyTA (B_sub s_idx) M) (P_sub s_idx) (k_sel j : ℕ)).eval (1 / (n₀ : ℚ))
  -- Step 4: Extract depressed witnesses at `n₀` and `n₀ - β_i` and apply Lemma 2.3 + remainder bound
  obtain ⟨hn₀_low, _hn₀_sub_nat, hn₀_dep, hn₀_shifts⟩ := hA_sub n₀ hn₀_mem
  have hn₀_high : n₀ < 2 * N_cal := (hA_range n₀ hn₀_mem).2
  have hn₀_4N : n₀ < 4 * N := by omega
  have hn₀_mem_dep := (Finset.mem_filter.mp hn₀_dep).2
  obtain ⟨x₀, hx₀1, hx₀_eq⟩ := hn₀_mem_dep
  have hn₀_gt_Xmin : ((a : ℝ) + C₀) * (X_min : ℝ) ^ r < (n₀ : ℝ) := by
    have : (N : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (le_trans hN_cal_low hn₀_low)
    linarith
  obtain ⟨_hx₀_gt_Xmin, hx₀_low_sand, hx₀_high_sand⟩ :=
    depressed_witness_properties hr hs ha hC₀ hX_min hn₀_gt_Xmin hx₀1 hx₀_eq
  have hshift_wit : ∀ i : Fin 4,
      ∃ x_i : ℕ, 1 ≤ x_i ∧ x_i ≤ x₀ ∧
        |(s : ℝ) * (Nat.factorial (n₀ - β i) : ℝ) - (a : ℝ) * (x_i : ℝ) ^ r| ≤
          C₀ * (x_i : ℝ) ^ (r - 2) := by
    intro i
    have hmem_i := Finset.mem_filter.mp (hn₀_shifts i)
    have hni_ge_N : N ≤ n₀ - β i := (Finset.mem_Ico.mp hmem_i.1).1
    obtain ⟨x_i, hxi1, hxi_eq⟩ := hmem_i.2
    have hni_gt_Xmin : ((a : ℝ) + C₀) * (X_min : ℝ) ^ r < ((n₀ - β i : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ ((n₀ - β i : ℕ) : ℝ) := by exact_mod_cast hni_ge_N
      linarith
    obtain ⟨hxi_gt_Xmin, _, _⟩ :=
      depressed_witness_properties hr hs ha hC₀ hX_min hni_gt_Xmin hxi1 hxi_eq
    have hxi_large : 2 * C₀ + 2 < (x_i : ℝ) :=
      lt_trans hX_min (by exact_mod_cast hxi_gt_Xmin)
    have hxi_le_x₀ : x_i ≤ x₀ :=
      depressed_witness_mono hr hs ha hC₀ (Nat.sub_le n₀ (β i)) hxi_large hx₀1 hxi_eq hx₀_eq
    exact ⟨x_i, hxi1, hxi_le_x₀, hxi_eq⟩
  choose x_shift hx_shift1 hx_shift_le hx_shift_eq using hshift_wit
  let p_full : Fin 5 → ℕ :=
    Fin.cases x₀ (fun i => n₀ ^ (β i / r) * x_shift i)
  let p_sub : Fin q → ℕ := fun s_idx => p_full (emb s_idx)
  let ω_sub : Fin q → ℝ := fun s_idx => omegaReal r (B_sub s_idx) (1 / (n₀ : ℝ))
  set ρ : ℝ := (2 * C₀ / (a : ℝ)) * (4 * (N : ℝ)) ^ M / (x₀ : ℝ) ^ 2
  have hp_sub_pos : ∀ s_idx : Fin q, 1 ≤ p_sub s_idx := by
    intro s_idx
    dsimp [p_sub]
    refine Fin.cases hx₀1 (fun i => ?_) (emb s_idx)
    simp only [p_full, Fin.cases_succ]
    exact Nat.mul_pos (Nat.one_le_pow _ n₀ (by omega)) (hx_shift1 i)
  have hx₀_pos : (0 : ℝ) < (x₀ : ℝ) := Nat.cast_pos.mpr hx₀1
  have hρ_bound : ∀ s_idx : Fin q, |ω_sub s_idx - (p_sub s_idx : ℝ) / (x₀ : ℝ)| ≤ ρ := by
    intro s_idx
    dsimp [ω_sub, p_sub, B_sub]
    refine Fin.cases ?_ (fun i => ?_) (emb s_idx)
    · simp only [B_full, p_full, Fin.cases_zero]
      rw [omegaReal_zero_B, div_self (ne_of_gt hx₀_pos), sub_self, abs_zero]
      dsimp [ρ]; positivity
    · simp only [B_full, p_full, Fin.cases_succ]
      have hβi := hβ_prop i
      have hβn : β i ≤ n₀ := by
        have := hβi.2.2
        omega
      exact (lemma23_simultaneous_approx hr hs ha hC₀ hβi.1 hβi.2.1 hβi.2.2 hβn hn₀_4N
        hx₀1 (hx_shift1 i) (hx_shift_le i) hx₀_eq (hx_shift_eq i)).2
  have hexact_card :
      (Finset.univ.filter (fun s_idx : Fin q => ω_sub s_idx ≠ (p_sub s_idx : ℝ) / (x₀ : ℝ))).card ≤ 4 := by
    let S_err := Finset.univ.filter (fun s_idx : Fin q => ω_sub s_idx ≠ (p_sub s_idx : ℝ) / (x₀ : ℝ))
    have h0_not_err : ∀ s_idx ∈ S_err, emb s_idx ≠ 0 := by
      intro s_idx hs h0
      have hne := (Finset.mem_filter.mp hs).2
      apply hne
      dsimp [ω_sub, p_sub, B_sub]
      rw [h0]
      simp only [B_full, p_full, Fin.cases_zero]
      rw [omegaReal_zero_B, div_self (ne_of_gt hx₀_pos)]
    have himg_sub : Finset.image emb S_err ⊆ (Finset.univ.erase (0 : Fin 5)) := by
      intro y hy
      obtain ⟨s_idx, hs, rfl⟩ := Finset.mem_image.mp hy
      exact Finset.mem_erase.mpr ⟨h0_not_err s_idx hs, Finset.mem_univ _⟩
    have hcard_eq : (Finset.image emb S_err).card = S_err.card :=
      Finset.card_image_of_injective S_err emb.injective
    have hcard_le := Finset.card_le_card himg_sub
    rw [hcard_eq] at hcard_le
    have herase_card : ((Finset.univ : Finset (Fin 5)).erase (0 : Fin 5)).card = 4 := by
      rw [Finset.card_erase_of_mem (Finset.mem_univ _), Finset.card_univ, Fintype.card_fin]
    change S_err.card ≤ 4
    omega
  -- Step 5: Upper bounds `B_mat` and `E` and application of `support_restricted_chain`
  set Z_nat : ℕ := r ^ (a_mult + 4) * n₀ ^ (D + (a_mult + 4) * M)
  have hZ_pos : 0 < Z_nat :=
    Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  set B_mat_Q : ℚ := (4 * (r : ℚ) * (N_cal : ℚ)) ^ (a_mult + 5) * (2 : ℚ) ^ M * B₀
  have hBmat_bound : ∀ s_idx j : Fin q, |((Pmat s_idx j : ℚ) : ℝ)| ≤ (B_mat_Q : ℝ) := by
    intro s_idx j
    have hQ := hk_upper s_idx j
    have hkj_le : (k_sel j : ℕ) + 1 ≤ a_mult + 5 := by
      have hlt := (k_sel j).isLt
      omega
    have hbase1 : (1 : ℚ) ≤ 4 * (r : ℚ) * (N_cal : ℚ) := by
      have : 1 ≤ 4 * r * N_cal := Nat.mul_pos (Nat.mul_pos (by decide) (by omega)) (by omega)
      exact_mod_cast this
    have hpow_le :
        (4 * (r : ℚ) * (N_cal : ℚ)) ^ ((k_sel j : ℕ) + 1) ≤
          (4 * (r : ℚ) * (N_cal : ℚ)) ^ (a_mult + 5) :=
      pow_le_pow_right₀ hbase1 hkj_le
    have hQ_top : |Pmat s_idx j| ≤ B_mat_Q := by
      dsimp [B_mat_Q]
      refine hQ.trans ?_
      exact mul_le_mul_of_nonneg_right
        (mul_le_mul_of_nonneg_right hpow_le (by positivity))
        (by dsimp [B₀]; positivity)
    rw [← Rat.cast_abs]
    exact Rat.cast_le.mpr hQ_top
  set E_Q : ℚ :=
    2 * (2 * (r : ℚ) * (N_cal : ℚ)) ^ (a_mult + 4) * B₀ * ((4 * (M : ℚ)) / (N_cal : ℚ)) ^ (3 * D)
  have hE_bound : ∀ j : Fin q, |∑ s_idx : Fin q, ((Pmat s_idx j : ℚ) : ℝ) * ω_sub s_idx| ≤ (E_Q : ℝ) := by
    intro j
    simp only [Pmat, Matrix.of_apply]
    have hkj_a4 : (k_sel j : ℕ) ≤ a_mult + 4 := by
      have hlt := (k_sel j).isLt
      omega
    have hkj_O1 : (k_sel j : ℕ) ≤ 3 * D + 1 := by
      have ha_le_D : a_mult ≤ D := by
        have h1 : a_mult ≤ a_mult * M := Nat.le_mul_of_pos_right a_mult hM1
        omega
      omega
    have hvan_sub : ∀ v : ℕ, v < 3 * D + 1 →
        PowerSeries.coeff v
          (∑ s_idx : Fin q,
            polyToPS ((P_sub s_idx).map (Int.castRingHom ℚ)) * omegaSeries r (B_sub s_idx)) = 0 := by
      intro v hv
      rw [hR_sub_eq]
      exact hvanish v hv
    have hr_sub : ∀ v : ℕ, 3 * D + 1 ≤ v →
        |PowerSeries.coeff v
          (∑ s_idx : Fin q,
            polyToPS ((P_sub s_idx).map (Int.castRingHom ℚ)) * omegaSeries r (B_sub s_idx))| ≤
          B₀ * (2 * (M : ℚ)) ^ v := by
      intro v hv
      rw [hR_sub_eq]
      exact hrCoeff v hv
    exact prop24_remainder_real_eval_bound (by omega : 1 ≤ r) hM1 h8M_le_Ncal hn₀_low hn₀_high
      hkj_a4 (Nat.le_succ (3 * D)) hkj_O1 B_sub hBsub_le_M P_sub B₀ (by dsimp [B₀]; positivity)
      hvan_sub hr_sub
  have hchain := support_restricted_chain hq_pos Pmat hk_det Z_nat hZ_pos hk_denom
    p_sub hp_sub_pos ω_sub (x₀ : ℝ) hx₀_pos 4 ρ (B_mat_Q : ℝ) (E_Q : ℝ)
    hexact_card hρ_bound hBmat_bound hE_bound
  have hn₀_sub_R : (n₀ : ℝ) ≤ (101 : ℝ) / 100 * (N_cal : ℝ) + 2 := by
    have hdiv_le : ((N + 99) / 100 : ℕ) ≤ N / 100 + 1 := by omega
    have h1 : n₀ ≤ N_cal + N_cal / 100 + 1 := by omega
    have h100 : 100 * n₀ ≤ 101 * N_cal + 100 := by omega
    have hR : (100 : ℝ) * (n₀ : ℝ) ≤ 101 * (N_cal : ℝ) + 100 := by exact_mod_cast h100
    linarith
  have hcast_Z : (Z_nat : ℝ) = (r : ℝ) ^ (a_mult + 4) * (n₀ : ℝ) ^ (D + (a_mult + 4) * M) := by
    dsimp [Z_nat]; push_cast; rfl
  have hcast_B₀ : (B₀ : ℝ) = (4 : ℝ) ^ M * (r : ℝ) * (4 * (r : ℝ) ^ 6 * (M : ℝ)) ^ D := by
    dsimp [B₀]; push_cast; rfl
  have hcast_Bmat :
      (B_mat_Q : ℝ) =
        (4 * (r : ℝ) * (N_cal : ℝ)) ^ (a_mult + 5) * (2 : ℝ) ^ M * (B₀ : ℝ) := by
    dsimp [B_mat_Q]; push_cast; rfl
  have hcast_E :
      (E_Q : ℝ) =
        2 * (2 * (r : ℝ) * (N_cal : ℝ)) ^ (a_mult + 4) * (B₀ : ℝ) *
          ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (3 * D) := by
    dsimp [E_Q]; push_cast; rfl
  obtain ⟨hT1_lt, hT2_lt⟩ := prop22_asymptotic_contradiction_m4 hr hs ha hC₀
    hM_low hM_rpow hN_cal_low hN_cal_high hn₀_low hn₀_sub_R hn₀_high rfl ha_mult_bound
    hx₀1 hx₀_low_sand hx₀_high_sand hN_log
    hcast_B₀ hcast_Z hcast_Bmat hcast_E rfl
  have hZ_R_pos : (0 : ℝ) < (Z_nat : ℝ) := Nat.cast_pos.mpr hZ_pos
  have h1_le : (1 : ℝ) ≤ (Z_nat : ℝ) * ((4 : ℝ) * (x₀ : ℝ) * (B_mat_Q : ℝ) * ρ + (x₀ : ℝ) * (E_Q : ℝ)) :=
    (div_le_iff₀' hZ_R_pos).mp hchain
  linarith only [h1_le, hT1_lt, hT2_lt]

/-- **Proposition 2.1 (`prop:depressed`, `κ = 2, m = 4, θ = 1/6`) — Complete End-to-End Theorem**:
For every degree `r ≥ 2`, positive integers `s, a ≥ 1`, and `C₀ > 0`, there exists an explicit
constant `C_bound > 0` depending only on `(r, s, a, C₀)` such that for **every** `N ≥ 1`,
`#{N ≤ n < 2N : ∃ x ≥ 1, |s * n! - a * x^r| ≤ C₀ * x^{r - 2}} ≤ C_bound * N^{5 / 6}`. -/
theorem proposition_2_1_kappa2_end_to_end
    (r s a : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a)
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((depressedSolutions r s a C₀ N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((5 : ℝ) / 6) := by
  classical
  -- Explicit thresholds depending only on `(r, s, a, C₀)`
  let X_min : ℕ := Nat.ceil (2 * C₀) + 3
  have hX_min : 2 * C₀ + 2 < (X_min : ℝ) := by
    dsimp [X_min]
    push_cast
    have := Nat.le_ceil (2 * C₀)
    linarith
  let L_req : ℝ :=
    30 * (r : ℝ) *
      (122 + 20 * Real.log (8 * (r : ℝ)) + Real.log (3 * (a : ℝ)) +
        Real.log (2 * (s : ℝ)) + |Real.log (8 * C₀ / (a : ℝ))|)
  let N₀ : ℕ :=
    max ((200 * r) ^ 6)
      (max (Nat.ceil (((a : ℝ) + C₀) * (X_min : ℝ) ^ r) + 1)
        (Nat.ceil (Real.exp L_req) + 1))
  let C_asymp : ℝ := (4 * (r : ℝ)) + ((4 * r + 1 : ℕ) : ℝ) * 122402
  let C_bound : ℝ := max C_asymp ((N₀ : ℝ) + 1)
  have hC_asymp_pos : 0 < C_asymp := by dsimp [C_asymp]; positivity
  have hC_bound_pos : 0 < C_bound := lt_of_lt_of_le hC_asymp_pos (le_max_left _ _)
  refine ⟨C_bound, hC_bound_pos, ?_⟩
  intro N hN1
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  by_cases hN_large : N₀ ≤ N
  · -- Large `N ≥ N₀`: full Padé-repulsion + tuple pigeonhole proof
    have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN_M6 : (200 * r) ^ 6 ≤ N := le_trans (le_max_left _ _) hN_large
    have hN_X : Nat.ceil (((a : ℝ) + C₀) * (X_min : ℝ) ^ r) + 1 ≤ N :=
      le_trans (le_trans (le_max_left _ _) (le_max_right _ _)) hN_large
    have hN_exp : Nat.ceil (Real.exp L_req) + 1 ≤ N :=
      le_trans (le_trans (le_max_right _ _) (le_max_right _ _)) hN_large
    have hN_Xmin : ((a : ℝ) + C₀) * (X_min : ℝ) ^ r < (N : ℝ) := by
      have h1 := Nat.le_ceil (((a : ℝ) + C₀) * (X_min : ℝ) ^ r)
      have h2 : (Nat.ceil (((a : ℝ) + C₀) * (X_min : ℝ) ^ r) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast hN_X
      linarith
    have hN_log : L_req ≤ Real.log (N : ℝ) := by
      have h1 := Nat.le_ceil (Real.exp L_req)
      have h2 : (Nat.ceil (Real.exp L_req) : ℝ) + 1 ≤ (N : ℝ) := by exact_mod_cast hN_exp
      have hexp_le : Real.exp L_req ≤ (N : ℝ) := by linarith
      have hlog := (Real.log_le_log_iff (Real.exp_pos L_req) hN_pos).mpr hexp_le
      rwa [Real.log_exp] at hlog
    let M : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 6))
    have hrpow_nonneg : (0 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by positivity
    have hM_rpow : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := Nat.floor_le hrpow_nonneg
    have hrpow_lt_M1 : (N : ℝ) ^ ((1 : ℝ) / 6) < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have h200r_le_rpow : ((200 * r : ℕ) : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
      have h1 : (((200 * r : ℕ) : ℝ)) ^ (6 : ℝ) ≤ (N : ℝ) := by
        have h6 : (6 : ℝ) = ((6 : ℕ) : ℝ) := by norm_num
        rw [h6, Real.rpow_natCast]
        exact_mod_cast hN_M6
      have h2 := Real.rpow_le_rpow (by positivity) h1 (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 6)
      rw [← Real.rpow_mul (by positivity)] at h2
      norm_num at h2
      exact_mod_cast h2
    have hM_low : 200 * r ≤ M := Nat.le_floor h200r_le_rpow
    have hM1 : 1 ≤ M := by omega
    have hM_half : ((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 6) ≤ (M : ℝ) := by
      have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 6) := by
        have : (400 : ℝ) ≤ ((200 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 400 ≤ 200 * r)
        linarith
      linarith
    -- Partition `S_sol := depressedSolutions r s a C₀ N` into `(4 r + 1)`-tuples
    let S_sol : Finset ℕ := depressedSolutions r s a C₀ N
    set R_card : ℕ := S_sol.card
    let solEmb : Fin R_card ↪o ℕ := S_sol.orderEmbOfFin rfl
    let L_blk : ℕ := 4 * r + 1
    let q_tup : ℕ := R_card / L_blk
    let rem : ℕ := R_card % L_blk
    have hrem_le : rem ≤ 4 * r := by
      have := Nat.mod_lt R_card (by dsimp [L_blk]; omega : 0 < L_blk)
      dsimp [rem, L_blk] at this ⊢
      omega
    have hblk_idx : ∀ (u : Fin q_tup) (j : Fin L_blk), L_blk * (u : ℕ) + (j : ℕ) < R_card := by
      intro u j
      have hu := u.isLt
      have hj := j.isLt
      have hdiv := Nat.div_mul_le_self R_card L_blk
      calc L_blk * (u : ℕ) + (j : ℕ)
          < L_blk * (u : ℕ) + L_blk := Nat.add_lt_add_left hj _
        _ = L_blk * ((u : ℕ) + 1) := by ring
        _ ≤ L_blk * q_tup := Nat.mul_le_mul_left L_blk hu
        _ = q_tup * L_blk := Nat.mul_comm _ _
        _ ≤ R_card := hdiv
    let tup : Fin q_tup → Fin (4 * r + 1) → ℕ := fun u j =>
      solEmb ⟨L_blk * (u : ℕ) + (j : ℕ), hblk_idx u j⟩
    have htup_strict : ∀ u : Fin q_tup, StrictMono (tup u) := by
      intro u j1 j2 hj
      exact solEmb.strictMono (by change L_blk * (u : ℕ) + (j1 : ℕ) < L_blk * (u : ℕ) + (j2 : ℕ); omega)
    have htup_mem : ∀ (u : Fin q_tup) (j : Fin (4 * r + 1)), tup u j ∈ S_sol := by
      intro u j
      exact Finset.orderEmbOfFin_mem S_sol rfl _
    let j_bot : Fin (4 * r + 1) := ⟨0, Nat.succ_pos _⟩
    let j_top : Fin (4 * r + 1) := ⟨4 * r, Nat.lt_succ_self _⟩
    let Wide : Finset (Fin q_tup) := Finset.univ.filter fun u => M < tup u j_top - tup u j_bot
    let Narrow : Finset (Fin q_tup) := Finset.univ.filter fun u => tup u j_top - tup u j_bot ≤ M
    have hq_split : q_tup = Wide.card + Narrow.card := by
      have hcomp : Narrow = Finset.univ.filter (fun u : Fin q_tup => ¬ (M < tup u j_top - tup u j_bot)) := by
        ext u
        simp only [Narrow, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hcomp]
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin q_tup)))
        (p := fun u : Fin q_tup => M < tup u j_top - tup u j_bot)
      simpa using hcard.symm
    have hR_part : R_card = rem + (4 * r + 1) * (Wide.card + Narrow.card) := by
      rw [← hq_split]
      have hdiv := (Nat.div_add_mod R_card L_blk).symm
      dsimp [L_blk, q_tup, rem] at hdiv ⊢
      linarith
    -- Wide tuples bound via `prop21_wide_tuples_bound`
    have hwide_bound : Wide.card * (M + 1) ≤ N := by
      let wEmb : Fin Wide.card ↪o Fin q_tup := Wide.orderEmbOfFin rfl
      refine prop21_wide_tuples_bound N M
        (fun k => tup (wEmb k) j_bot) (fun k => tup (wEmb k) j_top) ?_ ?_
      · intro k
        have hk_mem := Finset.orderEmbOfFin_mem Wide rfl k
        have hgap : M < tup (wEmb k) j_top - tup (wEmb k) j_bot := (Finset.mem_filter.mp hk_mem).2
        have hbot_in := Finset.mem_Ico.mp (Finset.mem_filter.mp (htup_mem (wEmb k) j_bot)).1
        have htop_in := Finset.mem_Ico.mp (Finset.mem_filter.mp (htup_mem (wEmb k) j_top)).1
        exact ⟨hbot_in.1, htop_in.2, hgap⟩
      · intro k1 k2 hk
        have hu_lt : (wEmb k1 : ℕ) < (wEmb k2 : ℕ) := wEmb.strictMono hk
        have hidx_le : L_blk * (wEmb k1 : ℕ) + 4 * r < L_blk * (wEmb k2 : ℕ) + 0 := by
          dsimp [L_blk]
          have : (wEmb k1 : ℕ) + 1 ≤ (wEmb k2 : ℕ) := hu_lt
          nlinarith
        exact le_of_lt (solEmb.strictMono hidx_le)
    -- Narrow tuples bound via `prop21_mod_r_pigeonhole_tuple` + `prop22_repulsion_card_bound_m4`
    have hnarrow_extract : ∀ u : Narrow,
        ∃ (n_u : ℕ) (j_u : Fin (4 * r + 1)) (β_u : Fin 4 → ℕ),
          n_u = tup u.1 j_u ∧
          n_u ∈ S_sol ∧
          StrictMono β_u ∧
          (∀ i : Fin 4, r ∣ β_u i ∧ r ≤ β_u i ∧ β_u i ≤ M) ∧
          (∀ i : Fin 4, n_u - β_u i ∈ S_sol) := by
      intro u
      have hdiam : tup u.1 j_top - tup u.1 j_bot ≤ M := (Finset.mem_filter.mp u.2).2
      obtain ⟨idx, hidx_strict, hβ_p, hβ_strict⟩ :=
        prop21_mod_r_pigeonhole_tuple (m := 4) (r := r) (M := M) (by omega)
          (tup u.1) (htup_strict u.1) hdiam
      let j_u := idx ⟨4, Nat.lt_succ_self 4⟩
      let n_u := tup u.1 j_u
      let β_u : Fin 4 → ℕ := fun i =>
        n_u - tup u.1 (idx ⟨4 - 1 - (i : ℕ), by omega⟩)
      refine ⟨n_u, j_u, β_u, rfl, htup_mem u.1 j_u, hβ_strict, hβ_p, ?_⟩
      intro i
      set k_sub : Fin 5 := ⟨4 - 1 - (i : ℕ), by omega⟩
      have hlt_idx : k_sub < ⟨4, Nat.lt_succ_self 4⟩ := by
        change 4 - 1 - (i : ℕ) < 4
        omega
      have hle_top : tup u.1 (idx k_sub) ≤ n_u :=
        le_of_lt (htup_strict u.1 (hidx_strict hlt_idx))
      have hsub_eq : n_u - (n_u - tup u.1 (idx k_sub)) = tup u.1 (idx k_sub) :=
        Nat.sub_sub_self hle_top
      change n_u - (n_u - tup u.1 (idx k_sub)) ∈ S_sol
      rw [hsub_eq]
      exact htup_mem u.1 (idx k_sub)
    choose n_nar j_nar β_nar hn_nar_eq hn_nar_mem hβ_nar_strict hβ_nar_prop hn_nar_shifts using
      hnarrow_extract
    have hn_nar_inj : Function.Injective n_nar := by
      intro u1 u2 hneq
      rw [hn_nar_eq u1, hn_nar_eq u2] at hneq
      have hidx_eq := Fin.ext_iff.mp (solEmb.injective hneq)
      dsimp only at hidx_eq
      have hL_pos : 0 < L_blk := by dsimp [L_blk]; omega
      have hdiv1 : (L_blk * (u1.1 : ℕ) + (j_nar u1 : ℕ)) / L_blk = (u1.1 : ℕ) := by
        rw [Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (j_nar u1).isLt, add_zero]
      have hdiv2 : (L_blk * (u2.1 : ℕ) + (j_nar u2 : ℕ)) / L_blk = (u2.1 : ℕ) := by
        rw [Nat.mul_add_div hL_pos, Nat.div_eq_of_lt (j_nar u2).isLt, add_zero]
      have hu_eq : (u1.1 : ℕ) = (u2.1 : ℕ) := by
        rw [← hdiv1, ← hdiv2, hidx_eq]
      exact Subtype.ext (Fin.ext hu_eq)
    -- Assign each `u : Narrow` to its subinterval `k ∈ Fin 100` (`H = (N + 99) / 100`) and `β ∈ Fin 4 → Fin M`
    let H : ℕ := (N + 99) / 100
    have hH_pos : 1 ≤ H := by
      dsimp [H]
      omega
    have h100H : N ≤ 100 * H := by dsimp [H]; omega
    let subIdx : Narrow → Fin 100 := fun u =>
      ⟨(n_nar u - N) / H, by
        have hmem_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (hn_nar_mem u)).1
        have hdiff_lt : n_nar u - N < 100 * H := by omega
        exact (Nat.div_lt_iff_lt_mul hH_pos).mpr hdiff_lt⟩
    let betaFin : Narrow → (Fin 4 → Fin M) := fun u i =>
      ⟨β_nar u i - 1, by
        have h1 := (hβ_nar_prop u i).2.1
        have h2 := (hβ_nar_prop u i).2.2
        omega⟩
    let bucketMap : Narrow → Fin 100 × (Fin 4 → Fin M) := fun u => (subIdx u, betaFin u)
    have hbucket_bound :
        ∀ b : Fin 100 × (Fin 4 → Fin M),
          ((Finset.univ.filter (fun u : Narrow => bucketMap u = b)).card : ℝ) ≤
            (600 * (N : ℝ)) / ((M : ℝ) ^ 5) := by
      intro b
      let Fib : Finset Narrow := Finset.univ.filter (fun u : Narrow => bucketMap u = b)
      change (Fib.card : ℝ) ≤ (600 * (N : ℝ)) / ((M : ℝ) ^ 5)
      by_cases hFib : Fib.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hFib
        have hb0 : bucketMap u₀ = b := (Finset.mem_filter.mp hu₀).2
        let k_b : Fin 100 := b.1
        let N_cal_b : ℕ := N + (k_b : ℕ) * H
        let β_rep : Fin 4 → ℕ := β_nar u₀
        have hβ_eq_on_Fib : ∀ u ∈ Fib, β_nar u = β_rep := by
          intro u hu
          have hbu : bucketMap u = b := (Finset.mem_filter.mp hu).2
          have hbf : betaFin u = betaFin u₀ := by
            have h1 := congr_arg Prod.snd hbu
            have h2 := congr_arg Prod.snd hb0
            exact h1.trans h2.symm
          funext i
          have hval := congr_arg Fin.val (congr_fun hbf i)
          dsimp [betaFin] at hval
          have hu_pos := (hβ_nar_prop u i).2.1
          have hu0_pos := (hβ_nar_prop u₀ i).2.1
          dsimp [β_rep]
          omega
        have hu₀_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (hn_nar_mem u₀)).1
        have hk_b_eq : subIdx u₀ = k_b := congr_arg Prod.fst hb0
        have hNcal_le_u0 : N_cal_b ≤ n_nar u₀ := by
          dsimp [N_cal_b]
          rw [← hk_b_eq]
          dsimp [subIdx]
          have hmul := Nat.div_mul_le_self (n_nar u₀ - N) H
          have hlow := hu₀_Ico.1
          omega
        have hNcal_low : N ≤ N_cal_b := Nat.le_add_right N _
        have hNcal_high : N_cal_b < 2 * N := lt_of_le_of_lt hNcal_le_u0 hu₀_Ico.2
        let A_fib : Finset ℕ := Finset.image n_nar Fib
        have hAfib_card : A_fib.card = Fib.card :=
          Finset.card_image_of_injective Fib hn_nar_inj
        have hAfib_sub : ∀ n ∈ A_fib,
            N_cal_b ≤ n ∧ n < N_cal_b + (N + 99) / 100 ∧
            n ∈ depressedSolutions r s a C₀ N ∧
            ∀ i : Fin 4, n - β_rep i ∈ depressedSolutions r s a C₀ N := by
          intro n hn
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
          have hbu : subIdx u = k_b := congr_arg Prod.fst (Finset.mem_filter.mp hu).2
          have hu_Ico := Finset.mem_Ico.mp (Finset.mem_filter.mp (hn_nar_mem u)).1
          have hdiv_mod := Nat.div_add_mod (n_nar u - N) H
          have hmod_lt := Nat.mod_lt (n_nar u - N) hH_pos
          have hk_val : (n_nar u - N) / H = (k_b : ℕ) := congr_arg Fin.val hbu
          have hlow_u : N_cal_b ≤ n_nar u := by
            dsimp [N_cal_b]
            have : (k_b : ℕ) * H = H * ((n_nar u - N) / H) := by rw [hk_val, mul_comm]
            omega
          have hhigh_u : n_nar u < N_cal_b + H := by
            dsimp [N_cal_b]
            have : (k_b : ℕ) * H = H * ((n_nar u - N) / H) := by rw [hk_val, mul_comm]
            omega
          have hβ_eq := hβ_eq_on_Fib u hu
          refine ⟨hlow_u, hhigh_u, hn_nar_mem u, fun i => ?_⟩
          rw [← hβ_eq]
          exact hn_nar_shifts u i
        rw [← hAfib_card]
        exact prop22_repulsion_card_bound_m4 hr hs ha hC₀ hX_min hN_Xmin hM_low hM_rpow hN_log
          hNcal_low hNcal_high β_rep (hβ_nar_strict u₀) (hβ_nar_prop u₀) A_fib hAfib_sub
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFib]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
    have hnarrow_card :
        (Narrow.card : ℝ) ≤
          (M : ℝ) ^ 4 * ((100 + 2 : ℕ) : ℝ) * (((600 : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 5)) := by
      have hfib_sum :
          (∑ b : Fin 100 × (Fin 4 → Fin M),
            (Finset.univ.filter (fun u : Narrow => bucketMap u = b)).card) = Narrow.card := by
        have h := Finset.card_eq_sum_card_fiberwise
          (f := bucketMap) (s := (Finset.univ : Finset Narrow))
          (t := (Finset.univ : Finset (Fin 100 × (Fin 4 → Fin M))))
          (fun _ _ => Finset.mem_univ _)
        simpa [Finset.card_univ, Fintype.card_coe] using h.symm
      have hfib_R :
          (Narrow.card : ℝ) =
            ∑ b : Fin 100 × (Fin 4 → Fin M),
              ((Finset.univ.filter (fun u : Narrow => bucketMap u = b)).card : ℝ) := by
        rw [← hfib_sum, Nat.cast_sum]
      rw [hfib_R]
      calc ∑ b : Fin 100 × (Fin 4 → Fin M),
              ((Finset.univ.filter (fun u : Narrow => bucketMap u = b)).card : ℝ)
          ≤ ∑ _b : Fin 100 × (Fin 4 → Fin M), (600 * (N : ℝ)) / ((M : ℝ) ^ 5) :=
            Finset.sum_le_sum fun b _ => hbucket_bound b
        _ = (100 : ℝ) * (M : ℝ) ^ 4 * ((600 * (N : ℝ)) / ((M : ℝ) ^ 5)) := by
            simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
        _ ≤ (M : ℝ) ^ 4 * ((100 + 2 : ℕ) : ℝ) * (((600 : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 5)) := by
            push_cast
            have : (0 : ℝ) ≤ (M : ℝ) ^ 4 * ((600 * (N : ℝ)) / ((M : ℝ) ^ 5)) := by positivity
            nlinarith
    -- Assemble total dyadic count via `prop21_total_solutions_bound`
    have htot := prop21_total_solutions_bound (K₀ := 100) (A₀ := 600)
      hM1 hR_part hrem_le hwide_bound hnarrow_card
    have hN_div_M : (N : ℝ) / (M : ℝ) ≤ 2 * (N : ℝ) ^ ((5 : ℝ) / 6) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      rw [div_le_iff₀ hM_pos]
      calc (N : ℝ)
          = (N : ℝ) ^ ((5 : ℝ) / 6) * (N : ℝ) ^ ((1 : ℝ) / 6) := by
            conv_lhs => rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]
            norm_num
        _ = 2 * (N : ℝ) ^ ((5 : ℝ) / 6) * (((1 : ℝ) / 2) * (N : ℝ) ^ ((1 : ℝ) / 6)) := by ring
        _ ≤ 2 * (N : ℝ) ^ ((5 : ℝ) / 6) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_half (by positivity)
    have h1_le_N56 : (1 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 6) :=
      Real.one_le_rpow hN1_R (by norm_num)
    have hR_le_asymp : (R_card : ℝ) ≤ C_asymp * (N : ℝ) ^ ((5 : ℝ) / 6) := by
      dsimp [C_asymp]
      push_cast at htot ⊢
      have hK : (1 : ℝ) + 102 * 600 = 61201 := by norm_num
      rw [hK] at htot
      have h4r : 4 * (r : ℝ) ≤ (4 * (r : ℝ)) * (N : ℝ) ^ ((5 : ℝ) / 6) :=
        le_mul_of_one_le_right (by positivity) h1_le_N56
      have h2_term :
          (4 * (r : ℝ) + 1) * 61201 * ((N : ℝ) / (M : ℝ)) ≤
            (4 * (r : ℝ) + 1) * 122402 * (N : ℝ) ^ ((5 : ℝ) / 6) := by
        have hm := mul_le_mul_of_nonneg_left hN_div_M
          (by positivity : (0 : ℝ) ≤ (4 * (r : ℝ) + 1) * 61201)
        linarith
      linarith
    exact hR_le_asymp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · -- Small `1 ≤ N < N₀`: absorbed into `C_bound ≥ N₀ + 1`
    have hlt : N < N₀ := not_le.mp hN_large
    have hcard_le_N : (depressedSolutions r s a C₀ N).card ≤ N := by
      calc (depressedSolutions r s a C₀ N).card
          ≤ (Finset.Ico N (2 * N)).card := Finset.card_filter_le _ _
        _ = N := by simp; omega
    have h1_le_N56 : (1 : ℝ) ≤ (N : ℝ) ^ ((5 : ℝ) / 6) :=
      Real.one_le_rpow hN1_R (by norm_num)
    have hN_le_C : (N : ℝ) ≤ C_bound := by
      have h1 : (N : ℝ) ≤ (N₀ : ℝ) + 1 := by
        have : (N : ℝ) ≤ (N₀ : ℝ) := by exact_mod_cast (le_of_lt hlt)
        linarith
      exact h1.trans (le_max_right _ _)
    calc ((depressedSolutions r s a C₀ N).card : ℝ)
        ≤ (N : ℝ) := by exact_mod_cast hcard_le_N
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ C_bound * (N : ℝ) ^ ((5 : ℝ) / 6) :=
          mul_le_mul hN_le_C h1_le_N56 zero_le_one (le_of_lt hC_bound_pos)

/-! ## General Gap-`d` Depressed Solutions and Simultaneous Rational Approximation (`2 ≤ d ≤ r`) -/

/-- General gap-`d` depressed solution set
`{N ≤ n < 2N : ∃ x ≥ 1, |s * n! - a * x^r| ≤ C₀ * x^{r - d}}`
(coinciding identically with `depressedSolutions r s a C₀ N` when `d = 2`). -/
noncomputable def depressedGapSolutions (r s a d : ℕ) (C₀ : ℝ) (N : ℕ) : Finset ℕ :=
  open Classical in
  (Finset.Ico N (2 * N)).filter fun n =>
    ∃ x : ℕ, 1 ≤ x ∧
      |(s : ℝ) * (Nat.factorial n : ℝ) - (a : ℝ) * (x : ℝ) ^ r| ≤ C₀ * (x : ℝ) ^ (r - d)

theorem depressedGapSolutions_two_eq (r s a : ℕ) (C₀ : ℝ) (N : ℕ) :
    depressedGapSolutions r s a 2 C₀ N = depressedSolutions r s a C₀ N :=
  rfl

theorem depressedGapSolutions_subset_Ico (r s a d : ℕ) (C₀ : ℝ) (N : ℕ) :
    depressedGapSolutions r s a d C₀ N ⊆ Finset.Ico N (2 * N) := by
  classical
  exact Finset.filter_subset _ _

/-- Monotonicity in gap `d`: for `2 ≤ d`, `depressedGapSolutions r s a d C₀ N ⊆ depressedSolutions r s a C₀ N`
(since `x^{r - d} ≤ x^{r - 2}` for `x ≥ 1`). -/
theorem depressedGapSolutions_subset_depressedSolutions
    {r s a d : ℕ} (hd2 : 2 ≤ d) (C₀ : ℝ) (N : ℕ) :
    depressedGapSolutions r s a d C₀ N ⊆ depressedSolutions r s a C₀ N := by
  classical
  intro n hn
  simp only [depressedGapSolutions, depressedSolutions, Finset.mem_filter] at hn ⊢
  rcases hn with ⟨hn_Ico, x, hx1, hx_ineq⟩
  refine ⟨hn_Ico, x, hx1, ?_⟩
  have hx1R : (1 : ℝ) ≤ (x : ℝ) := by exact_mod_cast hx1
  have hpow_le : (x : ℝ) ^ (r - d) ≤ (x : ℝ) ^ (r - 2) :=
    pow_le_pow_right₀ hx1R (by omega : r - d ≤ r - 2)
  rcases le_or_gt 0 C₀ with hC_nn | hC_neg
  · exact hx_ineq.trans (mul_le_mul_of_nonneg_left hpow_le hC_nn)
  · exfalso
    have hx_pos : (0 : ℝ) < (x : ℝ) ^ (r - d) := pow_pos (by linarith only [hx1R]) (r - d)
    have hneg : C₀ * (x : ℝ) ^ (r - d) < 0 := mul_neg_of_neg_of_pos hC_neg hx_pos
    have hnn : (0 : ℝ) ≤ |(s : ℝ) * (Nat.factorial n : ℝ) - (a : ℝ) * (x : ℝ) ^ r| :=
      abs_nonneg _
    linarith only [hx_ineq, hneg, hnn]

/-- **Gap-`d` Simultaneous Rational Approximation (`2 ≤ d ≤ r`)**:
Generalizes `lemma23_simultaneous_approx` from gap `2` to arbitrary depressed gap `2 ≤ d ≤ r`:
if `n₀` and `n₀ - β` (`r ∣ β`, `r ≤ β ≤ M`, `n₀ < 4 * N`) have gap-`d` depressed witnesses
`x₀` and `x_i` with `x_i ≤ x₀`, then `p_i = n₀^{β / r} * x_i ≥ 1` satisfies
`|omegaReal r (β - 1) (1 / n₀) - p_i / x₀| ≤ (2 * C₀ / a) * (4 * N)^M / x₀^d`. -/
theorem lemma23_simultaneous_approx_gap_d
    {r s a d N M n₀ β x₀ x_i : ℕ}
    (hd2 : 2 ≤ d) (hdr : d ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a)
    {C₀ : ℝ} (hC₀ : 0 < C₀)
    (hdvd : r ∣ β) (_hβ_low : r ≤ β) (hβ_high : β ≤ M)
    (hβn : β ≤ n₀) (hn_high : n₀ < 4 * N)
    (hx₀1 : 1 ≤ x₀) (hxi1 : 1 ≤ x_i) (hxi_le_x₀ : x_i ≤ x₀)
    (hdep₀ : |(s : ℝ) * (Nat.factorial n₀ : ℝ) - (a : ℝ) * (x₀ : ℝ) ^ r| ≤
      C₀ * (x₀ : ℝ) ^ (r - d))
    (hdepi : |(s : ℝ) * (Nat.factorial (n₀ - β) : ℝ) - (a : ℝ) * (x_i : ℝ) ^ r| ≤
      C₀ * (x_i : ℝ) ^ (r - d)) :
    let p_i : ℕ := n₀ ^ (β / r) * x_i
    1 ≤ p_i ∧
    |omegaReal r (β - 1) (1 / (n₀ : ℝ)) - (p_i : ℝ) / (x₀ : ℝ)| ≤
      (2 * C₀ / (a : ℝ)) * (4 * (N : ℝ)) ^ M / (x₀ : ℝ) ^ d := by
  intro p_i
  have hr1 : 1 ≤ r := by omega
  have hn₀1 : 1 ≤ n₀ := by omega
  have hβ1 : 1 ≤ β := by
    rcases hdvd with ⟨k, rfl⟩
    have : 1 ≤ k := by
      rcases k with _ | k'
      · simp at _hβ_low; omega
      · omega
    exact Nat.mul_pos hr1 this
  have hp_pos : 1 ≤ p_i := Nat.mul_pos (Nat.one_le_pow _ n₀ hn₀1) hxi1
  refine ⟨hp_pos, ?_⟩
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀1
  have hx₀_pos : (0 : ℝ) < (x₀ : ℝ) := Nat.cast_pos.mpr hx₀1
  have ha_pos : (0 : ℝ) < (a : ℝ) := Nat.cast_pos.mpr ha
  have hs_pos : (0 : ℝ) < (s : ℝ) := Nat.cast_pos.mpr hs
  have hBx : ((β - 1 : ℕ) : ℝ) * (1 / (n₀ : ℝ)) < 1 := by
    rw [mul_one_div, div_lt_one hn₀_pos]
    have : β - 1 < n₀ := by omega
    exact_mod_cast this
  have homega_ge1 : 1 ≤ omegaReal r (β - 1) (1 / (n₀ : ℝ)) :=
    one_le_omegaReal hr1 (β - 1) (by positivity) hBx
  have homega_pow_ge1 : 1 ≤ (omegaReal r (β - 1) (1 / (n₀ : ℝ))) ^ (r - 1) :=
    one_le_pow₀ homega_ge1
  have hsep := lemma23_root_separation_bound hr1 (lt_of_lt_of_le zero_lt_one homega_ge1)
    (by positivity : (0 : ℝ) ≤ (p_i : ℝ) / (x₀ : ℝ))
  have homega_r := omegaReal_one_div_pow_r_eq_factorial_ratio hr1 hβ1 hβn
  have hp_pow : ((p_i : ℝ) / (x₀ : ℝ)) ^ r = (n₀ : ℝ) ^ β * (x_i : ℝ) ^ r / (x₀ : ℝ) ^ r := by
    dsimp [p_i]
    rw [div_pow]
    push_cast
    rw [mul_pow, ← pow_mul, Nat.div_mul_cancel hdvd]
  set U_i : ℝ := (s : ℝ) * (Nat.factorial (n₀ - β) : ℝ)
  set U₀ : ℝ := (s : ℝ) * (Nat.factorial n₀ : ℝ)
  set V_i : ℝ := (a : ℝ) * (x_i : ℝ) ^ r
  set V₀ : ℝ := (a : ℝ) * (x₀ : ℝ) ^ r
  have hU₀_pos : 0 < U₀ := mul_pos hs_pos (Nat.cast_pos.mpr (Nat.factorial_pos n₀))
  have hV₀_pos : 0 < V₀ := mul_pos ha_pos (pow_pos hx₀_pos r)
  have hUi_div_le1 : |U_i / U₀| ≤ 1 := by
    have hUi_nonneg : 0 ≤ U_i := by dsimp [U_i]; positivity
    have hUi_le_U0 : U_i ≤ U₀ := by
      dsimp [U_i, U₀]
      refine mul_le_mul_of_nonneg_left ?_ (le_of_lt hs_pos)
      exact_mod_cast Nat.factorial_le (by omega : n₀ - β ≤ n₀)
    rw [abs_of_nonneg (div_nonneg hUi_nonneg (le_of_lt hU₀_pos)), div_le_one hU₀_pos]
    exact hUi_le_U0
  have hratio_id :
      (n₀ : ℝ) ^ β * (Nat.factorial (n₀ - β) : ℝ) / (Nat.factorial n₀ : ℝ) -
          (n₀ : ℝ) ^ β * (x_i : ℝ) ^ r / (x₀ : ℝ) ^ r =
        (n₀ : ℝ) ^ β * ((U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀)) := by
    have h1 : (Nat.factorial (n₀ - β) : ℝ) / (Nat.factorial n₀ : ℝ) = U_i / U₀ := by
      dsimp [U_i, U₀]
      rw [mul_div_mul_left _ _ (ne_of_gt hs_pos)]
    have h2 : (x_i : ℝ) ^ r / (x₀ : ℝ) ^ r = V_i / V₀ := by
      dsimp [V_i, V₀]
      rw [mul_div_mul_left _ _ (ne_of_gt ha_pos)]
    calc (n₀ : ℝ) ^ β * (Nat.factorial (n₀ - β) : ℝ) / (Nat.factorial n₀ : ℝ) -
            (n₀ : ℝ) ^ β * (x_i : ℝ) ^ r / (x₀ : ℝ) ^ r
        = (n₀ : ℝ) ^ β *
            ((Nat.factorial (n₀ - β) : ℝ) / (Nat.factorial n₀ : ℝ) -
              (x_i : ℝ) ^ r / (x₀ : ℝ) ^ r) := by ring
      _ = (n₀ : ℝ) ^ β * (U_i / U₀ - V_i / V₀) := by rw [h1, h2]
      _ = (n₀ : ℝ) ^ β * ((U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀)) := by
          congr 1
          field_simp [ne_of_gt hU₀_pos, ne_of_gt hV₀_pos]
          ring
  have hxi_rd_le : (x_i : ℝ) ^ (r - d) ≤ (x₀ : ℝ) ^ (r - d) :=
    pow_le_pow_left₀ (by positivity) (by exact_mod_cast hxi_le_x₀) (r - d)
  have hinner_abs :
      |(U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀)| ≤
        (2 * C₀ / (a : ℝ)) / (x₀ : ℝ) ^ d := by
    have hterm1 : |(U_i - V_i) / V₀| ≤ C₀ * (x₀ : ℝ) ^ (r - d) / V₀ := by
      rw [abs_div, abs_of_pos hV₀_pos]
      refine div_le_div_of_nonneg_right ?_ (le_of_lt hV₀_pos)
      exact hdepi.trans (mul_le_mul_of_nonneg_left hxi_rd_le (le_of_lt hC₀))
    have hterm2 : |(U_i / U₀) * ((V₀ - U₀) / V₀)| ≤ C₀ * (x₀ : ℝ) ^ (r - d) / V₀ := by
      have habs_V0 : |(V₀ - U₀) / V₀| = |U₀ - V₀| / V₀ := by
        rw [abs_div, abs_of_pos hV₀_pos, abs_sub_comm]
      rw [abs_mul, habs_V0]
      calc |U_i / U₀| * (|U₀ - V₀| / V₀)
          ≤ 1 * (|U₀ - V₀| / V₀) :=
            mul_le_mul_of_nonneg_right hUi_div_le1 (by positivity)
        _ = |U₀ - V₀| / V₀ := one_mul _
        _ ≤ C₀ * (x₀ : ℝ) ^ (r - d) / V₀ :=
            div_le_div_of_nonneg_right hdep₀ (le_of_lt hV₀_pos)
    have hsimpl :
        2 * (C₀ * (x₀ : ℝ) ^ (r - d) / V₀) = (2 * C₀ / (a : ℝ)) / (x₀ : ℝ) ^ d := by
      have hv0_split : V₀ = (a : ℝ) * (x₀ : ℝ) ^ (r - d) * (x₀ : ℝ) ^ d := by
        dsimp [V₀]
        conv_lhs => rw [← Nat.sub_add_cancel hdr, pow_add]
        ring
      rw [hv0_split]
      have hrd_ne : (x₀ : ℝ) ^ (r - d) ≠ 0 := pow_ne_zero _ (ne_of_gt hx₀_pos)
      have hxd_ne : (x₀ : ℝ) ^ d ≠ 0 := pow_ne_zero _ (ne_of_gt hx₀_pos)
      field_simp [ne_of_gt ha_pos, hrd_ne, hxd_ne]
    calc |(U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀)|
        ≤ |(U_i - V_i) / V₀| + |(U_i / U₀) * ((V₀ - U₀) / V₀)| := abs_add_le _ _
      _ ≤ C₀ * (x₀ : ℝ) ^ (r - d) / V₀ + C₀ * (x₀ : ℝ) ^ (r - d) / V₀ :=
          add_le_add hterm1 hterm2
      _ = 2 * (C₀ * (x₀ : ℝ) ^ (r - d) / V₀) := by ring
      _ = (2 * C₀ / (a : ℝ)) / (x₀ : ℝ) ^ d := hsimpl
  have hn₀_pow_le : (n₀ : ℝ) ^ β ≤ (4 * (N : ℝ)) ^ M := by
    have hn_le_4N : (n₀ : ℝ) ≤ 4 * (N : ℝ) := by
      exact_mod_cast (le_of_lt hn_high)
    have h4N1 : (1 : ℝ) ≤ 4 * (N : ℝ) := by
      have : 1 ≤ 4 * N := by omega
      exact_mod_cast this
    calc (n₀ : ℝ) ^ β ≤ (4 * (N : ℝ)) ^ β := pow_le_pow_left₀ (by positivity) hn_le_4N β
      _ ≤ (4 * (N : ℝ)) ^ M := pow_le_pow_right₀ h4N1 hβ_high
  calc |omegaReal r (β - 1) (1 / (n₀ : ℝ)) - (p_i : ℝ) / (x₀ : ℝ)|
      ≤ |omegaReal r (β - 1) (1 / (n₀ : ℝ)) - (p_i : ℝ) / (x₀ : ℝ)| *
          (omegaReal r (β - 1) (1 / (n₀ : ℝ))) ^ (r - 1) :=
        le_mul_of_one_le_right (abs_nonneg _) homega_pow_ge1
    _ ≤ |(omegaReal r (β - 1) (1 / (n₀ : ℝ))) ^ r - ((p_i : ℝ) / (x₀ : ℝ)) ^ r| := hsep
    _ = |(n₀ : ℝ) ^ β * ((U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀))| := by
        rw [homega_r, hp_pow, hratio_id]
    _ = (n₀ : ℝ) ^ β * |(U_i - V_i) / V₀ + (U_i / U₀) * ((V₀ - U₀) / V₀)| := by
        rw [abs_mul, abs_of_nonneg (by positivity)]
    _ ≤ (4 * (N : ℝ)) ^ M * ((2 * C₀ / (a : ℝ)) / (x₀ : ℝ) ^ d) :=
        mul_le_mul hn₀_pow_le hinner_abs (abs_nonneg _) (by positivity)
    _ = (2 * C₀ / (a : ℝ)) * (4 * (N : ℝ)) ^ M / (x₀ : ℝ) ^ d := by ring

end PadeLean
