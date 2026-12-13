import PadeLean.Prop21EndToEnd
import PadeLean.K1PartialTierSiegel
import PadeLean.KummerNagata
import PadeLean.KummerDetNonzero

namespace PadeLean

open Finset Polynomial

/-!
# Unconditional Single-Shift (`k = 1, L = 6`) Partial-Tier Kummer Pair Repulsion (`d ≥ 7`, `θ = 1 / 3`)

Statement-first skeleton and end-to-end repulsion glue for `k1_kummer_repulsion_d_ge_7` and
`k1_kummer_repulsion_d_ge_8` (`pade-lean/K1_N23_MATH.md` §2), proving `O(N / ⌊N^{1/3}⌋^2)`
subinterval pair repulsion on `depressedGapSolutions r s_eff 1 d C_eff N` for `7 ≤ d ≤ r`.
-/

/-! ## Section 1: `omegaReal` Magnitude Bound and Exact 7-Term Divided-Power Taylor Expansion -/

private theorem sub_pow_eq_sum_choose_k1 (a b : ℝ) (n : ℕ) :
    (a - b) ^ n =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * a ^ (n - m) * (-b) ^ m := by
  have h : a - b = (-b) + a := by ring
  rw [h, add_pow]
  refine Finset.sum_congr rfl fun m _ => by ring

private theorem nat_floor_rat_mul_eq_div_k1 (a b D : ℕ) (hb : 0 < b) :
    Nat.floor (((a : ℝ) / (b : ℝ)) * (D : ℝ)) = (a * D) / b := by
  have hb_pos : (0 : ℝ) < (b : ℝ) := Nat.cast_pos.mpr hb
  rw [Nat.floor_eq_iff (by positivity)]
  constructor
  · rw [div_mul_eq_mul_div, le_div_iff₀ hb_pos]
    have hdiv := Nat.div_mul_le_self (a * D) b
    exact_mod_cast hdiv
  · rw [div_mul_eq_mul_div, div_lt_iff₀ hb_pos]
    have hmod := Nat.div_add_mod (a * D) b
    have hlt := Nat.mod_lt (a * D) hb
    have hnat : a * D < ((a * D) / b + 1) * b := by
      calc a * D = b * ((a * D) / b) + (a * D) % b := hmod.symm
        _ < b * ((a * D) / b) + b := by omega
        _ = ((a * D) / b + 1) * b := by ring
    exact_mod_cast hnat

/-- Two-sided bound `1 ≤ omegaReal r B (1 / n₀) ≤ 2^M` whenever `1 ≤ r`, `1 ≤ M`, `B ≤ M`,
and `2 * M ≤ n₀` (`K1_N23_MATH.md` §2.2). -/
theorem omegaReal_one_div_le_two_pow {r B M n₀ : ℕ}
    (hr : 1 ≤ r) (hM1 : 1 ≤ M) (hBM : B ≤ M) (h2Mn₀ : 2 * M ≤ n₀) :
    1 ≤ omegaReal r B (1 / (n₀ : ℝ)) ∧
    omegaReal r B (1 / (n₀ : ℝ)) ≤ (2 : ℝ) ^ M := by
  have hn₀1 : 1 ≤ n₀ := by omega
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀1
  let x : ℝ := 1 / (n₀ : ℝ)
  have hx0 : 0 ≤ x := by dsimp [x]; positivity
  have hBx : (B : ℝ) * x < 1 := by
    dsimp [x]
    rw [mul_one_div, div_lt_one hn₀_pos]
    exact_mod_cast (by omega : B < n₀)
  have hω1 : 1 ≤ omegaReal r B x := one_le_omegaReal hr B hx0 hBx
  refine ⟨hω1, ?_⟩
  have hprod_eq := omegaReal_pow_r_mul_prod hr B hx0 hBx
  have hhalf_prod :
      ∀ K : ℕ, K ≤ B →
        ((1 : ℝ) / 2) ^ K ≤ ∏ j ∈ Finset.Ico 1 (K + 1), (1 - (j : ℝ) * x) := by
    intro K
    induction K with
    | zero => intro _; simp
    | succ k ih =>
        intro hkB
        have ih_k := ih (by omega)
        rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ k + 1), pow_succ]
        have h2j : 2 * ((k + 1 : ℕ) : ℝ) ≤ (n₀ : ℝ) := by
          exact_mod_cast (by omega : 2 * (k + 1) ≤ n₀)
        have hjx : ((k + 1 : ℕ) : ℝ) * x ≤ (1 : ℝ) / 2 := by
          dsimp [x]
          rw [mul_one_div, div_le_div_iff₀ hn₀_pos (by norm_num : (0 : ℝ) < 2)]
          linarith only [h2j]
        have hfac : (1 : ℝ) / 2 ≤ 1 - ((k + 1 : ℕ) : ℝ) * x := by linarith only [hjx]
        exact mul_le_mul ih_k hfac (by norm_num)
          (le_trans (by positivity) ih_k)
  have hωr_pos : 0 ≤ (omegaReal r B x) ^ r := pow_nonneg (by linarith only [hω1]) r
  have hmul1 : ((1 : ℝ) / 2) ^ B * (omegaReal r B x) ^ r ≤ 1 := by
    calc ((1 : ℝ) / 2) ^ B * (omegaReal r B x) ^ r
        ≤ (∏ j ∈ Finset.Ico 1 (B + 1), (1 - (j : ℝ) * x)) * (omegaReal r B x) ^ r :=
          mul_le_mul_of_nonneg_right (hhalf_prod B (le_refl B)) hωr_pos
      _ = 1 := hprod_eq
  have hωr_le_2B : (omegaReal r B x) ^ r ≤ (2 : ℝ) ^ B := by
    have h2B_mul := mul_le_mul_of_nonneg_left hmul1 (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ B)
    have hcancel : (2 : ℝ) ^ B * (((1 : ℝ) / 2) ^ B * (omegaReal r B x) ^ r) =
        (omegaReal r B x) ^ r := by
      rw [← mul_assoc, ← mul_pow]
      norm_num
    rw [hcancel, mul_one] at h2B_mul
    exact h2B_mul
  have h2B_le_2M : (2 : ℝ) ^ B ≤ (2 : ℝ) ^ M := pow_le_pow_right₀ (by norm_num) hBM
  calc omegaReal r B x
      = (omegaReal r B x) ^ 1 := (pow_one _).symm
    _ ≤ (omegaReal r B x) ^ r := pow_le_pow_right₀ hω1 hr
    _ ≤ (2 : ℝ) ^ B := hωr_le_2B
    _ ≤ (2 : ℝ) ^ M := h2B_le_2M

/-- **Exact 7-Term Univariate Divided-Power Taylor Identity (`K1_N23_MATH.md` §2.2)**:
For any `c : Fin 7 → ℝ` and `ω, δ : Fin 1 → ℝ`,
`F(ω - δ) = ∑_{t : Fin 7} (𝒟^{(t)} F)(ω) · (-δ 0)^t`. -/
theorem k1_deg6_divided_taylor_expansion (c : Fin 7 → ℝ) (ω δ : Fin 1 → ℝ) :
    kummerDividedPartial k1Deg6Exponents c ![0] (fun i => ω i - δ i) =
      ∑ t : Fin 7,
        kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents t) ω *
          (-δ 0) ^ t.val := by
  unfold kummerDividedPartial
  have hlhs :
      (∑ s : Fin 7,
          (multiBinom (k1Deg6Exponents s) ![0] : ℝ) * c s *
            ∏ i : Fin 1, (ω i - δ i) ^ (k1Deg6Exponents s i - (![0] : Fin 1 → ℕ) i)) =
        ∑ s : Fin 7, c s * (ω 0 - δ 0) ^ s.val := by
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← k1Deg6Exponents_zero_eq, multiBinom_k1Deg6Exponents]
    simp [k1Deg6Exponents]
  have hrhs :
      (∑ t : Fin 7,
          (∑ s : Fin 7,
            (multiBinom (k1Deg6Exponents s) (k1Deg6Exponents t) : ℝ) * c s *
              ∏ i : Fin 1, (ω i) ^ (k1Deg6Exponents s i - k1Deg6Exponents t i)) *
            (-δ 0) ^ t.val) =
        ∑ s : Fin 7,
          c s *
            ∑ t : Fin 7,
              (Nat.choose s.val t.val : ℝ) * (ω 0) ^ (s.val - t.val) * (-δ 0) ^ t.val := by
    trans (∑ t : Fin 7, ∑ s : Fin 7,
      c s * ((Nat.choose s.val t.val : ℝ) * (ω 0) ^ (s.val - t.val) * (-δ 0) ^ t.val))
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => ?_
      rw [multiBinom_k1Deg6Exponents]
      simp [k1Deg6Exponents]
      ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  rw [hlhs, hrhs]
  refine Finset.sum_congr rfl fun s _ => ?_
  congr 1
  rw [sub_pow_eq_sum_choose_k1 (ω 0) (δ 0) s.val,
    Fin.sum_univ_eq_sum_range (fun m => (Nat.choose s.val m : ℝ) * (ω 0) ^ (s.val - m) * (-δ 0) ^ m) 7]
  refine Finset.sum_subset (Finset.range_mono (by omega : s.val + 1 ≤ 7)) fun m _ hm_not => ?_
  have hgt : s.val < m := by
    simp only [Finset.mem_range, not_lt] at hm_not
    omega
  rw [Nat.choose_eq_zero_of_lt hgt]
  simp

/-- Top-tier divided-power evaluation bound for `t ∈ {4, 5, 6}` (`K1_N23_MATH.md` §2.2):
since `𝒟^{(6)} F(ω) = c_6`, `𝒟^{(5)} F(ω) = c_5 + 6 c_6 ω_0`, and
`𝒟^{(4)} F(ω) = c_4 + 5 c_5 ω_0 + 15 c_6 ω_0^2`, whenever `|c_s| ≤ B_mat` and `1 ≤ ω_0 ≤ 2^M`,
`|(𝒟^{(t)} F)(ω)| ≤ 21 * 4^M * B_mat`. -/
theorem k1_top_tiers_divided_partial_bound {M : ℕ}
    (c : Fin 7 → ℝ) (ω : Fin 1 → ℝ) {B_mat : ℝ} (hB_mat : 0 ≤ B_mat)
    (hc : ∀ s : Fin 7, |c s| ≤ B_mat)
    (hω_low : 1 ≤ ω 0) (hω_high : ω 0 ≤ (2 : ℝ) ^ M)
    (t : Fin 7) (ht4 : 4 ≤ t.val) :
    |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents t) ω| ≤
      21 * (4 : ℝ) ^ M * B_mat := by
  have hω_nn : 0 ≤ ω 0 := by linarith only [hω_low]
  have h2M_le_4M : (2 : ℝ) ^ M ≤ (4 : ℝ) ^ M := pow_le_pow_left₀ (by norm_num) (by norm_num) M
  have h1_le_4M : (1 : ℝ) ≤ (4 : ℝ) ^ M := one_le_pow₀ (by norm_num)
  have hω_le_4M : ω 0 ≤ (4 : ℝ) ^ M := hω_high.trans h2M_le_4M
  have hω2_le_4M : (ω 0) ^ 2 ≤ (4 : ℝ) ^ M := by
    calc (ω 0) ^ 2 ≤ ((2 : ℝ) ^ M) ^ 2 := pow_le_pow_left₀ hω_nn hω_high 2
      _ = ((2 : ℝ) ^ 2) ^ M := by rw [← pow_mul, mul_comm, pow_mul]
      _ = (4 : ℝ) ^ M := by norm_num
  have hc4 := hc 4
  have hc5 := hc 5
  have hc6 := hc 6
  unfold kummerDividedPartial
  have hsum7 :
      ∀ ν : Fin 1 → ℕ,
        (∑ s : Fin 7,
            (multiBinom (k1Deg6Exponents s) ν : ℝ) * c s *
              ∏ i : Fin 1, (ω i) ^ (k1Deg6Exponents s i - ν i)) =
          ∑ s : Fin 7, (Nat.choose s.val (ν 0) : ℝ) * c s * (ω 0) ^ (s.val - ν 0) := by
    intro ν
    refine Finset.sum_congr rfl fun s _ => ?_
    unfold multiBinom
    simp [k1Deg6Exponents]
  rw [hsum7]
  fin_cases t
  · simp at ht4
  · simp at ht4
  · simp at ht4
  · simp at ht4
  · -- `t = 4`: `c 4 + 5 * c 5 * ω 0 + 15 * c 6 * (ω 0)^2`
    rw [Fin.sum_univ_seven]
    dsimp [k1Deg6Exponents]
    simp only [Nat.choose]
    norm_num
    have h1 : |c 4 + 5 * c 5 * ω 0 + 15 * c 6 * ω 0 ^ 2| ≤
        |c 4| + 5 * |c 5| * ω 0 + 15 * |c 6| * ω 0 ^ 2 := by
      have ha1 := abs_add_le (c 4 + 5 * c 5 * ω 0) (15 * c 6 * ω 0 ^ 2)
      have ha2 := abs_add_le (c 4) (5 * c 5 * ω 0)
      have hm5 : |5 * c 5 * ω 0| = 5 * |c 5| * ω 0 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 5), abs_of_nonneg hω_nn]
      have hm15 : |15 * c 6 * ω 0 ^ 2| = 15 * |c 6| * ω 0 ^ 2 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 15),
          abs_of_nonneg (pow_nonneg hω_nn 2)]
      linarith only [ha1, ha2, hm5, hm15]
    have hb4 : |c 4| ≤ (4 : ℝ) ^ M * B_mat := by
      calc |c 4| ≤ 1 * B_mat := by linarith only [hc4]
        _ ≤ (4 : ℝ) ^ M * B_mat := mul_le_mul_of_nonneg_right h1_le_4M hB_mat
    have hb5 : 5 * |c 5| * ω 0 ≤ 5 * ((4 : ℝ) ^ M * B_mat) := by
      have h5c : |c 5| * ω 0 ≤ B_mat * (4 : ℝ) ^ M :=
        mul_le_mul hc5 hω_le_4M hω_nn hB_mat
      linarith only [h5c]
    have hb6 : 15 * |c 6| * ω 0 ^ 2 ≤ 15 * ((4 : ℝ) ^ M * B_mat) := by
      have h6c : |c 6| * ω 0 ^ 2 ≤ B_mat * (4 : ℝ) ^ M :=
        mul_le_mul hc6 hω2_le_4M (pow_nonneg hω_nn 2) hB_mat
      linarith only [h6c]
    linarith only [h1, hb4, hb5, hb6]
  · -- `t = 5`: `c 5 + 6 * c 6 * ω 0`
    rw [Fin.sum_univ_seven]
    dsimp [k1Deg6Exponents]
    simp only [Nat.choose]
    norm_num
    have h1 : |c 5 + 6 * c 6 * ω 0| ≤ |c 5| + 6 * |c 6| * ω 0 := by
      have ha := abs_add_le (c 5) (6 * c 6 * ω 0)
      have hm6 : |6 * c 6 * ω 0| = 6 * |c 6| * ω 0 := by
        rw [abs_mul, abs_mul, abs_of_nonneg (by norm_num : (0 : ℝ) ≤ 6), abs_of_nonneg hω_nn]
      linarith only [ha, hm6]
    have hb5 : |c 5| ≤ (4 : ℝ) ^ M * B_mat := by
      calc |c 5| ≤ 1 * B_mat := by linarith only [hc5]
        _ ≤ (4 : ℝ) ^ M * B_mat := mul_le_mul_of_nonneg_right h1_le_4M hB_mat
    have hb6 : 6 * |c 6| * ω 0 ≤ 6 * ((4 : ℝ) ^ M * B_mat) := by
      have h6c : |c 6| * ω 0 ≤ B_mat * (4 : ℝ) ^ M :=
        mul_le_mul hc6 hω_le_4M hω_nn hB_mat
      linarith only [h6c]
    have hnn : 0 ≤ (4 : ℝ) ^ M * B_mat := by positivity
    linarith only [h1, hb5, hb6, hnn]
  · -- `t = 6`: `c 6`
    rw [Fin.sum_univ_seven]
    dsimp [k1Deg6Exponents]
    simp only [Nat.choose]
    norm_num
    have hb6 : |c 6| ≤ (4 : ℝ) ^ M * B_mat := by
      calc |c 6| ≤ 1 * B_mat := by linarith only [hc6]
        _ ≤ (4 : ℝ) ^ M * B_mat := mul_le_mul_of_nonneg_right h1_le_4M hB_mat
    have hnn : 0 ≤ (4 : ℝ) ^ M * B_mat := by positivity
    linarith only [hb6, hnn]

/-! ## Section 2: Support Extraction, Multiplicity Pigeonhole, and `Z * x₀^6` Liouville Integrality -/

private theorem padeScaledAngle_zero_P_k1 (T TA : Polynomial ℤ) :
    ∀ u : ℕ, padeScaledAngle T TA 0 u = 0
  | 0 => rfl
  | u + 1 => by simp [padeScaledAngle, padeScaledAngle_zero_P_k1 T TA u]

private theorem padeAngle_zero_P_k1 (T TA : Polynomial ℤ) (u : ℕ) :
    padeAngle T TA 0 u = 0 := by
  simp [padeAngle, padeScaledAngle_zero_P_k1]

private theorem multiBinom_vec1_zero_k1 (e : Fin 1 → ℕ) :
    multiBinom e ![0] = 1 := by
  unfold multiBinom
  simp

private theorem k1_monomial_x0_pow6_eq_real (s : Fin 7) {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (p : Fin 1 → ℕ) :
    ((x₀ ^ (6 - s.val) * (p 0) ^ s.val : ℕ) : ℝ) =
      (x₀ : ℝ) ^ 6 * ∏ i : Fin 1, ((p i : ℝ) / (x₀ : ℝ)) ^ (k1Deg6Exponents s i) := by
  have hx₀_ne : (x₀ : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have hs6 : s.val ≤ 6 := by omega
  have h6_split : 6 = (6 - s.val) + s.val := (Nat.sub_add_cancel hs6).symm
  have hx6 : (x₀ : ℝ) ^ 6 = (x₀ : ℝ) ^ (6 - s.val) * (x₀ : ℝ) ^ s.val := by
    conv_lhs => rw [h6_split, pow_add]
  have hprod :
      ∏ i : Fin 1, ((p i : ℝ) / (x₀ : ℝ)) ^ (k1Deg6Exponents s i) =
        ((p 0 : ℝ) ^ s.val) / ((x₀ : ℝ) ^ s.val) := by
    simp [k1Deg6Exponents, div_pow]
  calc ((x₀ ^ (6 - s.val) * (p 0) ^ s.val : ℕ) : ℝ)
      = (x₀ : ℝ) ^ (6 - s.val) * (p 0 : ℝ) ^ s.val := by push_cast; rfl
    _ = (x₀ : ℝ) ^ (6 - s.val) * ((x₀ : ℝ) ^ s.val * ((p 0 : ℝ) ^ s.val / (x₀ : ℝ) ^ s.val)) := by
        rw [mul_div_cancel₀ _ (pow_ne_zero _ hx₀_ne)]
    _ = ((x₀ : ℝ) ^ (6 - s.val) * (x₀ : ℝ) ^ s.val) * (((p 0 : ℝ) ^ s.val) / ((x₀ : ℝ) ^ s.val)) := by
        ring
    _ = (x₀ : ℝ) ^ 6 * ∏ i : Fin 1, ((p i : ℝ) / (x₀ : ℝ)) ^ (k1Deg6Exponents s i) := by
        rw [← hx6, ← hprod]

private theorem k1_exists_low_multiplicity_point (A : Finset ℕ) (hpos : ∀ n ∈ A, 1 ≤ n)
    {M N D : ℕ} (hM : 1 ≤ M) (hM3 : M ^ 3 ≤ N)
    (hcard : ((4000 : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2) < (A.card : ℝ))
    {Δ : Polynomial ℚ} (hΔ : Δ ≠ 0) (hdeg : Δ.natDegree ≤ 8 * D) :
    ∃ n₀ ∈ A, 500 * (Δ.rootMultiplicity (1 / (n₀ : ℚ)) * M) ≤ D := by
  have hM2_pos : (0 : ℝ) < (M : ℝ) ^ 2 := pow_pos (Nat.cast_pos.mpr hM) 2
  have hcard_mul : 4000 * N < A.card * M ^ 2 := by
    have hR : (4000 : ℝ) * (N : ℝ) < (A.card : ℝ) * (M : ℝ) ^ 2 :=
      (div_lt_iff₀ hM2_pos).mp hcard
    exact_mod_cast hR
  have hA_nonempty : A.Nonempty := by
    refine Finset.card_pos.mp ?_
    by_contra h0
    have hA0 : A.card = 0 := by omega
    rw [hA0, zero_mul] at hcard_mul
    omega
  by_contra hnone
  simp only [not_exists, not_and, not_le] at hnone
  have hsum_lower :
      A.card * (D + 1) ≤ ∑ n ∈ A, (500 * (Δ.rootMultiplicity (1 / (n : ℚ)) * M)) := by
    calc A.card * (D + 1)
        = ∑ _n ∈ A, (D + 1) := by simp
      _ ≤ ∑ n ∈ A, (500 * (Δ.rootMultiplicity (1 / (n : ℚ)) * M)) :=
          Finset.sum_le_sum fun n hn => hnone n hn
  have hsum_upper :
      ∑ n ∈ A, (500 * (Δ.rootMultiplicity (1 / (n : ℚ)) * M)) ≤ 4000 * D * M := by
    have hfactor :
        ∑ n ∈ A, (500 * (Δ.rootMultiplicity (1 / (n : ℚ)) * M)) =
          (500 * M) * (∑ n ∈ A, Δ.rootMultiplicity (1 / (n : ℚ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hfactor]
    have hroots := sum_reciprocal_rootMultiplicity_le_natDegree A hpos hΔ
    calc (500 * M) * (∑ n ∈ A, Δ.rootMultiplicity (1 / (n : ℚ)))
        ≤ (500 * M) * (8 * D) := Nat.mul_le_mul_left (500 * M) (hroots.trans hdeg)
      _ = 4000 * D * M := by ring
  have hcomb : A.card * (D + 1) ≤ 4000 * D * M := hsum_lower.trans hsum_upper
  have hmul_M2 : A.card * M ^ 2 * (D + 1) ≤ 4000 * D * M ^ 3 := by
    have h1 := Nat.mul_le_mul_right (M ^ 2) hcomb
    calc A.card * M ^ 2 * (D + 1)
        = A.card * (D + 1) * M ^ 2 := by ring
      _ ≤ 4000 * D * M * M ^ 2 := h1
      _ = 4000 * D * M ^ 3 := by ring
  have hle_N : 4000 * D * M ^ 3 ≤ 4000 * N * D := by
    calc 4000 * D * M ^ 3
        ≤ 4000 * D * N := Nat.mul_le_mul_left (4000 * D) hM3
      _ = 4000 * N * D := by ring
  have hlt : 4000 * N * D < A.card * M ^ 2 * (D + 1) := by
    have h1 : 4000 * N * D ≤ A.card * M ^ 2 * D :=
      Nat.mul_le_mul_right D (le_of_lt hcard_mul)
    have h2 : 0 < A.card * M ^ 2 :=
      Nat.mul_pos (Finset.card_pos.mpr hA_nonempty) (Nat.pow_pos hM)
    calc 4000 * N * D ≤ A.card * M ^ 2 * D := h1
      _ < A.card * M ^ 2 * D + A.card * M ^ 2 := Nat.lt_add_of_pos_right h2
      _ = A.card * M ^ 2 * (D + 1) := by ring
  exact absurd (hmul_M2.trans hle_N) (not_le_of_gt hlt)

/-- **Support Extraction, Root-Multiplicity Pigeonhole, and `Z * x₀^6` Liouville Integrality
(`K1_N23_MATH.md` §2.1)**:
Given `P : Fin 7 → Polynomial ℤ` of degree `≤ D` (not all zero, `21 * M ≤ D`) and a fiber
`A_fib ⊆ [N, 2N)` with `4000 * N / M^2 < A_fib.card` (`M^3 ≤ N`), some `n₀ ∈ A_fib` has
support-Wronskian multiplicity `a_mult` at `1 / n₀` satisfying `500 * (a_mult * M) ≤ D` and,
for every `x₀ ≥ 1` and `p : Fin 1 → ℕ` (`∀ i, 1 ≤ p i`), admits a derivative order
`u ≤ a_mult + 6` such that `Z * x₀^6 * F^{⟨u⟩}(1 / n₀, p / x₀) ∈ ℤ \ {0}` where
`Z = r^{a_mult + 6} * n₀^{D + (a_mult + 6) * M}`. -/
theorem k1_support_nonvanishing_and_liouville
    {r M D N : ℕ} (hr : 7 ≤ r) (hM1 : 1 ≤ M) (hMN : M < N)
    (hM3 : M ^ 3 ≤ N) (hMD : 21 * M ≤ D)
    (B : Fin 1 → ℕ) (hB_pos : ∀ i : Fin 1, 1 ≤ B i) (hBM : ∀ i : Fin 1, B i ≤ M)
    (P : Fin 7 → Polynomial ℤ) (hP_deg : ∀ s : Fin 7, (P s).natDegree ≤ D)
    (hP_ne : ∃ s : Fin 7, P s ≠ 0)
    (A_fib : Finset ℕ)
    (hA_range : ∀ n ∈ A_fib, N ≤ n ∧ n < 2 * N)
    (hA_card : ((4000 : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2) < (A_fib.card : ℝ)) :
    ∃ n₀ ∈ A_fib, ∃ a_mult : ℕ,
      500 * (a_mult * M) ≤ D ∧
      ∀ (x₀ : ℕ), 1 ≤ x₀ →
        ∀ (p : Fin 1 → ℕ), (∀ i : Fin 1, 1 ≤ p i) →
          ∃ u : ℕ, u ≤ a_mult + 6 ∧
            let Z : ℕ := r ^ (a_mult + 6) * n₀ ^ (D + (a_mult + 6) * M)
            let c_eval : Fin 7 → ℝ := fun s =>
              (((padeAngle (polyT r M) (kummerPolyTA B M (k1Deg6Exponents s)) (P s) u).eval
                (1 / (n₀ : ℚ)) : ℚ) : ℝ)
            ∃ m : ℤ, m ≠ 0 ∧
              (m : ℝ) =
                (Z : ℝ) * (x₀ : ℝ) ^ 6 *
                  kummerDividedPartial k1Deg6Exponents c_eval ![0]
                    (fun i => (p i : ℝ) / (x₀ : ℝ)) := by
  classical
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hB_inj : Function.Injective B := fun i j _ => Subsingleton.elim i j
  let S : Finset (Fin 7) := Finset.univ.filter fun s => P s ≠ 0
  set q : ℕ := S.card
  obtain ⟨s_nz, hs_nz⟩ := hP_ne
  have hq_pos : 0 < q :=
    Finset.card_pos.mpr ⟨s_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_nz⟩⟩
  have hq_le : q ≤ 7 := (Finset.card_le_univ S).trans (by simp)
  let emb : Fin q ↪o Fin 7 := S.orderEmbOfFin rfl
  let E_sub : Fin q → (Fin 1 → ℕ) := fun idx => k1Deg6Exponents (emb idx)
  let P_sub : Fin q → Polynomial ℤ := fun idx => P (emb idx)
  have hE_sub_inj : Function.Injective E_sub :=
    k1Deg6Exponents_injective.comp emb.injective
  have hE_sub_lt : ∀ (idx : Fin q) (i : Fin 1), E_sub idx i < r :=
    fun idx i => k1Deg6Exponents_lt_of_seven_le hr (emb idx) i
  have hP_sub_ne : ∀ idx : Fin q, P_sub idx ≠ 0 :=
    fun idx => (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl idx)).2
  have hP_sub_deg : ∀ idx : Fin q, (P_sub idx).natDegree ≤ D :=
    fun idx => hP_deg (emb idx)
  have hΔ_ne : deltaTilde (polyT r M) (fun idx => kummerPolyTA B M (E_sub idx)) P_sub ≠ 0 :=
    kummer_deltaTilde_ne_zero hr2 B hB_inj hB_pos hBM E_sub hE_sub_inj hE_sub_lt P_sub hP_sub_ne
  let ΔQ : Polynomial ℚ :=
    (deltaTilde (polyT r M) (fun idx => kummerPolyTA B M (E_sub idx)) P_sub).map
      (Int.castRingHom ℚ)
  have hΔQ_ne : ΔQ ≠ 0 := map_intCast_ne_zero hΔ_ne
  have hΔQ_deg : ΔQ.natDegree ≤ 8 * D := by
    dsimp [ΔQ]
    rw [natDegree_map_intCast]
    have hdeg_raw := kummer_natDegree_deltaTilde_le (r := r) hM1 B hBM E_sub P_sub hP_sub_deg
    have hq_pair : q * (q - 1) / 2 ≤ 21 := by
      have : q * (q - 1) ≤ 7 * 6 := Nat.mul_le_mul hq_le (Nat.sub_le_sub_right hq_le 1)
      omega
    have hqD : q * D ≤ 7 * D := Nat.mul_le_mul_right D hq_le
    have hqM : (q * (q - 1) / 2) * M ≤ 21 * M := Nat.mul_le_mul_right M hq_pair
    omega
  have hA_pos : ∀ n ∈ A_fib, 1 ≤ n := fun n hn => by
    have := (hA_range n hn).1
    omega
  obtain ⟨n₀, hn₀_mem, ha_bound⟩ :=
    k1_exists_low_multiplicity_point A_fib hA_pos hM1 hM3 hA_card hΔQ_ne hΔQ_deg
  set a_mult : ℕ := ΔQ.rootMultiplicity (1 / (n₀ : ℚ))
  have hn₀_ge_N : N ≤ n₀ := (hA_range n₀ hn₀_mem).1
  have hMn₀ : M < n₀ := lt_of_lt_of_le hMN hn₀_ge_N
  have hn₀1 : 1 ≤ n₀ := by omega
  obtain ⟨u_idx, _hu_strict, hdet⟩ :=
    kummer_wronskian_full_rank_submatrix hr2 hM1 hMn₀ B hB_inj hB_pos hBM
      E_sub hE_sub_inj hE_sub_lt P_sub hP_sub_ne
  refine ⟨n₀, hn₀_mem, a_mult, ha_bound, fun x₀ hx₀1 p hp_pos => ?_⟩
  let Z : ℕ := r ^ (a_mult + 6) * n₀ ^ (D + (a_mult + 6) * M)
  have hZ_pos : 0 < Z :=
    Nat.mul_pos (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
      (Nat.pos_of_ne_zero (pow_ne_zero _ (by omega)))
  let Pmat : Matrix (Fin q) (Fin q) ℚ :=
    Matrix.of fun idx j =>
      (padeAngle (polyT r M) (kummerPolyTA B M (E_sub idx)) (P_sub idx) (u_idx j : ℕ)).eval
        (1 / (n₀ : ℚ))
  have hint_sub : ∀ idx j : Fin q, ∃ z : ℤ, (Z : ℚ) * Pmat idx j = z := by
    intro idx j
    have hlt : (u_idx j : ℕ) < a_mult + q := (u_idx j).isLt
    have hu_le : (u_idx j : ℕ) ≤ a_mult + 6 := by omega
    exact (kummer_nagata_integrality_and_denom hr1 hM1 hn₀1 B hBM
      (E_sub idx) (P_sub idx) (hP_sub_deg idx) hu_le).2
  let μ : Fin 7 → ℕ := fun s => x₀ ^ (6 - s.val) * (p 0) ^ s.val
  have hμ_pos : ∀ s : Fin 7, 1 ≤ μ s :=
    fun s => Nat.mul_pos (Nat.one_le_pow _ x₀ hx₀1) (Nat.one_le_pow _ (p 0) (hp_pos 0))
  let p_sub : Fin q → ℕ := fun idx => μ (emb idx)
  obtain ⟨j_sel, hj_low⟩ :=
    support_restricted_lower_bound hq_pos Pmat hdet Z hZ_pos hint_sub p_sub
      (fun idx => hμ_pos (emb idx))
  let u : ℕ := (u_idx j_sel : ℕ)
  have hu_le : u ≤ a_mult + 6 := by
    have hlt : u < a_mult + q := (u_idx j_sel).isLt
    omega
  have hint_all :
      ∀ s : Fin 7,
        ∃ z : ℤ,
          (Z : ℚ) *
            (padeAngle (polyT r M) (kummerPolyTA B M (k1Deg6Exponents s)) (P s) u).eval
              (1 / (n₀ : ℚ)) = z := by
    intro s
    exact (kummer_nagata_integrality_and_denom hr1 hM1 hn₀1 B hBM
      (k1Deg6Exponents s) (P s) (hP_deg s) hu_le).2
  choose z_all hz_all using hint_all
  let m : ℤ := ∑ s : Fin 7, z_all s * (μ s : ℤ)
  have hm_Q :
      (m : ℚ) =
        (Z : ℚ) *
          ∑ s : Fin 7,
            (padeAngle (polyT r M) (kummerPolyTA B M (k1Deg6Exponents s)) (P s) u).eval
              (1 / (n₀ : ℚ)) * (μ s : ℚ) := by
    push_cast [m]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hz_all s, mul_assoc]
  have hsum_sub_eq :
      (∑ idx : Fin q, Pmat idx j_sel * (p_sub idx : ℚ)) =
        ∑ s : Fin 7,
          (padeAngle (polyT r M) (kummerPolyTA B M (k1Deg6Exponents s)) (P s) u).eval
            (1 / (n₀ : ℚ)) * (μ s : ℚ) := by
    have hbij :
        (∑ idx : Fin q, Pmat idx j_sel * (p_sub idx : ℚ)) =
          ∑ s ∈ S,
            (padeAngle (polyT r M) (kummerPolyTA B M (k1Deg6Exponents s)) (P s) u).eval
              (1 / (n₀ : ℚ)) * (μ s : ℚ) := by
      refine Finset.sum_bij (fun idx _ => emb idx) ?_ ?_ ?_ ?_
      · intro idx _
        exact Finset.orderEmbOfFin_mem S rfl idx
      · intro a _ b _ hab
        exact emb.injective hab
      · intro s hs
        have hrange : Set.range emb = (S : Set (Fin 7)) := Finset.range_orderEmbOfFin S rfl
        have hs_range : s ∈ Set.range emb := by rwa [hrange]
        obtain ⟨idx, rfl⟩ := hs_range
        exact ⟨idx, Finset.mem_univ idx, rfl⟩
      · intro idx _
        rfl
    rw [hbij]
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs_not => ?_
    have hPs0 : P s = 0 := by simpa [S] using hs_not
    rw [hPs0, padeAngle_zero_P_k1]
    simp
  have hm_ne : m ≠ 0 := by
    intro hm0
    have hZQ_pos : (0 : ℚ) < (Z : ℚ) := Nat.cast_pos.mpr hZ_pos
    have hdiv_pos : (0 : ℚ) < (1 : ℚ) / (Z : ℚ) := one_div_pos.mpr hZQ_pos
    have hsum_ne : ∑ idx : Fin q, Pmat idx j_sel * (p_sub idx : ℚ) ≠ 0 := by
      intro h0
      rw [h0, abs_zero] at hj_low
      linarith only [hdiv_pos, hj_low]
    have hm0Q : (m : ℚ) = 0 := by exact_mod_cast hm0
    rw [hm_Q, ← hsum_sub_eq] at hm0Q
    exact mul_ne_zero (ne_of_gt hZQ_pos) hsum_ne hm0Q
  refine ⟨u, hu_le, m, hm_ne, ?_⟩
  have hm_R :
      (m : ℝ) =
        (Z : ℝ) *
          ∑ s : Fin 7,
            (((padeAngle (polyT r M) (kummerPolyTA B M (k1Deg6Exponents s)) (P s) u).eval
              (1 / (n₀ : ℚ)) : ℚ) : ℝ) * (μ s : ℝ) := by
    have hcast := congr_arg (fun q_val : ℚ => (q_val : ℝ)) hm_Q
    push_cast at hcast
    exact hcast
  rw [hm_R]
  unfold kummerDividedPartial
  rw [mul_assoc]
  congr 1
  rw [Finset.mul_sum]
  refine Finset.sum_congr rfl fun s _ => ?_
  have hμ_R :
      (μ s : ℝ) =
        (x₀ : ℝ) ^ 6 * ∏ i : Fin 1, ((p i : ℝ) / (x₀ : ℝ)) ^ (k1Deg6Exponents s i) :=
    k1_monomial_x0_pow6_eq_real s hx₀1 p
  rw [hμ_R, multiBinom_vec1_zero_k1, Nat.cast_one, one_mul]
  have hprod_eq :
      (∏ i : Fin 1, ((p i : ℝ) / (x₀ : ℝ)) ^ (k1Deg6Exponents s i - (![0] : Fin 1 → ℕ) i)) =
        ∏ i : Fin 1, ((p i : ℝ) / (x₀ : ℝ)) ^ (k1Deg6Exponents s i) := by
    refine Finset.prod_congr rfl fun i _ => ?_
    fin_cases i
    simp
  rw [hprod_eq]
  ring

/-! ## Section 3: Explicit `o(1)`-Free Finite-`N` 7-Tier Decay Bounds -/

private theorem exp_neg_three_lt_one_seventh : Real.exp (-3 : ℝ) < (1 : ℝ) / 7 := by
  have h1 := Real.add_one_le_exp (1 : ℝ)
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith only [h1]
  have h8 : (8 : ℝ) ≤ Real.exp 3 := by
    have hexp3 : Real.exp (3 : ℝ) = Real.exp 1 * Real.exp 1 * Real.exp 1 := by
      have : (3 : ℝ) = 1 + 1 + 1 := by norm_num
      rw [this, Real.exp_add, Real.exp_add]
    rw [hexp3]
    nlinarith only [h2]
  rw [Real.exp_neg]
  have hinv : (Real.exp 3)⁻¹ ≤ (1 : ℝ) / 8 := by
    rw [inv_eq_one_div]
    exact one_div_le_one_div_of_le (by norm_num) h8
  linarith only [hinv]

private theorem k1_log_eight_le_three : Real.log 8 ≤ 3 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
  rw [h8, Real.log_pow]
  have h2 := log_two_le_one
  push_cast
  linarith only [h2]

private theorem k1_log_21_le_five : Real.log 21 ≤ 5 := by
  have h32 : Real.log 32 ≤ 5 := by
    have : (32 : ℝ) = (2 : ℝ) ^ 5 := by norm_num
    rw [this, Real.log_pow]
    have h2 := log_two_le_one
    push_cast
    linarith only [h2]
  have h : Real.log 21 ≤ Real.log 32 :=
    (Real.log_le_log_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  exact h.trans h32

private theorem k1_log_64_le_six : Real.log 64 ≤ 6 := by
  have h64 : (64 : ℝ) = (2 : ℝ) ^ 6 := by norm_num
  rw [h64, Real.log_pow]
  have h2 := log_two_le_one
  push_cast
  linarith only [h2]

private theorem k1_log_896_le_ten : Real.log 896 ≤ 10 := by
  have h1024 : Real.log 1024 ≤ 10 := by
    have : (1024 : ℝ) = (2 : ℝ) ^ 10 := by norm_num
    rw [this, Real.log_pow]
    have h2 := log_two_le_one
    push_cast
    linarith only [h2]
  have h : Real.log 896 ≤ Real.log 1024 :=
    (Real.log_le_log_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  exact h.trans h1024

private theorem k1_log_4096_le_twelve : Real.log 4096 ≤ 12 := by
  have h4096 : (4096 : ℝ) = (2 : ℝ) ^ 12 := by norm_num
  rw [h4096, Real.log_pow]
  have h2 := log_two_le_one
  push_cast
  linarith only [h2]

private theorem k1_log_B0_le
    {r M D N : ℕ} {B₀ : ℝ}
    (hr1 : 1 ≤ r)
    (hM_le_NR : (M : ℝ) ≤ (N : ℝ))
    (hD_le_6NR : (D : ℝ) ≤ 6 * (N : ℝ))
    (hB₀_eq : B₀ = (4096 : ℝ) ^ M * (8 * (r : ℝ) ^ 4) ^ D) :
    Real.log B₀ ≤ (12 + 24 * Real.log (8 * (r : ℝ))) * (N : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  set K_r : ℝ := Real.log (8 * (r : ℝ))
  have hKr_pos : 0 < K_r :=
    Real.log_pos (by linarith only [hr_pos, (by exact_mod_cast hr1 : (1 : ℝ) ≤ (r : ℝ))])
  rw [hB₀_eq,
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow]
  have h1 : (M : ℝ) * Real.log 4096 ≤ 12 * (N : ℝ) := by
    have h12 := k1_log_4096_le_twelve
    calc (M : ℝ) * Real.log 4096 ≤ (M : ℝ) * 12 :=
          mul_le_mul_of_nonneg_left h12 (Nat.cast_nonneg M)
      _ ≤ 12 * (N : ℝ) := by linarith only [hM_le_NR]
  have h8r4 : Real.log (8 * (r : ℝ) ^ 4) ≤ 4 * K_r := by
    have h4Kr : 4 * K_r = Real.log ((8 * (r : ℝ)) ^ 4) := by
      dsimp [K_r]; rw [Real.log_pow]; push_cast; rfl
    rw [h4Kr]
    refine (Real.log_le_log_iff (by positivity) (by positivity)).mpr ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num : (8 : ℝ) ≤ 8 ^ 4) (by positivity)
  have h2 : (D : ℝ) * Real.log (8 * (r : ℝ) ^ 4) ≤ 24 * K_r * (N : ℝ) := by
    calc (D : ℝ) * Real.log (8 * (r : ℝ) ^ 4)
        ≤ (D : ℝ) * (4 * K_r) := mul_le_mul_of_nonneg_left h8r4 (Nat.cast_nonneg D)
      _ ≤ (6 * (N : ℝ)) * (4 * K_r) := mul_le_mul_of_nonneg_right hD_le_6NR (by positivity)
      _ = 24 * K_r * (N : ℝ) := by ring
  linarith only [h1, h2]

private theorem k1_log_Ej_le
    {r M D N N_cal u : ℕ} {B₀ E_w w : ℝ}
    (hr1 : 1 ≤ r) (hM1 : 1 ≤ M) (hN1 : 1 ≤ N)
    (hN_cal_low : N ≤ N_cal) (hN_cal_high : N_cal < 2 * N)
    (hD_le_6NR : (D : ℝ) ≤ 6 * (N : ℝ))
    (hL_le_3N : Real.log (N : ℝ) ≤ 3 * (N : ℝ))
    (hlog_M : Real.log (M : ℝ) ≤ Real.log (N : ℝ) / 3)
    (hu_bound : (u : ℝ) ≤ (1 / 700000 : ℝ) * (D : ℝ) + 6)
    (h7_le_N : (7 : ℝ) ≤ (N : ℝ))
    (hw0 : 0 ≤ w) (hw2 : w ≤ 2)
    (hB₀_pos : 0 < B₀)
    (hlog_B₀ : Real.log B₀ ≤ (12 + 24 * Real.log (8 * (r : ℝ))) * (N : ℝ))
    (hM_le_NR : (M : ℝ) ≤ (N : ℝ))
    (hE_eq :
      E_w = 896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (w * (D : ℝ))) :
    Real.log E_w ≤
      ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * w) * (D : ℝ) * Real.log (N : ℝ) +
        (76 + 26 * Real.log (8 * (r : ℝ))) * (N : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_cal1 : 1 ≤ N_cal := le_trans hN1 hN_cal_low
  set L : ℝ := Real.log (N : ℝ)
  set K_r : ℝ := Real.log (8 * (r : ℝ))
  have hKr_pos : 0 < K_r :=
    Real.log_pos (by linarith only [hr_pos, (by exact_mod_cast hr1 : (1 : ℝ) ≤ (r : ℝ))])
  rw [hE_eq,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (ne_of_gt hB₀_pos),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow,
    Real.log_rpow (by positivity)]
  have h1 : Real.log 896 ≤ 10 * (N : ℝ) := by
    have h10 := k1_log_896_le_ten
    nlinarith only [h10, hN1_R]
  have h2 : Real.log ((D + 1 : ℕ) : ℝ) ≤ 6 * (N : ℝ) := by
    have hD1_le : ((D + 1 : ℕ) : ℝ) ≤ 8 * (N : ℝ) := by
      push_cast
      linarith only [hD_le_6NR, hN1_R]
    have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hD1_le
    rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)] at hl
    have h8 := k1_log_eight_le_three
    dsimp [L] at hL_le_3N ⊢
    nlinarith only [hl, h8, hL_le_3N, hN1_R]
  have hlog_2rN : Real.log (2 * (r : ℝ) * (N_cal : ℝ)) ≤ K_r + L := by
    have hle : 2 * (r : ℝ) * (N_cal : ℝ) ≤ (8 * (r : ℝ)) * (N : ℝ) := by
      have hNc : (N_cal : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (le_of_lt hN_cal_high)
      nlinarith only [hNc, hr_pos, hN_pos]
    have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hle
    rw [Real.log_mul (by positivity) (ne_of_gt hN_pos)] at hl
    exact hl
  have h3 :
      (u : ℝ) * Real.log (2 * (r : ℝ) * (N_cal : ℝ)) ≤
        (1 / 700000 : ℝ) * (D : ℝ) * L + (18 + 2 * K_r) * (N : ℝ) := by
    have hpos_2rN : (1 : ℝ) ≤ 2 * (r : ℝ) * (N_cal : ℝ) := by
      have : 1 ≤ 2 * r * N_cal := Nat.mul_pos (Nat.mul_pos (by decide) hr1) hN_cal1
      exact_mod_cast this
    have hDKr : (D : ℝ) * K_r ≤ 6 * (N : ℝ) * K_r :=
      mul_le_mul_of_nonneg_right hD_le_6NR (le_of_lt hKr_pos)
    have h6Kr : 6 * K_r ≤ (N : ℝ) * K_r := by nlinarith only [h7_le_N, hKr_pos]
    calc (u : ℝ) * Real.log (2 * (r : ℝ) * (N_cal : ℝ))
        ≤ ((1 / 700000 : ℝ) * (D : ℝ) + 6) * (K_r + L) :=
          mul_le_mul hu_bound hlog_2rN (Real.log_nonneg hpos_2rN) (by positivity)
      _ = (1 / 700000 : ℝ) * (D : ℝ) * L + (1 / 700000 : ℝ) * ((D : ℝ) * K_r) + 6 * K_r + 6 * L := by
          ring
      _ ≤ (1 / 700000 : ℝ) * (D : ℝ) * L + (18 + 2 * K_r) * (N : ℝ) := by
          dsimp [L] at hL_le_3N ⊢
          linarith only [hDKr, h6Kr, hL_le_3N, hKr_pos, hN_pos]
  have h4 : (M : ℝ) * Real.log 64 ≤ 6 * (N : ℝ) := by
    have h64 := k1_log_64_le_six
    calc (M : ℝ) * Real.log 64 ≤ (M : ℝ) * 6 :=
          mul_le_mul_of_nonneg_left h64 (Nat.cast_nonneg M)
      _ ≤ 6 * (N : ℝ) := by linarith only [hM_le_NR]
  have h5 :
      (w * (D : ℝ)) * Real.log ((4 * (M : ℝ)) / (N_cal : ℝ)) ≤
        -(2 / 3 : ℝ) * w * (D : ℝ) * L + 24 * (N : ℝ) := by
    have hratio_le : (4 * (M : ℝ)) / (N_cal : ℝ) ≤ (4 * (M : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hN_pos (by exact_mod_cast hN_cal_low)
    have hlog_ratio : Real.log ((4 * (M : ℝ)) / (N_cal : ℝ)) ≤ 2 - (2 / 3 : ℝ) * L := by
      have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hratio_le
      rw [Real.log_div (by positivity) (ne_of_gt hN_pos),
        Real.log_mul (by norm_num) (ne_of_gt hM_pos)] at hl
      have h4' := log_four_le_two
      dsimp [L] at hlog_M ⊢
      linarith only [hl, h4', hlog_M]
    have hwD_le : w * (D : ℝ) ≤ 12 * (N : ℝ) := by
      calc w * (D : ℝ) ≤ 2 * (6 * (N : ℝ)) :=
            mul_le_mul hw2 hD_le_6NR (Nat.cast_nonneg D) (by norm_num)
        _ = 12 * (N : ℝ) := by ring
    calc (w * (D : ℝ)) * Real.log ((4 * (M : ℝ)) / (N_cal : ℝ))
        ≤ (w * (D : ℝ)) * (2 - (2 / 3 : ℝ) * L) :=
          mul_le_mul_of_nonneg_left hlog_ratio (mul_nonneg hw0 (Nat.cast_nonneg D))
      _ = -(2 / 3 : ℝ) * w * (D : ℝ) * L + 2 * (w * (D : ℝ)) := by ring
      _ ≤ -(2 / 3 : ℝ) * w * (D : ℝ) * L + 24 * (N : ℝ) := by linarith only [hwD_le]
  dsimp [L, K_r] at hlog_B₀ h1 h2 h3 h4 h5 ⊢
  linarith only [h1, h2, h3, h4, h5, hlog_B₀]

/-- **Explicit `o(1)`-Free Finite-`N` Tier 0–6 Decay Bounds (`K1_N23_MATH.md` §2.3)**:
At `D = (73 * N_cal) / (4 * r)` (`λ = 73 / 4`), `K₀ = 500`, `A₀ = 4000`,
`B₀ = 4096^M * (8 * r^4)^D`, and
`L_req = 30 * r * (203 + 28 * log (8 * r) + log (2 * s_eff) + 6 * |log (2 * C_eff)|)`,
all seven Taylor tiers multiplied by `Z * x₀^6` are strictly `< 1 / 7`. -/
theorem k1_kummer_asymptotic_tier_bounds
    {r s_eff N N_cal n₀ M D a_mult u x₀ : ℕ}
    {C_eff B₀ Z B_mat E₀ E₁ E₂ E₃ ρ₇ : ℝ}
    (hr : 7 ≤ r) (hs : 1 ≤ s_eff) (hC : 0 < C_eff)
    (hM_low : 200 * r ≤ M)
    (hM_rpow : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3))
    (hN_cal_low : N ≤ N_cal) (hN_cal_high : N_cal < 2 * N)
    (hn₀_low : N_cal ≤ n₀) (hn₀_sub : n₀ ≤ N_cal + N / 500)
    (hD_def : D = (73 * N_cal) / (4 * r))
    (ha_mult : 500 * (a_mult * M) ≤ D)
    (hu_le : u ≤ a_mult + 6)
    (hx₀1 : 1 ≤ x₀)
    (hx₀_low : ((1 : ℝ) / 2) * (x₀ : ℝ) ^ r ≤ (s_eff : ℝ) * (Nat.factorial n₀ : ℝ))
    (hx₀_high : (s_eff : ℝ) * (Nat.factorial n₀ : ℝ) ≤ ((3 : ℝ) / 2) * (x₀ : ℝ) ^ r)
    (hN_log :
      30 * (r : ℝ) *
        (203 + 28 * Real.log (8 * (r : ℝ)) +
          Real.log (2 * (s_eff : ℝ)) + 6 * |Real.log (2 * C_eff)|) ≤
        Real.log (N : ℝ))
    (hB₀_eq : B₀ = (4096 : ℝ) ^ M * (8 * (r : ℝ) ^ 4) ^ D)
    (hZ_eq : Z = (r : ℝ) ^ (a_mult + 6) * (n₀ : ℝ) ^ (D + (a_mult + 6) * M))
    (hBmat_eq : B_mat = (4 * (r : ℝ) * (N_cal : ℝ)) ^ (u + 1) * (64 : ℝ) ^ M * B₀)
    (hE₀_eq :
      E₀ = 896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ ((2 : ℝ) * (D : ℝ)))
    (hE₁_eq :
      E₁ = 896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((29 : ℝ) / 20) * (D : ℝ)))
    (hE₂_eq :
      E₂ = 896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((17 : ℝ) / 20) * (D : ℝ)))
    (hE₃_eq :
      E₃ = 896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((3 : ℝ) / 10) * (D : ℝ)))
    (hρ_eq : ρ₇ = 2 * C_eff * (4 * (N : ℝ)) ^ M / (x₀ : ℝ) ^ 7) :
    Z * (x₀ : ℝ) ^ 6 * E₀ < (1 : ℝ) / 7 ∧
    Z * (x₀ : ℝ) ^ 6 * E₁ * ρ₇ < (1 : ℝ) / 7 ∧
    Z * (x₀ : ℝ) ^ 6 * E₂ * ρ₇ ^ 2 < (1 : ℝ) / 7 ∧
    Z * (x₀ : ℝ) ^ 6 * E₃ * ρ₇ ^ 3 < (1 : ℝ) / 7 ∧
    21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 4 < (1 : ℝ) / 7 ∧
    21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 5 < (1 : ℝ) / 7 ∧
    21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 6 < (1 : ℝ) / 7 := by
  have hr1 : 1 ≤ r := by omega
  have hM1400 : 1400 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM3_le_N : M ^ 3 ≤ N := by
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hpow3 : ((M : ℝ) ^ 3) ≤ (((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) hM_rpow 3
    have hrpow3 : (((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_nn]
      norm_num
    rw [hrpow3] at hpow3
    exact_mod_cast hpow3
  have hM_le_N : M ≤ N := by
    have : M * 1 ≤ M * M ^ 2 := Nat.mul_le_mul_left M (Nat.one_le_pow 2 M hM1)
    have h3 : M * M ^ 2 = M ^ 3 := by ring
    omega
  have hN1400 : 1400 ≤ N := le_trans hM1400 hM_le_N
  have hN1 : 1 ≤ N := by omega
  have h7_le_N : (7 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 7 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr7_R : (7 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
  have hr1_R : (1 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hM_le_NR : (M : ℝ) ≤ (N : ℝ) := by exact_mod_cast hM_le_N
  have hN_cal1 : 1 ≤ N_cal := by omega
  have hn₀1 : 1 ≤ n₀ := by omega
  have hn₀_pos : (0 : ℝ) < (n₀ : ℝ) := Nat.cast_pos.mpr hn₀1
  have hx₀_pos : (0 : ℝ) < (x₀ : ℝ) := Nat.cast_pos.mpr hx₀1
  have hs_pos : (0 : ℝ) < (s_eff : ℝ) := Nat.cast_pos.mpr hs
  set L : ℝ := Real.log (N : ℝ)
  set K_r : ℝ := Real.log (8 * (r : ℝ))
  have hKr_pos : 0 < K_r := Real.log_pos (by linarith only [hr7_R])
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog_M : Real.log (M : ℝ) ≤ L / 3 := by
    have h1 := (Real.log_le_log_iff hM_pos (Real.rpow_pos_of_pos hN_pos _)).mpr hM_rpow
    rw [Real.log_rpow hN_pos] at h1
    dsimp [L]
    linarith only [h1]
  have hL_le_rpow : L ≤ 3 * (N : ℝ) ^ ((1 : ℝ) / 3) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / 3))
    rw [Real.log_rpow hN_pos] at h1
    dsimp [L]
    linarith only [h1]
  have hrpow2_le_N : ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 ≤ (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    conv_rhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1_R (by norm_num)
  have hrpow1_le_N : (N : ℝ) ^ ((1 : ℝ) / 3) ≤ (N : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1_R (by norm_num)
  have hL_le_3N : L ≤ 3 * (N : ℝ) := by linarith only [hL_le_rpow, hrpow1_le_N]
  have hML_le_3N : (M : ℝ) * L ≤ 3 * (N : ℝ) := by
    calc (M : ℝ) * L
        ≤ ((N : ℝ) ^ ((1 : ℝ) / 3)) * (3 * (N : ℝ) ^ ((1 : ℝ) / 3)) :=
          mul_le_mul hM_rpow hL_le_rpow (le_of_lt hL_pos) (by positivity)
      _ = 3 * ((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 2 := by ring
      _ ≤ 3 * (N : ℝ) := by linarith only [hrpow2_le_N]
  -- Bounds on `D`, `a_mult`, and `u`
  have hD_le_6N : D ≤ 6 * N := by
    rw [hD_def]
    refine Nat.div_le_of_le_mul ?_
    calc 73 * N_cal ≤ 146 * N := by omega
      _ ≤ 4 * 7 * (6 * N) := by omega
      _ ≤ 4 * r * (6 * N) := Nat.mul_le_mul_right (6 * N) (Nat.mul_le_mul_left 4 hr)
  have hD_le_6NR : (D : ℝ) ≤ 6 * (N : ℝ) := by exact_mod_cast hD_le_6N
  have hD_upper : (D : ℝ) ≤ 73 * (N_cal : ℝ) / (4 * (r : ℝ)) := by
    rw [hD_def, le_div_iff₀ (by positivity)]
    have hdiv := Nat.div_mul_le_self (73 * N_cal) (4 * r)
    exact_mod_cast hdiv
  have hD_lower : 73 * (N_cal : ℝ) / (4 * (r : ℝ)) - 1 ≤ (D : ℝ) := by
    rw [hD_def]
    have hmod := Nat.div_add_mod (73 * N_cal) (4 * r)
    have hlt := Nat.mod_lt (73 * N_cal) (by omega : 0 < 4 * r)
    have hnat : 73 * N_cal < ((73 * N_cal) / (4 * r) + 1) * (4 * r) := by
      calc 73 * N_cal = 4 * r * ((73 * N_cal) / (4 * r)) + (73 * N_cal) % (4 * r) := hmod.symm
        _ < 4 * r * ((73 * N_cal) / (4 * r)) + 4 * r := by omega
        _ = ((73 * N_cal) / (4 * r) + 1) * (4 * r) := by ring
    have hR : 73 * (N_cal : ℝ) ≤
        (((73 * N_cal) / (4 * r) : ℕ) : ℝ) * (4 * (r : ℝ)) + 4 * (r : ℝ) := by
      have hcast : 73 * (N_cal : ℝ) <
          ((((73 * N_cal) / (4 * r) : ℕ) : ℝ) + 1) * (4 * (r : ℝ)) := by
        exact_mod_cast hnat
      linarith only [hcast]
    have hdiv : 73 * (N_cal : ℝ) / (4 * (r : ℝ)) ≤
        (((73 * N_cal) / (4 * r) : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hR]
    linarith only [hdiv]
  have haM_le : ((a_mult * M : ℕ) : ℝ) ≤ (D : ℝ) / 500 := by
    have hR : (500 : ℝ) * ((a_mult * M : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast ha_mult
    linarith only [hR]
  have ha_le : (a_mult : ℝ) ≤ (1 / 700000 : ℝ) * (D : ℝ) := by
    have hnat : 700000 * a_mult ≤ D := by
      calc 700000 * a_mult = 500 * (a_mult * 1400) := by ring
        _ ≤ 500 * (a_mult * M) := Nat.mul_le_mul_left 500 (Nat.mul_le_mul_left a_mult hM1400)
        _ ≤ D := ha_mult
    have hR : (700000 : ℝ) * (a_mult : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hu_bound : (u : ℝ) ≤ (1 / 700000 : ℝ) * (D : ℝ) + 6 := by
    have hu_R : (u : ℝ) ≤ (a_mult : ℝ) + 6 := by exact_mod_cast hu_le
    linarith only [hu_R, ha_le]
  -- Factor log bounds: `B₀`, `Z`, `21 * 4^M * B_mat`, `E₀`, `E₁`, `E₂`, `E₃`
  have hB₀_pos : 0 < B₀ := by rw [hB₀_eq]; positivity
  have hlog_B₀ : Real.log B₀ ≤ (12 + 24 * K_r) * (N : ℝ) :=
    k1_log_B0_le hr1 hM_le_NR hD_le_6NR hB₀_eq
  have hZ_pos : 0 < Z := by rw [hZ_eq]; positivity
  have hlog_n₀ : Real.log (n₀ : ℝ) ≤ L + 2 := by
    have hn_le_4N : (n₀ : ℝ) ≤ 4 * (N : ℝ) := by
      exact_mod_cast (by omega : n₀ ≤ 4 * N)
    have h1 := (Real.log_le_log_iff hn₀_pos (by positivity)).mpr hn_le_4N
    rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)] at h1
    have h4 := log_four_le_two
    dsimp [L]
    linarith only [h1, h4]
  have hlog_Z : Real.log Z ≤ (501 / 500 : ℝ) * (D : ℝ) * L + (48 + K_r) * (N : ℝ) := by
    rw [hZ_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hlogr_Kr : Real.log (r : ℝ) ≤ K_r :=
      (Real.log_le_log_iff hr_pos (by positivity)).mpr (by linarith only [hr_pos])
    have h1 : ((a_mult + 6 : ℕ) : ℝ) * Real.log (r : ℝ) ≤ K_r * (N : ℝ) := by
      have ha6 : ((a_mult + 6 : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        linarith only [ha_le, hD_le_6NR, h7_le_N]
      calc ((a_mult + 6 : ℕ) : ℝ) * Real.log (r : ℝ)
          ≤ (N : ℝ) * K_r := mul_le_mul ha6 hlogr_Kr (Real.log_nonneg hr1_R) (by positivity)
        _ = K_r * (N : ℝ) := by ring
    have h2 :
        ((D + (a_mult + 6) * M : ℕ) : ℝ) * Real.log (n₀ : ℝ) ≤
          (501 / 500 : ℝ) * (D : ℝ) * L + 48 * (N : ℝ) := by
      have hexp_le :
          ((D + (a_mult + 6) * M : ℕ) : ℝ) ≤ (501 / 500 : ℝ) * (D : ℝ) + 6 * (M : ℝ) := by
        have hsplit : D + (a_mult + 6) * M = D + (a_mult * M) + 6 * M := by ring
        rw [hsplit]
        push_cast at haM_le ⊢
        linarith only [haM_le]
      calc ((D + (a_mult + 6) * M : ℕ) : ℝ) * Real.log (n₀ : ℝ)
          ≤ ((501 / 500 : ℝ) * (D : ℝ) + 6 * (M : ℝ)) * (L + 2) :=
            mul_le_mul hexp_le hlog_n₀ (Real.log_nonneg (by exact_mod_cast hn₀1)) (by positivity)
        _ = (501 / 500 : ℝ) * (D : ℝ) * L + (1002 / 500 : ℝ) * (D : ℝ) +
              6 * ((M : ℝ) * L) + 12 * (M : ℝ) := by ring
        _ ≤ (501 / 500 : ℝ) * (D : ℝ) * L + 48 * (N : ℝ) := by
            linarith only [hD_le_6NR, hML_le_3N, hM_le_NR]
    linarith only [h1, h2]
  have hBmat_pos : 0 < B_mat := by rw [hBmat_eq]; positivity
  have hlog_top :
      Real.log (21 * (4 : ℝ) ^ M * B_mat) ≤
        (1 / 700000 : ℝ) * (D : ℝ) * L + (46 + 26 * K_r) * (N : ℝ) := by
    rw [Real.log_mul (by positivity) (ne_of_gt hBmat_pos),
      Real.log_mul (by norm_num) (by positivity),
      Real.log_pow,
      hBmat_eq,
      Real.log_mul (by positivity) (ne_of_gt hB₀_pos),
      Real.log_mul (by positivity) (by positivity),
      Real.log_pow, Real.log_pow]
    have h21 : Real.log 21 ≤ 5 * (N : ℝ) := by
      have h5 := k1_log_21_le_five
      nlinarith only [h5, hN1_R]
    have h4M : (M : ℝ) * Real.log 4 ≤ 2 * (N : ℝ) := by
      have h4 := log_four_le_two
      calc (M : ℝ) * Real.log 4 ≤ (M : ℝ) * 2 :=
            mul_le_mul_of_nonneg_left h4 (Nat.cast_nonneg M)
        _ ≤ 2 * (N : ℝ) := by linarith only [hM_le_NR]
    have hlog_4rN : Real.log (4 * (r : ℝ) * (N_cal : ℝ)) ≤ K_r + L := by
      have hle : 4 * (r : ℝ) * (N_cal : ℝ) ≤ (8 * (r : ℝ)) * (N : ℝ) := by
        have hNc : (N_cal : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (le_of_lt hN_cal_high)
        nlinarith only [hNc, hr_pos]
      have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hle
      rw [Real.log_mul (by positivity) (ne_of_gt hN_pos)] at hl
      exact hl
    have h1 :
        ((u + 1 : ℕ) : ℝ) * Real.log (4 * (r : ℝ) * (N_cal : ℝ)) ≤
          (1 / 700000 : ℝ) * (D : ℝ) * L + (21 + 2 * K_r) * (N : ℝ) := by
      have hu1 : ((u + 1 : ℕ) : ℝ) ≤ (1 / 700000 : ℝ) * (D : ℝ) + 7 := by
        push_cast; linarith only [hu_bound]
      have hpos_4rN : (1 : ℝ) ≤ 4 * (r : ℝ) * (N_cal : ℝ) := by
        have : 1 ≤ 4 * r * N_cal := Nat.mul_pos (Nat.mul_pos (by decide) hr1) hN_cal1
        exact_mod_cast this
      have hDKr : (D : ℝ) * K_r ≤ 6 * (N : ℝ) * K_r :=
        mul_le_mul_of_nonneg_right hD_le_6NR (le_of_lt hKr_pos)
      have h7Kr : 7 * K_r ≤ (N : ℝ) * K_r := by nlinarith only [h7_le_N, hKr_pos]
      calc ((u + 1 : ℕ) : ℝ) * Real.log (4 * (r : ℝ) * (N_cal : ℝ))
          ≤ ((1 / 700000 : ℝ) * (D : ℝ) + 7) * (K_r + L) :=
            mul_le_mul hu1 hlog_4rN (Real.log_nonneg hpos_4rN) (by positivity)
        _ = (1 / 700000 : ℝ) * (D : ℝ) * L + (1 / 700000 : ℝ) * ((D : ℝ) * K_r) +
              7 * K_r + 7 * L := by ring
        _ ≤ (1 / 700000 : ℝ) * (D : ℝ) * L + (21 + 2 * K_r) * (N : ℝ) := by
            linarith only [hDKr, h7Kr, hL_le_3N, hKr_pos, hN_pos]
    have h64M : (M : ℝ) * Real.log 64 ≤ 6 * (N : ℝ) := by
      have h64 := k1_log_64_le_six
      calc (M : ℝ) * Real.log 64 ≤ (M : ℝ) * 6 :=
            mul_le_mul_of_nonneg_left h64 (Nat.cast_nonneg M)
        _ ≤ 6 * (N : ℝ) := by linarith only [hM_le_NR]
    linarith only [h21, h4M, h1, h64M, hlog_B₀]
  have hE₀_pos : 0 < E₀ := by rw [hE₀_eq]; positivity
  have hE₁_pos : 0 < E₁ := by rw [hE₁_eq]; positivity
  have hE₂_pos : 0 < E₂ := by rw [hE₂_eq]; positivity
  have hE₃_pos : 0 < E₃ := by rw [hE₃_eq]; positivity
  have hlog_E₀ :
      Real.log E₀ ≤
        ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * (2 : ℝ)) * (D : ℝ) * L +
          (76 + 26 * K_r) * (N : ℝ) :=
    k1_log_Ej_le hr1 hM1 hN1 hN_cal_low hN_cal_high hD_le_6NR hL_le_3N hlog_M
      hu_bound h7_le_N (by norm_num) (by norm_num) hB₀_pos hlog_B₀ hM_le_NR hE₀_eq
  have hlog_E₁ :
      Real.log E₁ ≤
        ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * ((29 : ℝ) / 20)) * (D : ℝ) * L +
          (76 + 26 * K_r) * (N : ℝ) :=
    k1_log_Ej_le hr1 hM1 hN1 hN_cal_low hN_cal_high hD_le_6NR hL_le_3N hlog_M
      hu_bound h7_le_N (by norm_num) (by norm_num) hB₀_pos hlog_B₀ hM_le_NR hE₁_eq
  have hlog_E₂ :
      Real.log E₂ ≤
        ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * ((17 : ℝ) / 20)) * (D : ℝ) * L +
          (76 + 26 * K_r) * (N : ℝ) :=
    k1_log_Ej_le hr1 hM1 hN1 hN_cal_low hN_cal_high hD_le_6NR hL_le_3N hlog_M
      hu_bound h7_le_N (by norm_num) (by norm_num) hB₀_pos hlog_B₀ hM_le_NR hE₂_eq
  have hlog_E₃ :
      Real.log E₃ ≤
        ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * ((3 : ℝ) / 10)) * (D : ℝ) * L +
          (76 + 26 * K_r) * (N : ℝ) :=
    k1_log_Ej_le hr1 hM1 hN1 hN_cal_low hN_cal_high hD_le_6NR hL_le_3N hlog_M
      hu_bound h7_le_N (by norm_num) (by norm_num) hB₀_pos hlog_B₀ hM_le_NR hE₃_eq
  -- Two-sided `Real.log (x₀ : ℝ)` bounds
  have hlog_x₀_low : ((N_cal : ℝ) / (r : ℝ)) * L - (N : ℝ) ≤ Real.log (x₀ : ℝ) := by
    have hpow_low : (N : ℝ) ^ N_cal / (2 * Real.exp (2 * (N : ℝ))) ≤ (x₀ : ℝ) ^ r := by
      have hfac1 : (Nat.factorial N_cal : ℝ) ≤ (s_eff : ℝ) * (Nat.factorial n₀ : ℝ) := by
        have hs1 : (1 : ℝ) ≤ (s_eff : ℝ) := by exact_mod_cast hs
        have hfn : (Nat.factorial N_cal : ℝ) ≤ (Nat.factorial n₀ : ℝ) := by
          exact_mod_cast Nat.factorial_le hn₀_low
        have hfn0 : (0 : ℝ) ≤ (Nat.factorial n₀ : ℝ) := Nat.cast_nonneg _
        nlinarith only [hs1, hfn, hfn0]
      have hstirl := pow_self_le_exp_mul_factorial N_cal
      have hNNc : (N : ℝ) ^ N_cal ≤ (N_cal : ℝ) ^ N_cal :=
        pow_le_pow_left₀ (by positivity) (by exact_mod_cast hN_cal_low) N_cal
      have hexp_le : Real.exp (N_cal : ℝ) ≤ Real.exp (2 * (N : ℝ)) :=
        Real.exp_le_exp.mpr (by exact_mod_cast (le_of_lt hN_cal_high))
      have hfac_low :
          (N : ℝ) ^ N_cal ≤ Real.exp (2 * (N : ℝ)) * (((3 : ℝ) / 2) * (x₀ : ℝ) ^ r) := by
        calc (N : ℝ) ^ N_cal ≤ (N_cal : ℝ) ^ N_cal := hNNc
          _ ≤ Real.exp (N_cal : ℝ) * (Nat.factorial N_cal : ℝ) := hstirl
          _ ≤ Real.exp (2 * (N : ℝ)) * ((s_eff : ℝ) * (Nat.factorial n₀ : ℝ)) :=
              mul_le_mul hexp_le hfac1 (by positivity) (by positivity)
          _ ≤ Real.exp (2 * (N : ℝ)) * (((3 : ℝ) / 2) * (x₀ : ℝ) ^ r) :=
              mul_le_mul_of_nonneg_left hx₀_high (by positivity)
      rw [div_le_iff₀ (by positivity)]
      have hexp_p := Real.exp_pos (2 * (N : ℝ))
      have hpow_nn : (0 : ℝ) ≤ (x₀ : ℝ) ^ r := by positivity
      calc (N : ℝ) ^ N_cal
          ≤ Real.exp (2 * (N : ℝ)) * (((3 : ℝ) / 2) * (x₀ : ℝ) ^ r) := hfac_low
        _ ≤ Real.exp (2 * (N : ℝ)) * (2 * (x₀ : ℝ) ^ r) :=
            mul_le_mul_of_nonneg_left (by nlinarith only [hpow_nn]) (le_of_lt hexp_p)
        _ = (x₀ : ℝ) ^ r * (2 * Real.exp (2 * (N : ℝ))) := by ring
    have hlog_pow := (Real.log_le_log_iff (by positivity) (pow_pos hx₀_pos r)).mpr hpow_low
    rw [Real.log_pow, Real.log_div (by positivity) (by positivity),
      Real.log_pow, Real.log_mul (by norm_num) (ne_of_gt (Real.exp_pos _)),
      Real.log_exp] at hlog_pow
    have hlog2 := log_two_le_one
    have hr_log : (N_cal : ℝ) * L - 3 * (N : ℝ) ≤ (r : ℝ) * Real.log (x₀ : ℝ) := by
      dsimp [L] at hlog_pow ⊢
      linarith only [hlog_pow, hlog2, hN1_R]
    have hdiv_r : ((N_cal : ℝ) * L - 3 * (N : ℝ)) / (r : ℝ) ≤ Real.log (x₀ : ℝ) := by
      rw [div_le_iff₀ hr_pos]
      linarith only [hr_log]
    have herr_div : (3 * (N : ℝ)) / (r : ℝ) ≤ (N : ℝ) := by
      rw [div_le_iff₀ hr_pos]
      nlinarith only [hr7_R, hN_pos]
    calc ((N_cal : ℝ) / (r : ℝ)) * L - (N : ℝ)
        ≤ ((N_cal : ℝ) * L - 3 * (N : ℝ)) / (r : ℝ) := by
          rw [sub_div, mul_div_right_comm]
          linarith only [herr_div]
      _ ≤ Real.log (x₀ : ℝ) := hdiv_r
  have hlog2s_nn : 0 ≤ Real.log (2 * (s_eff : ℝ)) :=
    Real.log_nonneg (by linarith only [hs_pos, (by exact_mod_cast hs : (1 : ℝ) ≤ (s_eff : ℝ))])
  have hlog_x₀_high :
      Real.log (x₀ : ℝ) ≤
        (501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L +
          (1 + (1 / 7 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (N : ℝ) := by
    have hpow_high : (x₀ : ℝ) ^ r ≤ (2 * (s_eff : ℝ)) * (n₀ : ℝ) ^ n₀ := by
      have hfac_up : (Nat.factorial n₀ : ℝ) ≤ (n₀ : ℝ) ^ n₀ := by
        exact_mod_cast factorial_le_pow_self hn₀1
      have h1 : ((1 : ℝ) / 2) * (x₀ : ℝ) ^ r ≤ (s_eff : ℝ) * (n₀ : ℝ) ^ n₀ :=
        hx₀_low.trans (mul_le_mul_of_nonneg_left hfac_up (by positivity))
      linarith only [h1]
    have hlog_pow := (Real.log_le_log_iff (pow_pos hx₀_pos r) (by positivity)).mpr hpow_high
    rw [Real.log_pow, Real.log_mul (by positivity) (by positivity), Real.log_pow] at hlog_pow
    have h2s_N : Real.log (2 * (s_eff : ℝ)) ≤ Real.log (2 * (s_eff : ℝ)) * (N : ℝ) :=
      le_mul_of_one_le_right hlog2s_nn hN1_R
    have hn₀_sub_R : (n₀ : ℝ) ≤ (501 / 500 : ℝ) * (N_cal : ℝ) := by
      have h1 : (n₀ : ℝ) ≤ (N_cal : ℝ) + ((N / 500 : ℕ) : ℝ) := by exact_mod_cast hn₀_sub
      have h2 : ((N / 500 : ℕ) : ℝ) ≤ (N : ℝ) / 500 := by
        rw [le_div_iff₀ (by norm_num)]
        exact_mod_cast Nat.div_mul_le_self N 500
      have hNc : (N : ℝ) ≤ (N_cal : ℝ) := by exact_mod_cast hN_cal_low
      linarith only [h1, h2, hNc]
    have hn₀_log_le :
        (n₀ : ℝ) * Real.log (n₀ : ℝ) ≤ (501 / 500 : ℝ) * (N_cal : ℝ) * L + 5 * (N : ℝ) := by
      have hNc_le : (N_cal : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (le_of_lt hN_cal_high)
      calc (n₀ : ℝ) * Real.log (n₀ : ℝ)
          ≤ ((501 / 500 : ℝ) * (N_cal : ℝ)) * (L + 2) :=
            mul_le_mul hn₀_sub_R hlog_n₀ (Real.log_nonneg (by exact_mod_cast hn₀1)) (by positivity)
        _ = (501 / 500 : ℝ) * (N_cal : ℝ) * L + (1002 / 500 : ℝ) * (N_cal : ℝ) := by ring
        _ ≤ (501 / 500 : ℝ) * (N_cal : ℝ) * L + 5 * (N : ℝ) := by linarith only [hNc_le, hN_pos]
    have hr_log :
        (r : ℝ) * Real.log (x₀ : ℝ) ≤
          (501 / 500 : ℝ) * (N_cal : ℝ) * L + (5 + Real.log (2 * (s_eff : ℝ))) * (N : ℝ) := by
      linarith only [hlog_pow, h2s_N, hn₀_log_le]
    have hdiv_r :
        Real.log (x₀ : ℝ) ≤
          ((501 / 500 : ℝ) * (N_cal : ℝ) * L + (5 + Real.log (2 * (s_eff : ℝ))) * (N : ℝ)) /
            (r : ℝ) := by
      rw [le_div_iff₀ hr_pos]
      linarith only [hr_log]
    have herr_div :
        ((5 + Real.log (2 * (s_eff : ℝ))) * (N : ℝ)) / (r : ℝ) ≤
          (1 + (1 / 7 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (N : ℝ) := by
      rw [div_le_iff₀ hr_pos]
      have hcoef_r :
          5 + Real.log (2 * (s_eff : ℝ)) ≤
            (1 + (1 / 7 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (r : ℝ) := by
        nlinarith only [hr7_R, hlog2s_nn]
      have hm := mul_le_mul_of_nonneg_right hcoef_r (le_of_lt hN_pos)
      linarith only [hm]
    calc Real.log (x₀ : ℝ)
        ≤ ((501 / 500 : ℝ) * (N_cal : ℝ) * L + (5 + Real.log (2 * (s_eff : ℝ))) * (N : ℝ)) /
            (r : ℝ) := hdiv_r
      _ ≤ (501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L +
            (1 + (1 / 7 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (N : ℝ) := by
          rw [add_div]
          have hfirst :
              ((501 / 500 : ℝ) * (N_cal : ℝ) * L) / (r : ℝ) =
                (501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L := by ring
          rw [hfirst]
          linarith only [herr_div]
  -- Shared master threshold and auxiliary `ρ₇` numerator log bound
  set C_master : ℝ :=
    200 + 28 * K_r + Real.log (2 * (s_eff : ℝ)) + 6 * |Real.log (2 * C_eff)|
  have habs_C_nn : 0 ≤ |Real.log (2 * C_eff)| := abs_nonneg _
  have hNc_ge_N : (N : ℝ) ≤ (N_cal : ℝ) := by exact_mod_cast hN_cal_low
  have hNc_mul : ((N : ℝ) / (r : ℝ)) * L ≤ ((N_cal : ℝ) / (r : ℝ)) * L :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNc_ge_N (le_of_lt hr_pos))
      (le_of_lt hL_pos)
  have hNL_ge : 30 * (r : ℝ) * (C_master + 3) * (N : ℝ) ≤ (N : ℝ) * L := by
    have h1 : 30 * (r : ℝ) * (C_master + 3) ≤ L := by
      dsimp [C_master, K_r, L] at hN_log ⊢
      linarith only [hN_log]
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hN_pos)
    linarith only [hm]
  have hmain_decay :
      -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) + C_master * (N : ℝ) ≤ -3 * (N : ℝ) := by
    have hdiv :=
      (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 30 * (r : ℝ))).mpr hNL_ge
    have hsimp :
        (30 * (r : ℝ) * (C_master + 3) * (N : ℝ)) / (30 * (r : ℝ)) =
          (C_master + 3) * (N : ℝ) := by
      field_simp [ne_of_gt hr_pos]
    rw [hsimp] at hdiv
    have hrw : -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) = -(((N : ℝ) * L) / (30 * (r : ℝ))) := by
      ring
    rw [hrw]
    linarith only [hdiv]
  set A_ρ : ℝ := (2 * C_eff) * (4 * (N : ℝ)) ^ M
  have hAρ_pos : 0 < A_ρ := by dsimp [A_ρ]; positivity
  have hlog_Aρ : Real.log A_ρ ≤ (5 + |Real.log (2 * C_eff)|) * (N : ℝ) := by
    dsimp [A_ρ]
    rw [Real.log_mul (by positivity) (by positivity),
      Real.log_pow,
      Real.log_mul (by norm_num) (ne_of_gt hN_pos)]
    have hlog_2C : Real.log (2 * C_eff) ≤ |Real.log (2 * C_eff)| * (N : ℝ) := by
      calc Real.log (2 * C_eff) ≤ |Real.log (2 * C_eff)| := le_abs_self _
        _ = |Real.log (2 * C_eff)| * 1 := (mul_one _).symm
        _ ≤ |Real.log (2 * C_eff)| * (N : ℝ) := mul_le_mul_of_nonneg_left hN1_R habs_C_nn
    have hlog_4N : (M : ℝ) * (Real.log 4 + Real.log (N : ℝ)) ≤ 5 * (N : ℝ) := by
      have h4 := log_four_le_two
      calc (M : ℝ) * (Real.log 4 + Real.log (N : ℝ))
          ≤ (M : ℝ) * (2 + Real.log (N : ℝ)) :=
            mul_le_mul_of_nonneg_left (by linarith only [h4]) (Nat.cast_nonneg M)
        _ = 2 * (M : ℝ) + (M : ℝ) * L := by dsimp [L]; ring
        _ ≤ 5 * (N : ℝ) := by linarith only [hM_le_NR, hML_le_3N]
    linarith only [hlog_2C, hlog_4N]
  have hρ_pos : 0 < ρ₇ := by rw [hρ_eq]; positivity
  have hρ_le_one : ρ₇ ≤ 1 := by
    have hlog_ρ : Real.log ρ₇ ≤ 0 := by
      have hρ_A : ρ₇ = A_ρ / (x₀ : ℝ) ^ 7 := hρ_eq
      rw [hρ_A, Real.log_div (ne_of_gt hAρ_pos) (by positivity), Real.log_pow]
      push_cast
      have hsl_ρ : -7 * (((N_cal : ℝ) / (r : ℝ)) * L) ≤ -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
        have hrw1 : -7 * (((N : ℝ) / (r : ℝ)) * L) = -7 * (((N : ℝ) * L) / (r : ℝ)) := by ring
        have hrw2 :
            -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) =
              -(1 / 30 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
        have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
        have hstep : -7 * (((N : ℝ) / (r : ℝ)) * L) ≤ -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
          rw [hrw1, hrw2]
          linarith only [hpos_NLr]
        linarith only [hNc_mul, hstep]
      have herr_ρ : (5 + |Real.log (2 * C_eff)|) * (N : ℝ) + 7 * (N : ℝ) ≤ C_master * (N : ℝ) := by
        have hcoef : (5 + |Real.log (2 * C_eff)|) + 7 ≤ C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn, habs_C_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog_Aρ, hlog_x₀_low, hsl_ρ, herr_ρ, hmain_decay, hN1_R]
    have hexp := Real.exp_le_exp.mpr hlog_ρ
    rw [Real.exp_log hρ_pos, Real.exp_zero] at hexp
    exact hexp
  -- Tier 0: `Z * x₀^6 * E₀ < 1 / 7`
  have hT0 : Z * (x₀ : ℝ) ^ 6 * E₀ < (1 : ℝ) / 7 := by
    have hT0_pos : 0 < Z * (x₀ : ℝ) ^ 6 * E₀ := by positivity
    have hlog_T0 : Real.log (Z * (x₀ : ℝ) ^ 6 * E₀) ≤ -3 := by
      rw [Real.log_mul (by positivity) (ne_of_gt hE₀_pos),
        Real.log_mul (ne_of_gt hZ_pos) (by positivity),
        Real.log_pow]
      push_cast
      have hD_slope0 :
          6 * ((501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L) +
              ((501 / 500 : ℝ) + ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * (2 : ℝ))) *
                (D : ℝ) * L ≤
            -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) + 2 * (N : ℝ) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_lower (le_of_lt hL_pos)
        have h1 :
            6 * ((501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L) +
                ((501 / 500 : ℝ) + ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * (2 : ℝ))) *
                  (73 * (N_cal : ℝ) / (4 * (r : ℝ)) - 1) * L =
              -(292381 / 8400000 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) +
                (695797 / 2100000 : ℝ) * L := by ring
        have h2 :
            -(292381 / 8400000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(292381 / 8400000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(292381 / 8400000 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 30 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        have hL2 : (695797 / 2100000 : ℝ) * L ≤ 2 * (N : ℝ) := by
          linarith only [hL_le_3N, hN_pos]
        linarith only [hD_mul, hNc_mul, h1, h2, hL2]
      have herr0 :
          (48 + K_r) * (N : ℝ) +
              6 * ((1 + (1 / 7 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (N : ℝ)) +
              (76 + 26 * K_r) * (N : ℝ) + 2 * (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            (48 + K_r) + 6 * (1 + (1 / 7 : ℝ) * Real.log (2 * (s_eff : ℝ))) +
              (76 + 26 * K_r) + 2 ≤ C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn, habs_C_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog_Z, hlog_x₀_high, hlog_E₀, hD_slope0, herr0, hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T0
    rw [Real.exp_log hT0_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_three_lt_one_seventh
  -- Tier 1: `Z * x₀^6 * E₁ * ρ₇ < 1 / 7`
  have hT1 : Z * (x₀ : ℝ) ^ 6 * E₁ * ρ₇ < (1 : ℝ) / 7 := by
    have hT1_pos : 0 < Z * (x₀ : ℝ) ^ 6 * E₁ * ρ₇ := by positivity
    have hT1_rw : Z * (x₀ : ℝ) ^ 6 * E₁ * ρ₇ = Z * E₁ * (A_ρ / (x₀ : ℝ)) := by
      rw [hρ_eq]; field_simp [ne_of_gt hx₀_pos]
    have hlog_T1 : Real.log (Z * (x₀ : ℝ) ^ 6 * E₁ * ρ₇) ≤ -3 := by
      rw [hT1_rw,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (ne_of_gt hZ_pos) (ne_of_gt hE₁_pos),
        Real.log_div (ne_of_gt hAρ_pos) (ne_of_gt hx₀_pos)]
      have hD_slope1 :
          ((501 / 500 : ℝ) + ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * ((29 : ℝ) / 20))) *
              (D : ℝ) * L - ((N_cal : ℝ) / (r : ℝ)) * L ≤
            -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_upper (le_of_lt hL_pos)
        have h1 :
            ((501 / 500 : ℝ) + ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * ((29 : ℝ) / 20))) *
                (73 * (N_cal : ℝ) / (4 * (r : ℝ))) * L - ((N_cal : ℝ) / (r : ℝ)) * L =
              -(2983181 / 8400000 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) := by ring
        have h2 :
            -(2983181 / 8400000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(2983181 / 8400000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(2983181 / 8400000 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 30 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        linarith only [hD_mul, hNc_mul, h1, h2]
      have herr1 :
          (48 + K_r) * (N : ℝ) + (76 + 26 * K_r) * (N : ℝ) +
              (5 + |Real.log (2 * C_eff)|) * (N : ℝ) + (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            (48 + K_r) + (76 + 26 * K_r) + (5 + |Real.log (2 * C_eff)|) + 1 ≤ C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn, habs_C_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog_Z, hlog_E₁, hlog_Aρ, hlog_x₀_low, hD_slope1, herr1, hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T1
    rw [Real.exp_log hT1_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_three_lt_one_seventh
  -- Tier 2: `Z * x₀^6 * E₂ * ρ₇^2 < 1 / 7`
  have hT2 : Z * (x₀ : ℝ) ^ 6 * E₂ * ρ₇ ^ 2 < (1 : ℝ) / 7 := by
    have hT2_pos : 0 < Z * (x₀ : ℝ) ^ 6 * E₂ * ρ₇ ^ 2 := by positivity
    have hT2_rw : Z * (x₀ : ℝ) ^ 6 * E₂ * ρ₇ ^ 2 = Z * E₂ * (A_ρ ^ 2 / (x₀ : ℝ) ^ 8) := by
      rw [hρ_eq]; field_simp [ne_of_gt hx₀_pos]
    have hlog_T2 : Real.log (Z * (x₀ : ℝ) ^ 6 * E₂ * ρ₇ ^ 2) ≤ -3 := by
      rw [hT2_rw,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (ne_of_gt hZ_pos) (ne_of_gt hE₂_pos),
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      have hD_slope2 :
          ((501 / 500 : ℝ) + ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * ((17 : ℝ) / 20))) *
              (D : ℝ) * L - 8 * (((N_cal : ℝ) / (r : ℝ)) * L) ≤
            -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_upper (le_of_lt hL_pos)
        have h1 :
            ((501 / 500 : ℝ) + ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * ((17 : ℝ) / 20))) *
                (73 * (N_cal : ℝ) / (4 * (r : ℝ))) * L - 8 * (((N_cal : ℝ) / (r : ℝ)) * L) =
              -(463181 / 8400000 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) := by ring
        have h2 :
            -(463181 / 8400000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(463181 / 8400000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(463181 / 8400000 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 30 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        linarith only [hD_mul, hNc_mul, h1, h2]
      have herr2 :
          (48 + K_r) * (N : ℝ) + (76 + 26 * K_r) * (N : ℝ) +
              2 * ((5 + |Real.log (2 * C_eff)|) * (N : ℝ)) + 8 * (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            (48 + K_r) + (76 + 26 * K_r) + 2 * (5 + |Real.log (2 * C_eff)|) + 8 ≤ C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn, habs_C_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog_Z, hlog_E₂, hlog_Aρ, hlog_x₀_low, hD_slope2, herr2, hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T2
    rw [Real.exp_log hT2_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_three_lt_one_seventh
  -- Tier 3: `Z * x₀^6 * E₃ * ρ₇^3 < 1 / 7`
  have hT3 : Z * (x₀ : ℝ) ^ 6 * E₃ * ρ₇ ^ 3 < (1 : ℝ) / 7 := by
    have hT3_pos : 0 < Z * (x₀ : ℝ) ^ 6 * E₃ * ρ₇ ^ 3 := by positivity
    have hT3_rw : Z * (x₀ : ℝ) ^ 6 * E₃ * ρ₇ ^ 3 = Z * E₃ * (A_ρ ^ 3 / (x₀ : ℝ) ^ 15) := by
      rw [hρ_eq]; field_simp [ne_of_gt hx₀_pos]
    have hlog_T3 : Real.log (Z * (x₀ : ℝ) ^ 6 * E₃ * ρ₇ ^ 3) ≤ -3 := by
      rw [hT3_rw,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (ne_of_gt hZ_pos) (ne_of_gt hE₃_pos),
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      have hD_slope3 :
          ((501 / 500 : ℝ) + ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * ((3 : ℝ) / 10))) *
              (D : ℝ) * L - 15 * (((N_cal : ℝ) / (r : ℝ)) * L) ≤
            -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_upper (le_of_lt hL_pos)
        have h1 :
            ((501 / 500 : ℝ) + ((1 / 700000 : ℝ) - (2 / 3 : ℝ) * ((3 : ℝ) / 10))) *
                (73 * (N_cal : ℝ) / (4 * (r : ℝ))) * L - 15 * (((N_cal : ℝ) / (r : ℝ)) * L) =
              -(1017727 / 2800000 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) := by ring
        have h2 :
            -(1017727 / 2800000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(1017727 / 2800000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(1017727 / 2800000 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 30 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        linarith only [hD_mul, hNc_mul, h1, h2]
      have herr3 :
          (48 + K_r) * (N : ℝ) + (76 + 26 * K_r) * (N : ℝ) +
              3 * ((5 + |Real.log (2 * C_eff)|) * (N : ℝ)) + 15 * (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            (48 + K_r) + (76 + 26 * K_r) + 3 * (5 + |Real.log (2 * C_eff)|) + 15 ≤ C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn, habs_C_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog_Z, hlog_E₃, hlog_Aρ, hlog_x₀_low, hD_slope3, herr3, hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T3
    rw [Real.exp_log hT3_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_three_lt_one_seventh
  -- Tier 4: `21 * 4^M * Z * x₀^6 * B_mat * ρ₇^4 < 1 / 7`
  have hT4_pos : 0 < 21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 4 := by positivity
  have hT4 : 21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 4 < (1 : ℝ) / 7 := by
    have hT4_rw :
        21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 4 =
          (21 * (4 : ℝ) ^ M * B_mat) * Z * (A_ρ ^ 4 / (x₀ : ℝ) ^ 22) := by
      rw [hρ_eq]; field_simp [ne_of_gt hx₀_pos]
    have hlog_T4 : Real.log (21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 4) ≤ -3 := by
      rw [hT4_rw,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (ne_of_gt hZ_pos),
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow]
      push_cast
      have hD_slope4 :
          ((1 / 700000 : ℝ) + (501 / 500 : ℝ)) * (D : ℝ) * L -
              22 * (((N_cal : ℝ) / (r : ℝ)) * L) ≤
            -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_upper (le_of_lt hL_pos)
        have h1 :
            ((1 / 700000 : ℝ) + (501 / 500 : ℝ)) *
                (73 * (N_cal : ℝ) / (4 * (r : ℝ))) * L -
              22 * (((N_cal : ℝ) / (r : ℝ)) * L) =
            -(10397727 / 2800000 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) := by ring
        have h2 :
            -(10397727 / 2800000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(10397727 / 2800000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(10397727 / 2800000 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (30 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 30 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        linarith only [hD_mul, hNc_mul, h1, h2]
      have herr4 :
          (46 + 26 * K_r) * (N : ℝ) + (48 + K_r) * (N : ℝ) +
              4 * ((5 + |Real.log (2 * C_eff)|) * (N : ℝ)) + 22 * (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            (46 + 26 * K_r) + (48 + K_r) + 4 * (5 + |Real.log (2 * C_eff)|) + 22 ≤ C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn, habs_C_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog_top, hlog_Z, hlog_Aρ, hlog_x₀_low, hD_slope4, herr4, hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T4
    rw [Real.exp_log hT4_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_three_lt_one_seventh
  -- Tiers 5 and 6 follow immediately from `hT4` and `0 < ρ₇ ≤ 1`
  have hT5_pos : 0 < 21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 5 := by positivity
  have hT5 : 21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 5 < (1 : ℝ) / 7 := by
    have hle :
        21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 5 ≤
          21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 4 := by
      have hrw :
          21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 5 =
            (21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 4) * ρ₇ := by ring
      rw [hrw]
      exact mul_le_of_le_one_right (le_of_lt hT4_pos) hρ_le_one
    exact lt_of_le_of_lt hle hT4
  have hT6 : 21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 6 < (1 : ℝ) / 7 := by
    have hle :
        21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 6 ≤
          21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 5 := by
      have hrw :
          21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 6 =
            (21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 5) * ρ₇ := by ring
      rw [hrw]
      exact mul_le_of_le_one_right (le_of_lt hT5_pos) hρ_le_one
    exact lt_of_le_of_lt hle hT5
  exact ⟨hT0, hT1, hT2, hT3, hT4, hT5, hT6⟩

/-! ## Section 4: Unconditional `k = 1` Pair Repulsion for `d ≥ 7` and `d ≥ 8` (`θ = 1 / 3`) -/

private theorem k1_taylor_abs_sum_bound {M : ℕ}
    (c : Fin 7 → ℝ) (ω δ : Fin 1 → ℝ)
    {E₀ E₁ E₂ E₃ B_mat ρ₇ : ℝ}
    (_hE₀_nn : 0 ≤ E₀) (hE₁_nn : 0 ≤ E₁) (hE₂_nn : 0 ≤ E₂) (hE₃_nn : 0 ≤ E₃)
    (hBmat_nn : 0 ≤ B_mat) (hρ_nn : 0 ≤ ρ₇)
    (hδ : |δ 0| ≤ ρ₇)
    (h0 : |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 0) ω| ≤ E₀)
    (h1 : |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 1) ω| ≤ E₁)
    (h2 : |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 2) ω| ≤ E₂)
    (h3 : |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 3) ω| ≤ E₃)
    (hc : ∀ s : Fin 7, |c s| ≤ B_mat)
    (hω_low : 1 ≤ ω 0) (hω_high : ω 0 ≤ (2 : ℝ) ^ M) :
    |kummerDividedPartial k1Deg6Exponents c ![0] (fun i => ω i - δ i)| ≤
      E₀ + E₁ * ρ₇ + E₂ * ρ₇ ^ 2 + E₃ * ρ₇ ^ 3 +
        21 * (4 : ℝ) ^ M * B_mat * ρ₇ ^ 4 +
        21 * (4 : ℝ) ^ M * B_mat * ρ₇ ^ 5 +
        21 * (4 : ℝ) ^ M * B_mat * ρ₇ ^ 6 := by
  rw [k1_deg6_divided_taylor_expansion]
  refine (Finset.abs_sum_le_sum_abs _ _).trans ?_
  rw [Fin.sum_univ_seven]
  have hδ_pow : ∀ k : ℕ, |(-δ 0) ^ k| ≤ ρ₇ ^ k := fun k => by
    rw [abs_pow, abs_neg]
    exact pow_le_pow_left₀ (abs_nonneg _) hδ k
  have ht0 :
      |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 0) ω * (-δ 0) ^ (0 : Fin 7).val| ≤
        E₀ := by
    change |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 0) ω * (-δ 0) ^ 0| ≤ E₀
    simpa using h0
  have ht1 :
      |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 1) ω * (-δ 0) ^ (1 : Fin 7).val| ≤
        E₁ * ρ₇ := by
    change |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 1) ω * (-δ 0) ^ 1| ≤ E₁ * ρ₇
    rw [abs_mul]
    simpa [pow_one] using mul_le_mul h1 (hδ_pow 1) (abs_nonneg _) hE₁_nn
  have ht2 :
      |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 2) ω * (-δ 0) ^ (2 : Fin 7).val| ≤
        E₂ * ρ₇ ^ 2 := by
    change |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 2) ω * (-δ 0) ^ 2| ≤ E₂ * ρ₇ ^ 2
    rw [abs_mul]
    exact mul_le_mul h2 (hδ_pow 2) (abs_nonneg _) hE₂_nn
  have ht3 :
      |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 3) ω * (-δ 0) ^ (3 : Fin 7).val| ≤
        E₃ * ρ₇ ^ 3 := by
    change |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 3) ω * (-δ 0) ^ 3| ≤ E₃ * ρ₇ ^ 3
    rw [abs_mul]
    exact mul_le_mul h3 (hδ_pow 3) (abs_nonneg _) hE₃_nn
  have h21_nn : 0 ≤ 21 * (4 : ℝ) ^ M * B_mat := by positivity
  have ht4 :
      |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 4) ω * (-δ 0) ^ (4 : Fin 7).val| ≤
        21 * (4 : ℝ) ^ M * B_mat * ρ₇ ^ 4 := by
    change |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 4) ω * (-δ 0) ^ 4| ≤ _
    rw [abs_mul]
    exact mul_le_mul
      (k1_top_tiers_divided_partial_bound c ω hBmat_nn hc hω_low hω_high 4 (by decide))
      (hδ_pow 4) (abs_nonneg _) h21_nn
  have ht5 :
      |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 5) ω * (-δ 0) ^ (5 : Fin 7).val| ≤
        21 * (4 : ℝ) ^ M * B_mat * ρ₇ ^ 5 := by
    change |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 5) ω * (-δ 0) ^ 5| ≤ _
    rw [abs_mul]
    exact mul_le_mul
      (k1_top_tiers_divided_partial_bound c ω hBmat_nn hc hω_low hω_high 5 (by decide))
      (hδ_pow 5) (abs_nonneg _) h21_nn
  have ht6 :
      |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 6) ω * (-δ 0) ^ (6 : Fin 7).val| ≤
        21 * (4 : ℝ) ^ M * B_mat * ρ₇ ^ 6 := by
    change |kummerDividedPartial k1Deg6Exponents c (k1Deg6Exponents 6) ω * (-δ 0) ^ 6| ≤ _
    rw [abs_mul]
    exact mul_le_mul
      (k1_top_tiers_divided_partial_bound c ω hBmat_nn hc hω_low hω_high 6 (by decide))
      (hδ_pow 6) (abs_nonneg _) h21_nn
  have _ := hρ_nn
  linarith only [ht0, ht1, ht2, ht3, ht4, ht5, ht6]

/-- **Unconditional Single-Shift (`k = 1, L = 6`) Kummer Pair Repulsion for `7 ≤ d ≤ r` (`θ = 1 / 3`)**:
For every `r ≥ d ≥ 7`, `s_eff ≥ 1`, and `C_eff > 0`, with `K₀ = 500`, `A₀ = 4000`, and explicit
`N₀`, every subinterval `[N_cal, N_cal + H)` (`H = (N + K₀ - 1) / K₀`) and every `r`-divisible
shift `r ≤ β₁ ≤ ⌊N^{1/3}⌋` admits at most `A₀ * N / ⌊N^{1/3}⌋^2` gap-`d` depressed solution pairs
`(n - β₁, n)` in `depressedGapSolutions r s_eff 1 d C_eff N`. -/
theorem k1_kummer_repulsion_d_ge_7 (r d : ℕ) (hd7 : 7 ≤ d) (hdr : d ≤ r) :
    ∀ (s_eff : ℕ), 1 ≤ s_eff → ∀ (C_eff : ℝ), 0 < C_eff →
      ∃ (K₀ A₀ N₀ : ℕ), 1 ≤ K₀ ∧ 1 ≤ A₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let M : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))
          2 * r ≤ M →
          ∀ (b : Fin K₀) (β₁ : ℕ),
            r ∣ β₁ → r ≤ β₁ → β₁ ≤ M →
            let H : ℕ := (N + K₀ - 1) / K₀
            let N_cal : ℕ := N + (b : ℕ) * H
            ∀ A_fib : Finset ℕ,
              (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧
                n ∈ depressedGapSolutions r s_eff 1 d C_eff N ∧
                n - β₁ ∈ depressedGapSolutions r s_eff 1 d C_eff N) →
              (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2) := by
  classical
  intro s_eff hs C_eff hC
  have hr7 : 7 ≤ r := le_trans hd7 hdr
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hd2 : 2 ≤ d := by omega
  let X_min : ℕ := Nat.ceil (2 * C_eff) + 3
  let L_req : ℝ :=
    30 * (r : ℝ) *
      (203 + 28 * Real.log (8 * (r : ℝ)) +
        Real.log (2 * (s_eff : ℝ)) + 6 * |Real.log (2 * C_eff)|)
  let N₀ : ℕ :=
    max ((200 * r) ^ 3)
      (max (Nat.ceil (((1 : ℝ) + C_eff) * (X_min : ℝ) ^ r) + 1)
        (Nat.ceil (Real.exp L_req) + 1))
  refine ⟨500, 4000, N₀, by decide, by decide, ?_⟩
  intro N hN₀ M _h2rM b β₁ hβ_dvd hβ_low hβ_high H N_cal A_fib hAfib
  by_contra hgt
  have hA_card : ((4000 : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2) < (A_fib.card : ℝ) := not_le.mp hgt
  have hN_pow3 : (200 * r) ^ 3 ≤ N := le_trans (le_max_left _ _) hN₀
  have hN_Xmin_nat : Nat.ceil (((1 : ℝ) + C_eff) * (X_min : ℝ) ^ r) + 1 ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN₀)
  have hN_exp_nat : Nat.ceil (Real.exp L_req) + 1 ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN₀)
  have hN1 : 1 ≤ N := by
    have : 1 ≤ (200 * r) ^ 3 := Nat.one_le_pow 3 (200 * r) (by omega)
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hM_low : 200 * r ≤ M := by
    dsimp [M]
    refine Nat.le_floor ?_
    have hpow_le : (((200 * r : ℕ) : ℝ) ^ 3) ≤ (N : ℝ) := by exact_mod_cast hN_pow3
    have h1 := Real.rpow_le_rpow (by positivity) hpow_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 3)
    rw [← Real.rpow_natCast ((200 * r : ℕ) : ℝ) 3,
      ← Real.rpow_mul (Nat.cast_nonneg (200 * r))] at h1
    norm_num at h1
    exact_mod_cast h1
  have hM1400 : 1400 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM_rpow : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 3) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hM3 : M ^ 3 ≤ N := by
    have hpow3 : ((M : ℝ) ^ 3) ≤ (((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) hM_rpow 3
    have hrpow3 : (((N : ℝ) ^ ((1 : ℝ) / 3)) ^ 3) = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    rw [hrpow3] at hpow3
    exact_mod_cast hpow3
  have h8M_le_N : 8 * M ≤ N := by
    have h1 : 8 ≤ M ^ 2 := by
      calc 8 ≤ 1400 ^ 1 := by decide
        _ ≤ M ^ 1 := Nat.pow_le_pow_left hM1400 1
        _ ≤ M ^ 2 := Nat.pow_le_pow_right hM1 (by decide)
    have h2 : 8 * M ≤ M ^ 2 * M := Nat.mul_le_mul_right M h1
    have h3 : M ^ 2 * M = M ^ 3 := by ring
    omega
  have hMN : M < N := by omega
  have hX_min : 2 * C_eff + 2 < (X_min : ℝ) := by
    dsimp [X_min]
    have hceil := Nat.le_ceil (2 * C_eff)
    push_cast
    linarith only [hceil]
  have hN_Xmin : ((1 : ℝ) + C_eff) * (X_min : ℝ) ^ r < (N : ℝ) := by
    have hceil := Nat.le_ceil (((1 : ℝ) + C_eff) * (X_min : ℝ) ^ r)
    have hcast :
        (Nat.ceil (((1 : ℝ) + C_eff) * (X_min : ℝ) ^ r) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hN_Xmin_nat
    linarith only [hceil, hcast]
  have hN_log : L_req ≤ Real.log (N : ℝ) := by
    have hceil := Nat.le_ceil (Real.exp L_req)
    have hcast : (Nat.ceil (Real.exp L_req) : ℝ) + 1 ≤ (N : ℝ) := by
      exact_mod_cast hN_exp_nat
    have hexp_le : Real.exp L_req ≤ (N : ℝ) := by linarith only [hceil, hcast]
    have hlog := (Real.log_le_log_iff (Real.exp_pos _) hN_pos).mpr hexp_le
    rwa [Real.log_exp] at hlog
  -- Nonemptiness of `A_fib` gives `N ≤ N_cal < 2 * N`
  have hA_range : ∀ n ∈ A_fib, N ≤ n ∧ n < 2 * N := by
    intro n hn
    have hdep := (hAfib n hn).2.2.1
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp hdep).1
  have hAfib_ne : A_fib.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hlhs_pos : (0 : ℝ) < ((4000 : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2) := by positivity
    have hcard_pos : (0 : ℝ) < (A_fib.card : ℝ) := lt_trans hlhs_pos hA_card
    exact Nat.cast_pos.mp hcard_pos
  obtain ⟨n_wit, hn_wit⟩ := hAfib_ne
  have hN_cal_low : N ≤ N_cal := by dsimp [N_cal]; omega
  have hN_cal_high : N_cal < 2 * N :=
    lt_of_le_of_lt (hAfib n_wit hn_wit).1 (hA_range n_wit hn_wit).2
  -- Calibration degree `D = (73 * N_cal) / (4 * r)` satisfies `21 * M ≤ D` and `18 ≤ D`
  let D : ℕ := (73 * N_cal) / (4 * r)
  have hMD : 21 * M ≤ D := by
    dsimp [D]
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 4 * r)).mpr ?_
    have h1 : 21 * M * (4 * r) ≤ (200 * r) * M := by
      calc 21 * M * (4 * r) = 84 * (r * M) := by ring
        _ ≤ 200 * (r * M) := Nat.mul_le_mul_right _ (by decide)
        _ = (200 * r) * M := by ring
    have h2 : (200 * r) * M ≤ M * M := Nat.mul_le_mul_right M hM_low
    have h3 : M * M ≤ M ^ 3 := by
      calc M * M = M ^ 2 * 1 := by ring
        _ ≤ M ^ 2 * M := Nat.mul_le_mul_left (M ^ 2) hM1
        _ = M ^ 3 := by ring
    omega
  have h18_le_D : 18 ≤ D := by omega
  -- Single shift `B : Fin 1 → ℕ := fun _ => β₁ - 1`
  let B : Fin 1 → ℕ := fun _ => β₁ - 1
  have hB_pos : ∀ i : Fin 1, 1 ≤ B i := fun _ => by dsimp [B]; omega
  have hBM : ∀ i : Fin 1, B i ≤ M := fun _ => by dsimp [B]; omega
  -- Step 1: Construct 7 Partial-Tier Kummer polynomials (`K1PartialTierSiegel.lean`)
  let B₀ : ℝ := (4096 : ℝ) ^ M * (8 * (r : ℝ) ^ 4) ^ D
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
  obtain ⟨P, hP_deg, ⟨s_nz, _hs_ge2, hs_ne⟩, hP_coeff, hord3, hord2, hord1, hord0⟩ :=
    k1_partial_tier_init_construction hr7 hM1 h18_le_D B hBM
  -- Step 2: Select low-multiplicity point `n₀ ∈ A_fib` with `500 * (a_mult * M) ≤ D`
  obtain ⟨n₀, hn₀_mem, a_mult, ha_mult, hliouv⟩ :=
    k1_support_nonvanishing_and_liouville hr7 hM1 hMN hM3 hMD B hB_pos hBM
      P hP_deg ⟨s_nz, hs_ne⟩ A_fib hA_range hA_card
  obtain ⟨hn₀_low, hn₀_lt_H, hn₀_dep, hn₀_shift⟩ := hAfib n₀ hn₀_mem
  have hn₀_sub : n₀ ≤ N_cal + N / 500 := by
    dsimp [H] at hn₀_lt_H
    omega
  have hn₀_high_2Nc : n₀ < 2 * N_cal := by omega
  have hn₀_4N : n₀ < 4 * N := by omega
  have h2M_le_n₀ : 2 * M ≤ n₀ := by omega
  -- Step 3: Extract gap-`d` depressed witnesses `x₀` and `x₁` and apply gap-`d` simultaneous approx
  obtain ⟨x₀, hx₀1, hx₀_gap⟩ := (Finset.mem_filter.mp hn₀_dep).2
  have hx₀_dep2 :
      |(s_eff : ℝ) * (Nat.factorial n₀ : ℝ) - ((1 : ℕ) : ℝ) * (x₀ : ℝ) ^ r| ≤
        C_eff * (x₀ : ℝ) ^ (r - 2) := by
    have hx₀1R : (1 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hx₀1
    have hpow : (x₀ : ℝ) ^ (r - d) ≤ (x₀ : ℝ) ^ (r - 2) :=
      pow_le_pow_right₀ hx₀1R (by omega : r - d ≤ r - 2)
    exact hx₀_gap.trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hC))
  have hn₀_gt_Xmin : (((1 : ℕ) : ℝ) + C_eff) * (X_min : ℝ) ^ r < (n₀ : ℝ) := by
    have : (N : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (le_trans hN_cal_low hn₀_low)
    push_cast
    linarith only [hN_Xmin, this]
  obtain ⟨_hx₀_gt, hx₀_low_raw, hx₀_high_raw⟩ :=
    depressed_witness_properties hr2 hs (le_refl 1) hC hX_min hn₀_gt_Xmin hx₀1 hx₀_dep2
  have hx₀_low : ((1 : ℝ) / 2) * (x₀ : ℝ) ^ r ≤ (s_eff : ℝ) * (Nat.factorial n₀ : ℝ) := by
    push_cast at hx₀_low_raw
    linarith only [hx₀_low_raw]
  have hx₀_high : (s_eff : ℝ) * (Nat.factorial n₀ : ℝ) ≤ ((3 : ℝ) / 2) * (x₀ : ℝ) ^ r := by
    push_cast at hx₀_high_raw
    linarith only [hx₀_high_raw]
  have hmem1 := Finset.mem_filter.mp hn₀_shift
  have hn1_ge_N : N ≤ n₀ - β₁ := (Finset.mem_Ico.mp hmem1.1).1
  obtain ⟨x₁, hx₁1, hx₁_gap⟩ := hmem1.2
  have hx₁_dep2 :
      |(s_eff : ℝ) * (Nat.factorial (n₀ - β₁) : ℝ) - ((1 : ℕ) : ℝ) * (x₁ : ℝ) ^ r| ≤
        C_eff * (x₁ : ℝ) ^ (r - 2) := by
    have hx₁1R : (1 : ℝ) ≤ (x₁ : ℝ) := by exact_mod_cast hx₁1
    have hpow : (x₁ : ℝ) ^ (r - d) ≤ (x₁ : ℝ) ^ (r - 2) :=
      pow_le_pow_right₀ hx₁1R (by omega : r - d ≤ r - 2)
    exact hx₁_gap.trans (mul_le_mul_of_nonneg_left hpow (le_of_lt hC))
  have hn1_gt_Xmin : (((1 : ℕ) : ℝ) + C_eff) * (X_min : ℝ) ^ r < ((n₀ - β₁ : ℕ) : ℝ) := by
    have : (N : ℝ) ≤ ((n₀ - β₁ : ℕ) : ℝ) := by exact_mod_cast hn1_ge_N
    push_cast
    linarith only [hN_Xmin, this]
  obtain ⟨hx₁_gt, _, _⟩ :=
    depressed_witness_properties hr2 hs (le_refl 1) hC hX_min hn1_gt_Xmin hx₁1 hx₁_dep2
  have hx₁_large : 2 * C_eff + 2 < (x₁ : ℝ) :=
    lt_trans hX_min (by exact_mod_cast hx₁_gt)
  have hx₁_le_x₀ : x₁ ≤ x₀ :=
    depressed_witness_mono hr2 hs (le_refl 1) hC (Nat.sub_le n₀ β₁)
      hx₁_large hx₀1 hx₁_dep2 hx₀_dep2
  let p : Fin 1 → ℕ := fun _ => n₀ ^ (β₁ / r) * x₁
  let ω : Fin 1 → ℝ := kummerRealVec r B (1 / (n₀ : ℝ))
  let δ : Fin 1 → ℝ := fun i => ω i - (p i : ℝ) / (x₀ : ℝ)
  let ρ₇ : ℝ := 2 * C_eff * (4 * (N : ℝ)) ^ M / (x₀ : ℝ) ^ 7
  have hρ_nn : 0 ≤ ρ₇ := by dsimp [ρ₇]; positivity
  have hβn : β₁ ≤ n₀ := by omega
  have hsim :=
    lemma23_simultaneous_approx_gap_d hd2 hdr hs (le_refl 1) hC hβ_dvd hβ_low hβ_high
      hβn hn₀_4N hx₀1 hx₁1 hx₁_le_x₀ hx₀_gap hx₁_gap
  have hp_pos : ∀ i : Fin 1, 1 ≤ p i := fun _ => hsim.1
  have hδ_le : |δ 0| ≤ ρ₇ := by
    have h23 := hsim.2
    dsimp [δ, ω, kummerRealVec, B, p, ρ₇] at h23 ⊢
    push_cast at h23 ⊢
    rw [div_one] at h23
    refine h23.trans ?_
    have hx₀1R : (1 : ℝ) ≤ (x₀ : ℝ) := by exact_mod_cast hx₀1
    have hx_pow : (x₀ : ℝ) ^ 7 ≤ (x₀ : ℝ) ^ d := pow_le_pow_right₀ hx₀1R hd7
    have hx7_pos : (0 : ℝ) < (x₀ : ℝ) ^ 7 := pow_pos (by linarith only [hx₀1R]) 7
    exact div_le_div_of_nonneg_left (by positivity) hx7_pos hx_pow
  obtain ⟨hω_low, hω_high⟩ := omegaReal_one_div_le_two_pow hr1 hM1 (hBM 0) h2M_le_n₀
  -- Step 4: Obtain nonvanishing derivative order `u ≤ a_mult + 6` and nonzero integer `m`
  obtain ⟨u, hu_le, m, hm_ne, hm_eq⟩ := hliouv x₀ hx₀1 p hp_pos
  let Z_nat : ℕ := r ^ (a_mult + 6) * n₀ ^ (D + (a_mult + 6) * M)
  let Z : ℝ := (r : ℝ) ^ (a_mult + 6) * (n₀ : ℝ) ^ (D + (a_mult + 6) * M)
  have hZ_cast : (Z_nat : ℝ) = Z := by dsimp [Z_nat, Z]; push_cast; rfl
  let c_eval : Fin 7 → ℝ := fun s =>
    (((padeAngle (polyT r M) (kummerPolyTA B M (k1Deg6Exponents s)) (P s) u).eval
      (1 / (n₀ : ℚ)) : ℚ) : ℝ)
  let B_mat : ℝ := (4 * (r : ℝ) * (N_cal : ℝ)) ^ (u + 1) * (64 : ℝ) ^ M * B₀
  let E₀ : ℝ :=
    896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
      ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ ((2 : ℝ) * (D : ℝ))
  let E₁ : ℝ :=
    896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
      ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((29 : ℝ) / 20) * (D : ℝ))
  let E₂ : ℝ :=
    896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
      ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((17 : ℝ) / 20) * (D : ℝ))
  let E₃ : ℝ :=
    896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
      ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((3 : ℝ) / 10) * (D : ℝ))
  -- Step 5: Verify Leibniz divided-power remainder bounds `E₀..E₃` and matrix bound `B_mat`
  have h2_6M : (2 : ℝ) ^ (6 * M) = (64 : ℝ) ^ M := by
    rw [pow_mul]
    norm_num
  have h896_eq : (2 : ℝ) ^ (6 + 1) * ((7 : ℕ) : ℝ) = 896 := by norm_num
  have hc_bound : ∀ s : Fin 7, |c_eval s| ≤ B_mat := by
    intro s
    have hb := kummer_nagata_eval_abs_bound hr1 hM1 h8M_le_N hN_cal_low hn₀_low hn₀_high_2Nc
      B hBM (k1Deg6Exponents s) (k1Deg6Exponents_sum_le_six s) (P s) (hP_deg s)
      hB₀_nn (hP_coeff s) (u := u)
    rw [h2_6M] at hb
    exact hb
  have hE₀_bound : |kummerDividedPartial k1Deg6Exponents c_eval (k1Deg6Exponents 0) ω| ≤ E₀ := by
    have hfloor : Nat.floor ((2 : ℝ) * (D : ℝ)) = 2 * D := by
      have : (2 : ℝ) * (D : ℝ) = ((2 * D : ℕ) : ℝ) := by push_cast; ring
      rw [this, Nat.floor_natCast]
    have hb := kummer_leibniz_divided_eval_bound_nonneg hr1 hM1 h8M_le_N hN_cal_low
      hn₀_low hn₀_high_2Nc B hBM k1Deg6Exponents k1Deg6Exponents_sum_le_six P hP_deg hB₀_nn
      hP_coeff (k1Deg6Exponents 0) (k1Deg6Exponents_sum_le_six 0)
      (w := (2 : ℝ)) (by norm_num) (u := u) (by rw [hfloor]; exact hord0)
    dsimp [E₀]
    calc |kummerDividedPartial k1Deg6Exponents c_eval (k1Deg6Exponents 0) ω|
        ≤ (2 : ℝ) ^ (6 + 1) * ((7 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
            (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (6 * M) * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ ((2 : ℝ) * (D : ℝ)) := hb
      _ = 896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ ((2 : ℝ) * (D : ℝ)) := by
          rw [h2_6M, h896_eq]
  have hE₁_bound : |kummerDividedPartial k1Deg6Exponents c_eval (k1Deg6Exponents 1) ω| ≤ E₁ := by
    have hfloor : Nat.floor (((29 : ℝ) / 20) * (D : ℝ)) = (29 * D) / 20 :=
      nat_floor_rat_mul_eq_div_k1 29 20 D (by decide)
    have hb := kummer_leibniz_divided_eval_bound_nonneg hr1 hM1 h8M_le_N hN_cal_low
      hn₀_low hn₀_high_2Nc B hBM k1Deg6Exponents k1Deg6Exponents_sum_le_six P hP_deg hB₀_nn
      hP_coeff (k1Deg6Exponents 1) (k1Deg6Exponents_sum_le_six 1)
      (w := (29 : ℝ) / 20) (by norm_num) (u := u) (by rw [hfloor]; exact hord1)
    dsimp [E₁]
    calc |kummerDividedPartial k1Deg6Exponents c_eval (k1Deg6Exponents 1) ω|
        ≤ (2 : ℝ) ^ (6 + 1) * ((7 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
            (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (6 * M) * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((29 : ℝ) / 20) * (D : ℝ)) := hb
      _ = 896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((29 : ℝ) / 20) * (D : ℝ)) := by
          rw [h2_6M, h896_eq]
  have hE₂_bound : |kummerDividedPartial k1Deg6Exponents c_eval (k1Deg6Exponents 2) ω| ≤ E₂ := by
    have hfloor : Nat.floor (((17 : ℝ) / 20) * (D : ℝ)) = (17 * D) / 20 :=
      nat_floor_rat_mul_eq_div_k1 17 20 D (by decide)
    have hb := kummer_leibniz_divided_eval_bound_nonneg hr1 hM1 h8M_le_N hN_cal_low
      hn₀_low hn₀_high_2Nc B hBM k1Deg6Exponents k1Deg6Exponents_sum_le_six P hP_deg hB₀_nn
      hP_coeff (k1Deg6Exponents 2) (k1Deg6Exponents_sum_le_six 2)
      (w := (17 : ℝ) / 20) (by norm_num) (u := u) (by rw [hfloor]; exact hord2)
    dsimp [E₂]
    calc |kummerDividedPartial k1Deg6Exponents c_eval (k1Deg6Exponents 2) ω|
        ≤ (2 : ℝ) ^ (6 + 1) * ((7 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
            (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (6 * M) * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((17 : ℝ) / 20) * (D : ℝ)) := hb
      _ = 896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((17 : ℝ) / 20) * (D : ℝ)) := by
          rw [h2_6M, h896_eq]
  have hE₃_bound : |kummerDividedPartial k1Deg6Exponents c_eval (k1Deg6Exponents 3) ω| ≤ E₃ := by
    have hfloor : Nat.floor (((3 : ℝ) / 10) * (D : ℝ)) = (3 * D) / 10 :=
      nat_floor_rat_mul_eq_div_k1 3 10 D (by decide)
    have hb := kummer_leibniz_divided_eval_bound_nonneg hr1 hM1 h8M_le_N hN_cal_low
      hn₀_low hn₀_high_2Nc B hBM k1Deg6Exponents k1Deg6Exponents_sum_le_six P hP_deg hB₀_nn
      hP_coeff (k1Deg6Exponents 3) (k1Deg6Exponents_sum_le_six 3)
      (w := (3 : ℝ) / 10) (by norm_num) (u := u) (by rw [hfloor]; exact hord3)
    dsimp [E₃]
    calc |kummerDividedPartial k1Deg6Exponents c_eval (k1Deg6Exponents 3) ω|
        ≤ (2 : ℝ) ^ (6 + 1) * ((7 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
            (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (6 * M) * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((3 : ℝ) / 10) * (D : ℝ)) := hb
      _ = 896 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (64 : ℝ) ^ M * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((3 : ℝ) / 10) * (D : ℝ)) := by
          rw [h2_6M, h896_eq]
  -- Step 6: Combine 7-tier Taylor bound + asymptotic `< 1/7` decay vs `1 ≤ |(m : ℝ)|`
  have hZx_nn : 0 ≤ Z * (x₀ : ℝ) ^ 6 := by dsimp [Z]; positivity
  have harg_eq : (fun i : Fin 1 => (p i : ℝ) / (x₀ : ℝ)) = (fun i => ω i - δ i) := by
    funext i
    dsimp [δ]
    ring
  have htaylor_le :=
    k1_taylor_abs_sum_bound c_eval ω δ
      (by dsimp [E₀]; positivity) (by dsimp [E₁]; positivity)
      (by dsimp [E₂]; positivity) (by dsimp [E₃]; positivity)
      (by dsimp [B_mat]; positivity) hρ_nn
      hδ_le hE₀_bound hE₁_bound hE₂_bound hE₃_bound hc_bound hω_low hω_high
  obtain ⟨hT0_lt, hT1_lt, hT2_lt, hT3_lt, hT4_lt, hT5_lt, hT6_lt⟩ :=
    k1_kummer_asymptotic_tier_bounds hr7 hs hC hM_low hM_rpow hN_cal_low hN_cal_high
      hn₀_low hn₀_sub rfl ha_mult hu_le hx₀1 hx₀_low hx₀_high hN_log
      rfl rfl rfl rfl rfl rfl rfl rfl
  have h1_le_m : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast this
  have hm_abs_le :
      |(m : ℝ)| ≤
        (Z * (x₀ : ℝ) ^ 6 * E₀) +
        (Z * (x₀ : ℝ) ^ 6 * E₁ * ρ₇) +
        (Z * (x₀ : ℝ) ^ 6 * E₂ * ρ₇ ^ 2) +
        (Z * (x₀ : ℝ) ^ 6 * E₃ * ρ₇ ^ 3) +
        (21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 4) +
        (21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 5) +
        (21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 6) := by
    have hm_eq' :
        (m : ℝ) =
          Z * (x₀ : ℝ) ^ 6 *
            kummerDividedPartial k1Deg6Exponents c_eval ![0] (fun i => ω i - δ i) := by
      rw [hm_eq, hZ_cast, harg_eq]
    rw [hm_eq', abs_mul, abs_of_nonneg hZx_nn]
    calc (Z * (x₀ : ℝ) ^ 6) *
            |kummerDividedPartial k1Deg6Exponents c_eval ![0] (fun i => ω i - δ i)|
        ≤ (Z * (x₀ : ℝ) ^ 6) *
            (E₀ + E₁ * ρ₇ + E₂ * ρ₇ ^ 2 + E₃ * ρ₇ ^ 3 +
              21 * (4 : ℝ) ^ M * B_mat * ρ₇ ^ 4 +
              21 * (4 : ℝ) ^ M * B_mat * ρ₇ ^ 5 +
              21 * (4 : ℝ) ^ M * B_mat * ρ₇ ^ 6) :=
          mul_le_mul_of_nonneg_left htaylor_le hZx_nn
      _ = (Z * (x₀ : ℝ) ^ 6 * E₀) +
            (Z * (x₀ : ℝ) ^ 6 * E₁ * ρ₇) +
            (Z * (x₀ : ℝ) ^ 6 * E₂ * ρ₇ ^ 2) +
            (Z * (x₀ : ℝ) ^ 6 * E₃ * ρ₇ ^ 3) +
            (21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 4) +
            (21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 5) +
            (21 * (4 : ℝ) ^ M * Z * (x₀ : ℝ) ^ 6 * B_mat * ρ₇ ^ 6) := by ring
  linarith only [h1_le_m, hm_abs_le, hT0_lt, hT1_lt, hT2_lt, hT3_lt, hT4_lt, hT5_lt, hT6_lt]

/-- **Unconditional Single-Shift (`k = 1`) Kummer Pair Repulsion for `8 ≤ d ≤ r` (`θ = 1 / 3`)**:
Immediate specialization of `k1_kummer_repulsion_d_ge_7`. -/
theorem k1_kummer_repulsion_d_ge_8 (r d : ℕ) (hd8 : 8 ≤ d) (hdr : d ≤ r) :
    ∀ (s_eff : ℕ), 1 ≤ s_eff → ∀ (C_eff : ℝ), 0 < C_eff →
      ∃ (K₀ A₀ N₀ : ℕ), 1 ≤ K₀ ∧ 1 ≤ A₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let M : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))
          2 * r ≤ M →
          ∀ (b : Fin K₀) (β₁ : ℕ),
            r ∣ β₁ → r ≤ β₁ → β₁ ≤ M →
            let H : ℕ := (N + K₀ - 1) / K₀
            let N_cal : ℕ := N + (b : ℕ) * H
            ∀ A_fib : Finset ℕ,
              (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧
                n ∈ depressedGapSolutions r s_eff 1 d C_eff N ∧
                n - β₁ ∈ depressedGapSolutions r s_eff 1 d C_eff N) →
              (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2) :=
  k1_kummer_repulsion_d_ge_7 r d (by omega) hdr

end PadeLean
