import PadeLean.Prop21EndToEnd
import PadeLean.CubicJetSiegel
import PadeLean.KummerNagata
import PadeLean.KummerDetNonzero

namespace PadeLean

open Finset Polynomial

/-!
# Cubic Multivariate Jet-Padé `4`-Tuple Repulsion for `r ≥ 4`

Complete unconditional proof of **Theorem 1.1(ii) (`thm:general-r3`(ii))** in
`paper_jet_kummer.tex` (lines 581–644) and `pade-lean/CUBIC_MATH.md` (§3–§5), establishing
`cubic_jet_repulsion_r_ge_4` unconditionally with zero extra hypotheses.
-/

/-! ## Section 1: Exact 20-Term Divided-Power Multivariate Taylor Identity -/

private theorem multiBinom_vec3_zero (e : Fin 3 → ℕ) :
    multiBinom e ![0, 0, 0] = 1 := by
  unfold multiBinom
  rw [Fin.prod_univ_three]
  simp

private theorem multiBinom_self {k : ℕ} (e : Fin k → ℕ) :
    multiBinom e e = 1 := by
  unfold multiBinom
  exact Finset.prod_eq_one fun i _ => Nat.choose_self (e i)

private theorem multiBinom_eq_zero_of_not_le {k : ℕ} {e ν : Fin k → ℕ}
    (h : ¬ ∀ i : Fin k, ν i ≤ e i) :
    multiBinom e ν = 0 := by
  rw [not_forall] at h
  obtain ⟨i, hi⟩ := h
  unfold multiBinom
  exact Finset.prod_eq_zero (Finset.mem_univ i) (Nat.choose_eq_zero_of_lt (not_le.mp hi))

private theorem exists_cubicJet20Exponents (ν : Fin 3 → ℕ)
    (hν : ∑ i : Fin 3, ν i ≤ 3) :
    ∃ t : Fin 20, cubicJet20Exponents t = ν := by
  rw [Fin.sum_univ_three] at hν
  have h0 : ν 0 < 4 := by omega
  have h1 : ν 1 < 4 := by omega
  have h2 : ν 2 < 4 := by omega
  have hdec :
      ∀ a b c : Fin 4, a.1 + b.1 + c.1 ≤ 3 →
        ∃ t : Fin 20,
          cubicJet20Exponents t 0 = a.1 ∧
          cubicJet20Exponents t 1 = b.1 ∧
          cubicJet20Exponents t 2 = c.1 := by
    decide
  obtain ⟨t, ht0, ht1, ht2⟩ := hdec ⟨ν 0, h0⟩ ⟨ν 1, h1⟩ ⟨ν 2, h2⟩ hν
  refine ⟨t, funext fun i => ?_⟩
  fin_cases i
  · exact ht0
  · exact ht1
  · exact ht2

private theorem sub_pow_eq_sum_choose (a b : ℝ) (n : ℕ) :
    (a - b) ^ n =
      ∑ m ∈ Finset.range (n + 1),
        (Nat.choose n m : ℝ) * a ^ (n - m) * (-b) ^ m := by
  have h : a - b = (-b) + a := by ring
  rw [h, add_pow]
  refine Finset.sum_congr rfl fun m _ => ?_
  ring

private theorem cubic_monomial_taylor_expand (e : Fin 3 → ℕ)
    (he : ∑ i : Fin 3, e i ≤ 3) (ω δ : Fin 3 → ℝ) :
    ∏ i : Fin 3, (ω i - δ i) ^ (e i) =
      ∑ t : Fin 20,
        (multiBinom e (cubicJet20Exponents t) : ℝ) *
          (∏ i : Fin 3, (ω i) ^ (e i - cubicJet20Exponents t i)) *
          (∏ i : Fin 3, (-δ i) ^ (cubicJet20Exponents t i)) := by
  classical
  let term : (Fin 3 → ℕ) → ℝ := fun ν =>
    (multiBinom e ν : ℝ) *
      (∏ i : Fin 3, (ω i) ^ (e i - ν i)) *
      (∏ i : Fin 3, (-δ i) ^ (ν i))
  let box : Finset (Fin 3 → ℕ) := Fintype.piFinset fun i : Fin 3 => Finset.range (e i + 1)
  have hprod :
      ∏ i : Fin 3, (ω i - δ i) ^ (e i) = ∑ ν ∈ box, term ν := by
    have h1 :
        ∏ i : Fin 3, (ω i - δ i) ^ (e i) =
          ∏ i : Fin 3,
            ∑ m ∈ Finset.range (e i + 1),
              (Nat.choose (e i) m : ℝ) * (ω i) ^ (e i - m) * (-δ i) ^ m := by
      refine Finset.prod_congr rfl fun i _ => sub_pow_eq_sum_choose (ω i) (δ i) (e i)
    rw [h1, Finset.prod_univ_sum]
    refine Finset.sum_congr rfl fun ν _ => ?_
    dsimp [term, multiBinom]
    rw [Nat.cast_prod, Finset.prod_mul_distrib, Finset.prod_mul_distrib]
  rw [hprod]
  let E_img : Finset (Fin 3 → ℕ) := Finset.univ.image cubicJet20Exponents
  have himg_sum :
      ∑ ν ∈ E_img, term ν = ∑ t : Fin 20, term (cubicJet20Exponents t) :=
    Finset.sum_image fun a _ b _ hab => cubicJet20Exponents_injective hab
  rw [← himg_sum]
  refine Finset.sum_subset ?_ ?_
  · intro ν hν
    have hle : ∀ i : Fin 3, ν i ≤ e i := by
      intro i
      have hi := (Fintype.mem_piFinset.mp hν) i
      exact Nat.lt_succ_iff.mp (Finset.mem_range.mp hi)
    have hsum_le : ∑ i : Fin 3, ν i ≤ 3 :=
      (Finset.sum_le_sum fun i _ => hle i).trans he
    obtain ⟨t, rfl⟩ := exists_cubicJet20Exponents ν hsum_le
    exact Finset.mem_image_of_mem cubicJet20Exponents (Finset.mem_univ t)
  · intro ν _ hnot
    have hnot_le : ¬ ∀ i : Fin 3, ν i ≤ e i := by
      intro hle
      apply hnot
      exact Fintype.mem_piFinset.mpr fun i => Finset.mem_range.mpr (Nat.lt_succ_of_le (hle i))
    dsimp [term]
    rw [multiBinom_eq_zero_of_not_le hnot_le]
    simp

/-- **Exact 20-Term Divided-Power Multivariate Taylor Identity
(`paper_jet_kummer.tex` lines 611–617)**:
For any `c : Fin 20 → ℝ` and `ω, δ : Fin 3 → ℝ`,
`F(ω - δ) = ∑_{t : Fin 20} ((1 / E_t!) ∂_Y^{E_t} F)(ω) · (-δ)^{E_t}`. -/
theorem cubic_jet_divided_taylor_expansion (c : Fin 20 → ℝ) (ω δ : Fin 3 → ℝ) :
    kummerDividedPartial cubicJet20Exponents c ![0, 0, 0] (fun i => ω i - δ i) =
      ∑ t : Fin 20,
        kummerDividedPartial cubicJet20Exponents c (cubicJet20Exponents t) ω *
          ∏ i : Fin 3, (-δ i) ^ (cubicJet20Exponents t i) := by
  unfold kummerDividedPartial
  have hrhs :
      (∑ t : Fin 20,
        (∑ s : Fin 20,
          (multiBinom (cubicJet20Exponents s) (cubicJet20Exponents t) : ℝ) * c s *
            ∏ i : Fin 3, (ω i) ^ (cubicJet20Exponents s i - cubicJet20Exponents t i)) *
          ∏ i : Fin 3, (-δ i) ^ (cubicJet20Exponents t i)) =
      ∑ s : Fin 20,
        c s *
          ∑ t : Fin 20,
            (multiBinom (cubicJet20Exponents s) (cubicJet20Exponents t) : ℝ) *
              (∏ i : Fin 3, (ω i) ^ (cubicJet20Exponents s i - cubicJet20Exponents t i)) *
              (∏ i : Fin 3, (-δ i) ^ (cubicJet20Exponents t i)) := by
    trans (∑ t : Fin 20, ∑ s : Fin 20,
      c s * ((multiBinom (cubicJet20Exponents s) (cubicJet20Exponents t) : ℝ) *
        (∏ i : Fin 3, (ω i) ^ (cubicJet20Exponents s i - cubicJet20Exponents t i)) *
        (∏ i : Fin 3, (-δ i) ^ (cubicJet20Exponents t i))))
    · refine Finset.sum_congr rfl fun t _ => ?_
      rw [Finset.sum_mul]
      refine Finset.sum_congr rfl fun s _ => by ring
    · rw [Finset.sum_comm]
      refine Finset.sum_congr rfl fun s _ => (Finset.mul_sum _ _ _).symm
  rw [hrhs]
  refine Finset.sum_congr rfl fun s _ => ?_
  rw [multiBinom_vec3_zero, Nat.cast_one, one_mul,
    ← cubic_monomial_taylor_expand (cubicJet20Exponents s) (cubicJet20Exponents_sum_le_three s) ω δ]
  rfl

/-! ## Section 2: Support Extraction, Root-Multiplicity Pigeonhole, and Liouville Integrality -/

private theorem padeScaledAngle_zero_P (T TA : Polynomial ℤ) :
    ∀ u : ℕ, padeScaledAngle T TA 0 u = 0
  | 0 => rfl
  | u + 1 => by simp [padeScaledAngle, padeScaledAngle_zero_P T TA u]

private theorem padeAngle_zero_P (T TA : Polynomial ℤ) (u : ℕ) :
    padeAngle T TA 0 u = 0 := by
  simp [padeAngle, padeScaledAngle_zero_P]

private theorem cubic_monomial_x0_cubed_eq_rat (e : Fin 3 → ℕ)
    (he : ∑ i : Fin 3, e i ≤ 3) {x₀ : ℕ} (hx₀ : 1 ≤ x₀) (p : Fin 3 → ℕ) :
    ((x₀ ^ (3 - ∑ i : Fin 3, e i) * ∏ i : Fin 3, (p i) ^ (e i) : ℕ) : ℚ) =
      (x₀ : ℚ) ^ 3 * ∏ i : Fin 3, ((p i : ℚ) / (x₀ : ℚ)) ^ (e i) := by
  have hx₀_ne : (x₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  have h3_split : 3 = (3 - ∑ i : Fin 3, e i) + ∑ i : Fin 3, e i := (Nat.sub_add_cancel he).symm
  have hx3 : (x₀ : ℚ) ^ 3 = (x₀ : ℚ) ^ (3 - ∑ i : Fin 3, e i) * (x₀ : ℚ) ^ (∑ i : Fin 3, e i) := by
    conv_lhs => rw [h3_split, pow_add]
  have hprod_div :
      ∏ i : Fin 3, ((p i : ℚ) / (x₀ : ℚ)) ^ (e i) =
        (∏ i : Fin 3, (p i : ℚ) ^ (e i)) / (x₀ : ℚ) ^ (∑ i : Fin 3, e i) := by
    rw [Fin.prod_univ_three, Fin.prod_univ_three, Fin.sum_univ_three,
      div_pow, div_pow, div_pow, pow_add, pow_add]
    field_simp [hx₀_ne]
  rw [hx3, hprod_div]
  push_cast
  have hpow_ne : (x₀ : ℚ) ^ (∑ i : Fin 3, e i) ≠ 0 := pow_ne_zero _ hx₀_ne
  field_simp [hpow_ne]

private theorem cubic_exists_low_multiplicity_point (A : Finset ℕ) (hpos : ∀ n ∈ A, 1 ≤ n)
    {M N D : ℕ} (hM : 1 ≤ M) (hM5 : M ^ 5 ≤ N)
    (hcard : ((10500 : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4) < (A.card : ℝ))
    {Δ : Polynomial ℚ} (hΔ : Δ ≠ 0) (hdeg : Δ.natDegree ≤ 21 * D) :
    ∃ n₀ ∈ A, 500 * (Δ.rootMultiplicity (1 / (n₀ : ℚ)) * M) ≤ D := by
  have hM4_pos : (0 : ℝ) < (M : ℝ) ^ 4 := pow_pos (Nat.cast_pos.mpr hM) 4
  have hcard_mul : 10500 * N < A.card * M ^ 4 := by
    have hR : (10500 : ℝ) * (N : ℝ) < (A.card : ℝ) * (M : ℝ) ^ 4 :=
      (div_lt_iff₀ hM4_pos).mp hcard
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
      ∑ n ∈ A, (500 * (Δ.rootMultiplicity (1 / (n : ℚ)) * M)) ≤ 10500 * D * M := by
    have hfactor :
        ∑ n ∈ A, (500 * (Δ.rootMultiplicity (1 / (n : ℚ)) * M)) =
          (500 * M) * (∑ n ∈ A, Δ.rootMultiplicity (1 / (n : ℚ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hfactor]
    have hroots := sum_reciprocal_rootMultiplicity_le_natDegree A hpos hΔ
    calc (500 * M) * (∑ n ∈ A, Δ.rootMultiplicity (1 / (n : ℚ)))
        ≤ (500 * M) * (21 * D) := Nat.mul_le_mul_left (500 * M) (hroots.trans hdeg)
      _ = 10500 * D * M := by ring
  have hcomb : A.card * (D + 1) ≤ 10500 * D * M := hsum_lower.trans hsum_upper
  have hmul_M4 : A.card * M ^ 4 * (D + 1) ≤ 10500 * D * M ^ 5 := by
    have h1 := Nat.mul_le_mul_right (M ^ 4) hcomb
    calc A.card * M ^ 4 * (D + 1)
        = A.card * (D + 1) * M ^ 4 := by ring
      _ ≤ 10500 * D * M * M ^ 4 := h1
      _ = 10500 * D * M ^ 5 := by ring
  have hle_N : 10500 * D * M ^ 5 ≤ 10500 * N * D := by
    calc 10500 * D * M ^ 5
        ≤ 10500 * D * N := Nat.mul_le_mul_left (10500 * D) hM5
      _ = 10500 * N * D := by ring
  have hlt : 10500 * N * D < A.card * M ^ 4 * (D + 1) := by
    have h1 : 10500 * N * D ≤ A.card * M ^ 4 * D :=
      Nat.mul_le_mul_right D (le_of_lt hcard_mul)
    have h2 : 0 < A.card * M ^ 4 :=
      Nat.mul_pos (Finset.card_pos.mpr hA_nonempty) (Nat.pow_pos hM)
    calc 10500 * N * D ≤ A.card * M ^ 4 * D := h1
      _ < A.card * M ^ 4 * D + A.card * M ^ 4 := Nat.lt_add_of_pos_right h2
      _ = A.card * M ^ 4 * (D + 1) := by ring
  exact absurd (hmul_M4.trans hle_N) (not_le_of_gt hlt)

/-- **Support Extraction, Root-Multiplicity Pigeonhole, and `Z * x₀^3` Liouville Integrality
(`paper_jet_kummer.tex` lines 601–608 & `CUBIC_MATH.md` §4–§5)**:
Given `P : Fin 20 → Polynomial ℤ` of degree `≤ D` (not all zero, `190 * M ≤ D`) and a fiber
`A_fib ⊆ [N, 2N)` with `10500 * N / M^4 < A_fib.card` (`M^5 ≤ N`), some `n₀ ∈ A_fib` has
support-Wronskian multiplicity `a_mult` at `1 / n₀` satisfying `500 * (a_mult * M) ≤ D` and,
for every `x₀ ≥ 1` and `p : Fin 3 → ℕ` (`∀ i, 1 ≤ p i`), admits a derivative order
`u ≤ a_mult + 19` such that `Z * x₀^3 * F^{⟨u⟩}(1 / n₀, p / x₀) ∈ ℤ \ {0}` where
`Z = r^{a_mult + 19} * n₀^{D + (a_mult + 19) * M}`. -/
theorem cubic_jet_support_nonvanishing_and_liouville
    {r M D N : ℕ} (hr : 4 ≤ r) (hM1 : 1 ≤ M) (hMN : M < N)
    (hM5 : M ^ 5 ≤ N) (hMD : 190 * M ≤ D)
    (B : Fin 3 → ℕ) (hB_inj : Function.Injective B)
    (hB_pos : ∀ i : Fin 3, 1 ≤ B i) (hBM : ∀ i : Fin 3, B i ≤ M)
    (P : Fin 20 → Polynomial ℤ) (hP_deg : ∀ s : Fin 20, (P s).natDegree ≤ D)
    (hP_ne : ∃ s : Fin 20, P s ≠ 0)
    (A_fib : Finset ℕ)
    (hA_range : ∀ n ∈ A_fib, N ≤ n ∧ n < 2 * N)
    (hA_card : ((10500 : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4) < (A_fib.card : ℝ)) :
    ∃ n₀ ∈ A_fib, ∃ a_mult : ℕ,
      500 * (a_mult * M) ≤ D ∧
      ∀ (x₀ : ℕ), 1 ≤ x₀ →
        ∀ (p : Fin 3 → ℕ), (∀ i : Fin 3, 1 ≤ p i) →
          ∃ u : ℕ, u ≤ a_mult + 19 ∧
            let Z : ℕ := r ^ (a_mult + 19) * n₀ ^ (D + (a_mult + 19) * M)
            let c_eval : Fin 20 → ℝ := fun s =>
              (((padeAngle (polyT r M) (kummerPolyTA B M (cubicJet20Exponents s)) (P s) u).eval
                (1 / (n₀ : ℚ)) : ℚ) : ℝ)
            ∃ m : ℤ, m ≠ 0 ∧
              (m : ℝ) =
                (Z : ℝ) * (x₀ : ℝ) ^ 3 *
                  kummerDividedPartial cubicJet20Exponents c_eval ![0, 0, 0]
                    (fun i => (p i : ℝ) / (x₀ : ℝ)) := by
  classical
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  let S : Finset (Fin 20) := Finset.univ.filter fun s => P s ≠ 0
  set q : ℕ := S.card
  obtain ⟨s_nz, hs_nz⟩ := hP_ne
  have hq_pos : 0 < q :=
    Finset.card_pos.mpr ⟨s_nz, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hs_nz⟩⟩
  have hq_le : q ≤ 20 := (Finset.card_le_univ S).trans (by simp)
  let emb : Fin q ↪o Fin 20 := S.orderEmbOfFin rfl
  let E_sub : Fin q → (Fin 3 → ℕ) := fun idx => cubicJet20Exponents (emb idx)
  let P_sub : Fin q → Polynomial ℤ := fun idx => P (emb idx)
  have hE_sub_inj : Function.Injective E_sub :=
    cubicJet20Exponents_injective.comp emb.injective
  have hE_sub_lt : ∀ (idx : Fin q) (i : Fin 3), E_sub idx i < r := by
    intro idx i
    have hsum := cubicJet20Exponents_sum_le_three (emb idx)
    have hi : E_sub idx i ≤ ∑ j : Fin 3, cubicJet20Exponents (emb idx) j :=
      Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)
    omega
  have hP_sub_ne : ∀ idx : Fin q, P_sub idx ≠ 0 := by
    intro idx
    exact (Finset.mem_filter.mp (Finset.orderEmbOfFin_mem S rfl idx)).2
  have hP_sub_deg : ∀ idx : Fin q, (P_sub idx).natDegree ≤ D :=
    fun idx => hP_deg (emb idx)
  have hΔ_ne : deltaTilde (polyT r M) (fun idx => kummerPolyTA B M (E_sub idx)) P_sub ≠ 0 :=
    kummer_deltaTilde_ne_zero hr2 B hB_inj hB_pos hBM E_sub hE_sub_inj hE_sub_lt P_sub hP_sub_ne
  let ΔQ : Polynomial ℚ :=
    (deltaTilde (polyT r M) (fun idx => kummerPolyTA B M (E_sub idx)) P_sub).map
      (Int.castRingHom ℚ)
  have hΔQ_ne : ΔQ ≠ 0 := map_intCast_ne_zero hΔ_ne
  have hΔQ_deg : ΔQ.natDegree ≤ 21 * D := by
    dsimp [ΔQ]
    rw [natDegree_map_intCast]
    have hdeg_raw := kummer_natDegree_deltaTilde_le (r := r) hM1 B hBM E_sub P_sub hP_sub_deg
    have hq_pair : q * (q - 1) / 2 ≤ 190 := by
      have : q * (q - 1) ≤ 20 * 19 := Nat.mul_le_mul hq_le (Nat.sub_le_sub_right hq_le 1)
      omega
    have hqD : q * D ≤ 20 * D := Nat.mul_le_mul_right D hq_le
    have hqM : (q * (q - 1) / 2) * M ≤ 190 * M := Nat.mul_le_mul_right M hq_pair
    omega
  have hA_pos : ∀ n ∈ A_fib, 1 ≤ n := fun n hn => by
    have := (hA_range n hn).1
    omega
  obtain ⟨n₀, hn₀_mem, ha_bound⟩ :=
    cubic_exists_low_multiplicity_point A_fib hA_pos hM1 hM5 hA_card hΔQ_ne hΔQ_deg
  set a_mult : ℕ := ΔQ.rootMultiplicity (1 / (n₀ : ℚ))
  have hn₀_ge_N : N ≤ n₀ := (hA_range n₀ hn₀_mem).1
  have hMn₀ : M < n₀ := lt_of_lt_of_le hMN hn₀_ge_N
  have hn₀1 : 1 ≤ n₀ := by omega
  obtain ⟨u_idx, _hu_strict, hdet⟩ :=
    kummer_wronskian_full_rank_submatrix hr2 hM1 hMn₀ B hB_inj hB_pos hBM
      E_sub hE_sub_inj hE_sub_lt P_sub hP_sub_ne
  refine ⟨n₀, hn₀_mem, a_mult, ha_bound, fun x₀ hx₀1 p hp_pos => ?_⟩
  let Z : ℕ := r ^ (a_mult + 19) * n₀ ^ (D + (a_mult + 19) * M)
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
    have hu_le : (u_idx j : ℕ) ≤ a_mult + 19 := by omega
    exact (kummer_nagata_integrality_and_denom hr1 hM1 hn₀1 B hBM
      (E_sub idx) (P_sub idx) (hP_sub_deg idx) hu_le).2
  let μ : Fin 20 → ℕ := fun s =>
    x₀ ^ (3 - ∑ i : Fin 3, cubicJet20Exponents s i) *
      ∏ i : Fin 3, (p i) ^ (cubicJet20Exponents s i)
  have hμ_pos : ∀ s : Fin 20, 1 ≤ μ s := by
    intro s
    dsimp [μ]
    refine Nat.mul_pos (Nat.one_le_pow _ x₀ hx₀1) ?_
    rw [Fin.prod_univ_three]
    exact Nat.mul_pos
      (Nat.mul_pos (Nat.one_le_pow _ _ (hp_pos 0)) (Nat.one_le_pow _ _ (hp_pos 1)))
      (Nat.one_le_pow _ _ (hp_pos 2))
  let p_sub : Fin q → ℕ := fun idx => μ (emb idx)
  obtain ⟨j_sel, hj_low⟩ :=
    support_restricted_lower_bound hq_pos Pmat hdet Z hZ_pos hint_sub p_sub
      (fun idx => hμ_pos (emb idx))
  let u : ℕ := (u_idx j_sel : ℕ)
  have hu_le : u ≤ a_mult + 19 := by
    have hlt : u < a_mult + q := (u_idx j_sel).isLt
    omega
  have hint_all :
      ∀ s : Fin 20,
        ∃ z : ℤ,
          (Z : ℚ) *
            (padeAngle (polyT r M) (kummerPolyTA B M (cubicJet20Exponents s)) (P s) u).eval
              (1 / (n₀ : ℚ)) = z := by
    intro s
    exact (kummer_nagata_integrality_and_denom hr1 hM1 hn₀1 B hBM
      (cubicJet20Exponents s) (P s) (hP_deg s) hu_le).2
  choose z_all hz_all using hint_all
  let m : ℤ := ∑ s : Fin 20, z_all s * (μ s : ℤ)
  have hm_Q :
      (m : ℚ) =
        (Z : ℚ) *
          ∑ s : Fin 20,
            (padeAngle (polyT r M) (kummerPolyTA B M (cubicJet20Exponents s)) (P s) u).eval
              (1 / (n₀ : ℚ)) * (μ s : ℚ) := by
    push_cast [m]
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun s _ => ?_
    rw [← hz_all s, mul_assoc]
  have hsum_sub_eq :
      (∑ idx : Fin q, Pmat idx j_sel * (p_sub idx : ℚ)) =
        ∑ s : Fin 20,
          (padeAngle (polyT r M) (kummerPolyTA B M (cubicJet20Exponents s)) (P s) u).eval
            (1 / (n₀ : ℚ)) * (μ s : ℚ) := by
    have hbij :
        (∑ idx : Fin q, Pmat idx j_sel * (p_sub idx : ℚ)) =
          ∑ s ∈ S,
            (padeAngle (polyT r M) (kummerPolyTA B M (cubicJet20Exponents s)) (P s) u).eval
              (1 / (n₀ : ℚ)) * (μ s : ℚ) := by
      refine Finset.sum_bij (fun idx _ => emb idx) ?_ ?_ ?_ ?_
      · intro idx _
        exact Finset.orderEmbOfFin_mem S rfl idx
      · intro a _ b _ hab
        exact emb.injective hab
      · intro s hs
        have hrange : Set.range emb = (S : Set (Fin 20)) := Finset.range_orderEmbOfFin S rfl
        have hs_range : s ∈ Set.range emb := by rwa [hrange]
        obtain ⟨idx, rfl⟩ := hs_range
        exact ⟨idx, Finset.mem_univ idx, rfl⟩
      · intro idx _
        rfl
    rw [hbij]
    refine Finset.sum_subset (Finset.subset_univ _) fun s _ hs_not => ?_
    have hPs0 : P s = 0 := by simpa [S] using hs_not
    rw [hPs0, padeAngle_zero_P]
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
          ∑ s : Fin 20,
            (((padeAngle (polyT r M) (kummerPolyTA B M (cubicJet20Exponents s)) (P s) u).eval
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
        (x₀ : ℝ) ^ 3 * ∏ i : Fin 3, ((p i : ℝ) / (x₀ : ℝ)) ^ (cubicJet20Exponents s i) := by
    have hQ := cubic_monomial_x0_cubed_eq_rat (cubicJet20Exponents s)
      (cubicJet20Exponents_sum_le_three s) hx₀1 p
    have hR := congr_arg (fun q_val : ℚ => (q_val : ℝ)) hQ
    dsimp [μ]
    push_cast at hR ⊢
    exact hR
  rw [hμ_R, multiBinom_vec3_zero, Nat.cast_one, one_mul]
  have hprod_eq :
      (∏ i : Fin 3, ((p i : ℝ) / (x₀ : ℝ)) ^ (cubicJet20Exponents s i - ![0, 0, 0] i)) =
        ∏ i : Fin 3, ((p i : ℝ) / (x₀ : ℝ)) ^ (cubicJet20Exponents s i) := rfl
  rw [hprod_eq]
  ring

/-! ## Section 3: Explicit `o(1)`-Free Finite-`N` Tier 0–3 Decay Bounds -/

private theorem exp_neg_three_lt_quarter : Real.exp (-3 : ℝ) < (1 : ℝ) / 4 := by
  have h2 : (2 : ℝ) ≤ Real.exp 1 := by linarith [Real.add_one_le_exp (1 : ℝ)]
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

private theorem log_three_le_two : Real.log 3 ≤ 2 := by
  have h : Real.log 3 ≤ Real.log 4 :=
    (Real.log_le_log_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  exact h.trans log_four_le_two

private theorem log_eight_le_three : Real.log 8 ≤ 3 := by
  have h8 : (8 : ℝ) = (2 : ℝ) ^ 3 := by norm_num
  rw [h8, Real.log_pow]
  have h2 := log_two_le_one
  push_cast
  linarith only [h2]

private theorem log_six_le_three : Real.log 6 ≤ 3 := by
  have h : Real.log 6 ≤ Real.log 8 :=
    (Real.log_le_log_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  exact h.trans log_eight_le_three

private theorem log_ten_le_four : Real.log 10 ≤ 4 := by
  have h16 : Real.log 16 ≤ 4 := by
    have : (16 : ℝ) = (2 : ℝ) ^ 4 := by norm_num
    rw [this, Real.log_pow]
    have h2 := log_two_le_one
    push_cast
    linarith only [h2]
  have h : Real.log 10 ≤ Real.log 16 :=
    (Real.log_le_log_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  exact h.trans h16

private theorem log_128_le_seven : Real.log 128 ≤ 7 := by
  have h128 : (128 : ℝ) = (2 : ℝ) ^ 7 := by norm_num
  rw [h128, Real.log_pow]
  have h2 := log_two_le_one
  push_cast
  linarith only [h2]

private theorem log_320_le_nine : Real.log 320 ≤ 9 := by
  have h512 : Real.log 512 ≤ 9 := by
    have : (512 : ℝ) = (2 : ℝ) ^ 9 := by norm_num
    rw [this, Real.log_pow]
    have h2 := log_two_le_one
    push_cast
    linarith only [h2]
  have h : Real.log 320 ≤ Real.log 512 :=
    (Real.log_le_log_iff (by norm_num) (by norm_num)).mpr (by norm_num)
  exact h.trans h512

private theorem cubic_log_B0_le
    {r M D N : ℕ} {B₀ : ℝ}
    (hr1 : 1 ≤ r) (hM1 : 1 ≤ M)
    (hM_le_NR : (M : ℝ) ≤ (N : ℝ))
    (hD_le_2NR : (D : ℝ) ≤ 2 * (N : ℝ))
    (hlog_M : Real.log (M : ℝ) ≤ Real.log (N : ℝ) / 5)
    (hB₀_eq :
      B₀ = (128 : ℝ) ^ M *
        (4 * (r : ℝ) ^ 10 * (2 * (M : ℝ)) ^ ((467 : ℝ) / 1100)) ^ D) :
    Real.log B₀ ≤
      (467 / 5500 : ℝ) * (D : ℝ) * Real.log (N : ℝ) +
        (9 + 20 * Real.log (8 * (r : ℝ))) * (N : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  set L : ℝ := Real.log (N : ℝ)
  set K_r : ℝ := Real.log (8 * (r : ℝ))
  have hKr_pos : 0 < K_r := Real.log_pos (by linarith only [hr_pos, (by exact_mod_cast hr1 : (1 : ℝ) ≤ (r : ℝ))])
  rw [hB₀_eq,
    Real.log_mul (by positivity) (by positivity),
    Real.log_pow, Real.log_pow,
    Real.log_mul (by positivity) (by positivity),
    Real.log_rpow (by positivity),
    Real.log_mul (by norm_num) (ne_of_gt hM_pos)]
  have h1 : (M : ℝ) * Real.log 128 ≤ 7 * (N : ℝ) := by
    have h7 := log_128_le_seven
    calc (M : ℝ) * Real.log 128 ≤ (M : ℝ) * 7 :=
          mul_le_mul_of_nonneg_left h7 (Nat.cast_nonneg M)
      _ ≤ 7 * (N : ℝ) := by linarith only [hM_le_NR]
  have h4r10 : Real.log (4 * (r : ℝ) ^ 10) ≤ 10 * K_r := by
    have h10Kr : 10 * K_r = Real.log ((8 * (r : ℝ)) ^ 10) := by
      dsimp [K_r]; rw [Real.log_pow]; push_cast; rfl
    rw [h10Kr]
    refine (Real.log_le_log_iff (by positivity) (by positivity)).mpr ?_
    rw [mul_pow]
    exact mul_le_mul_of_nonneg_right (by norm_num : (4 : ℝ) ≤ 8 ^ 10) (by positivity)
  have h2 : (D : ℝ) * Real.log (4 * (r : ℝ) ^ 10) ≤ 20 * K_r * (N : ℝ) := by
    calc (D : ℝ) * Real.log (4 * (r : ℝ) ^ 10)
        ≤ (D : ℝ) * (10 * K_r) := mul_le_mul_of_nonneg_left h4r10 (Nat.cast_nonneg D)
      _ ≤ (2 * (N : ℝ)) * (10 * K_r) := mul_le_mul_of_nonneg_right hD_le_2NR (by positivity)
      _ = 20 * K_r * (N : ℝ) := by ring
  have h3 : (D : ℝ) * (((467 : ℝ) / 1100) * Real.log 2) ≤ 2 * (N : ℝ) := by
    have hlog2 := log_two_le_one
    have hsub : ((467 : ℝ) / 1100) * Real.log 2 ≤ 1 := by linarith only [hlog2]
    calc (D : ℝ) * (((467 : ℝ) / 1100) * Real.log 2)
        ≤ (D : ℝ) * 1 := mul_le_mul_of_nonneg_left hsub (Nat.cast_nonneg D)
      _ ≤ 2 * (N : ℝ) := by linarith only [hD_le_2NR]
  have h4 : (D : ℝ) * (((467 : ℝ) / 1100) * Real.log (M : ℝ)) ≤ (467 / 5500 : ℝ) * (D : ℝ) * L := by
    have hm := mul_le_mul_of_nonneg_left hlog_M (by positivity : (0 : ℝ) ≤ (D : ℝ) * ((467 : ℝ) / 1100))
    dsimp [L] at hlog_M hm ⊢
    linarith only [hm]
  linarith only [h1, h2, h3, h4]

private theorem cubic_log_Ej_le
    {r M D N N_cal u : ℕ} {B₀ E_w w : ℝ}
    (hr1 : 1 ≤ r) (hM1 : 1 ≤ M) (hN1 : 1 ≤ N)
    (hN_cal_low : N ≤ N_cal) (hN_cal_high : N_cal < 2 * N)
    (hD_le_2NR : (D : ℝ) ≤ 2 * (N : ℝ))
    (hL_le_5N : Real.log (N : ℝ) ≤ 5 * (N : ℝ))
    (hlog_M : Real.log (M : ℝ) ≤ Real.log (N : ℝ) / 5)
    (hu_bound : (u : ℝ) ≤ (1 / 400000 : ℝ) * (D : ℝ) + 19)
    (h20_le_N : (20 : ℝ) ≤ (N : ℝ))
    (hw0 : 0 ≤ w) (hw3 : w ≤ 3)
    (hB₀_pos : 0 < B₀)
    (hlog_B₀ :
      Real.log B₀ ≤
        (467 / 5500 : ℝ) * (D : ℝ) * Real.log (N : ℝ) +
          (9 + 20 * Real.log (8 * (r : ℝ))) * (N : ℝ))
    (hM_le_NR : (M : ℝ) ≤ (N : ℝ))
    (hE_eq :
      E_w = 320 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (8 : ℝ) ^ M * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (w * (D : ℝ))) :
    Real.log E_w ≤
      ((467 / 5500 : ℝ) + (1 / 400000 : ℝ) - (4 / 5 : ℝ) * w) * (D : ℝ) * Real.log (N : ℝ) +
        (135 + 22 * Real.log (8 * (r : ℝ))) * (N : ℝ) := by
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hN_cal1 : 1 ≤ N_cal := le_trans hN1 hN_cal_low
  set L : ℝ := Real.log (N : ℝ)
  set K_r : ℝ := Real.log (8 * (r : ℝ))
  have hKr_pos : 0 < K_r := Real.log_pos (by linarith only [hr_pos, (by exact_mod_cast hr1 : (1 : ℝ) ≤ (r : ℝ))])
  rw [hE_eq,
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (ne_of_gt hB₀_pos),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by positivity) (by positivity),
    Real.log_mul (by norm_num) (by positivity),
    Real.log_pow, Real.log_pow,
    Real.log_rpow (by positivity)]
  have h1 : Real.log 320 ≤ 9 * (N : ℝ) := by
    have h9 := log_320_le_nine
    nlinarith only [h9, hN1_R]
  have h2 : Real.log ((D + 1 : ℕ) : ℝ) ≤ 7 * (N : ℝ) := by
    have hD1_le : ((D + 1 : ℕ) : ℝ) ≤ 4 * (N : ℝ) := by
      push_cast
      linarith only [hD_le_2NR, hN1_R]
    have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hD1_le
    rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)] at hl
    have h4 := log_four_le_two
    dsimp [L] at hL_le_5N ⊢
    nlinarith only [hl, h4, hL_le_5N, hN1_R]
  have hlog_2rN : Real.log (2 * (r : ℝ) * (N_cal : ℝ)) ≤ K_r + L := by
    have hle : 2 * (r : ℝ) * (N_cal : ℝ) ≤ (8 * (r : ℝ)) * (N : ℝ) := by
      have hNc : (N_cal : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast (le_of_lt hN_cal_high)
      nlinarith only [hNc, hr_pos, hN_pos]
    have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hle
    rw [Real.log_mul (by positivity) (ne_of_gt hN_pos)] at hl
    exact hl
  have h3 :
      (u : ℝ) * Real.log (2 * (r : ℝ) * (N_cal : ℝ)) ≤
        (1 / 400000 : ℝ) * (D : ℝ) * L + (95 + 2 * K_r) * (N : ℝ) := by
    have hpos_2rN : (1 : ℝ) ≤ 2 * (r : ℝ) * (N_cal : ℝ) := by
      have : 1 ≤ 2 * r * N_cal := Nat.mul_pos (Nat.mul_pos (by decide) hr1) hN_cal1
      exact_mod_cast this
    have hDKr : (D : ℝ) * K_r ≤ 2 * (N : ℝ) * K_r :=
      mul_le_mul_of_nonneg_right hD_le_2NR (le_of_lt hKr_pos)
    have h19Kr : 19 * K_r ≤ (N : ℝ) * K_r := by nlinarith only [h20_le_N, hKr_pos]
    calc (u : ℝ) * Real.log (2 * (r : ℝ) * (N_cal : ℝ))
        ≤ ((1 / 400000 : ℝ) * (D : ℝ) + 19) * (K_r + L) :=
          mul_le_mul hu_bound hlog_2rN (Real.log_nonneg hpos_2rN) (by positivity)
      _ = (1 / 400000 : ℝ) * (D : ℝ) * L + (1 / 400000 : ℝ) * ((D : ℝ) * K_r) + 19 * K_r + 19 * L := by
          ring
      _ ≤ (1 / 400000 : ℝ) * (D : ℝ) * L + (95 + 2 * K_r) * (N : ℝ) := by
          dsimp [L] at hL_le_5N ⊢
          linarith only [hDKr, h19Kr, hL_le_5N, hKr_pos, hN_pos]
  have h4 : (M : ℝ) * Real.log 8 ≤ 3 * (N : ℝ) := by
    have h8 := log_eight_le_three
    calc (M : ℝ) * Real.log 8 ≤ (M : ℝ) * 3 :=
          mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg M)
      _ ≤ 3 * (N : ℝ) := by linarith only [hM_le_NR]
  have h5 :
      (w * (D : ℝ)) * Real.log ((4 * (M : ℝ)) / (N_cal : ℝ)) ≤
        -(4 / 5 : ℝ) * w * (D : ℝ) * L + 12 * (N : ℝ) := by
    have hratio_le : (4 * (M : ℝ)) / (N_cal : ℝ) ≤ (4 * (M : ℝ)) / (N : ℝ) :=
      div_le_div_of_nonneg_left (by positivity) hN_pos (by exact_mod_cast hN_cal_low)
    have hlog_ratio : Real.log ((4 * (M : ℝ)) / (N_cal : ℝ)) ≤ 2 - (4 / 5 : ℝ) * L := by
      have hl := (Real.log_le_log_iff (by positivity) (by positivity)).mpr hratio_le
      rw [Real.log_div (by positivity) (ne_of_gt hN_pos),
        Real.log_mul (by norm_num) (ne_of_gt hM_pos)] at hl
      have h4' := log_four_le_two
      dsimp [L] at hlog_M ⊢
      linarith only [hl, h4', hlog_M]
    have hwD_le : w * (D : ℝ) ≤ 6 * (N : ℝ) := by
      calc w * (D : ℝ) ≤ 3 * (2 * (N : ℝ)) :=
            mul_le_mul hw3 hD_le_2NR (Nat.cast_nonneg D) (by norm_num)
        _ = 6 * (N : ℝ) := by ring
    calc (w * (D : ℝ)) * Real.log ((4 * (M : ℝ)) / (N_cal : ℝ))
        ≤ (w * (D : ℝ)) * (2 - (4 / 5 : ℝ) * L) :=
          mul_le_mul_of_nonneg_left hlog_ratio (mul_nonneg hw0 (Nat.cast_nonneg D))
      _ = -(4 / 5 : ℝ) * w * (D : ℝ) * L + 2 * (w * (D : ℝ)) := by ring
      _ ≤ -(4 / 5 : ℝ) * w * (D : ℝ) * L + 12 * (N : ℝ) := by linarith only [hwD_le]
  dsimp [L, K_r] at hlog_B₀ h1 h2 h3 h4 h5 ⊢
  linarith only [h1, h2, h3, h4, h5, hlog_B₀]

/-- **Explicit `o(1)`-Free Finite-`N` Tier 0–3 Decay Bounds
(`paper_jet_kummer.tex` lines 587–644 & `CUBIC_MATH.md` §3.3)**:
At `D = (8 * N_cal) / (3 * r)` (`λ = 8 / 3 ∈ (5511 / 2114, 8250 / 2989)`),
`K₀ = 500`, `A₀ = 10500`, `C₁ = 128`, `C₂(r) = 4 * r^10`, and
`L_req = 15 * r * (303 + 23 * log (8 * r) + log (2 * s_eff) + 3 * |log (2 * C_eff)|)`,
all four Taylor tiers multiplied by `Z * x₀^3` are strictly `< 1 / 4`. -/
theorem cubic_jet_asymptotic_tier_bounds
    {r s_eff N N_cal n₀ M D a_mult u x₀ : ℕ}
    {C_eff B₀ Z B_mat E₀ E₁ E₂ ρ : ℝ}
    (hr : 4 ≤ r) (hs : 1 ≤ s_eff) (hC : 0 < C_eff)
    (hM_low : 200 * r ≤ M)
    (hM_rpow : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5))
    (hN_cal_low : N ≤ N_cal) (hN_cal_high : N_cal < 2 * N)
    (hn₀_low : N_cal ≤ n₀) (hn₀_sub : n₀ ≤ N_cal + N / 500)
    (hD_def : D = (8 * N_cal) / (3 * r))
    (ha_mult : 500 * (a_mult * M) ≤ D)
    (hu_le : u ≤ a_mult + 19)
    (hx₀1 : 1 ≤ x₀)
    (hx₀_low : ((1 : ℝ) / 2) * (x₀ : ℝ) ^ r ≤ (s_eff : ℝ) * (Nat.factorial n₀ : ℝ))
    (hx₀_high : (s_eff : ℝ) * (Nat.factorial n₀ : ℝ) ≤ ((3 : ℝ) / 2) * (x₀ : ℝ) ^ r)
    (hN_log :
      15 * (r : ℝ) *
        (303 + 23 * Real.log (8 * (r : ℝ)) +
          Real.log (2 * (s_eff : ℝ)) + 3 * |Real.log (2 * C_eff)|) ≤
        Real.log (N : ℝ))
    (hB₀_eq :
      B₀ = (128 : ℝ) ^ M *
        (4 * (r : ℝ) ^ 10 * (2 * (M : ℝ)) ^ ((467 : ℝ) / 1100)) ^ D)
    (hZ_eq : Z = (r : ℝ) ^ (a_mult + 19) * (n₀ : ℝ) ^ (D + (a_mult + 19) * M))
    (hBmat_eq : B_mat = (4 * (r : ℝ) * (N_cal : ℝ)) ^ (u + 1) * (8 : ℝ) ^ M * B₀)
    (hE₀_eq :
      E₀ = 320 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (8 : ℝ) ^ M * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((14 : ℝ) / 5) * (D : ℝ)))
    (hE₁_eq :
      E₁ = 320 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (8 : ℝ) ^ M * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((19 : ℝ) / 10) * (D : ℝ)))
    (hE₂_eq :
      E₂ = 320 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (8 : ℝ) ^ M * B₀ *
        ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ ((1 : ℝ) * (D : ℝ)))
    (hρ_eq : ρ = 2 * C_eff * (4 * (N : ℝ)) ^ M / (x₀ : ℝ) ^ 2) :
    Z * (x₀ : ℝ) ^ 3 * E₀ < (1 : ℝ) / 4 ∧
    3 * Z * (x₀ : ℝ) ^ 3 * E₁ * ρ < (1 : ℝ) / 4 ∧
    6 * Z * (x₀ : ℝ) ^ 3 * E₂ * ρ ^ 2 < (1 : ℝ) / 4 ∧
    10 * Z * (x₀ : ℝ) ^ 3 * B_mat * ρ ^ 3 < (1 : ℝ) / 4 := by
  have hr1 : 1 ≤ r := by omega
  have hM800 : 800 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM5_le_N : M ^ 5 ≤ N := by
    have hN_nn : (0 : ℝ) ≤ (N : ℝ) := Nat.cast_nonneg N
    have hpow5 : ((M : ℝ) ^ 5) ≤ (((N : ℝ) ^ ((1 : ℝ) / 5)) ^ 5) :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) hM_rpow 5
    have hrpow5 : (((N : ℝ) ^ ((1 : ℝ) / 5)) ^ 5) = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul hN_nn]
      norm_num
    rw [hrpow5] at hpow5
    exact_mod_cast hpow5
  have hM_le_N : M ≤ N := by
    have : M * 1 ≤ M * M ^ 4 := Nat.mul_le_mul_left M (Nat.one_le_pow 4 M hM1)
    have h5 : M * M ^ 4 = M ^ 5 := by ring
    omega
  have hN800 : 800 ≤ N := le_trans hM800 hM_le_N
  have hN1 : 1 ≤ N := by omega
  have h20_le_N : (20 : ℝ) ≤ (N : ℝ) := by exact_mod_cast (by omega : 20 ≤ N)
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have hr_pos : (0 : ℝ) < (r : ℝ) := Nat.cast_pos.mpr hr1
  have hr4_R : (4 : ℝ) ≤ (r : ℝ) := by exact_mod_cast hr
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
  have hKr_pos : 0 < K_r := Real.log_pos (by linarith only [hr4_R])
  have hL_pos : 0 < L := Real.log_pos (by exact_mod_cast (by omega : 1 < N))
  have hlog_M : Real.log (M : ℝ) ≤ L / 5 := by
    have h1 := (Real.log_le_log_iff hM_pos (Real.rpow_pos_of_pos hN_pos _)).mpr hM_rpow
    rw [Real.log_rpow hN_pos] at h1
    dsimp [L]
    linarith only [h1]
  have hL_le_rpow : L ≤ 5 * (N : ℝ) ^ ((1 : ℝ) / 5) := by
    have h1 := Real.log_le_sub_one_of_pos (Real.rpow_pos_of_pos hN_pos ((1 : ℝ) / 5))
    rw [Real.log_rpow hN_pos] at h1
    dsimp [L]
    linarith only [h1]
  have hrpow2_le_N : ((N : ℝ) ^ ((1 : ℝ) / 5)) ^ 2 ≤ (N : ℝ) := by
    rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
    conv_rhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1_R (by norm_num)
  have hrpow1_le_N : (N : ℝ) ^ ((1 : ℝ) / 5) ≤ (N : ℝ) := by
    conv_rhs => rw [← Real.rpow_one (N : ℝ)]
    exact Real.rpow_le_rpow_of_exponent_le hN1_R (by norm_num)
  have hL_le_5N : L ≤ 5 * (N : ℝ) := by linarith only [hL_le_rpow, hrpow1_le_N]
  have hML_le_5N : (M : ℝ) * L ≤ 5 * (N : ℝ) := by
    calc (M : ℝ) * L
        ≤ ((N : ℝ) ^ ((1 : ℝ) / 5)) * (5 * (N : ℝ) ^ ((1 : ℝ) / 5)) :=
          mul_le_mul hM_rpow hL_le_rpow (le_of_lt hL_pos) (by positivity)
      _ = 5 * ((N : ℝ) ^ ((1 : ℝ) / 5)) ^ 2 := by ring
      _ ≤ 5 * (N : ℝ) := by linarith only [hrpow2_le_N]
  -- Bounds on `D`, `a_mult`, and `u`
  have hD_le_2N : D ≤ 2 * N := by
    rw [hD_def]
    refine Nat.div_le_of_le_mul ?_
    calc 8 * N_cal ≤ 16 * N := by omega
      _ ≤ 3 * 4 * (2 * N) := by omega
      _ ≤ 3 * r * (2 * N) := Nat.mul_le_mul_right (2 * N) (Nat.mul_le_mul_left 3 hr)
  have hD_le_2NR : (D : ℝ) ≤ 2 * (N : ℝ) := by exact_mod_cast hD_le_2N
  have hD_upper : (D : ℝ) ≤ 8 * (N_cal : ℝ) / (3 * (r : ℝ)) := by
    rw [hD_def, le_div_iff₀ (by positivity)]
    have hdiv := Nat.div_mul_le_self (8 * N_cal) (3 * r)
    exact_mod_cast hdiv
  have hD_lower : 8 * (N_cal : ℝ) / (3 * (r : ℝ)) - 1 ≤ (D : ℝ) := by
    rw [hD_def]
    have hmod := Nat.div_add_mod (8 * N_cal) (3 * r)
    have hlt := Nat.mod_lt (8 * N_cal) (by omega : 0 < 3 * r)
    have hnat : 8 * N_cal < ((8 * N_cal) / (3 * r) + 1) * (3 * r) := by
      calc 8 * N_cal = 3 * r * ((8 * N_cal) / (3 * r)) + (8 * N_cal) % (3 * r) := hmod.symm
        _ < 3 * r * ((8 * N_cal) / (3 * r)) + 3 * r := by omega
        _ = ((8 * N_cal) / (3 * r) + 1) * (3 * r) := by ring
    have hR : 8 * (N_cal : ℝ) ≤ (((8 * N_cal) / (3 * r) : ℕ) : ℝ) * (3 * (r : ℝ)) + 3 * (r : ℝ) := by
      have hcast : 8 * (N_cal : ℝ) < ((((8 * N_cal) / (3 * r) : ℕ) : ℝ) + 1) * (3 * (r : ℝ)) := by
        exact_mod_cast hnat
      linarith only [hcast]
    have hdiv : 8 * (N_cal : ℝ) / (3 * (r : ℝ)) ≤ (((8 * N_cal) / (3 * r) : ℕ) : ℝ) + 1 := by
      rw [div_le_iff₀ (by positivity)]
      linarith only [hR]
    linarith only [hdiv]
  have haM_le : ((a_mult * M : ℕ) : ℝ) ≤ (D : ℝ) / 500 := by
    have hR : (500 : ℝ) * ((a_mult * M : ℕ) : ℝ) ≤ (D : ℝ) := by exact_mod_cast ha_mult
    linarith only [hR]
  have ha_le : (a_mult : ℝ) ≤ (1 / 400000 : ℝ) * (D : ℝ) := by
    have hnat : 400000 * a_mult ≤ D := by
      calc 400000 * a_mult = 500 * (a_mult * 800) := by ring
        _ ≤ 500 * (a_mult * M) := Nat.mul_le_mul_left 500 (Nat.mul_le_mul_left a_mult hM800)
        _ ≤ D := ha_mult
    have hR : (400000 : ℝ) * (a_mult : ℝ) ≤ (D : ℝ) := by exact_mod_cast hnat
    linarith only [hR]
  have hu_bound : (u : ℝ) ≤ (1 / 400000 : ℝ) * (D : ℝ) + 19 := by
    have hu_R : (u : ℝ) ≤ (a_mult : ℝ) + 19 := by exact_mod_cast hu_le
    linarith only [hu_R, ha_le]
  -- Factor log bounds: `B₀`, `Z`, `B_mat`, `E₀`, `E₁`, `E₂`
  have hB₀_pos : 0 < B₀ := by rw [hB₀_eq]; positivity
  have hlog_B₀ : Real.log B₀ ≤ (467 / 5500 : ℝ) * (D : ℝ) * L + (9 + 20 * K_r) * (N : ℝ) :=
    cubic_log_B0_le hr1 hM1 hM_le_NR hD_le_2NR hlog_M hB₀_eq
  have hZ_pos : 0 < Z := by rw [hZ_eq]; positivity
  have hlog_n₀ : Real.log (n₀ : ℝ) ≤ L + 2 := by
    have hn_le_4N : (n₀ : ℝ) ≤ 4 * (N : ℝ) := by
      exact_mod_cast (by omega : n₀ ≤ 4 * N)
    have h1 := (Real.log_le_log_iff hn₀_pos (by positivity)).mpr hn_le_4N
    rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)] at h1
    have h4 := log_four_le_two
    dsimp [L]
    linarith only [h1, h4]
  have hlog_Z : Real.log Z ≤ (501 / 500 : ℝ) * (D : ℝ) * L + (138 + K_r) * (N : ℝ) := by
    rw [hZ_eq, Real.log_mul (by positivity) (by positivity), Real.log_pow, Real.log_pow]
    have hlogr_Kr : Real.log (r : ℝ) ≤ K_r :=
      (Real.log_le_log_iff hr_pos (by positivity)).mpr (by linarith only [hr_pos])
    have h1 : ((a_mult + 19 : ℕ) : ℝ) * Real.log (r : ℝ) ≤ K_r * (N : ℝ) := by
      have ha19 : ((a_mult + 19 : ℕ) : ℝ) ≤ (N : ℝ) := by
        push_cast
        linarith only [ha_le, hD_le_2NR, h20_le_N]
      calc ((a_mult + 19 : ℕ) : ℝ) * Real.log (r : ℝ)
          ≤ (N : ℝ) * K_r := mul_le_mul ha19 hlogr_Kr (Real.log_nonneg hr1_R) (by positivity)
        _ = K_r * (N : ℝ) := by ring
    have h2 :
        ((D + (a_mult + 19) * M : ℕ) : ℝ) * Real.log (n₀ : ℝ) ≤
          (501 / 500 : ℝ) * (D : ℝ) * L + 138 * (N : ℝ) := by
      have hexp_le :
          ((D + (a_mult + 19) * M : ℕ) : ℝ) ≤ (501 / 500 : ℝ) * (D : ℝ) + 19 * (M : ℝ) := by
        have hsplit : D + (a_mult + 19) * M = D + (a_mult * M) + 19 * M := by ring
        rw [hsplit]
        push_cast at haM_le ⊢
        linarith only [haM_le]
      calc ((D + (a_mult + 19) * M : ℕ) : ℝ) * Real.log (n₀ : ℝ)
          ≤ ((501 / 500 : ℝ) * (D : ℝ) + 19 * (M : ℝ)) * (L + 2) :=
            mul_le_mul hexp_le hlog_n₀ (Real.log_nonneg (by exact_mod_cast hn₀1)) (by positivity)
        _ = (501 / 500 : ℝ) * (D : ℝ) * L + (1002 / 500 : ℝ) * (D : ℝ) +
              19 * ((M : ℝ) * L) + 38 * (M : ℝ) := by ring
        _ ≤ (501 / 500 : ℝ) * (D : ℝ) * L + 138 * (N : ℝ) := by
            linarith only [hD_le_2NR, hML_le_5N, hM_le_NR]
    linarith only [h1, h2]
  have hBmat_pos : 0 < B_mat := by rw [hBmat_eq]; positivity
  have hlog_Bmat :
      Real.log B_mat ≤
        ((467 / 5500 : ℝ) + (1 / 400000 : ℝ)) * (D : ℝ) * L + (112 + 22 * K_r) * (N : ℝ) := by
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
        ((u + 1 : ℕ) : ℝ) * Real.log (4 * (r : ℝ) * (N_cal : ℝ)) ≤
          (1 / 400000 : ℝ) * (D : ℝ) * L + (100 + 2 * K_r) * (N : ℝ) := by
      have hu1 : ((u + 1 : ℕ) : ℝ) ≤ (1 / 400000 : ℝ) * (D : ℝ) + 20 := by
        push_cast; linarith only [hu_bound]
      have hpos_4rN : (1 : ℝ) ≤ 4 * (r : ℝ) * (N_cal : ℝ) := by
        have : 1 ≤ 4 * r * N_cal := Nat.mul_pos (Nat.mul_pos (by decide) hr1) hN_cal1
        exact_mod_cast this
      have hDKr : (D : ℝ) * K_r ≤ 2 * (N : ℝ) * K_r :=
        mul_le_mul_of_nonneg_right hD_le_2NR (le_of_lt hKr_pos)
      have h20Kr : 20 * K_r ≤ (N : ℝ) * K_r := by nlinarith only [h20_le_N, hKr_pos]
      calc ((u + 1 : ℕ) : ℝ) * Real.log (4 * (r : ℝ) * (N_cal : ℝ))
          ≤ ((1 / 400000 : ℝ) * (D : ℝ) + 20) * (K_r + L) :=
            mul_le_mul hu1 hlog_4rN (Real.log_nonneg hpos_4rN) (by positivity)
        _ = (1 / 400000 : ℝ) * (D : ℝ) * L + (1 / 400000 : ℝ) * ((D : ℝ) * K_r) + 20 * K_r + 20 * L := by
            ring
        _ ≤ (1 / 400000 : ℝ) * (D : ℝ) * L + (100 + 2 * K_r) * (N : ℝ) := by
            linarith only [hDKr, h20Kr, hL_le_5N, hKr_pos, hN_pos]
    have h2 : (M : ℝ) * Real.log 8 ≤ 3 * (N : ℝ) := by
      have h8 := log_eight_le_three
      calc (M : ℝ) * Real.log 8 ≤ (M : ℝ) * 3 :=
            mul_le_mul_of_nonneg_left h8 (Nat.cast_nonneg M)
        _ ≤ 3 * (N : ℝ) := by linarith only [hM_le_NR]
    linarith only [h1, h2, hlog_B₀]
  have hE₀_pos : 0 < E₀ := by rw [hE₀_eq]; positivity
  have hE₁_pos : 0 < E₁ := by rw [hE₁_eq]; positivity
  have hE₂_pos : 0 < E₂ := by rw [hE₂_eq]; positivity
  have hlog_E₀ :
      Real.log E₀ ≤
        ((467 / 5500 : ℝ) + (1 / 400000 : ℝ) - (4 / 5 : ℝ) * ((14 : ℝ) / 5)) * (D : ℝ) * L +
          (135 + 22 * K_r) * (N : ℝ) :=
    cubic_log_Ej_le hr1 hM1 hN1 hN_cal_low hN_cal_high hD_le_2NR hL_le_5N hlog_M
      hu_bound h20_le_N (by norm_num : (0 : ℝ) ≤ (14 : ℝ) / 5) (by norm_num : (14 : ℝ) / 5 ≤ 3)
      hB₀_pos hlog_B₀ hM_le_NR hE₀_eq
  have hlog_E₁ :
      Real.log E₁ ≤
        ((467 / 5500 : ℝ) + (1 / 400000 : ℝ) - (4 / 5 : ℝ) * ((19 : ℝ) / 10)) * (D : ℝ) * L +
          (135 + 22 * K_r) * (N : ℝ) :=
    cubic_log_Ej_le hr1 hM1 hN1 hN_cal_low hN_cal_high hD_le_2NR hL_le_5N hlog_M
      hu_bound h20_le_N (by norm_num : (0 : ℝ) ≤ (19 : ℝ) / 10) (by norm_num : (19 : ℝ) / 10 ≤ 3)
      hB₀_pos hlog_B₀ hM_le_NR hE₁_eq
  have hlog_E₂ :
      Real.log E₂ ≤
        ((467 / 5500 : ℝ) + (1 / 400000 : ℝ) - (4 / 5 : ℝ) * (1 : ℝ)) * (D : ℝ) * L +
          (135 + 22 * K_r) * (N : ℝ) :=
    cubic_log_Ej_le hr1 hM1 hN1 hN_cal_low hN_cal_high hD_le_2NR hL_le_5N hlog_M
      hu_bound h20_le_N (by norm_num : (0 : ℝ) ≤ (1 : ℝ)) (by norm_num : (1 : ℝ) ≤ 3)
      hB₀_pos hlog_B₀ hM_le_NR hE₂_eq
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
      nlinarith only [hr4_R, hN_pos]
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
          (2 + (1 / 4 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (N : ℝ) := by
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
          (2 + (1 / 4 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (N : ℝ) := by
      rw [div_le_iff₀ hr_pos]
      have hcoef_r :
          5 + Real.log (2 * (s_eff : ℝ)) ≤
            (2 + (1 / 4 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (r : ℝ) := by
        nlinarith only [hr4_R, hlog2s_nn]
      have hm := mul_le_mul_of_nonneg_right hcoef_r (le_of_lt hN_pos)
      linarith only [hm]
    calc Real.log (x₀ : ℝ)
        ≤ ((501 / 500 : ℝ) * (N_cal : ℝ) * L + (5 + Real.log (2 * (s_eff : ℝ))) * (N : ℝ)) /
            (r : ℝ) := hdiv_r
      _ ≤ (501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L +
            (2 + (1 / 4 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (N : ℝ) := by
          rw [add_div]
          have hfirst :
              ((501 / 500 : ℝ) * (N_cal : ℝ) * L) / (r : ℝ) =
                (501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L := by ring
          rw [hfirst]
          linarith only [herr_div]
  -- Shared master threshold and auxiliary `ρ` numerator log bound
  set C_master : ℝ :=
    300 + 23 * K_r + Real.log (2 * (s_eff : ℝ)) + 3 * |Real.log (2 * C_eff)|
  have habs_C_nn : 0 ≤ |Real.log (2 * C_eff)| := abs_nonneg _
  have hNc_ge_N : (N : ℝ) ≤ (N_cal : ℝ) := by exact_mod_cast hN_cal_low
  have hNc_mul : ((N : ℝ) / (r : ℝ)) * L ≤ ((N_cal : ℝ) / (r : ℝ)) * L :=
    mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hNc_ge_N (le_of_lt hr_pos))
      (le_of_lt hL_pos)
  have hNL_ge : 15 * (r : ℝ) * (C_master + 3) * (N : ℝ) ≤ (N : ℝ) * L := by
    have h1 : 15 * (r : ℝ) * (C_master + 3) ≤ L := by
      dsimp [C_master, K_r, L] at hN_log ⊢
      linarith only [hN_log]
    have hm := mul_le_mul_of_nonneg_right h1 (le_of_lt hN_pos)
    linarith only [hm]
  have hmain_decay :
      -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) + C_master * (N : ℝ) ≤ -3 * (N : ℝ) := by
    have hdiv :=
      (div_le_div_iff_of_pos_right (by positivity : (0 : ℝ) < 15 * (r : ℝ))).mpr hNL_ge
    have hsimp :
        (15 * (r : ℝ) * (C_master + 3) * (N : ℝ)) / (15 * (r : ℝ)) =
          (C_master + 3) * (N : ℝ) := by
      field_simp [ne_of_gt hr_pos]
    rw [hsimp] at hdiv
    have hrw : -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) = -(((N : ℝ) * L) / (15 * (r : ℝ))) := by
      ring
    rw [hrw]
    linarith only [hdiv]
  have hlog_4N : (M : ℝ) * Real.log (4 * (N : ℝ)) ≤ 7 * (N : ℝ) := by
    rw [Real.log_mul (by norm_num) (ne_of_gt hN_pos)]
    have h4 := log_four_le_two
    calc (M : ℝ) * (Real.log 4 + Real.log (N : ℝ))
        ≤ (M : ℝ) * (2 + Real.log (N : ℝ)) :=
          mul_le_mul_of_nonneg_left (by linarith only [h4]) (Nat.cast_nonneg M)
      _ = 2 * (M : ℝ) + (M : ℝ) * L := by dsimp [L]; ring
      _ ≤ 7 * (N : ℝ) := by linarith only [hM_le_NR, hML_le_5N]
  have hlog_2C : Real.log (2 * C_eff) ≤ |Real.log (2 * C_eff)| * (N : ℝ) := by
    calc Real.log (2 * C_eff) ≤ |Real.log (2 * C_eff)| := le_abs_self _
      _ = |Real.log (2 * C_eff)| * 1 := (mul_one _).symm
      _ ≤ |Real.log (2 * C_eff)| * (N : ℝ) := mul_le_mul_of_nonneg_left hN1_R habs_C_nn
  -- Tier 0: `Z * x₀^3 * E₀ < 1 / 4`
  have hT0 : Z * (x₀ : ℝ) ^ 3 * E₀ < (1 : ℝ) / 4 := by
    have hT0_pos : 0 < Z * (x₀ : ℝ) ^ 3 * E₀ := by positivity
    have hlog_T0 : Real.log (Z * (x₀ : ℝ) ^ 3 * E₀) ≤ -3 := by
      rw [Real.log_mul (by positivity) (ne_of_gt hE₀_pos),
        Real.log_mul (ne_of_gt hZ_pos) (by positivity),
        Real.log_pow]
      push_cast
      have hD_slope0 :
          3 * ((501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L) +
              ((501 / 500 : ℝ) +
                ((467 / 5500 : ℝ) + (1 / 400000 : ℝ) - (4 / 5 : ℝ) * ((14 : ℝ) / 5))) *
                (D : ℝ) * L ≤
            -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) + 6 * (N : ℝ) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_lower (le_of_lt hL_pos)
        have h1 :
            3 * ((501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L) +
                ((501 / 500 : ℝ) +
                  ((467 / 5500 : ℝ) + (1 / 400000 : ℝ) - (4 / 5 : ℝ) * ((14 : ℝ) / 5))) *
                  (8 * (N_cal : ℝ) / (3 * (r : ℝ)) - 1) * L =
              -(113689 / 1650000 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) +
                (5073589 / 4400000 : ℝ) * L := by ring
        have h2 :
            -(113689 / 1650000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(113689 / 1650000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(113689 / 1650000 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 15 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        have hL6 : (5073589 / 4400000 : ℝ) * L ≤ 6 * (N : ℝ) := by
          linarith only [hL_le_5N, hN_pos]
        linarith only [hD_mul, hNc_mul, h1, h2, hL6]
      have herr0 :
          (138 + K_r) * (N : ℝ) +
              3 * ((2 + (1 / 4 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (N : ℝ)) +
              (135 + 22 * K_r) * (N : ℝ) + 6 * (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            (138 + K_r) + 3 * (2 + (1 / 4 : ℝ) * Real.log (2 * (s_eff : ℝ))) +
              (135 + 22 * K_r) + 6 ≤ C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn, habs_C_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog_Z, hlog_x₀_high, hlog_E₀, hD_slope0, herr0, hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T0
    rw [Real.exp_log hT0_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_three_lt_quarter
  -- Tier 1: `3 * Z * x₀^3 * E₁ * ρ < 1 / 4`
  have hT1 : 3 * Z * (x₀ : ℝ) ^ 3 * E₁ * ρ < (1 : ℝ) / 4 := by
    have hT1_pos : 0 < 3 * Z * (x₀ : ℝ) ^ 3 * E₁ * ρ := by rw [hρ_eq]; positivity
    have hT1_rw :
        3 * Z * (x₀ : ℝ) ^ 3 * E₁ * ρ =
          3 * Z * (x₀ : ℝ) * E₁ * ((2 * C_eff) * (4 * (N : ℝ)) ^ M) := by
      rw [hρ_eq]
      field_simp [ne_of_gt hx₀_pos]
    have hlog_T1 : Real.log (3 * Z * (x₀ : ℝ) ^ 3 * E₁ * ρ) ≤ -3 := by
      rw [hT1_rw,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (ne_of_gt hE₁_pos),
        Real.log_mul (by positivity) (ne_of_gt hx₀_pos),
        Real.log_mul (by norm_num) (ne_of_gt hZ_pos),
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      have hlog3 : Real.log 3 ≤ 2 * (N : ℝ) := by
        have h3 := log_three_le_two
        nlinarith only [h3, hN1_R]
      have hD_slope1 :
          (501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L +
              ((501 / 500 : ℝ) +
                ((467 / 5500 : ℝ) + (1 / 400000 : ℝ) - (4 / 5 : ℝ) * ((19 : ℝ) / 10))) *
                (D : ℝ) * L ≤
            -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) + 3 * (N : ℝ) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_lower (le_of_lt hL_pos)
        have h1 :
            (501 / 500 : ℝ) * ((N_cal : ℝ) / (r : ℝ)) * L +
                ((501 / 500 : ℝ) +
                  ((467 / 5500 : ℝ) + (1 / 400000 : ℝ) - (4 / 5 : ℝ) * ((19 : ℝ) / 10))) *
                  (8 * (N_cal : ℝ) / (3 * (r : ℝ)) - 1) * L =
              -(252289 / 1650000 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) +
                (1905589 / 4400000 : ℝ) * L := by ring
        have h2 :
            -(252289 / 1650000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(252289 / 1650000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(252289 / 1650000 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 15 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        have hL3 : (1905589 / 4400000 : ℝ) * L ≤ 3 * (N : ℝ) := by
          linarith only [hL_le_5N, hN_pos]
        linarith only [hD_mul, hNc_mul, h1, h2, hL3]
      have herr1 :
          2 * (N : ℝ) + (138 + K_r) * (N : ℝ) +
              (2 + (1 / 4 : ℝ) * Real.log (2 * (s_eff : ℝ))) * (N : ℝ) +
              (135 + 22 * K_r) * (N : ℝ) + |Real.log (2 * C_eff)| * (N : ℝ) +
              7 * (N : ℝ) + 3 * (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            2 + (138 + K_r) + (2 + (1 / 4 : ℝ) * Real.log (2 * (s_eff : ℝ))) +
              (135 + 22 * K_r) + |Real.log (2 * C_eff)| + 7 + 3 ≤ C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn, habs_C_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog3, hlog_Z, hlog_x₀_high, hlog_E₁, hlog_2C, hlog_4N, hD_slope1, herr1,
        hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T1
    rw [Real.exp_log hT1_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_three_lt_quarter
  -- Tier 2: `6 * Z * x₀^3 * E₂ * ρ^2 < 1 / 4`
  have hT2 : 6 * Z * (x₀ : ℝ) ^ 3 * E₂ * ρ ^ 2 < (1 : ℝ) / 4 := by
    have hT2_pos : 0 < 6 * Z * (x₀ : ℝ) ^ 3 * E₂ * ρ ^ 2 := by rw [hρ_eq]; positivity
    have hT2_rw :
        6 * Z * (x₀ : ℝ) ^ 3 * E₂ * ρ ^ 2 =
          6 * Z * E₂ * (((2 * C_eff) * (4 * (N : ℝ)) ^ M) ^ 2 / (x₀ : ℝ)) := by
      rw [hρ_eq]
      field_simp [ne_of_gt hx₀_pos]
    have hlog_T2 : Real.log (6 * Z * (x₀ : ℝ) ^ 3 * E₂ * ρ ^ 2) ≤ -3 := by
      rw [hT2_rw,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (ne_of_gt hE₂_pos),
        Real.log_mul (by norm_num) (ne_of_gt hZ_pos),
        Real.log_div (by positivity) (ne_of_gt hx₀_pos),
        Real.log_pow,
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      push_cast
      have hlog6 : Real.log 6 ≤ 3 * (N : ℝ) := by
        have h6 := log_six_le_three
        nlinarith only [h6, hN1_R]
      have hD_slope2 :
          ((501 / 500 : ℝ) +
            ((467 / 5500 : ℝ) + (1 / 400000 : ℝ) - (4 / 5 : ℝ) * (1 : ℝ))) *
              (D : ℝ) * L - ((N_cal : ℝ) / (r : ℝ)) * L ≤
            -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_upper (le_of_lt hL_pos)
        have h1 :
            ((501 / 500 : ℝ) +
              ((467 / 5500 : ℝ) + (1 / 400000 : ℝ) - (4 / 5 : ℝ) * (1 : ℝ))) *
                (8 * (N_cal : ℝ) / (3 * (r : ℝ))) * L - ((N_cal : ℝ) / (r : ℝ)) * L =
              -(387589 / 1650000 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) := by ring
        have h2 :
            -(387589 / 1650000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(387589 / 1650000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(387589 / 1650000 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 15 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        linarith only [hD_mul, hNc_mul, h1, h2]
      have herr2 :
          3 * (N : ℝ) + (138 + K_r) * (N : ℝ) + (135 + 22 * K_r) * (N : ℝ) +
              2 * (|Real.log (2 * C_eff)| * (N : ℝ) + 7 * (N : ℝ)) + (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            3 + (138 + K_r) + (135 + 22 * K_r) + 2 * (|Real.log (2 * C_eff)| + 7) + 1 ≤
              C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn, habs_C_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog6, hlog_Z, hlog_E₂, hlog_2C, hlog_4N, hlog_x₀_low, hD_slope2, herr2,
        hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T2
    rw [Real.exp_log hT2_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_three_lt_quarter
  -- Tier 3: `10 * Z * x₀^3 * B_mat * ρ^3 < 1 / 4`
  have hT3 : 10 * Z * (x₀ : ℝ) ^ 3 * B_mat * ρ ^ 3 < (1 : ℝ) / 4 := by
    have hT3_pos : 0 < 10 * Z * (x₀ : ℝ) ^ 3 * B_mat * ρ ^ 3 := by rw [hρ_eq]; positivity
    have hT3_rw :
        10 * Z * (x₀ : ℝ) ^ 3 * B_mat * ρ ^ 3 =
          10 * Z * B_mat * (((2 * C_eff) * (4 * (N : ℝ)) ^ M) ^ 3 / (x₀ : ℝ) ^ 3) := by
      rw [hρ_eq]
      field_simp [ne_of_gt hx₀_pos]
    have hlog_T3 : Real.log (10 * Z * (x₀ : ℝ) ^ 3 * B_mat * ρ ^ 3) ≤ -3 := by
      rw [hT3_rw,
        Real.log_mul (by positivity) (by positivity),
        Real.log_mul (by positivity) (ne_of_gt hBmat_pos),
        Real.log_mul (by norm_num) (ne_of_gt hZ_pos),
        Real.log_div (by positivity) (by positivity),
        Real.log_pow, Real.log_pow,
        Real.log_mul (by positivity) (by positivity),
        Real.log_pow]
      push_cast
      have hlog10 : Real.log 10 ≤ 4 * (N : ℝ) := by
        have h10 := log_ten_le_four
        nlinarith only [h10, hN1_R]
      have hD_slope3 :
          ((501 / 500 : ℝ) + ((467 / 5500 : ℝ) + (1 / 400000 : ℝ))) * (D : ℝ) * L -
              3 * (((N_cal : ℝ) / (r : ℝ)) * L) ≤
            -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) := by
        have hD_mul := mul_le_mul_of_nonneg_right hD_upper (le_of_lt hL_pos)
        have h1 :
            ((501 / 500 : ℝ) + ((467 / 5500 : ℝ) + (1 / 400000 : ℝ))) *
                (8 * (N_cal : ℝ) / (3 * (r : ℝ))) * L -
              3 * (((N_cal : ℝ) / (r : ℝ)) * L) =
            -(55863 / 550000 : ℝ) * (((N_cal : ℝ) / (r : ℝ)) * L) := by ring
        have h2 :
            -(55863 / 550000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) ≤
              -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) := by
          have hrw1 :
              -(55863 / 550000 : ℝ) * (((N : ℝ) / (r : ℝ)) * L) =
                -(55863 / 550000 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          have hrw2 :
              -(1 / (15 * (r : ℝ))) * ((N : ℝ) * L) =
                -(1 / 15 : ℝ) * (((N : ℝ) * L) / (r : ℝ)) := by ring
          rw [hrw1, hrw2]
          have hpos_NLr : 0 ≤ ((N : ℝ) * L) / (r : ℝ) := by positivity
          linarith only [hpos_NLr]
        linarith only [hD_mul, hNc_mul, h1, h2]
      have herr3 :
          4 * (N : ℝ) + (138 + K_r) * (N : ℝ) + (112 + 22 * K_r) * (N : ℝ) +
              3 * (|Real.log (2 * C_eff)| * (N : ℝ) + 7 * (N : ℝ)) + 3 * (N : ℝ) ≤
            C_master * (N : ℝ) := by
        have hcoef :
            4 + (138 + K_r) + (112 + 22 * K_r) + 3 * (|Real.log (2 * C_eff)| + 7) + 3 ≤
              C_master := by
          dsimp [C_master]
          linarith only [hKr_pos, hlog2s_nn, habs_C_nn]
        have hm := mul_le_mul_of_nonneg_right hcoef (le_of_lt hN_pos)
        linarith only [hm]
      linarith only [hlog10, hlog_Z, hlog_Bmat, hlog_2C, hlog_4N, hlog_x₀_low, hD_slope3, herr3,
        hmain_decay, hN1_R]
    have hexp_le := Real.exp_le_exp.mpr hlog_T3
    rw [Real.exp_log hT3_pos] at hexp_le
    exact lt_of_le_of_lt hexp_le exp_neg_three_lt_quarter
  exact ⟨hT0, hT1, hT2, hT3⟩

/-! ## Section 4: Unconditional Cubic Multivariate Jet-Padé `4`-Tuple Repulsion (`r ≥ 4`) -/

private theorem nat_floor_rat_mul_eq_div (a b D : ℕ) (hb : 0 < b) :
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

private theorem abs_prod_neg_delta_pow_le (e : Fin 3 → ℕ) (δ : Fin 3 → ℝ) {ρ : ℝ}
    (hρ : 0 ≤ ρ) (hδ : ∀ i : Fin 3, |δ i| ≤ ρ) :
    |∏ i : Fin 3, (-δ i) ^ (e i)| ≤ ρ ^ (∑ i : Fin 3, e i) := by
  rw [Fin.prod_univ_three, Fin.sum_univ_three,
    abs_mul, abs_mul, abs_pow, abs_pow, abs_pow, abs_neg, abs_neg, abs_neg,
    pow_add, pow_add]
  have h0 : |δ 0| ^ (e 0) ≤ ρ ^ (e 0) := pow_le_pow_left₀ (abs_nonneg _) (hδ 0) (e 0)
  have h1 : |δ 1| ^ (e 1) ≤ ρ ^ (e 1) := pow_le_pow_left₀ (abs_nonneg _) (hδ 1) (e 1)
  have h2 : |δ 2| ^ (e 2) ≤ ρ ^ (e 2) := pow_le_pow_left₀ (abs_nonneg _) (hδ 2) (e 2)
  have h01 : |δ 0| ^ (e 0) * |δ 1| ^ (e 1) ≤ ρ ^ (e 0) * ρ ^ (e 1) :=
    mul_le_mul h0 h1 (by positivity) (pow_nonneg hρ _)
  exact mul_le_mul h01 h2 (by positivity) (mul_nonneg (pow_nonneg hρ _) (pow_nonneg hρ _))

private theorem kummerDividedPartial_cubic_top_eq (c : Fin 20 → ℝ) (ω : Fin 3 → ℝ)
    (t : Fin 20) (ht : ∑ i : Fin 3, cubicJet20Exponents t i = 3) :
    kummerDividedPartial cubicJet20Exponents c (cubicJet20Exponents t) ω = c t := by
  unfold kummerDividedPartial
  rw [Finset.sum_eq_single t]
  · rw [multiBinom_self, Nat.cast_one, one_mul]
    have h1 : (∏ i : Fin 3, (ω i) ^ (cubicJet20Exponents t i - cubicJet20Exponents t i)) = 1 :=
      Finset.prod_eq_one fun i _ => by simp
    rw [h1, mul_one]
  · intro s _ hst
    have hnot_le : ¬ ∀ i : Fin 3, cubicJet20Exponents t i ≤ cubicJet20Exponents s i := by
      intro hle
      apply hst
      apply cubicJet20Exponents_injective
      have hs_le := cubicJet20Exponents_sum_le_three s
      rw [Fin.sum_univ_three] at ht hs_le
      have h0 := hle 0
      have h1 := hle 1
      have h2 := hle 2
      funext i
      fin_cases i
      · change cubicJet20Exponents s 0 = cubicJet20Exponents t 0; omega
      · change cubicJet20Exponents s 1 = cubicJet20Exponents t 1; omega
      · change cubicJet20Exponents s 2 = cubicJet20Exponents t 2; omega
    rw [multiBinom_eq_zero_of_not_le hnot_le]
    simp
  · intro hnot
    exact absurd (Finset.mem_univ t) hnot

private def cubicTier0 : Finset (Fin 20) := {0}
private def cubicTier1 : Finset (Fin 20) := {1, 2, 3}
private def cubicTier2 : Finset (Fin 20) := {4, 5, 6, 7, 8, 9}
private def cubicTier3 : Finset (Fin 20) := {10, 11, 12, 13, 14, 15, 16, 17, 18, 19}

private theorem cubic_taylor_abs_sum_bound
    (c : Fin 20 → ℝ) (ω δ : Fin 3 → ℝ)
    {E₀ E₁ E₂ B_mat ρ : ℝ}
    (_hE₀_nn : 0 ≤ E₀) (hE₁_nn : 0 ≤ E₁) (hE₂_nn : 0 ≤ E₂) (hBmat_nn : 0 ≤ B_mat) (hρ_nn : 0 ≤ ρ)
    (hδ : ∀ i : Fin 3, |δ i| ≤ ρ)
    (h0 : |kummerDividedPartial cubicJet20Exponents c ![0, 0, 0] ω| ≤ E₀)
    (h1 : ∀ i : Fin 3,
      |kummerDividedPartial cubicJet20Exponents c (fun j => if j = i then 1 else 0) ω| ≤ E₁)
    (h2 : ∀ ν : Fin 3 → ℕ, (∑ i : Fin 3, ν i) = 2 →
      |kummerDividedPartial cubicJet20Exponents c ν ω| ≤ E₂)
    (h3 : ∀ s : Fin 20, |c s| ≤ B_mat) :
    |kummerDividedPartial cubicJet20Exponents c ![0, 0, 0] (fun i => ω i - δ i)| ≤
      E₀ + 3 * E₁ * ρ + 6 * E₂ * ρ ^ 2 + 10 * B_mat * ρ ^ 3 := by
  rw [cubic_jet_divided_taylor_expansion]
  let term : Fin 20 → ℝ := fun t =>
    kummerDividedPartial cubicJet20Exponents c (cubicJet20Exponents t) ω *
      ∏ i : Fin 3, (-δ i) ^ (cubicJet20Exponents t i)
  have hpart :
      (Finset.univ : Finset (Fin 20)) =
        cubicTier0 ∪ (cubicTier1 ∪ (cubicTier2 ∪ cubicTier3)) := by decide
  have hd23 : Disjoint cubicTier2 cubicTier3 := by decide
  have hd123 : Disjoint cubicTier1 (cubicTier2 ∪ cubicTier3) := by decide
  have hd0123 : Disjoint cubicTier0 (cubicTier1 ∪ (cubicTier2 ∪ cubicTier3)) := by decide
  have hsum_split :
      (∑ t : Fin 20, |term t|) =
        (∑ t ∈ cubicTier0, |term t|) +
        (∑ t ∈ cubicTier1, |term t|) +
        (∑ t ∈ cubicTier2, |term t|) +
        (∑ t ∈ cubicTier3, |term t|) := by
    rw [hpart, Finset.sum_union hd0123, Finset.sum_union hd123, Finset.sum_union hd23]
    ring
  have hb0 : ∑ t ∈ cubicTier0, |term t| ≤ E₀ := by
    have hc0 : cubicTier0 = {0} := rfl
    rw [hc0, Finset.sum_singleton]
    dsimp [term]
    have he0 : cubicJet20Exponents 0 = ![0, 0, 0] := rfl
    rw [he0, abs_mul]
    have hp0 : (∏ i : Fin 3, (-δ i) ^ ((![0, 0, 0] : Fin 3 → ℕ) i)) = 1 := by
      rw [Fin.prod_univ_three]; simp
    rw [hp0, abs_one, mul_one]
    exact h0
  have hb1 : ∑ t ∈ cubicTier1, |term t| ≤ 3 * E₁ * ρ := by
    have ht1_prop :
        ∀ t ∈ cubicTier1,
          (∑ j : Fin 3, cubicJet20Exponents t j) = 1 ∧
            ∃ i : Fin 3, ∀ j : Fin 3, cubicJet20Exponents t j = (if j = i then 1 else 0) := by
      intro t ht
      rw [Fin.sum_univ_three]
      revert ht
      revert t
      decide
    calc ∑ t ∈ cubicTier1, |term t|
        ≤ ∑ _t ∈ cubicTier1, (E₁ * ρ) := by
          refine Finset.sum_le_sum fun t ht => ?_
          obtain ⟨hdeg1, i, hi_eq⟩ := ht1_prop t ht
          have hfun : cubicJet20Exponents t = (fun j => if j = i then 1 else 0) :=
            funext hi_eq
          dsimp [term]
          rw [abs_mul]
          have hpart_le :
              |kummerDividedPartial cubicJet20Exponents c (cubicJet20Exponents t) ω| ≤ E₁ := by
            rw [hfun]
            exact h1 i
          have hδ_le : |∏ j : Fin 3, (-δ j) ^ (cubicJet20Exponents t j)| ≤ ρ := by
            have hp := abs_prod_neg_delta_pow_le (cubicJet20Exponents t) δ hρ_nn hδ
            rw [hdeg1, pow_one] at hp
            exact hp
          exact mul_le_mul hpart_le hδ_le (abs_nonneg _) hE₁_nn
      _ = (cubicTier1.card : ℝ) * (E₁ * ρ) := by simp
      _ = 3 * E₁ * ρ := by
          have : cubicTier1.card = 3 := by decide
          rw [this]; push_cast; ring
  have hb2 : ∑ t ∈ cubicTier2, |term t| ≤ 6 * E₂ * ρ ^ 2 := by
    have ht2_prop : ∀ t ∈ cubicTier2, (∑ j : Fin 3, cubicJet20Exponents t j) = 2 := by
      intro t ht
      rw [Fin.sum_univ_three]
      revert ht
      revert t
      decide
    calc ∑ t ∈ cubicTier2, |term t|
        ≤ ∑ _t ∈ cubicTier2, (E₂ * ρ ^ 2) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hdeg2 := ht2_prop t ht
          dsimp [term]
          rw [abs_mul]
          have hpart_le := h2 (cubicJet20Exponents t) hdeg2
          have hδ_le : |∏ j : Fin 3, (-δ j) ^ (cubicJet20Exponents t j)| ≤ ρ ^ 2 := by
            have hp := abs_prod_neg_delta_pow_le (cubicJet20Exponents t) δ hρ_nn hδ
            rwa [hdeg2] at hp
          exact mul_le_mul hpart_le hδ_le (abs_nonneg _) hE₂_nn
      _ = (cubicTier2.card : ℝ) * (E₂ * ρ ^ 2) := by simp
      _ = 6 * E₂ * ρ ^ 2 := by
          have : cubicTier2.card = 6 := by decide
          rw [this]; push_cast; ring
  have hb3 : ∑ t ∈ cubicTier3, |term t| ≤ 10 * B_mat * ρ ^ 3 := by
    have ht3_prop : ∀ t ∈ cubicTier3, (∑ j : Fin 3, cubicJet20Exponents t j) = 3 := by
      intro t ht
      rw [Fin.sum_univ_three]
      revert ht
      revert t
      decide
    calc ∑ t ∈ cubicTier3, |term t|
        ≤ ∑ _t ∈ cubicTier3, (B_mat * ρ ^ 3) := by
          refine Finset.sum_le_sum fun t ht => ?_
          have hdeg3 := ht3_prop t ht
          dsimp [term]
          rw [abs_mul, kummerDividedPartial_cubic_top_eq c ω t hdeg3]
          have hδ_le : |∏ j : Fin 3, (-δ j) ^ (cubicJet20Exponents t j)| ≤ ρ ^ 3 := by
            have hp := abs_prod_neg_delta_pow_le (cubicJet20Exponents t) δ hρ_nn hδ
            rwa [hdeg3] at hp
          exact mul_le_mul (h3 t) hδ_le (abs_nonneg _) hBmat_nn
      _ = (cubicTier3.card : ℝ) * (B_mat * ρ ^ 3) := by simp
      _ = 10 * B_mat * ρ ^ 3 := by
          have : cubicTier3.card = 10 := by decide
          rw [this]; push_cast; ring
  calc |∑ t : Fin 20, term t|
      ≤ ∑ t : Fin 20, |term t| := Finset.abs_sum_le_sum_abs _ _
    _ = (∑ t ∈ cubicTier0, |term t|) + (∑ t ∈ cubicTier1, |term t|) +
          (∑ t ∈ cubicTier2, |term t|) + (∑ t ∈ cubicTier3, |term t|) := hsum_split
    _ ≤ E₀ + 3 * E₁ * ρ + 6 * E₂ * ρ ^ 2 + 10 * B_mat * ρ ^ 3 := by
        linarith only [hb0, hb1, hb2, hb3]

/-- **Unconditional Cubic Multivariate Jet-Padé `4`-Tuple Repulsion for `r ≥ 4`
(`thm:general-r3`(ii), `paper_jet_kummer.tex` lines 581–644)**:
For every `r ≥ 4`, `s_eff ≥ 1`, and `C_eff > 0`, with `K₀ = 500`, `A₀ = 10500`, and explicit `N₀`,
every subinterval `[N_cal, N_cal + H)` (`H = (N + K₀ - 1) / K₀`) and every strictly increasing
`r`-divisible shift triple `r ≤ β_0 < β_1 < β_2 ≤ ⌊N^{1/5}⌋` contains at most
`A₀ * N / ⌊N^{1/5}⌋^4` depressed `4`-tuples in `depressedSolutions r s_eff 1 C_eff N`. -/
theorem cubic_jet_repulsion_r_ge_4 (r : ℕ) (hr : 4 ≤ r) :
    ∀ (s_eff : ℕ), 1 ≤ s_eff → ∀ (C_eff : ℝ), 0 < C_eff →
      ∃ (K₀ A₀ N₀ : ℕ), 1 ≤ K₀ ∧ 1 ≤ A₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let M : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 5))
          2 * r ≤ M →
          ∀ (b : Fin K₀) (β : Fin 3 → ℕ),
            StrictMono β →
            (∀ i : Fin 3, r ∣ β i ∧ r ≤ β i ∧ β i ≤ M) →
            let H : ℕ := (N + K₀ - 1) / K₀
            let N_cal : ℕ := N + (b : ℕ) * H
            ∀ A_fib : Finset ℕ,
              (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧
                n ∈ depressedSolutions r s_eff 1 C_eff N ∧
                ∀ i : Fin 3, n - β i ∈ depressedSolutions r s_eff 1 C_eff N) →
              (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4) := by
  classical
  intro s_eff hs C_eff hC
  let X_min : ℕ := Nat.ceil (2 * C_eff) + 3
  let L_req : ℝ :=
    15 * (r : ℝ) *
      (303 + 23 * Real.log (8 * (r : ℝ)) +
        Real.log (2 * (s_eff : ℝ)) + 3 * |Real.log (2 * C_eff)|)
  let N₀ : ℕ :=
    max ((200 * r) ^ 5)
      (max (Nat.ceil (((1 : ℝ) + C_eff) * (X_min : ℝ) ^ r) + 1)
        (Nat.ceil (Real.exp L_req) + 1))
  refine ⟨500, 10500, N₀, by decide, by decide, ?_⟩
  intro N hN₀ M _h2rM b β hβ_strict hβ_prop H N_cal A_fib hAfib
  by_contra hgt
  have hA_card : ((10500 : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4) < (A_fib.card : ℝ) := not_le.mp hgt
  have hr2 : 2 ≤ r := by omega
  have hr1 : 1 ≤ r := by omega
  have hN_pow5 : (200 * r) ^ 5 ≤ N := le_trans (le_max_left _ _) hN₀
  have hN_Xmin_nat : Nat.ceil (((1 : ℝ) + C_eff) * (X_min : ℝ) ^ r) + 1 ≤ N :=
    le_trans (le_max_left _ _) (le_trans (le_max_right _ _) hN₀)
  have hN_exp_nat : Nat.ceil (Real.exp L_req) + 1 ≤ N :=
    le_trans (le_max_right _ _) (le_trans (le_max_right _ _) hN₀)
  have hN1 : 1 ≤ N := by
    have : 1 ≤ (200 * r) ^ 5 := Nat.one_le_pow 5 (200 * r) (by omega)
    omega
  have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
  have hM_low : 200 * r ≤ M := by
    dsimp [M]
    refine Nat.le_floor ?_
    have hpow_le : (((200 * r : ℕ) : ℝ) ^ 5) ≤ (N : ℝ) := by exact_mod_cast hN_pow5
    have h1 := Real.rpow_le_rpow (by positivity) hpow_le (by norm_num : (0 : ℝ) ≤ (1 : ℝ) / 5)
    rw [← Real.rpow_natCast ((200 * r : ℕ) : ℝ) 5,
      ← Real.rpow_mul (Nat.cast_nonneg (200 * r))] at h1
    norm_num at h1
    exact_mod_cast h1
  have hM800 : 800 ≤ M := by omega
  have hM1 : 1 ≤ M := by omega
  have hM_rpow : (M : ℝ) ≤ (N : ℝ) ^ ((1 : ℝ) / 5) :=
    Nat.floor_le (Real.rpow_nonneg (Nat.cast_nonneg N) _)
  have hM5 : M ^ 5 ≤ N := by
    have hpow5 : ((M : ℝ) ^ 5) ≤ (((N : ℝ) ^ ((1 : ℝ) / 5)) ^ 5) :=
      pow_le_pow_left₀ (Nat.cast_nonneg M) hM_rpow 5
    have hrpow5 : (((N : ℝ) ^ ((1 : ℝ) / 5)) ^ 5) = (N : ℝ) := by
      rw [← Real.rpow_natCast, ← Real.rpow_mul (Nat.cast_nonneg N)]
      norm_num
    rw [hrpow5] at hpow5
    exact_mod_cast hpow5
  have h8M_le_N : 8 * M ≤ N := by
    have h1 : 8 ≤ M ^ 4 := by
      calc 8 ≤ 800 ^ 1 := by decide
        _ ≤ M ^ 1 := Nat.pow_le_pow_left hM800 1
        _ ≤ M ^ 4 := Nat.pow_le_pow_right hM1 (by decide)
    have h2 : 8 * M ≤ M ^ 4 * M := Nat.mul_le_mul_right M h1
    have h3 : M ^ 4 * M = M ^ 5 := by ring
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
  -- Nonemptiness of `A_fib` gives `N ≤ N_cal < 2 * N` automatically
  have hA_range : ∀ n ∈ A_fib, N ≤ n ∧ n < 2 * N := by
    intro n hn
    have hdep := (hAfib n hn).2.2.1
    exact Finset.mem_Ico.mp (Finset.mem_filter.mp hdep).1
  have hAfib_ne : A_fib.Nonempty := by
    refine Finset.card_pos.mp ?_
    have hlhs_pos : (0 : ℝ) < ((10500 : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4) := by positivity
    have hcard_pos : (0 : ℝ) < (A_fib.card : ℝ) := lt_trans hlhs_pos hA_card
    exact Nat.cast_pos.mp hcard_pos
  obtain ⟨n_wit, hn_wit⟩ := hAfib_ne
  have hN_cal_low : N ≤ N_cal := by dsimp [N_cal]; omega
  have hN_cal_high : N_cal < 2 * N :=
    lt_of_le_of_lt (hAfib n_wit hn_wit).1 (hA_range n_wit hn_wit).2
  -- Calibration degree `D = (8 * N_cal) / (3 * r)` satisfies `190 * M ≤ D` and `22 ≤ D`
  let D : ℕ := (8 * N_cal) / (3 * r)
  have hMD : 190 * M ≤ D := by
    dsimp [D]
    refine (Nat.le_div_iff_mul_le (by omega : 0 < 3 * r)).mpr ?_
    have h1 : 3 ≤ M ^ 3 := by
      calc 3 ≤ 800 ^ 1 := by decide
        _ ≤ M ^ 1 := Nat.pow_le_pow_left hM800 1
        _ ≤ M ^ 3 := Nat.pow_le_pow_right hM1 (by decide)
    have h2 : 190 * M * (3 * r) ≤ 3 * (200 * r) * M := by
      calc 190 * M * (3 * r) = 570 * (r * M) := by ring
        _ ≤ 600 * (r * M) := Nat.mul_le_mul_right _ (by decide)
        _ = 3 * (200 * r) * M := by ring
    have h3 : 3 * (200 * r) * M ≤ M ^ 5 := by
      calc 3 * (200 * r) * M ≤ M ^ 3 * M * M :=
            Nat.mul_le_mul_right M (Nat.mul_le_mul h1 hM_low)
        _ = M ^ 5 := by ring
    omega
  have h22_le_D : 22 ≤ D := by omega
  -- Construct shift vector `B i = β i - 1` (`1 ≤ B i ≤ M`, injective)
  let B : Fin 3 → ℕ := fun i => β i - 1
  have hB_pos : ∀ i : Fin 3, 1 ≤ B i := fun i => by
    dsimp [B]
    have := (hβ_prop i).2.1
    omega
  have hBM : ∀ i : Fin 3, B i ≤ M := fun i => by
    dsimp [B]
    have := (hβ_prop i).2.2
    omega
  have hB_inj : Function.Injective B := by
    intro i j hij
    dsimp [B] at hij
    have hi := (hβ_prop i).2.1
    have hj := (hβ_prop j).2.1
    exact hβ_strict.injective (by omega : β i = β j)
  -- Step 1: Construct 20 initial Cubic Jet-Padé polynomials (`CubicJetSiegel.lean`)
  let B₀ : ℝ :=
    (128 : ℝ) ^ M *
      (4 * (r : ℝ) ^ 10 * (2 * (M : ℝ)) ^ ((467 : ℝ) / 1100)) ^ D
  have hB₀_nn : 0 ≤ B₀ := by dsimp [B₀]; positivity
  obtain ⟨P, hP_deg, ⟨s_cub, _hs_cub_deg, hs_cub_ne⟩, hP_coeff, hord2, hord1, hord0⟩ :=
    cubic_jet_init_construction hr hM1 h22_le_D B hBM
  -- Step 2: Select low-multiplicity point `n₀ ∈ A_fib` with `500 * (a_mult * M) ≤ D`
  obtain ⟨n₀, hn₀_mem, a_mult, ha_mult, hliouv⟩ :=
    cubic_jet_support_nonvanishing_and_liouville hr hM1 hMN hM5 hMD B hB_inj hB_pos hBM
      P hP_deg ⟨s_cub, hs_cub_ne⟩ A_fib hA_range hA_card
  obtain ⟨hn₀_low, hn₀_lt_H, hn₀_dep, hn₀_shifts⟩ := hAfib n₀ hn₀_mem
  have hn₀_sub : n₀ ≤ N_cal + N / 500 := by
    dsimp [H] at hn₀_lt_H
    omega
  have hn₀_high_2Nc : n₀ < 2 * N_cal := by omega
  have hn₀_4N : n₀ < 4 * N := by omega
  -- Step 3: Extract depressed witnesses `x₀` and `p : Fin 3 → ℕ` via Lemma 2.3
  obtain ⟨x₀, hx₀1, hx₀_dep_raw⟩ := (Finset.mem_filter.mp hn₀_dep).2
  have hn₀_gt_Xmin : (((1 : ℕ) : ℝ) + C_eff) * (X_min : ℝ) ^ r < (n₀ : ℝ) := by
    have : (N : ℝ) ≤ (n₀ : ℝ) := by exact_mod_cast (le_trans hN_cal_low hn₀_low)
    push_cast
    linarith only [hN_Xmin, this]
  obtain ⟨_hx₀_gt, hx₀_low_raw, hx₀_high_raw⟩ :=
    depressed_witness_properties hr2 hs (le_refl 1) hC hX_min hn₀_gt_Xmin hx₀1 hx₀_dep_raw
  have hx₀_low : ((1 : ℝ) / 2) * (x₀ : ℝ) ^ r ≤ (s_eff : ℝ) * (Nat.factorial n₀ : ℝ) := by
    push_cast at hx₀_low_raw
    linarith only [hx₀_low_raw]
  have hx₀_high : (s_eff : ℝ) * (Nat.factorial n₀ : ℝ) ≤ ((3 : ℝ) / 2) * (x₀ : ℝ) ^ r := by
    push_cast at hx₀_high_raw
    linarith only [hx₀_high_raw]
  have hshift_wit :
      ∀ i : Fin 3,
        ∃ x_i : ℕ, 1 ≤ x_i ∧ x_i ≤ x₀ ∧
          |(s_eff : ℝ) * (Nat.factorial (n₀ - β i) : ℝ) - ((1 : ℕ) : ℝ) * (x_i : ℝ) ^ r| ≤
            C_eff * (x_i : ℝ) ^ (r - 2) := by
    intro i
    have hmem_i := Finset.mem_filter.mp (hn₀_shifts i)
    have hni_ge_N : N ≤ n₀ - β i := (Finset.mem_Ico.mp hmem_i.1).1
    obtain ⟨x_i, hxi1, hxi_eq⟩ := hmem_i.2
    have hni_gt_Xmin : (((1 : ℕ) : ℝ) + C_eff) * (X_min : ℝ) ^ r < ((n₀ - β i : ℕ) : ℝ) := by
      have : (N : ℝ) ≤ ((n₀ - β i : ℕ) : ℝ) := by exact_mod_cast hni_ge_N
      push_cast
      linarith only [hN_Xmin, this]
    obtain ⟨hxi_gt, _, _⟩ :=
      depressed_witness_properties hr2 hs (le_refl 1) hC hX_min hni_gt_Xmin hxi1 hxi_eq
    have hxi_large : 2 * C_eff + 2 < (x_i : ℝ) :=
      lt_trans hX_min (by exact_mod_cast hxi_gt)
    have hxi_le_x₀ : x_i ≤ x₀ :=
      depressed_witness_mono hr2 hs (le_refl 1) hC (Nat.sub_le n₀ (β i))
        hxi_large hx₀1 hxi_eq hx₀_dep_raw
    exact ⟨x_i, hxi1, hxi_le_x₀, hxi_eq⟩
  choose x_shift hx_shift1 hx_shift_le hx_shift_eq using hshift_wit
  let p : Fin 3 → ℕ := fun i => n₀ ^ (β i / r) * x_shift i
  let ω : Fin 3 → ℝ := kummerRealVec r B (1 / (n₀ : ℝ))
  let δ : Fin 3 → ℝ := fun i => ω i - (p i : ℝ) / (x₀ : ℝ)
  let ρ : ℝ := 2 * C_eff * (4 * (N : ℝ)) ^ M / (x₀ : ℝ) ^ 2
  have hρ_nn : 0 ≤ ρ := by dsimp [ρ]; positivity
  have hp_pos : ∀ i : Fin 3, 1 ≤ p i := fun i => by
    have hβi := hβ_prop i
    have hβn : β i ≤ n₀ := by have := hβi.2.2; omega
    exact (lemma23_simultaneous_approx hr2 hs (le_refl 1) hC hβi.1 hβi.2.1 hβi.2.2 hβn hn₀_4N
      hx₀1 (hx_shift1 i) (hx_shift_le i) hx₀_dep_raw (hx_shift_eq i)).1
  have hδ_le : ∀ i : Fin 3, |δ i| ≤ ρ := fun i => by
    have hβi := hβ_prop i
    have hβn : β i ≤ n₀ := by have := hβi.2.2; omega
    have h23 := (lemma23_simultaneous_approx hr2 hs (le_refl 1) hC hβi.1 hβi.2.1 hβi.2.2 hβn hn₀_4N
      hx₀1 (hx_shift1 i) (hx_shift_le i) hx₀_dep_raw (hx_shift_eq i)).2
    dsimp [δ, ω, kummerRealVec, B, p, ρ] at h23 ⊢
    push_cast at h23
    simpa [div_one] using h23
  -- Step 4: Obtain nonvanishing derivative order `u ≤ a_mult + 19` and nonzero integer `m`
  obtain ⟨u, hu_le, m, hm_ne, hm_eq⟩ := hliouv x₀ hx₀1 p hp_pos
  let Z_nat : ℕ := r ^ (a_mult + 19) * n₀ ^ (D + (a_mult + 19) * M)
  let Z : ℝ := (r : ℝ) ^ (a_mult + 19) * (n₀ : ℝ) ^ (D + (a_mult + 19) * M)
  have hZ_cast : (Z_nat : ℝ) = Z := by dsimp [Z_nat, Z]; push_cast; rfl
  let c_eval : Fin 20 → ℝ := fun s =>
    (((padeAngle (polyT r M) (kummerPolyTA B M (cubicJet20Exponents s)) (P s) u).eval
      (1 / (n₀ : ℚ)) : ℚ) : ℝ)
  let B_mat : ℝ := (4 * (r : ℝ) * (N_cal : ℝ)) ^ (u + 1) * (8 : ℝ) ^ M * B₀
  let E₀ : ℝ :=
    320 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (8 : ℝ) ^ M * B₀ *
      ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((14 : ℝ) / 5) * (D : ℝ))
  let E₁ : ℝ :=
    320 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (8 : ℝ) ^ M * B₀ *
      ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((19 : ℝ) / 10) * (D : ℝ))
  let E₂ : ℝ :=
    320 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (8 : ℝ) ^ M * B₀ *
      ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ ((1 : ℝ) * (D : ℝ))
  -- Step 5: Verify Leibniz divided-power remainder bounds `E₀, E₁, E₂` and matrix bound `B_mat`
  have h2_3M : (2 : ℝ) ^ (3 * M) = (8 : ℝ) ^ M := by
    rw [pow_mul]
    norm_num
  have h320_eq : (2 : ℝ) ^ (3 + 1) * ((20 : ℕ) : ℝ) = 320 := by norm_num
  have hc_bound : ∀ s : Fin 20, |c_eval s| ≤ B_mat := by
    intro s
    have hb := kummer_nagata_eval_abs_bound hr1 hM1 h8M_le_N hN_cal_low hn₀_low hn₀_high_2Nc
      B hBM (cubicJet20Exponents s) (cubicJet20Exponents_sum_le_three s) (P s) (hP_deg s)
      hB₀_nn (hP_coeff s) (u := u)
    rw [h2_3M] at hb
    exact hb
  have hE₀_bound : |kummerDividedPartial cubicJet20Exponents c_eval ![0, 0, 0] ω| ≤ E₀ := by
    have hfloor : Nat.floor (((14 : ℝ) / 5) * (D : ℝ)) = (14 * D) / 5 :=
      nat_floor_rat_mul_eq_div 14 5 D (by decide)
    have hb := kummer_leibniz_divided_eval_bound hr1 hM1 h8M_le_N hN_cal_low hn₀_low hn₀_high_2Nc
      B hBM cubicJet20Exponents cubicJet20Exponents_sum_le_three P hP_deg hB₀_nn hP_coeff
      ![0, 0, 0] (by rw [Fin.sum_univ_three]; simp)
      (w := (14 : ℝ) / 5) (by norm_num) (u := u)
      (by rw [hfloor]; exact hord0)
    dsimp [E₀]
    calc |kummerDividedPartial cubicJet20Exponents c_eval ![0, 0, 0] ω|
        ≤ (2 : ℝ) ^ (3 + 1) * ((20 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
            (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (3 * M) * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((14 : ℝ) / 5) * (D : ℝ)) := hb
      _ = 320 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (8 : ℝ) ^ M * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((14 : ℝ) / 5) * (D : ℝ)) := by
          rw [h2_3M, h320_eq]
  have hE₁_bound :
      ∀ i : Fin 3,
        |kummerDividedPartial cubicJet20Exponents c_eval
          (fun j => if j = i then 1 else 0) ω| ≤ E₁ := by
    intro i
    have hfloor : Nat.floor (((19 : ℝ) / 10) * (D : ℝ)) = (19 * D) / 10 :=
      nat_floor_rat_mul_eq_div 19 10 D (by decide)
    have hν_le : (∑ j : Fin 3, (if j = i then 1 else 0)) ≤ 3 := by
      rw [Fin.sum_univ_three]
      fin_cases i <;> decide
    have hb := kummer_leibniz_divided_eval_bound hr1 hM1 h8M_le_N hN_cal_low hn₀_low hn₀_high_2Nc
      B hBM cubicJet20Exponents cubicJet20Exponents_sum_le_three P hP_deg hB₀_nn hP_coeff
      (fun j => if j = i then 1 else 0) hν_le
      (w := (19 : ℝ) / 10) (by norm_num) (u := u)
      (by rw [hfloor]; exact hord1 i)
    dsimp [E₁]
    calc |kummerDividedPartial cubicJet20Exponents c_eval (fun j => if j = i then 1 else 0) ω|
        ≤ (2 : ℝ) ^ (3 + 1) * ((20 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
            (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (3 * M) * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((19 : ℝ) / 10) * (D : ℝ)) := hb
      _ = 320 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (8 : ℝ) ^ M * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ (((19 : ℝ) / 10) * (D : ℝ)) := by
          rw [h2_3M, h320_eq]
  have hE₂_bound :
      ∀ ν : Fin 3 → ℕ, (∑ i : Fin 3, ν i) = 2 →
        |kummerDividedPartial cubicJet20Exponents c_eval ν ω| ≤ E₂ := by
    intro ν hν2
    have hfloor : Nat.floor ((1 : ℝ) * (D : ℝ)) = D := by
      rw [one_mul]
      exact Nat.floor_natCast D
    have hb := kummer_leibniz_divided_eval_bound hr1 hM1 h8M_le_N hN_cal_low hn₀_low hn₀_high_2Nc
      B hBM cubicJet20Exponents cubicJet20Exponents_sum_le_three P hP_deg hB₀_nn hP_coeff
      ν (by omega)
      (w := (1 : ℝ)) (le_refl 1) (u := u)
      (by rw [hfloor]; exact hord2 ν hν2)
    dsimp [E₂]
    calc |kummerDividedPartial cubicJet20Exponents c_eval ν ω|
        ≤ (2 : ℝ) ^ (3 + 1) * ((20 : ℕ) : ℝ) * ((D + 1 : ℕ) : ℝ) *
            (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (2 : ℝ) ^ (3 * M) * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ ((1 : ℝ) * (D : ℝ)) := hb
      _ = 320 * ((D + 1 : ℕ) : ℝ) * (2 * (r : ℝ) * (N_cal : ℝ)) ^ u * (8 : ℝ) ^ M * B₀ *
            ((4 * (M : ℝ)) / (N_cal : ℝ)) ^ ((1 : ℝ) * (D : ℝ)) := by
          rw [h2_3M, h320_eq]
  -- Step 6: Combine 4-tier Taylor bound + asymptotic `< 1/4` decay vs `1 ≤ |(m : ℝ)|`
  have hZx_nn : 0 ≤ Z * (x₀ : ℝ) ^ 3 := by dsimp [Z]; positivity
  have harg_eq : (fun i : Fin 3 => (p i : ℝ) / (x₀ : ℝ)) = (fun i => ω i - δ i) := by
    funext i
    dsimp [δ]
    ring
  have htaylor_le :=
    cubic_taylor_abs_sum_bound c_eval ω δ
      (by dsimp [E₀]; positivity) (by dsimp [E₁]; positivity)
      (by dsimp [E₂]; positivity) (by dsimp [B_mat]; positivity) hρ_nn
      hδ_le hE₀_bound hE₁_bound hE₂_bound hc_bound
  obtain ⟨hT0_lt, hT1_lt, hT2_lt, hT3_lt⟩ :=
    cubic_jet_asymptotic_tier_bounds hr hs hC hM_low hM_rpow hN_cal_low hN_cal_high
      hn₀_low hn₀_sub rfl ha_mult hu_le hx₀1 hx₀_low hx₀_high hN_log
      rfl rfl rfl rfl rfl rfl rfl
  have h1_le_m : (1 : ℝ) ≤ |(m : ℝ)| := by
    have : (1 : ℤ) ≤ |m| := Int.one_le_abs hm_ne
    exact_mod_cast this
  have hm_abs_le :
      |(m : ℝ)| ≤
        (Z * (x₀ : ℝ) ^ 3 * E₀) +
        (3 * Z * (x₀ : ℝ) ^ 3 * E₁ * ρ) +
        (6 * Z * (x₀ : ℝ) ^ 3 * E₂ * ρ ^ 2) +
        (10 * Z * (x₀ : ℝ) ^ 3 * B_mat * ρ ^ 3) := by
    have hm_eq' :
        (m : ℝ) =
          Z * (x₀ : ℝ) ^ 3 *
            kummerDividedPartial cubicJet20Exponents c_eval ![0, 0, 0] (fun i => ω i - δ i) := by
      rw [hm_eq, hZ_cast, harg_eq]
    rw [hm_eq', abs_mul, abs_of_nonneg hZx_nn]
    calc (Z * (x₀ : ℝ) ^ 3) *
            |kummerDividedPartial cubicJet20Exponents c_eval ![0, 0, 0] (fun i => ω i - δ i)|
        ≤ (Z * (x₀ : ℝ) ^ 3) * (E₀ + 3 * E₁ * ρ + 6 * E₂ * ρ ^ 2 + 10 * B_mat * ρ ^ 3) :=
          mul_le_mul_of_nonneg_left htaylor_le hZx_nn
      _ = (Z * (x₀ : ℝ) ^ 3 * E₀) +
            (3 * Z * (x₀ : ℝ) ^ 3 * E₁ * ρ) +
            (6 * Z * (x₀ : ℝ) ^ 3 * E₂ * ρ ^ 2) +
            (10 * Z * (x₀ : ℝ) ^ 3 * B_mat * ρ ^ 3) := by ring
  linarith only [h1_le_m, hm_abs_le, hT0_lt, hT1_lt, hT2_lt, hT3_lt]

end PadeLean
