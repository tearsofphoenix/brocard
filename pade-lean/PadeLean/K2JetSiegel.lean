import PadeLean.KummerTaylor
import PadeLean.KummerNagata
import PadeLean.CubicJetSiegel

namespace PadeLean

open Finset Polynomial

/-!
# Two-Stage Weighted-Box Quadratic Jet-Padé Construction (`k = 2`, `r ≥ 3`)

Two-stage 6-monomial weighted-box Siegel Jet-Padé construction in `k = 2` shift variables for
unconditional `O(N^{3/4})` polynomial-factorial repulsion (`d ≥ 3`, `r ≥ 3`), with explicit
constants `C₁ = 32`, `C₂(r) = 4 * r^4`, `α = 101 / 1600`, and sharp threshold `D₀ = 12`.
-/

/-- The 6-monomial degree-`≤ 2` exponent table in `k = 2` shift variables:
index `0` is Tier 0 (`![0, 0]`), indices `1..2` are Tier 1 (`![1, 0], ![0, 1]`),
and indices `3..5` are Tier 2 (`![2, 0], ![1, 1], ![0, 2]`). -/
def k2Quad6Exponents : Fin 6 → (Fin 2 → ℕ) :=
  ![![0, 0], ![1, 0], ![0, 1], ![2, 0], ![1, 1], ![0, 2]]

theorem k2Quad6Exponents_injective : Function.Injective k2Quad6Exponents := by
  have hdec : ∀ a b : Fin 6,
      (∀ i : Fin 2, k2Quad6Exponents a i = k2Quad6Exponents b i) → a = b := by
    decide
  intro a b hab
  exact hdec a b (fun i => congr_fun hab i)

theorem k2Quad6Exponents_sum_le_two (s : Fin 6) :
    ∑ i : Fin 2, k2Quad6Exponents s i ≤ 2 := by
  rw [Fin.sum_univ_two]
  revert s
  decide

theorem k2Quad6Exponents_lt_of_three_le {r : ℕ} (hr : 3 ≤ r) (s : Fin 6) (i : Fin 2) :
    k2Quad6Exponents s i < r := by
  have hle : k2Quad6Exponents s i ≤ 2 :=
    (Finset.single_le_sum (fun _ _ => Nat.zero_le _) (Finset.mem_univ i)).trans
      (k2Quad6Exponents_sum_le_two s)
  omega

private lemma k2_two_mul_sum_Ico_succ {D O : ℕ} (hDO : D ≤ O) :
    D * (D + 1) + 2 * (∑ v ∈ Finset.Ico (D + 1) (O + 1), v) = O * (O + 1) := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun v => v) (by omega : D + 1 ≤ O + 1)
  have hD2 := Finset.sum_range_id_mul_two (D + 1)
  have hO2 := Finset.sum_range_id_mul_two (O + 1)
  simp only [add_tsub_cancel_right] at hD2 hO2
  have hmul :
      (∑ v ∈ Finset.range (D + 1), v) * 2 +
          2 * (∑ v ∈ Finset.Ico (D + 1) (O + 1), v) =
        (∑ v ∈ Finset.range (O + 1), v) * 2 := by
    linarith only [hsplit]
  rw [hD2, hO2] at hmul
  linarith only [hmul]

private lemma k2_prod_Ico_const_pow_bound {D O A R W : ℕ} (hDO : D ≤ O)
    {C_img : ℕ → ℕ}
    (hfactor : ∀ v ∈ Finset.Ico (D + 1) (O + 1), 2 * C_img v + 1 ≤ A * R ^ v * W ^ v) :
    ∏ v ∈ Finset.Ico (D + 1) (O + 1), (2 * C_img v + 1) ≤
      A ^ (O - D) * R ^ (∑ v ∈ Finset.Ico (D + 1) (O + 1), v) *
        W ^ (∑ v ∈ Finset.Ico (D + 1) (O + 1), v) := by
  calc ∏ v ∈ Finset.Ico (D + 1) (O + 1), (2 * C_img v + 1)
      ≤ ∏ v ∈ Finset.Ico (D + 1) (O + 1), (A * (R ^ v * W ^ v)) := by
        refine Finset.prod_le_prod fun v hv => ?_
        simpa [mul_assoc] using hfactor v hv
    _ = (∏ _v ∈ Finset.Ico (D + 1) (O + 1), A) *
          ((∏ v ∈ Finset.Ico (D + 1) (O + 1), R ^ v) *
            (∏ v ∈ Finset.Ico (D + 1) (O + 1), W ^ v)) := by
        rw [Finset.prod_mul_distrib, Finset.prod_mul_distrib]
    _ = A ^ (O - D) * R ^ (∑ v ∈ Finset.Ico (D + 1) (O + 1), v) *
          W ^ (∑ v ∈ Finset.Ico (D + 1) (O + 1), v) := by
        rw [Finset.prod_const, Nat.card_Ico, Finset.prod_pow_eq_pow_sum,
          Finset.prod_pow_eq_pow_sum]
        have hsub : (O + 1) - (D + 1) = O - D := by omega
        rw [hsub, mul_assoc]

/-- **Weighted-Box Cardinality Inequality for `k = 2` Quadratic Jet-Padé**:
For all `r ≥ 3`, `M ≥ 1`, and `D ≥ 1`, with `O₁ = ⌊51 D / 50⌋`, `O₀ = ⌊51 D / 25⌋`,
`e_W = ⌈101 D / 1600⌉ = (101 * D + 1599) / 1600`, and
`X₀ = 27 * (D + 1)^2 * 2^{2 M} * r^{2 D} * (2 M)^{e_W}`,
the weighted domain box strictly dominates the signed Stage 1 & Stage 2 image box. -/
theorem k2_jet_weighted_box_card_lt {r M D : ℕ} (hr : 3 ≤ r) (hM : 1 ≤ M) (hD : 1 ≤ D) :
    let O₁ : ℕ := (51 * D) / 50
    let O₀ : ℕ := (51 * D) / 25
    let e_W : ℕ := (101 * D + 1599) / 1600
    let X₀ : ℕ := 27 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * D) * (2 * M) ^ e_W
    let C_img : ℕ → ℕ := fun v =>
      9 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
    (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1) ^ 2) *
        (∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1)) <
      ∏ _s : Fin 3, ∏ m : Fin (D + 1), (X₀ * (2 * M) ^ (m : ℕ) + 1) := by
  intro O₁ O₀ e_W X₀ C_img
  let A_coef : ℕ := 27 * (D + 1) ^ 2 * 2 ^ (2 * M)
  let W : ℕ := 2 * M
  let R : ℕ := r ^ 2
  let K₁ : ℕ := O₁ - D
  let K₀ : ℕ := O₀ - D
  let K : ℕ := 2 * K₁ + K₀
  let V : ℕ := 3 * (D + 1)
  let S₁ : ℕ := ∑ v ∈ Finset.Ico (D + 1) (O₁ + 1), v
  let S₀ : ℕ := ∑ v ∈ Finset.Ico (D + 1) (O₀ + 1), v
  let S_img : ℕ := 2 * S₁ + S₀
  let S_dom : ℕ := (∑ m : Fin (D + 1), (m : ℕ)) * 3
  have hDO₁ : D ≤ O₁ := by dsimp [O₁]; omega
  have hDO₀ : D ≤ O₀ := by dsimp [O₀]; omega
  have hW_pos : 1 ≤ W := by dsimp [W]; omega
  have hA_pos : 1 ≤ A_coef := by
    dsimp [A_coef]
    exact Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.one_le_pow 2 (D + 1) (by omega)))
      (Nat.one_le_pow (2 * M) 2 (by decide))
  have hX₀_eq : X₀ = A_coef * r ^ (2 * D) * W ^ e_W := rfl
  have hX₀_pos : 1 ≤ X₀ := by
    rw [hX₀_eq]
    exact Nat.mul_pos
      (Nat.mul_pos hA_pos (Nat.one_le_pow (2 * D) r (by omega)))
      (Nat.one_le_pow e_W W hW_pos)
  have hfactor : ∀ v : ℕ, 2 * C_img v + 1 ≤ (A_coef * X₀) * R ^ v * W ^ v := by
    intro v
    have hC_pos : 1 ≤ C_img v := by
      dsimp [C_img]
      exact Nat.mul_pos
        (Nat.mul_pos
          (Nat.mul_pos
            (Nat.mul_pos
              (Nat.mul_pos (by decide) (Nat.one_le_pow 2 (D + 1) (by omega)))
              (Nat.one_le_pow (2 * M) 2 (by decide)))
            (Nat.one_le_pow (2 * v) r (by omega)))
          (Nat.one_le_pow v (2 * M) hW_pos))
        hX₀_pos
    have h3C : 3 * C_img v = (A_coef * X₀) * R ^ v * W ^ v := by
      dsimp [C_img, A_coef, R, W]
      rw [← pow_mul]
      ring
    omega
  -- Step 1: Upper-bound LHS
  have hlhs :
      (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1) ^ 2) *
          (∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1)) ≤
        X₀ ^ K * A_coef ^ K * r ^ (2 * S_img) * W ^ S_img := by
    have h1 :
        ∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1) ≤
          (A_coef * X₀) ^ K₁ * R ^ S₁ * W ^ S₁ :=
      k2_prod_Ico_const_pow_bound hDO₁ (fun v _ => hfactor v)
    have h0 :
        ∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1) ≤
          (A_coef * X₀) ^ K₀ * R ^ S₀ * W ^ S₀ :=
      k2_prod_Ico_const_pow_bound hDO₀ (fun v _ => hfactor v)
    have h1_sq :
        ∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1) ^ 2 ≤
          (A_coef * X₀) ^ (2 * K₁) * R ^ (2 * S₁) * W ^ (2 * S₁) := by
      rw [Finset.prod_pow]
      calc (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1)) ^ 2
          ≤ ((A_coef * X₀) ^ K₁ * R ^ S₁ * W ^ S₁) ^ 2 := Nat.pow_le_pow_left h1 2
        _ = (A_coef * X₀) ^ (2 * K₁) * R ^ (2 * S₁) * W ^ (2 * S₁) := by
            rw [mul_pow, mul_pow, ← pow_mul (A_coef * X₀), ← pow_mul R, ← pow_mul W,
              Nat.mul_comm K₁ 2, Nat.mul_comm S₁ 2]
    calc (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1) ^ 2) *
            (∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1))
        ≤ ((A_coef * X₀) ^ (2 * K₁) * R ^ (2 * S₁) * W ^ (2 * S₁)) *
            ((A_coef * X₀) ^ K₀ * R ^ S₀ * W ^ S₀) := Nat.mul_le_mul h1_sq h0
      _ = ((A_coef * X₀) ^ (2 * K₁) * (A_coef * X₀) ^ K₀) *
            (R ^ (2 * S₁) * R ^ S₀) * (W ^ (2 * S₁) * W ^ S₀) := by ring
      _ = (A_coef * X₀) ^ K * R ^ S_img * W ^ S_img := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ = X₀ ^ K * A_coef ^ K * r ^ (2 * S_img) * W ^ S_img := by
          dsimp [R]
          rw [mul_pow, ← pow_mul]
          ring
  -- Step 2: Lower-bound RHS strictly
  have hrhs :
      X₀ ^ V * W ^ S_dom <
        ∏ _s : Fin 3, ∏ m : Fin (D + 1), (X₀ * W ^ (m : ℕ) + 1) := by
    have hne : (Finset.univ : Finset (Fin (D + 1))).Nonempty :=
      ⟨⟨0, Nat.succ_pos D⟩, Finset.mem_univ _⟩
    have hinner_lt :
        ∏ m : Fin (D + 1), (X₀ * W ^ (m : ℕ)) <
          ∏ m : Fin (D + 1), (X₀ * W ^ (m : ℕ) + 1) :=
      prod_lt_prod_succ Finset.univ hne (fun m : Fin (D + 1) => X₀ * W ^ (m : ℕ))
        (fun m _ => Nat.mul_pos hX₀_pos (Nat.one_le_pow _ W hW_pos))
    have hinner_eq :
        (∏ m : Fin (D + 1), (X₀ * W ^ (m : ℕ))) ^ 3 =
          X₀ ^ V * W ^ S_dom := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
        Finset.prod_pow_eq_pow_sum, mul_pow, ← pow_mul, ← pow_mul]
      have hV : (D + 1) * 3 = V := by dsimp [V]; ring
      rw [hV]
    rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← hinner_eq]
    exact Nat.pow_lt_pow_left hinner_lt (by decide : 3 ≠ 0)
  -- Step 3: Prove the three pure-`ℕ` exponent inequalities
  have hKV : K ≤ V := by dsimp [K, K₁, K₀, O₁, O₀, V]; omega
  have hK_le_VK : K ≤ V - K := by dsimp [K, K₁, K₀, O₁, O₀, V]; omega
  have hVK_lo : 48 * D + 75 ≤ 25 * (V - K) := by dsimp [K, K₁, K₀, O₁, O₀, V]; omega
  have h2S_dom : 2 * S_dom = 3 * D * (D + 1) := by
    dsimp [S_dom]
    rw [Fin.sum_univ_eq_sum_range (fun m => m) (D + 1)]
    have h2 := Finset.sum_range_id_mul_two (D + 1)
    simp only [add_tsub_cancel_right] at h2
    linarith only [h2]
  have hS_img_ub : 5000 * S_img ≤ 8106 * D ^ 2 + 2700 * D := by
    have hS1_eq : D * (D + 1) + 2 * S₁ = O₁ * (O₁ + 1) := k2_two_mul_sum_Ico_succ hDO₁
    have hS0_eq : D * (D + 1) + 2 * S₀ = O₀ * (O₀ + 1) := k2_two_mul_sum_Ico_succ hDO₀
    have hO1_hi : 50 * O₁ ≤ 51 * D := by dsimp [O₁]; omega
    have hO0_hi : 50 * O₀ ≤ 102 * D := by dsimp [O₀]; omega
    have hO1_sq : (50 * O₁) * (50 * O₁ + 50) ≤ (51 * D) * (51 * D + 50) :=
      Nat.mul_le_mul hO1_hi (by omega)
    have hO0_sq : (50 * O₀) * (50 * O₀ + 50) ≤ (102 * D) * (102 * D + 50) :=
      Nat.mul_le_mul hO0_hi (by omega)
    have hS_def : S_img = 2 * S₁ + S₀ := rfl
    nlinarith only [hS1_eq, hS0_eq, hO1_sq, hO0_sq, hS_def]
  have hr_exp_le : 2 * S_img ≤ 2 * D * (V - K) := by
    have h2500 : 2500 * (2 * S_img) ≤ 2500 * (2 * D * (V - K)) := by
      have hmul := Nat.mul_le_mul_left (200 * D) hVK_lo
      nlinarith only [hS_img_ub, hmul]
    omega
  have hW_exp_le : S_img ≤ e_W * (V - K) + S_dom := by
    have heW_lo : 101 * D ≤ 1600 * e_W := by dsimp [e_W]; omega
    have hprod : (101 * D) * (48 * D + 75) ≤ (1600 * e_W) * (25 * (V - K)) :=
      Nat.mul_le_mul heW_lo hVK_lo
    have h40000 : 40000 * S_img ≤ 40000 * (e_W * (V - K) + S_dom) := by
      nlinarith only [hS_img_ub, hprod, h2S_dom, hD]
    omega
  -- Step 4: Combine factor-by-factor in `ℕ`
  have hmid :
      X₀ ^ K * A_coef ^ K * r ^ (2 * S_img) * W ^ S_img ≤
        X₀ ^ V * W ^ S_dom := by
    have hXV_split : X₀ ^ V = X₀ ^ K * X₀ ^ (V - K) := by
      conv_lhs => rw [(Nat.add_sub_of_le hKV).symm]
      exact pow_add X₀ K (V - K)
    have hXVK :
        X₀ ^ (V - K) =
          A_coef ^ (V - K) * r ^ (2 * D * (V - K)) * W ^ (e_W * (V - K)) := by
      rw [hX₀_eq, mul_pow, mul_pow, ← pow_mul, ← pow_mul]
    have hXV_expand :
        X₀ ^ V * W ^ S_dom =
          X₀ ^ K * A_coef ^ (V - K) * r ^ (2 * D * (V - K)) *
            W ^ (e_W * (V - K) + S_dom) := by
      calc X₀ ^ V * W ^ S_dom
          = X₀ ^ K * (A_coef ^ (V - K) * r ^ (2 * D * (V - K)) * W ^ (e_W * (V - K))) *
              W ^ S_dom := by rw [hXV_split, hXVK]
        _ = X₀ ^ K * A_coef ^ (V - K) * r ^ (2 * D * (V - K)) *
              (W ^ (e_W * (V - K)) * W ^ S_dom) := by ring
        _ = X₀ ^ K * A_coef ^ (V - K) * r ^ (2 * D * (V - K)) *
              W ^ (e_W * (V - K) + S_dom) := by rw [← pow_add]
    rw [hXV_expand]
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (X₀ ^ K) ?_) ?_) ?_
    · exact Nat.pow_le_pow_right hA_pos hK_le_VK
    · exact Nat.pow_le_pow_right (by omega : 0 < r) hr_exp_le
    · exact Nat.pow_le_pow_right hW_pos hW_exp_le
  exact lt_of_le_of_lt (hlhs.trans hmid) hrhs

/-! ### Private Combinatorial, Linear-Algebraic, and Arithmetic Helpers -/

private def k2Tier1Idx (i : Fin 2) : Fin 6 := ⟨1 + i.val, by omega⟩
private def k2Tier2Idx (s : Fin 3) : Fin 6 := ⟨3 + s.val, by omega⟩

private lemma k2Quad6_zero_eq : k2Quad6Exponents 0 = ![0, 0] := rfl

private lemma k2Quad6_tier1_eq (i : Fin 2) :
    k2Quad6Exponents (k2Tier1Idx i) = (fun j => if j = i then 1 else 0) := by
  funext j
  revert i j
  decide

private lemma k2Quad6_tier1_sum (i : Fin 2) :
    ∑ j : Fin 2, k2Quad6Exponents (k2Tier1Idx i) j ≤ 1 := by
  rw [Fin.sum_univ_two]
  revert i
  decide

private lemma k2Quad6_tier2_sum_eq (s : Fin 3) :
    ∑ j : Fin 2, k2Quad6Exponents (k2Tier2Idx s) j = 2 := by
  rw [Fin.sum_univ_two]
  revert s
  decide

private lemma k2_multiBinom_zero_tier1 (i : Fin 2) :
    multiBinom (k2Quad6Exponents 0) (k2Quad6Exponents (k2Tier1Idx i)) = 0 := by
  unfold multiBinom; simp only [Fin.prod_univ_two]; revert i; decide

private lemma k2_multiBinom_tier1_tier1 (i' i : Fin 2) :
    multiBinom (k2Quad6Exponents (k2Tier1Idx i')) (k2Quad6Exponents (k2Tier1Idx i)) =
      if i' = i then 1 else 0 := by
  unfold multiBinom; simp only [Fin.prod_univ_two]; revert i' i; decide

private lemma k2_tier2_sub_tier1_sum_le (s : Fin 3) (i : Fin 2) :
    multiBinom (k2Quad6Exponents (k2Tier2Idx s)) (k2Quad6Exponents (k2Tier1Idx i)) ≠ 0 →
      ∑ j : Fin 2,
        (k2Quad6Exponents (k2Tier2Idx s) j - k2Quad6Exponents (k2Tier1Idx i) j) ≤ 1 := by
  unfold multiBinom
  simp only [Fin.prod_univ_two, Fin.sum_univ_two]
  revert s i
  decide

private lemma k2_sum_multiBinom_tier2_tier1 (i : Fin 2) :
    ∑ s : Fin 3,
      multiBinom (k2Quad6Exponents (k2Tier2Idx s)) (k2Quad6Exponents (k2Tier1Idx i)) = 3 := by
  unfold multiBinom
  simp only [Fin.prod_univ_two, Fin.sum_univ_succ, Fin.sum_univ_zero]
  revert i
  decide

private lemma k2_multiBinom_zero_right (s : Fin 6) :
    multiBinom (k2Quad6Exponents s) (k2Quad6Exponents 0) = 1 := by
  unfold multiBinom; simp only [Fin.prod_univ_two]; revert s; decide

private lemma sum_fin6_tiers {α : Type*} [AddCommMonoid α] (g : Fin 6 → α) :
    (∑ s : Fin 6, g s) =
      g 0 + (∑ i : Fin 2, g (k2Tier1Idx i)) + (∑ s : Fin 3, g (k2Tier2Idx s)) := by
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero, k2Tier1Idx, k2Tier2Idx,
    Fin.val_zero, Fin.val_succ]
  abel

private abbrev K2Dom (D : ℕ) := Fin 3 × Fin (D + 1) → ℤ

private def k2QAllMap {D : ℕ}
    (q0 : Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (q1 : Fin 2 → Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (q2 : Fin 3 → Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (s : Fin 6) (v : Fin (D + 1)) : K2Dom D →ₗ[ℤ] ℤ :=
  if _ : s.val = 0 then q0 v
  else if _ : s.val < 3 then q1 ⟨s.val - 1, by omega⟩ v
  else q2 ⟨s.val - 3, by omega⟩ v

private lemma k2QAllMap_zero {D : ℕ}
    (q0 : Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (q1 : Fin 2 → Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (q2 : Fin 3 → Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (v : Fin (D + 1)) :
    k2QAllMap q0 q1 q2 0 v = q0 v := by
  simp [k2QAllMap]

private lemma k2QAllMap_tier1 {D : ℕ}
    (q0 : Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (q1 : Fin 2 → Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (q2 : Fin 3 → Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (i : Fin 2) (v : Fin (D + 1)) :
    k2QAllMap q0 q1 q2 (k2Tier1Idx i) v = q1 i v := by
  have hne : ¬ (k2Tier1Idx i).val = 0 := by dsimp [k2Tier1Idx]; omega
  have hlt : (k2Tier1Idx i).val < 3 := by dsimp [k2Tier1Idx]; omega
  simp only [k2QAllMap, hne, ↓reduceDIte, hlt]
  congr 1
  ext
  dsimp [k2Tier1Idx]
  omega

private lemma k2QAllMap_tier2 {D : ℕ}
    (q0 : Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (q1 : Fin 2 → Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (q2 : Fin 3 → Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ)
    (s : Fin 3) (v : Fin (D + 1)) :
    k2QAllMap q0 q1 q2 (k2Tier2Idx s) v = q2 s v := by
  have hne : ¬ (k2Tier2Idx s).val = 0 := by dsimp [k2Tier2Idx]; omega
  have hnot3 : ¬ (k2Tier2Idx s).val < 3 := by dsimp [k2Tier2Idx]; omega
  simp only [k2QAllMap, hne, hnot3, ↓reduceDIte]
  congr 1
  ext
  dsimp [k2Tier2Idx]
  omega

private lemma k2_linearMap_apply_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℤ) →ₗ[ℤ] ℤ) (x : ι → ℤ) :
    L x = ∑ i : ι, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma k2_linearMap_natAbs_sum_le_of_box_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℤ) →ₗ[ℤ] ℤ) (b : ι → ℕ) (C_val : ℕ)
    (hbound : ∀ x : ι → ℤ, (∀ i : ι, |x i| ≤ (b i : ℤ)) → |L x| ≤ (C_val : ℤ)) :
    ∑ i : ι, (L (Pi.single i 1)).natAbs * b i ≤ C_val := by
  let A : ι → ℤ := fun i => L (Pi.single i 1)
  let x_star : ι → ℤ := fun i => if 0 ≤ A i then (b i : ℤ) else -(b i : ℤ)
  have hx_star : ∀ i : ι, |x_star i| ≤ (b i : ℤ) := by
    intro i
    have hb0 : (0 : ℤ) ≤ (b i : ℤ) := Nat.cast_nonneg (b i)
    dsimp [x_star]
    split_ifs <;> simp [abs_of_nonneg hb0]
  have heval : ((∑ i : ι, (A i).natAbs * b i : ℕ) : ℤ) = L x_star := by
    rw [k2_linearMap_apply_eq_sum_single L x_star]
    push_cast
    refine Finset.sum_congr rfl fun i _ => ?_
    dsimp [A, x_star]
    split_ifs with hAi
    · rw [abs_of_nonneg hAi]
    · have hAi_lt : A i < 0 := lt_of_not_ge hAi
      rw [abs_of_neg hAi_lt]
      ring
  have hleZ : ((∑ i : ι, (A i).natAbs * b i : ℕ) : ℤ) ≤ (C_val : ℤ) := by
    rw [heval]
    exact (le_abs_self _).trans (hbound x_star hx_star)
  exact_mod_cast hleZ

private lemma k2_coeff_poly_fin_sum_mul_ps (D : ℕ) (g_fn : Fin (D + 1) → ℤ)
    (F : PowerSeries ℚ) (m : ℕ) :
    PowerSeries.coeff m
        (polyToPS ((∑ v : Fin (D + 1), C (g_fn v) * X ^ (v : ℕ)).map (Int.castRingHom ℚ)) * F) =
      ∑ v : Fin (D + 1),
        if (v : ℕ) ≤ m then (g_fn v : ℚ) * PowerSeries.coeff (m - (v : ℕ)) F else 0 := by
  rw [PowerSeries.coeff_mul, Finset.Nat.sum_antidiagonal_eq_sum_range_succ_mk]
  have hlhs_simp :
      ∀ k ∈ Finset.range (m + 1),
        PowerSeries.coeff k
            (polyToPS ((∑ v : Fin (D + 1), C (g_fn v) * X ^ (v : ℕ)).map (Int.castRingHom ℚ))) *
          PowerSeries.coeff (m - k) F =
        if hk : k < D + 1 then (g_fn ⟨k, hk⟩ : ℚ) * PowerSeries.coeff (m - k) F else 0 := by
    intro k _
    rw [coeff_polyToPS, Polynomial.coeff_map, apply_intCastRingHom, coeff_sum_fin_C_mul_X_pow]
    split_ifs with hk
    · rfl
    · simp
  rw [Finset.sum_congr rfl hlhs_simp]
  let f_nat : ℕ → ℚ := fun k =>
    if hk : k < D + 1 then
      if k ≤ m then (g_fn ⟨k, hk⟩ : ℚ) * PowerSeries.coeff (m - k) F else 0
    else 0
  have hrhs_eq :
      (∑ v : Fin (D + 1),
        if (v : ℕ) ≤ m then (g_fn v : ℚ) * PowerSeries.coeff (m - (v : ℕ)) F else 0) =
      ∑ k ∈ Finset.range (D + 1), f_nat k := by
    rw [← Fin.sum_univ_eq_sum_range f_nat (D + 1)]
    refine Finset.sum_congr rfl fun v _ => ?_
    simp only [f_nat, v.isLt, ↓reduceDIte]
  rw [hrhs_eq]
  by_cases hmD : m ≤ D
  · refine (Finset.sum_congr rfl fun k hk => ?_).trans
      (Finset.sum_subset (Finset.range_mono (by omega : m + 1 ≤ D + 1)) fun k _ hk_not => ?_)
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [f_nat]; split_ifs <;> rfl
    · have hnot_le : ¬ k ≤ m := by
        simp only [Finset.mem_range, not_lt] at hk_not
        omega
      dsimp [f_nat]; split_ifs <;> rfl
  · symm
    refine (Finset.sum_subset (Finset.range_mono (by omega : D + 1 ≤ m + 1)) fun k _ hk_not => ?_).trans
      (Finset.sum_congr rfl fun k hk => ?_)
    · have hnot_lt : ¬ k < D + 1 := by simpa [Finset.mem_range] using hk_not
      simp only [f_nat, hnot_lt, ↓reduceDIte]
    · have hkm : k ≤ m := Nat.lt_succ_iff.mp (Finset.mem_range.mp hk)
      dsimp [f_nat]; split_ifs <;> rfl

private lemma k2_two_mul_le_two_pow {M : ℕ} (hM : 1 ≤ M) : 2 * M ≤ 2 ^ M := by
  induction M, hM using Nat.le_induction with
  | base => decide
  | succ m hm ih =>
      have h2 : 2 ≤ 2 ^ m := by
        calc 2 = 2 ^ 1 := rfl
          _ ≤ 2 ^ m := Nat.pow_le_pow_right (by decide) hm
      rw [pow_succ]
      linarith only [ih, h2]

private lemma k2_poly_factor_le_four_pow {D : ℕ} (hD : 12 ≤ D) :
    243 * (D + 1) ^ 4 ≤ 4 ^ D := by
  induction D, hD using Nat.le_induction with
  | base => norm_num
  | succ d hd ih =>
      have hquad : (d + 2) ^ 2 ≤ 2 * (d + 1) ^ 2 := by
        nlinarith only [hd]
      have hsq : ((d + 2) ^ 2) ^ 2 ≤ (2 * (d + 1) ^ 2) ^ 2 :=
        Nat.pow_le_pow_left hquad 2
      have hstep : (d + 2) ^ 4 ≤ 4 * (d + 1) ^ 4 := by
        have h1 : ((d + 2) ^ 2) ^ 2 = (d + 2) ^ 4 := by ring
        have h2 : (2 * (d + 1) ^ 2) ^ 2 = 4 * (d + 1) ^ 4 := by ring
        rw [h1, h2] at hsq
        exact hsq
      calc 243 * (d + 1 + 1) ^ 4
          = 243 * (d + 2) ^ 4 := rfl
        _ ≤ 243 * (4 * (d + 1) ^ 4) := Nat.mul_le_mul_left 243 hstep
        _ = 4 * (243 * (d + 1) ^ 4) := by ring
        _ ≤ 4 * 4 ^ d := Nat.mul_le_mul_left 4 ih
        _ = 4 ^ (d + 1) := by rw [pow_succ]; ring

/-- **Two-Stage Weighted-Box Quadratic Jet-Padé Construction (`k = 2`, `r ≥ 3`, `D ≥ 12`)**:
With explicit constants `C₁ = 32`, `C₂(r) = 4 * r^4`, `α = 101 / 1600`, and `D₀ = 12`,
for any `r ≥ 3`, `M ≥ 1`, `D ≥ 12`, and shifts `B : Fin 2 → ℕ` (`∀ i, B i ≤ M`),
there exist 6 integer polynomials `P : Fin 6 → Polynomial ℤ` of degree `≤ D` such that:
- (a) at least one quadratic polynomial (`|E_s| = 2`) is nonzero,
- (b) every coefficient satisfies `|[z^v] P_s| ≤ B₀ (2 M)^v` with
  `B₀ = 32^M (4 r^4 (2 M)^{101/1600})^D`,
- (c) `ord_0 R_{1, u_i} ≥ ⌊51 D / 50⌋ + 1` (`i ∈ Fin 2`) and
  `ord_0 R_{0, 0} ≥ ⌊51 D / 25⌋ + 1`. -/
theorem k2_jet_init_construction {r M D : ℕ} (hr : 3 ≤ r) (hM : 1 ≤ M) (hD : 12 ≤ D)
    (B : Fin 2 → ℕ) (hBM : ∀ i : Fin 2, B i ≤ M) :
    let O₁ : ℕ := (51 * D) / 50
    let O₀ : ℕ := (51 * D) / 25
    let B₀ : ℝ :=
      (32 : ℝ) ^ M *
        (4 * (r : ℝ) ^ 4 * (2 * (M : ℝ)) ^ ((101 : ℝ) / 1600)) ^ D
    ∃ P : Fin 6 → Polynomial ℤ,
      (∀ s : Fin 6, (P s).natDegree ≤ D) ∧
      (∃ s : Fin 6, (∑ i : Fin 2, k2Quad6Exponents s i) = 2 ∧ P s ≠ 0) ∧
      (∀ (s : Fin 6), ∀ v ≤ D,
        |(((P s).coeff v : ℤ) : ℝ)| ≤ B₀ * (2 * (M : ℝ)) ^ v) ∧
      (∀ i : Fin 2,
        ∀ m < O₁ + 1,
          PowerSeries.coeff m
            (kummerJetSeries r B k2Quad6Exponents P (fun j => if j = i then 1 else 0)) = 0) ∧
      (∀ m < O₀ + 1,
        PowerSeries.coeff m (kummerJetSeries r B k2Quad6Exponents P ![0, 0]) = 0) := by
  classical
  intro O₁ O₀ B₀
  have hr1 : 1 ≤ r := by omega
  have hD1 : 1 ≤ D := by omega
  let e_W : ℕ := (101 * D + 1599) / 1600
  let X₀ : ℕ := 27 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * D) * (2 * M) ^ e_W
  let C_img : ℕ → ℕ := fun v =>
    9 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
  -- Step 1: Extract nonnegative integer witnesses `φ_int e ℓ = r^{2ℓ} [z^ℓ] Φ_e(z)`
  have hφ_exists :
      ∀ (e : Fin 2 → ℕ) (ℓ : ℕ),
        ∃ z : ℕ, ((r ^ (2 * ℓ) : ℕ) : ℚ) * PowerSeries.coeff ℓ (kummerSeries r B e) = (z : ℚ) :=
    fun e ℓ => (kummer_taylor_coeff_int_and_bound hr1 B hBM e (le_refl _) ℓ).1
  choose φ_int hφ_int_eq using hφ_exists
  have hφ_int_le :
      ∀ {e : Fin 2 → ℕ} {L : ℕ}, (∑ j : Fin 2, e j ≤ L) → ∀ ℓ : ℕ,
        φ_int e ℓ ≤ r ^ (2 * ℓ) * 2 ^ (L * M) * (2 * M) ^ ℓ := by
    intro e L heL ℓ
    have hub := (kummer_taylor_coeff_int_and_bound hr1 B hBM e heL ℓ).2.2
    have hmulQ :
        (φ_int e ℓ : ℚ) ≤ ((r ^ (2 * ℓ) * 2 ^ (L * M) * (2 * M) ^ ℓ : ℕ) : ℚ) := by
      rw [← hφ_int_eq e ℓ]
      calc ((r ^ (2 * ℓ) : ℕ) : ℚ) * PowerSeries.coeff ℓ (kummerSeries r B e)
          ≤ ((r ^ (2 * ℓ) : ℕ) : ℚ) * ((2 : ℚ) ^ (L * M) * (2 * (M : ℚ)) ^ ℓ) :=
            mul_le_mul_of_nonneg_left hub (by positivity)
        _ = ((r ^ (2 * ℓ) * 2 ^ (L * M) * (2 * M) ^ ℓ : ℕ) : ℚ) := by
            push_cast; ring
    exact_mod_cast hmulQ
  have hφ_int_zero :
      ∀ {e : Fin 2 → ℕ}, (∀ j : Fin 2, e j = 0) → ∀ ℓ : ℕ,
        φ_int e ℓ = if ℓ = 0 then 1 else 0 := by
    intro e he0 ℓ
    have hkummer1 : kummerSeries r B e = 1 := by
      unfold kummerSeries
      refine Finset.prod_eq_one fun j _ => ?_
      rw [he0 j, pow_zero]
    have hQ : (φ_int e ℓ : ℚ) = (((if ℓ = 0 then 1 else 0 : ℕ) : ℚ)) := by
      rw [← hφ_int_eq e ℓ, hkummer1, PowerSeries.coeff_one]
      split_ifs with hℓ
      · subst hℓ; simp
      · simp
    exact_mod_cast hQ
  have hsum_mul_φ_zero :
      ∀ {e : Fin 2 → ℕ}, (∀ j : Fin 2, e j = 0) →
        ∀ (f : Fin (D + 1) → ℤ) (m : ℕ),
          (∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then f v * (φ_int e (m - (v : ℕ)) : ℤ) else 0) =
          if hm : m < D + 1 then f ⟨m, hm⟩ else 0 := by
    intro e he0 f m
    by_cases hm : m < D + 1
    · simp only [hm, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [hφ_int_zero he0 0]
      · intro v _ hv
        split_ifs with hvm
        · have hv_ne : (v : ℕ) ≠ m := fun hval => hv (Fin.ext hval)
          have hne : m - (v : ℕ) ≠ 0 := by omega
          simp [hφ_int_zero he0 (m - (v : ℕ)), hne]
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hm, ↓reduceDIte]
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with hvm
      · have hne : m - (v : ℕ) ≠ 0 := by
          have hvlt := v.isLt
          omega
        simp [hφ_int_zero he0 (m - (v : ℕ)), hne]
      · rfl
  -- Step 2: Build the 2-stage downward `ℤ`-linear maps on `K2Dom D = Fin 3 × Fin (D + 1) → ℤ`
  let E := k2Quad6Exponents
  let q2 : Fin 3 → Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ :=
    fun s2 m => ((r : ℤ) ^ (2 * (m : ℕ))) • LinearMap.proj (R := ℤ) (s2, m)
  let L1 : Fin 2 → ℕ → K2Dom D →ₗ[ℤ] ℤ :=
    fun i0 v =>
      ∑ s2 : Fin 3,
        (multiBinom (E (k2Tier2Idx s2)) (E (k2Tier1Idx i0)) : ℤ) •
          ∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun j => E (k2Tier2Idx s2) j - E (k2Tier1Idx i0) j)
                (v - (m : ℕ)) : ℤ) • q2 s2 m
            else 0
  let q1 : Fin 2 → Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ :=
    fun i0 u1 => -L1 i0 (u1 : ℕ)
  let L0 : ℕ → K2Dom D →ₗ[ℤ] ℤ :=
    fun v =>
      (∑ i0 : Fin 2,
        ∑ u1 : Fin (D + 1),
          if (u1 : ℕ) ≤ v then
            (φ_int (E (k2Tier1Idx i0)) (v - (u1 : ℕ)) : ℤ) • q1 i0 u1
          else 0) +
      (∑ s2 : Fin 3,
        ∑ m : Fin (D + 1),
          if (m : ℕ) ≤ v then
            (φ_int (E (k2Tier2Idx s2)) (v - (m : ℕ)) : ℤ) • q2 s2 m
          else 0)
  let q0 : Fin (D + 1) → K2Dom D →ₗ[ℤ] ℤ :=
    fun u0 => -L0 (u0 : ℕ)
  -- Step 3: Stage-by-stage triangle inequality bounds on `|x (s2, m)| ≤ X₀ (2 M)^m`
  let b_dom : Fin 3 × Fin (D + 1) → ℕ := fun ik => X₀ * (2 * M) ^ (ik.2 : ℕ)
  have hq2_bound :
      ∀ (x : K2Dom D), (∀ ik, |x ik| ≤ (b_dom ik : ℤ)) →
        ∀ (s2 : Fin 3) (m : Fin (D + 1)),
          |q2 s2 m x| ≤ ((r ^ (2 * (m : ℕ)) * (2 * M) ^ (m : ℕ) * X₀ : ℕ) : ℤ) := by
    intro x hx s2 m
    dsimp [q2]
    rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (r : ℤ) ^ (2 * (m : ℕ)))]
    calc (r : ℤ) ^ (2 * (m : ℕ)) * |x (s2, m)|
        ≤ (r : ℤ) ^ (2 * (m : ℕ)) * (b_dom (s2, m) : ℤ) :=
          mul_le_mul_of_nonneg_left (hx (s2, m)) (by positivity)
      _ = ((r ^ (2 * (m : ℕ)) * (2 * M) ^ (m : ℕ) * X₀ : ℕ) : ℤ) := by
          dsimp [b_dom]; ring
  have hconv_step :
      ∀ {K_coef L_deg v : ℕ} {e_diff : Fin 2 → ℕ} {q_fn : Fin (D + 1) → ℤ},
        (∑ j : Fin 2, e_diff j ≤ L_deg) →
        (∀ u : Fin (D + 1),
          |q_fn u| ≤ ((K_coef * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ)) →
        |∑ u : Fin (D + 1),
          if (u : ℕ) ≤ v then
            (φ_int e_diff (v - (u : ℕ)) : ℤ) * q_fn u
          else 0| ≤
          (((D + 1) * K_coef * 2 ^ (L_deg * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
    intro K_coef L_deg v e_diff q_fn he_diff hq_fn
    calc |∑ u : Fin (D + 1),
            if (u : ℕ) ≤ v then (φ_int e_diff (v - (u : ℕ)) : ℤ) * q_fn u else 0|
        ≤ ∑ u : Fin (D + 1),
            |if (u : ℕ) ≤ v then (φ_int e_diff (v - (u : ℕ)) : ℤ) * q_fn u else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : Fin (D + 1),
            ((K_coef * 2 ^ (L_deg * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs with huv
          · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hφZ :
                (φ_int e_diff (v - (u : ℕ)) : ℤ) ≤
                  ((r ^ (2 * (v - (u : ℕ))) * 2 ^ (L_deg * M) * (2 * M) ^ (v - (u : ℕ)) : ℕ) : ℤ) := by
              exact_mod_cast hφ_int_le he_diff (v - (u : ℕ))
            calc (φ_int e_diff (v - (u : ℕ)) : ℤ) * |q_fn u|
                ≤ ((r ^ (2 * (v - (u : ℕ))) * 2 ^ (L_deg * M) * (2 * M) ^ (v - (u : ℕ)) : ℕ) : ℤ) *
                    ((K_coef * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) :=
                  mul_le_mul hφZ (hq_fn u) (abs_nonneg _) (Nat.cast_nonneg _)
              _ = ((K_coef * 2 ^ (L_deg * M) *
                    (r ^ (2 * (v - (u : ℕ))) * r ^ (2 * (u : ℕ))) *
                    ((2 * M) ^ (v - (u : ℕ)) * (2 * M) ^ (u : ℕ)) * X₀ : ℕ) : ℤ) := by
                  push_cast; ring
              _ = ((K_coef * 2 ^ (L_deg * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
                  rw [← pow_add, ← pow_add]
                  have hr_add : 2 * (v - (u : ℕ)) + 2 * (u : ℕ) = 2 * v := by omega
                  have hW_add : (v - (u : ℕ)) + (u : ℕ) = v := Nat.sub_add_cancel huv
                  rw [hr_add, hW_add]
          · simp only [abs_zero]
            exact Nat.cast_nonneg _
      _ = (((D + 1) * K_coef * 2 ^ (L_deg * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
          simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
          push_cast; ring
  have hL1_bound :
      ∀ (x : K2Dom D), (∀ ik, |x ik| ≤ (b_dom ik : ℤ)) →
        ∀ (i0 : Fin 2) (v : ℕ),
          |L1 i0 v x| ≤
            ((3 * (D + 1) * 2 ^ M * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
    intro x hx i0 v
    have happly :
        L1 i0 v x =
          ∑ s2 : Fin 3,
            (multiBinom (E (k2Tier2Idx s2)) (E (k2Tier1Idx i0)) : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun j => E (k2Tier2Idx s2) j - E (k2Tier1Idx i0) j)
                    (v - (m : ℕ)) : ℤ) * q2 s2 m x
                else 0 := by
      simp only [L1, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s2 _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    rw [happly]
    calc |∑ s2 : Fin 3,
            (multiBinom (E (k2Tier2Idx s2)) (E (k2Tier1Idx i0)) : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun j => E (k2Tier2Idx s2) j - E (k2Tier1Idx i0) j)
                    (v - (m : ℕ)) : ℤ) * q2 s2 m x
                else 0|
        ≤ ∑ s2 : Fin 3,
            |(multiBinom (E (k2Tier2Idx s2)) (E (k2Tier1Idx i0)) : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun j => E (k2Tier2Idx s2) j - E (k2Tier1Idx i0) j)
                    (v - (m : ℕ)) : ℤ) * q2 s2 m x
                else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ s2 : Fin 3,
            (multiBinom (E (k2Tier2Idx s2)) (E (k2Tier1Idx i0)) : ℤ) *
              (((D + 1) * 1 * 2 ^ (1 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun s2 _ => ?_
          by_cases hmb : multiBinom (E (k2Tier2Idx s2)) (E (k2Tier1Idx i0)) = 0
          · simp [hmb]
          · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact hconv_step (k2_tier2_sub_tier1_sum_le s2 i0 hmb)
              (fun m => by simpa only [one_mul] using hq2_bound x hx s2 m)
      _ = ((3 * (D + 1) * 2 ^ M * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
          rw [← Finset.sum_mul]
          have hsum3 :
              (∑ s2 : Fin 3,
                (multiBinom (E (k2Tier2Idx s2)) (E (k2Tier1Idx i0)) : ℤ)) = 3 := by
            exact_mod_cast k2_sum_multiBinom_tier2_tier1 i0
          rw [hsum3]
          push_cast; ring
  have hq1_bound :
      ∀ (x : K2Dom D), (∀ ik, |x ik| ≤ (b_dom ik : ℤ)) →
        ∀ (i0 : Fin 2) (u1 : Fin (D + 1)),
          |q1 i0 u1 x| ≤
            ((3 * (D + 1) * 2 ^ M * r ^ (2 * (u1 : ℕ)) * (2 * M) ^ (u1 : ℕ) * X₀ : ℕ) : ℤ) := by
    intro x hx i0 u1
    dsimp [q1]
    rw [abs_neg]
    exact hL1_bound x hx i0 (u1 : ℕ)
  have hL0_bound :
      ∀ (x : K2Dom D), (∀ ik, |x ik| ≤ (b_dom ik : ℤ)) →
        ∀ v : ℕ, |L0 v x| ≤ (C_img v : ℤ) := by
    intro x hx v
    have happly :
        L0 v x =
          (∑ i0 : Fin 2,
            ∑ u1 : Fin (D + 1),
              if (u1 : ℕ) ≤ v then
                (φ_int (E (k2Tier1Idx i0)) (v - (u1 : ℕ)) : ℤ) * q1 i0 u1 x
              else 0) +
          (∑ s2 : Fin 3,
            ∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (E (k2Tier2Idx s2)) (v - (m : ℕ)) : ℤ) * q2 s2 m x
              else 0) := by
      simp only [L0, LinearMap.add_apply, LinearMap.sum_apply]
      congr 1
      · refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun u1 _ => ?_
        split_ifs <;> simp
      · refine Finset.sum_congr rfl fun s2 _ => Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
    have h1 :
        |∑ i0 : Fin 2,
          ∑ u1 : Fin (D + 1),
            if (u1 : ℕ) ≤ v then
              (φ_int (E (k2Tier1Idx i0)) (v - (u1 : ℕ)) : ℤ) * q1 i0 u1 x
            else 0| ≤
          ((6 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      calc |∑ i0 : Fin 2,
              ∑ u1 : Fin (D + 1),
                if (u1 : ℕ) ≤ v then
                  (φ_int (E (k2Tier1Idx i0)) (v - (u1 : ℕ)) : ℤ) * q1 i0 u1 x
                else 0|
          ≤ ∑ i0 : Fin 2,
              |∑ u1 : Fin (D + 1),
                if (u1 : ℕ) ≤ v then
                  (φ_int (E (k2Tier1Idx i0)) (v - (u1 : ℕ)) : ℤ) * q1 i0 u1 x
                else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _i0 : Fin 2,
              (((D + 1) * (3 * (D + 1) * 2 ^ M) * 2 ^ (1 * M) *
                r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) :=
            Finset.sum_le_sum fun i0 _ =>
              hconv_step (k2Quad6_tier1_sum i0) (hq1_bound x hx i0)
        _ = ((6 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have h2M : 2 ^ M * 2 ^ (1 * M) = 2 ^ (2 * M) := by
              rw [← pow_add]; congr 1; omega
            have hnat :
                2 * ((D + 1) * (3 * (D + 1) * 2 ^ M) * 2 ^ (1 * M) *
                    r ^ (2 * v) * (2 * M) ^ v * X₀) =
                  6 * (D + 1) ^ 2 * (2 ^ M * 2 ^ (1 * M)) *
                    r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
            have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
            rw [h2M] at hZ
            simpa using hZ
    have h2 :
        |∑ s2 : Fin 3,
          ∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (E (k2Tier2Idx s2)) (v - (m : ℕ)) : ℤ) * q2 s2 m x
            else 0| ≤
          ((3 * (D + 1) * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      calc |∑ s2 : Fin 3,
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (E (k2Tier2Idx s2)) (v - (m : ℕ)) : ℤ) * q2 s2 m x
                else 0|
          ≤ ∑ s2 : Fin 3,
              |∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (E (k2Tier2Idx s2)) (v - (m : ℕ)) : ℤ) * q2 s2 m x
                else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _s2 : Fin 3,
              (((D + 1) * 1 * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) :=
            Finset.sum_le_sum fun s2 _ =>
              hconv_step (le_of_eq (k2Quad6_tier2_sum_eq s2))
                (fun m => by simpa only [one_mul] using hq2_bound x hx s2 m)
        _ = ((3 * (D + 1) * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    rw [happly]
    refine (abs_add_le _ _).trans ((add_le_add h1 h2).trans ?_)
    have hnat_le :
        6 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
          3 * (D + 1) * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ ≤ C_img v := by
      dsimp [C_img]
      have hcoef : 6 * (D + 1) ^ 2 + 3 * (D + 1) ≤ 9 * (D + 1) ^ 2 := by
        nlinarith only [hD1]
      calc 6 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
              3 * (D + 1) * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
          = (6 * (D + 1) ^ 2 + 3 * (D + 1)) *
              (2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) := by ring
        _ ≤ (9 * (D + 1) ^ 2) * (2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) :=
            Nat.mul_le_mul_right _ hcoef
        _ = 9 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
    exact_mod_cast hnat_le
  have hL1_le_C_img :
      ∀ (x : K2Dom D), (∀ ik, |x ik| ≤ (b_dom ik : ℤ)) →
        ∀ (i0 : Fin 2) (v : ℕ), |L1 i0 v x| ≤ (C_img v : ℤ) := by
    intro x hx i0 v
    refine (hL1_bound x hx i0 v).trans ?_
    have hnat :
        3 * (D + 1) * 2 ^ M * r ^ (2 * v) * (2 * M) ^ v * X₀ ≤ C_img v := by
      dsimp [C_img]
      have h1 : 3 * (D + 1) ≤ 9 * (D + 1) ^ 2 := by nlinarith only [hD1]
      have h2 : 2 ^ M ≤ 2 ^ (2 * M) :=
        Nat.pow_le_pow_right (by decide) (by omega)
      exact Nat.mul_le_mul_right X₀
        (Nat.mul_le_mul_right ((2 * M) ^ v)
          (Nat.mul_le_mul_right (r ^ (2 * v)) (Nat.mul_le_mul h1 h2)))
    exact_mod_cast hnat
  -- Step 4: Apply `siegel_weighted_box_int` + `k2_jet_weighted_box_card_lt`
  let κ_idx := (Fin 2 × ↥(Finset.Ico (D + 1) (O₁ + 1))) ⊕ ↥(Finset.Ico (D + 1) (O₀ + 1))
  let L_sys : κ_idx → K2Dom D →ₗ[ℤ] ℤ := fun w =>
    match w with
    | Sum.inl (i0, v) => L1 i0 (v : ℕ)
    | Sum.inr v => L0 (v : ℕ)
  let C_sys : κ_idx → ℕ := fun w =>
    match w with
    | Sum.inl (_, v) => C_img (v : ℕ)
    | Sum.inr v => C_img (v : ℕ)
  let A_sys : κ_idx → Fin 3 × Fin (D + 1) → ℤ :=
    fun w ik => L_sys w (Pi.single ik 1)
  have hC_sys : ∀ w : κ_idx, ∑ ik, (A_sys w ik).natAbs * b_dom ik ≤ C_sys w := by
    intro w
    refine k2_linearMap_natAbs_sum_le_of_box_bound (L_sys w) b_dom (C_sys w) ?_
    cases w with
    | inl iv => exact fun x hx => hL1_le_C_img x hx iv.1 (iv.2 : ℕ)
    | inr v => exact fun x hx => hL0_bound x hx (v : ℕ)
  have hcard_lt :
      ∏ w : κ_idx, (2 * C_sys w + 1) < ∏ ik : Fin 3 × Fin (D + 1), (b_dom ik + 1) := by
    have hlhs_eq :
        ∏ w : κ_idx, (2 * C_sys w + 1) =
          (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1) ^ 2) *
            (∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1)) := by
      rw [Fintype.prod_sum_type]
      dsimp only [C_sys]
      rw [Fintype.prod_prod_type]
      dsimp only
      rw [Finset.prod_const, Finset.card_univ, Fintype.card_fin, ← Finset.prod_pow,
        Finset.prod_coe_sort (Finset.Ico (D + 1) (O₁ + 1)) (fun v => (2 * C_img v + 1) ^ 2),
        Finset.prod_coe_sort (Finset.Ico (D + 1) (O₀ + 1)) (fun v => 2 * C_img v + 1)]
    have hrhs_eq :
        ∏ ik : Fin 3 × Fin (D + 1), (b_dom ik + 1) =
          ∏ _s : Fin 3, ∏ m : Fin (D + 1), (X₀ * (2 * M) ^ (m : ℕ) + 1) := by
      rw [Fintype.prod_prod_type]
    rw [hlhs_eq, hrhs_eq]
    exact k2_jet_weighted_box_card_lt hr hM hD1
  obtain ⟨x, hx_ne, hx_bound, hx_vanish⟩ :=
    siegel_weighted_box_int A_sys b_dom C_sys hC_sys hcard_lt
  have hx_L1_zero : ∀ (i0 : Fin 2) (v : ℕ), v ∈ Finset.Ico (D + 1) (O₁ + 1) → L1 i0 v x = 0 := by
    intro i0 v hv
    have hvan := hx_vanish (Sum.inl (i0, ⟨v, hv⟩))
    rwa [← k2_linearMap_apply_eq_sum_single (L_sys (Sum.inl (i0, ⟨v, hv⟩))) x] at hvan
  have hx_L0_zero : ∀ v : ℕ, v ∈ Finset.Ico (D + 1) (O₀ + 1) → L0 v x = 0 := by
    intro v hv
    have hvan := hx_vanish (Sum.inr ⟨v, hv⟩)
    rwa [← k2_linearMap_apply_eq_sum_single (L_sys (Sum.inr ⟨v, hv⟩)) x] at hvan
  -- Step 5: Construct the 6 integer polynomials `P : Fin 6 → Polynomial ℤ`
  let q_all : Fin 6 → Fin (D + 1) → ℤ := fun s v => k2QAllMap q0 q1 q2 s v x
  let p_coeff : Fin 6 → Fin (D + 1) → ℤ :=
    fun s v => (r : ℤ) ^ (2 * D - 2 * (v : ℕ)) * q_all s v
  let P : Fin 6 → Polynomial ℤ :=
    fun s => ∑ v : Fin (D + 1), C (p_coeff s v) * X ^ (v : ℕ)
  -- (1) Degree `≤ D`
  have hP_deg : ∀ s : Fin 6, (P s).natDegree ≤ D := by
    intro s
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    have hnot : ¬ n < D + 1 := by omega
    dsimp [P]
    rw [coeff_sum_fin_C_mul_X_pow]
    simp [hnot]
  -- (2) Nonzero quadratic polynomial
  have hP_quad_ne : ∃ s : Fin 6, (∑ i : Fin 2, E s i) = 2 ∧ P s ≠ 0 := by
    have ⟨ik, hik_ne⟩ : ∃ ik : Fin 3 × Fin (D + 1), x ik ≠ 0 := by
      by_contra hall0
      simp only [not_exists, not_ne_iff] at hall0
      exact hx_ne (funext hall0)
    refine ⟨k2Tier2Idx ik.1, k2Quad6_tier2_sum_eq ik.1, ?_⟩
    intro hP0
    have hcoeff0 := congr_arg (fun f => f.coeff (ik.2 : ℕ)) hP0
    dsimp [P] at hcoeff0
    rw [coeff_sum_fin_C_mul_X_pow] at hcoeff0
    simp only [ik.2.isLt, ↓reduceDIte] at hcoeff0
    have hq_eq : q_all (k2Tier2Idx ik.1) ik.2 = (r : ℤ) ^ (2 * (ik.2 : ℕ)) * x ik := by
      dsimp [q_all]
      rw [k2QAllMap_tier2]
      simp [q2]
    dsimp [p_coeff] at hcoeff0
    rw [hq_eq] at hcoeff0
    have hr_ne1 : (r : ℤ) ^ (2 * D - 2 * (ik.2 : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
    have hr_ne2 : (r : ℤ) ^ (2 * (ik.2 : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
    have hx0 : x ik = 0 :=
      (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left hr_ne1)).resolve_left hr_ne2
    exact hik_ne hx0
  -- (3) Uniform coefficient bound `|[z^v] P_s| ≤ B₀ * (2 M)^v`
  have hq_all_bound :
      ∀ (s : Fin 6) (v : Fin (D + 1)), |q_all s v| ≤ (C_img (v : ℕ) : ℤ) := by
    intro s v
    dsimp [q_all, k2QAllMap]
    split_ifs with hs0 hs3
    · dsimp [q0]; rw [abs_neg]; exact hL0_bound x hx_bound (v : ℕ)
    · dsimp [q1]; rw [abs_neg]; exact hL1_le_C_img x hx_bound _ (v : ℕ)
    · refine (hq2_bound x hx_bound _ v).trans ?_
      have hnat :
          r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀ ≤ C_img (v : ℕ) := by
        dsimp [C_img]
        have h1 : 1 ≤ 9 * (D + 1) ^ 2 * 2 ^ (2 * M) :=
          Nat.mul_pos
            (Nat.mul_pos (by decide) (Nat.one_le_pow 2 (D + 1) (by omega)))
            (Nat.one_le_pow (2 * M) 2 (by decide))
        calc r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀
            = 1 * (r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀) := by ring
          _ ≤ (9 * (D + 1) ^ 2 * 2 ^ (2 * M)) *
                (r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀) := Nat.mul_le_mul_right _ h1
          _ = 9 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀ := by
              ring
      exact_mod_cast hnat
  let B₀_nat : ℕ := 9 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * D) * X₀
  have hB₀_nat_le_B₀ : (B₀_nat : ℝ) ≤ B₀ := by
    have hB₀_nat_eq :
        B₀_nat = (243 * (D + 1) ^ 4) * 16 ^ M * (r ^ 4) ^ D * (2 * M) ^ e_W := by
      dsimp [B₀_nat, X₀]
      have h16 : 2 ^ (2 * M) * 2 ^ (2 * M) = 16 ^ M := by
        rw [pow_mul, ← mul_pow]
        norm_num
      have hr4 : r ^ (2 * D) * r ^ (2 * D) = (r ^ 4) ^ D := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      calc 9 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * D) *
              (27 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * D) * (2 * M) ^ e_W)
          = (243 * (D + 1) ^ 4) * (2 ^ (2 * M) * 2 ^ (2 * M)) *
              (r ^ (2 * D) * r ^ (2 * D)) * (2 * M) ^ e_W := by ring
        _ = (243 * (D + 1) ^ 4) * 16 ^ M * (r ^ 4) ^ D * (2 * M) ^ e_W := by
            rw [h16, hr4]
    have h2M_R : (2 * (M : ℝ)) ≤ (2 : ℝ) ^ M := by
      exact_mod_cast k2_two_mul_le_two_pow hM
    have heW_R : (e_W : ℝ) ≤ ((101 : ℝ) / 1600) * (D : ℝ) + 1 := by
      have heW_nat : 1600 * e_W ≤ 101 * D + 1599 := by dsimp [e_W]; omega
      have heW_real : (1600 : ℝ) * (e_W : ℝ) ≤ 101 * (D : ℝ) + 1599 := by
        exact_mod_cast heW_nat
      linarith only [heW_real]
    have h2M_ge1 : (1 : ℝ) ≤ 2 * (M : ℝ) := by
      have hM_R : (1 : ℝ) ≤ (M : ℝ) := by exact_mod_cast hM
      linarith only [hM_R]
    have hW_rpow :
        (2 * (M : ℝ)) ^ e_W ≤
          (2 : ℝ) ^ M * ((2 * (M : ℝ)) ^ ((101 : ℝ) / 1600)) ^ D := by
      calc (2 * (M : ℝ)) ^ e_W
          = (2 * (M : ℝ)) ^ (e_W : ℝ) := (Real.rpow_natCast _ _).symm
        _ ≤ (2 * (M : ℝ)) ^ (((101 : ℝ) / 1600) * (D : ℝ) + 1) :=
            Real.rpow_le_rpow_of_exponent_le h2M_ge1 heW_R
        _ = (2 * (M : ℝ)) ^ (((101 : ℝ) / 1600) * (D : ℝ)) * (2 * (M : ℝ)) := by
            rw [Real.rpow_add (by positivity : (0 : ℝ) < 2 * (M : ℝ)), Real.rpow_one]
        _ ≤ (2 * (M : ℝ)) ^ (((101 : ℝ) / 1600) * (D : ℝ)) * (2 : ℝ) ^ M :=
            mul_le_mul_of_nonneg_left h2M_R (by positivity)
        _ = (2 : ℝ) ^ M * ((2 * (M : ℝ)) ^ ((101 : ℝ) / 1600)) ^ D := by
            rw [← Real.rpow_natCast ((2 * (M : ℝ)) ^ ((101 : ℝ) / 1600)) D,
              ← Real.rpow_mul (by positivity : (0 : ℝ) ≤ 2 * (M : ℝ)), mul_comm]
    rw [hB₀_nat_eq]
    push_cast
    calc ((243 : ℝ) * ((D : ℝ) + 1) ^ 4) * (16 : ℝ) ^ M * ((r : ℝ) ^ 4) ^ D *
            (2 * (M : ℝ)) ^ e_W
        ≤ (4 : ℝ) ^ D * (16 : ℝ) ^ M * ((r : ℝ) ^ 4) ^ D *
            ((2 : ℝ) ^ M * ((2 * (M : ℝ)) ^ ((101 : ℝ) / 1600)) ^ D) := by
          refine mul_le_mul ?_ hW_rpow (by positivity) (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          refine mul_le_mul_of_nonneg_right ?_ (by positivity)
          exact_mod_cast k2_poly_factor_le_four_pow hD
      _ = ((16 : ℝ) ^ M * (2 : ℝ) ^ M) *
            ((4 : ℝ) ^ D * ((r : ℝ) ^ 4) ^ D *
              ((2 * (M : ℝ)) ^ ((101 : ℝ) / 1600)) ^ D) := by ring
      _ = B₀ := by
          dsimp [B₀]
          have h32 : (16 : ℝ) ^ M * (2 : ℝ) ^ M = (32 : ℝ) ^ M := by
            rw [← mul_pow]; norm_num
          rw [h32, mul_pow, mul_pow]
  have hP_coeff_bound :
      ∀ (s : Fin 6), ∀ v ≤ D,
        |(((P s).coeff v : ℤ) : ℝ)| ≤ B₀ * (2 * (M : ℝ)) ^ v := by
    intro s v hvD
    have hv_lt : v < D + 1 := by omega
    dsimp [P]
    rw [coeff_sum_fin_C_mul_X_pow]
    simp only [hv_lt, ↓reduceDIte]
    have hp_Z : |p_coeff s ⟨v, hv_lt⟩| ≤ ((B₀_nat * (2 * M) ^ v : ℕ) : ℤ) := by
      dsimp [p_coeff]
      rw [abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (r : ℤ) ^ (2 * D - 2 * v))]
      calc (r : ℤ) ^ (2 * D - 2 * v) * |q_all s ⟨v, hv_lt⟩|
          ≤ (r : ℤ) ^ (2 * D - 2 * v) * (C_img v : ℤ) :=
            mul_le_mul_of_nonneg_left (hq_all_bound s ⟨v, hv_lt⟩) (by positivity)
        _ = ((B₀_nat * (2 * M) ^ v : ℕ) : ℤ) := by
            dsimp [C_img, B₀_nat]
            have hr2D : r ^ (2 * D - 2 * v) * r ^ (2 * v) = r ^ (2 * D) := by
              rw [← pow_add]; congr 1; omega
            have hnat :
                r ^ (2 * D - 2 * v) *
                    (9 * (D + 1) ^ 2 * 2 ^ (2 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) =
                  9 * (D + 1) ^ 2 * 2 ^ (2 * M) * (r ^ (2 * D - 2 * v) * r ^ (2 * v)) *
                    X₀ * (2 * M) ^ v := by ring
            have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
            rw [hr2D] at hZ
            simpa using hZ
    have hp_R : |((p_coeff s ⟨v, hv_lt⟩ : ℤ) : ℝ)| ≤ (B₀_nat : ℝ) * (2 * (M : ℝ)) ^ v := by
      have hcast : |((p_coeff s ⟨v, hv_lt⟩ : ℤ) : ℝ)| ≤ (((B₀_nat * (2 * M) ^ v : ℕ) : ℝ)) := by
        exact_mod_cast hp_Z
      refine hcast.trans (le_of_eq ?_)
      push_cast; ring
    exact hp_R.trans (mul_le_mul_of_nonneg_right hB₀_nat_le_B₀ (by positivity))
  -- Step 6: Master scaled Cauchy convolution identity for `kummerJetSeries`
  have hjet_scaled :
      ∀ (ν : Fin 2 → ℕ) (m : ℕ),
        ((r ^ (2 * m) : ℕ) : ℚ) *
            PowerSeries.coeff m (kummerJetSeries r B E P ν) =
          ((r ^ (2 * D) : ℕ) : ℚ) *
            ((∑ s : Fin 6,
              (multiBinom (E s) ν : ℤ) *
                ∑ v : Fin (D + 1),
                  if (v : ℕ) ≤ m then
                    q_all s v * (φ_int (fun j => E s j - ν j) (m - (v : ℕ)) : ℤ)
                  else 0 : ℤ) : ℚ) := by
    intro ν m
    have hterm :
        ∀ s : Fin 6,
          ((r ^ (2 * m) : ℕ) : ℚ) *
              PowerSeries.coeff m
                ((multiBinom (E s) ν : ℚ) •
                  (polyToPS ((P s).map (Int.castRingHom ℚ)) *
                    kummerSeries r B (fun j => E s j - ν j))) =
            ((r ^ (2 * D) : ℕ) : ℚ) *
              (((multiBinom (E s) ν : ℤ) *
                ∑ v : Fin (D + 1),
                  if (v : ℕ) ≤ m then
                    q_all s v * (φ_int (fun j => E s j - ν j) (m - (v : ℕ)) : ℤ)
                  else 0 : ℤ) : ℚ) := by
      intro s
      rw [PowerSeries.coeff_smul, smul_eq_mul, k2_coeff_poly_fin_sum_mul_ps,
        Int.cast_mul, Int.cast_natCast, Int.cast_sum]
      have hinner :
          ((r ^ (2 * m) : ℕ) : ℚ) *
              (∑ v : Fin (D + 1),
                if (v : ℕ) ≤ m then
                  (p_coeff s v : ℚ) *
                    PowerSeries.coeff (m - (v : ℕ))
                      (kummerSeries r B (fun j => E s j - ν j))
                else 0) =
            ((r ^ (2 * D) : ℕ) : ℚ) *
              (∑ v : Fin (D + 1),
                ((if (v : ℕ) ≤ m then
                  q_all s v * (φ_int (fun j => E s j - ν j) (m - (v : ℕ)) : ℤ)
                else 0 : ℤ) : ℚ)) := by
        rw [Finset.mul_sum, Finset.mul_sum]
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvm
        · dsimp [p_coeff]
          push_cast
          have hr_split :
              (r : ℚ) ^ (2 * m) * (r : ℚ) ^ (2 * D - 2 * (v : ℕ)) =
                (r : ℚ) ^ (2 * D) * (r : ℚ) ^ (2 * (m - (v : ℕ))) := by
            rw [← pow_add, ← pow_add]
            congr 1
            have hvlt := v.isLt
            omega
          have hφQ :
              (r : ℚ) ^ (2 * (m - (v : ℕ))) *
                  PowerSeries.coeff (m - (v : ℕ))
                    (kummerSeries r B (fun j => E s j - ν j)) =
                (φ_int (fun j => E s j - ν j) (m - (v : ℕ)) : ℚ) := by
            simpa using hφ_int_eq (fun j => E s j - ν j) (m - (v : ℕ))
          calc (r : ℚ) ^ (2 * m) *
                (((r : ℚ) ^ (2 * D - 2 * (v : ℕ)) * (q_all s v : ℚ)) *
                  PowerSeries.coeff (m - (v : ℕ))
                    (kummerSeries r B (fun j => E s j - ν j)))
              = ((r : ℚ) ^ (2 * m) * (r : ℚ) ^ (2 * D - 2 * (v : ℕ))) *
                  (q_all s v : ℚ) *
                  PowerSeries.coeff (m - (v : ℕ))
                    (kummerSeries r B (fun j => E s j - ν j)) := by ring
            _ = (r : ℚ) ^ (2 * D) * (q_all s v : ℚ) *
                  ((r : ℚ) ^ (2 * (m - (v : ℕ))) *
                    PowerSeries.coeff (m - (v : ℕ))
                      (kummerSeries r B (fun j => E s j - ν j))) := by
                rw [hr_split]; ring
            _ = (r : ℚ) ^ (2 * D) *
                  ((q_all s v : ℚ) *
                    (φ_int (fun j => E s j - ν j) (m - (v : ℕ)) : ℚ)) := by
                rw [hφQ]; ring
        · simp
      calc ((r ^ (2 * m) : ℕ) : ℚ) *
              ((multiBinom (E s) ν : ℚ) *
                ∑ v : Fin (D + 1),
                  if (v : ℕ) ≤ m then
                    (p_coeff s v : ℚ) *
                      PowerSeries.coeff (m - (v : ℕ))
                        (kummerSeries r B (fun j => E s j - ν j))
                  else 0)
          = (multiBinom (E s) ν : ℚ) *
              (((r ^ (2 * m) : ℕ) : ℚ) *
                ∑ v : Fin (D + 1),
                  if (v : ℕ) ≤ m then
                    (p_coeff s v : ℚ) *
                      PowerSeries.coeff (m - (v : ℕ))
                        (kummerSeries r B (fun j => E s j - ν j))
                  else 0) := by ring
        _ = (multiBinom (E s) ν : ℚ) *
              (((r ^ (2 * D) : ℕ) : ℚ) *
                ∑ v : Fin (D + 1),
                  ((if (v : ℕ) ≤ m then
                    q_all s v * (φ_int (fun j => E s j - ν j) (m - (v : ℕ)) : ℤ)
                  else 0 : ℤ) : ℚ)) := by rw [hinner]
        _ = ((r ^ (2 * D) : ℕ) : ℚ) *
              ((multiBinom (E s) ν : ℚ) *
                ∑ v : Fin (D + 1),
                  ((if (v : ℕ) ≤ m then
                    q_all s v * (φ_int (fun j => E s j - ν j) (m - (v : ℕ)) : ℤ)
                  else 0 : ℤ) : ℚ)) := by ring
    unfold kummerJetSeries
    rw [map_sum, Finset.mul_sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hterm s
  have hjet_eq_zero_of_int_sum :
      ∀ (ν : Fin 2 → ℕ) (m : ℕ),
        (∑ s : Fin 6,
          (multiBinom (E s) ν : ℤ) *
            ∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all s v * (φ_int (fun j => E s j - ν j) (m - (v : ℕ)) : ℤ)
              else 0) = 0 →
        PowerSeries.coeff m (kummerJetSeries r B E P ν) = 0 := by
    intro ν m hsum0
    have hsc := hjet_scaled ν m
    rw [hsum0, Int.cast_zero, mul_zero] at hsc
    have hr_ne : ((r ^ (2 * m) : ℕ) : ℚ) ≠ 0 := by
      have : 1 ≤ r ^ (2 * m) := Nat.one_le_pow _ r hr1
      exact_mod_cast (by omega : r ^ (2 * m) ≠ 0)
    exact (mul_eq_zero.mp hsc).resolve_left hr_ne
  -- Step 7: Prove the two vanishing order statements (Tier 1 and Tier 0)
  have hvanish_tier1 :
      ∀ i : Fin 2, ∀ m < O₁ + 1,
        PowerSeries.coeff m
          (kummerJetSeries r B E P (fun j => if j = i then 1 else 0)) = 0 := by
    intro i0 m hmO1
    rw [← k2Quad6_tier1_eq i0]
    refine hjet_eq_zero_of_int_sum (E (k2Tier1Idx i0)) m ?_
    rw [sum_fin6_tiers]
    have h0 :
        (multiBinom (E 0) (E (k2Tier1Idx i0)) : ℤ) *
          (∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then
              q_all 0 v * (φ_int (fun j => E 0 j - E (k2Tier1Idx i0) j) (m - (v : ℕ)) : ℤ)
            else 0) = 0 := by
      rw [k2_multiBinom_zero_tier1 i0]; simp
    have h1 :
        (∑ i' : Fin 2,
          (multiBinom (E (k2Tier1Idx i')) (E (k2Tier1Idx i0)) : ℤ) *
            ∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all (k2Tier1Idx i') v *
                  (φ_int (fun j => E (k2Tier1Idx i') j - E (k2Tier1Idx i0) j) (m - (v : ℕ)) : ℤ)
              else 0) =
          if hmD : m < D + 1 then -L1 i0 m x else 0 := by
      rw [Finset.sum_eq_single i0]
      · rw [k2_multiBinom_tier1_tier1 i0 i0]
        simp only [↓reduceIte, Nat.cast_one, one_mul]
        rw [hsum_mul_φ_zero (fun j => Nat.sub_self _)]
        split_ifs with hmD
        · simp [q_all, k2QAllMap_tier1, q1]
        · rfl
      · intro i' _ hi'
        rw [k2_multiBinom_tier1_tier1 i' i0]
        simp [hi']
      · intro hmem; exact absurd (Finset.mem_univ _) hmem
    have h2 :
        (∑ s2 : Fin 3,
          (multiBinom (E (k2Tier2Idx s2)) (E (k2Tier1Idx i0)) : ℤ) *
            ∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all (k2Tier2Idx s2) v *
                  (φ_int (fun j => E (k2Tier2Idx s2) j - E (k2Tier1Idx i0) j) (m - (v : ℕ)) : ℤ)
              else 0) = L1 i0 m x := by
      simp only [L1, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun s2 _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hvm
      · simp only [q_all, k2QAllMap_tier2, LinearMap.smul_apply, smul_eq_mul, mul_comm]
      · simp
    rw [h0, zero_add, h1, h2]
    split_ifs with hmD
    · ring
    · rw [zero_add]
      exact hx_L1_zero i0 m (Finset.mem_Ico.mpr ⟨by omega, hmO1⟩)
  have hvanish_tier0 :
      ∀ m < O₀ + 1, PowerSeries.coeff m (kummerJetSeries r B E P ![0, 0]) = 0 := by
    intro m hmO0
    rw [← k2Quad6_zero_eq]
    refine hjet_eq_zero_of_int_sum (E 0) m ?_
    have hsub0 : ∀ s : Fin 6, (fun j => E s j - E 0 j) = E s := by
      intro s; funext j; fin_cases j <;> simp [E, k2Quad6Exponents]
    have hmb1 :
        ∀ s : Fin 6,
          (multiBinom (E s) (E 0) : ℤ) *
            (∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all s v * (φ_int (fun j => E s j - E 0 j) (m - (v : ℕ)) : ℤ)
              else 0) =
          ∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then q_all s v * (φ_int (E s) (m - (v : ℕ)) : ℤ) else 0 := by
      intro s
      rw [k2_multiBinom_zero_right s, hsub0 s]
      simp
    simp only [hmb1]
    rw [sum_fin6_tiers]
    have h0 :
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 0 v * (φ_int (E 0) (m - (v : ℕ)) : ℤ) else 0) =
        if hmD : m < D + 1 then -L0 m x else 0 := by
      rw [hsum_mul_φ_zero (fun j => by fin_cases j <;> rfl)]
      split_ifs with hmD
      · simp [q_all, k2QAllMap_zero, q0]
      · rfl
    have h12 :
        (∑ i0 : Fin 2,
          ∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then
              q_all (k2Tier1Idx i0) v * (φ_int (E (k2Tier1Idx i0)) (m - (v : ℕ)) : ℤ)
            else 0) +
        (∑ s2 : Fin 3,
          ∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then
              q_all (k2Tier2Idx s2) v * (φ_int (E (k2Tier2Idx s2)) (m - (v : ℕ)) : ℤ)
            else 0) = L0 m x := by
      simp only [L0, LinearMap.add_apply, LinearMap.sum_apply]
      congr 1
      · refine Finset.sum_congr rfl fun i0 _ => Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvm
        · simp only [q_all, k2QAllMap_tier1, LinearMap.smul_apply, smul_eq_mul, mul_comm]
        · simp
      · refine Finset.sum_congr rfl fun s2 _ => Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvm
        · simp only [q_all, k2QAllMap_tier2, LinearMap.smul_apply, smul_eq_mul, mul_comm]
        · simp
    have reassoc :
        ∀ a b c : ℤ, a + b + c = a + (b + c) := by intros; ring
    rw [reassoc, h0, h12]
    split_ifs with hmD
    · ring
    · rw [zero_add]
      exact hx_L0_zero m (Finset.mem_Ico.mpr ⟨by omega, hmO0⟩)
  exact ⟨P, hP_deg, hP_quad_ne, hP_coeff_bound, hvanish_tier1, hvanish_tier0⟩

end PadeLean
