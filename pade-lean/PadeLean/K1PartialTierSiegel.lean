import PadeLean.KummerTaylor
import PadeLean.KummerNagata
import PadeLean.CubicJetSiegel

namespace PadeLean

open Finset Polynomial

/-!
# Four-Stage Partial-Tier Elimination Weighted-Box Siegel Construction (`k = 1, L = 6`, `r ≥ 7`)

Statement-first skeleton and combinatorial foundation for the single-shift (`k = 1, L = 6, q = 7`)
Partial-Tier Elimination Kummer Jet-Padé initial construction (`pade-lean/K1_N23_MATH.md` §1):
- Monomials `k1Deg6Exponents : Fin 7 → (Fin 1 → ℕ)` (`s ↦ (fun _ => s.val)`, `s ∈ {0..6}`);
- Vanishing orders `O₀ = 2 * D`, `O₁ = (29 * D) / 20`, `O₂ = (17 * D) / 20`, `O₃ = (3 * D) / 10`;
- Free domain `K1Dom D` with `V = 5 * D + 3 - O₃ - O₂` unknowns and exact `α = 0` (`e_W = 0`)
  weighted-box cardinality dominance `S_img ≤ S_box` for all `D ≥ 1`;
- `r^{2 D}` single-stage lag conservation across all 4 elimination stages, producing 7 integer
  polynomials `P : Fin 7 → Polynomial ℤ` bounded by `B₀ = 4096^M * (8 * r^4)^D` for `D ≥ 18`.
-/

/-- Univariate degree-`≤ 6` Kummer exponent tuple `E_s = (s)` (`s ∈ {0, 1, 2, 3, 4, 5, 6}`). -/
def k1Deg6Exponents (s : Fin 7) : Fin 1 → ℕ :=
  fun _ => s.val

@[simp]
theorem k1Deg6Exponents_apply (s : Fin 7) (i : Fin 1) :
    k1Deg6Exponents s i = s.val :=
  rfl

theorem k1Deg6Exponents_zero_eq :
    k1Deg6Exponents 0 = ![0] := by
  funext i
  fin_cases i
  rfl

theorem k1Deg6Exponents_injective : Function.Injective k1Deg6Exponents := by
  intro s₁ s₂ h
  exact Fin.ext (congr_fun h 0)

theorem k1Deg6Exponents_sum_eq (s : Fin 7) :
    ∑ i : Fin 1, k1Deg6Exponents s i = s.val := by
  simp [k1Deg6Exponents]

theorem k1Deg6Exponents_sum_le_six (s : Fin 7) :
    ∑ i : Fin 1, k1Deg6Exponents s i ≤ 6 := by
  rw [k1Deg6Exponents_sum_eq]
  omega

theorem k1Deg6Exponents_lt_of_seven_le {r : ℕ} (hr : 7 ≤ r) (s : Fin 7) (i : Fin 1) :
    k1Deg6Exponents s i < r := by
  dsimp [k1Deg6Exponents]
  omega

theorem multiBinom_k1Deg6Exponents (s t : Fin 7) :
    multiBinom (k1Deg6Exponents s) (k1Deg6Exponents t) = Nat.choose s.val t.val := by
  unfold multiBinom
  simp [k1Deg6Exponents]

/-- Combinatorial stage-sum identities (`K1_N23_MATH.md` §1.3):
`binom(4,3) + binom(5,3) + binom(6,3) = 34`,
`binom(4,2) + binom(5,2) + binom(6,2) = 31`,
`binom(4,1) + binom(5,1) + binom(6,1) = 15`. -/
theorem k1_stage_binom_sums :
    Nat.choose 4 3 + Nat.choose 5 3 + Nat.choose 6 3 = 34 ∧
    Nat.choose 4 2 + Nat.choose 5 2 + Nat.choose 6 2 = 31 ∧
    Nat.choose 4 1 + Nat.choose 5 1 + Nat.choose 6 1 = 15 := by
  decide

/-- Vanishing-order ordering for all `D ≥ 1`: `O₃ < D`, `O₂ < D`, `D ≤ O₁`, `D ≤ O₀`. -/
theorem k1_vanishing_order_bounds {D : ℕ} (hD : 1 ≤ D) :
    (3 * D) / 10 < D ∧ (17 * D) / 20 < D ∧ D ≤ (29 * D) / 20 ∧ D ≤ 2 * D := by
  omega

/-- Codimension dominance for all `D ≥ 1`: with `V = 5 * D + 3 - O₃ - O₂` and
`K = (O₁ - D) + (O₀ - D)`, both `K ≤ V - K` and `24 * D + 30 ≤ 10 * (V - K)` hold. -/
theorem k1_codimension_bounds {D : ℕ} (hD : 1 ≤ D) :
    let O₃ : ℕ := (3 * D) / 10
    let O₂ : ℕ := (17 * D) / 20
    let O₁ : ℕ := (29 * D) / 20
    let O₀ : ℕ := 2 * D
    let V : ℕ := 3 * (D + 1) + (D - O₃) + (D - O₂)
    let K : ℕ := (O₁ - D) + (O₀ - D)
    V = 5 * D + 3 - O₃ - O₂ ∧ K ≤ V - K ∧ 24 * D + 30 ≤ 10 * (V - K) := by
  dsimp only
  omega

/-- Domain of free unknowns `K1Dom D` in the 4-stage partial-tier elimination:
- `Sum.inl (t, m)`: full free tiers `s = 4 + t` (`t ∈ Fin 3`, `0 ≤ m ≤ D`);
- `Sum.inr (Sum.inl m)`: partial tier `s = 3` (`O₃ + 1 ≤ m ≤ D`);
- `Sum.inr (Sum.inr m)`: partial tier `s = 2` (`O₂ + 1 ≤ m ≤ D`). -/
abbrev K1Dom (D : ℕ) : Type :=
  (Fin 3 × Fin (D + 1)) ⊕
    ↥(Finset.Ico ((3 * D) / 10 + 1) (D + 1)) ⊕
    ↥(Finset.Ico ((17 * D) / 20 + 1) (D + 1))

/-- Polynomial degree `m ∈ {0, ..., D}` associated to a free unknown `idx : K1Dom D`. -/
def k1DomDeg (D : ℕ) : K1Dom D → ℕ
  | Sum.inl (_, m) => (m : ℕ)
  | Sum.inr (Sum.inl m) => (m : ℕ)
  | Sum.inr (Sum.inr m) => (m : ℕ)

/-- Explicit polynomial-factor absorption `940800 * (D + 1)^8 ≤ 8^D` for all `D ≥ 18`
(`K1_N23_MATH.md` §1.5). -/
theorem k1_poly_factor_le_eight_pow {D : ℕ} (hD : 18 ≤ D) :
    940800 * (D + 1) ^ 8 ≤ 8 ^ D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  induction k with
  | zero => decide
  | succ n ih =>
      set d : ℕ := 18 + n
      have h45 : 4 * (d + 2) ≤ 5 * (d + 1) := by dsimp [d]; omega
      have hpow : (4 * (d + 2)) ^ 8 ≤ (5 * (d + 1)) ^ 8 := Nat.pow_le_pow_left h45 8
      have h58 : 5 ^ 8 ≤ 8 * 4 ^ 8 := by decide
      have hstep : (d + 2) ^ 8 * 4 ^ 8 ≤ 8 * 4 ^ 8 * (d + 1) ^ 8 := by
        calc (d + 2) ^ 8 * 4 ^ 8
            = (4 * (d + 2)) ^ 8 := by rw [mul_pow]; ring
          _ ≤ (5 * (d + 1)) ^ 8 := hpow
          _ = 5 ^ 8 * (d + 1) ^ 8 := by rw [mul_pow]
          _ ≤ (8 * 4 ^ 8) * (d + 1) ^ 8 := Nat.mul_le_mul_right _ h58
      have hstep_div : (d + 2) ^ 8 ≤ 8 * (d + 1) ^ 8 := by
        have hmul : (d + 2) ^ 8 * 4 ^ 8 ≤ (8 * (d + 1) ^ 8) * 4 ^ 8 := by
          calc (d + 2) ^ 8 * 4 ^ 8 ≤ (8 * 4 ^ 8) * (d + 1) ^ 8 := hstep
            _ = (8 * (d + 1) ^ 8) * 4 ^ 8 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by decide : 0 < 4 ^ 8)
      have hd_eq : 18 + (n + 1) = d + 1 := by dsimp [d]; omega
      have ih_d : 940800 * (d + 1) ^ 8 ≤ 8 ^ d := ih (by omega)
      rw [hd_eq]
      calc 940800 * (d + 1 + 1) ^ 8
          = 940800 * (d + 2) ^ 8 := rfl
        _ ≤ 940800 * (8 * (d + 1) ^ 8) := Nat.mul_le_mul_left 940800 hstep_div
        _ = 8 * (940800 * (d + 1) ^ 8) := by ring
        _ ≤ 8 * 8 ^ d := Nat.mul_le_mul_left 8 ih_d
        _ = 8 ^ (d + 1) := (pow_succ' 8 d).symm

/-! ### Private Combinatorial, Linear-Algebraic, and Power-Series Helpers -/

private lemma k1_two_mul_sum_Ico_succ {a b : ℕ} (hab : a ≤ b) :
    a * (a + 1) + 2 * (∑ v ∈ Finset.Ico (a + 1) (b + 1), v) = b * (b + 1) := by
  have hsplit := Finset.sum_range_add_sum_Ico (fun v => v) (by omega : a + 1 ≤ b + 1)
  have ha2 := Finset.sum_range_id_mul_two (a + 1)
  have hb2 := Finset.sum_range_id_mul_two (b + 1)
  simp only [add_tsub_cancel_right] at ha2 hb2
  have hmul :
      (∑ v ∈ Finset.range (a + 1), v) * 2 +
          2 * (∑ v ∈ Finset.Ico (a + 1) (b + 1), v) =
        (∑ v ∈ Finset.range (b + 1), v) * 2 := by
    linarith only [hsplit]
  rw [ha2, hb2] at hmul
  linarith only [hmul]

private lemma k1_prod_Ico_const_pow_bound {D O A R W : ℕ} (hDO : D ≤ O)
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

/-- **Exact `α = 0` (`e_W = 0`) Weighted-Box Cardinality Dominance for `k = 1` Partial-Tier
Elimination (`K1_N23_MATH.md` §1.4)**:
For all `r ≥ 7`, `M ≥ 1`, and `D ≥ 1`, with `O₀ = 2 * D`, `O₁ = (29 * D) / 20`,
`O₂ = (17 * D) / 20`, `O₃ = (3 * D) / 10`, and
`X₀ = 1680 * (D + 1)^4 * 2^{6 M} * r^{2 D}` (zero `(2 M)^{e_W}` factor!),
the weighted domain box over `K1Dom D` strictly dominates the signed Stage 3 & Stage 4 image box. -/
theorem k1_partial_tier_weighted_box_card_lt {r M D : ℕ}
    (hr : 7 ≤ r) (hM : 1 ≤ M) (hD : 1 ≤ D) :
    let O₀ : ℕ := 2 * D
    let O₁ : ℕ := (29 * D) / 20
    let X₀ : ℕ := 1680 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * D)
    let C_img : ℕ → ℕ := fun v =>
      560 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
    (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1)) *
        (∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1)) <
      ∏ idx : K1Dom D, (X₀ * (2 * M) ^ (k1DomDeg D idx) + 1) := by
  intro O₀ O₁ X₀ C_img
  let O₂ : ℕ := (17 * D) / 20
  let O₃ : ℕ := (3 * D) / 10
  let A_coef : ℕ := 1680 * (D + 1) ^ 4 * 2 ^ (6 * M)
  let W : ℕ := 2 * M
  let R : ℕ := r ^ 2
  let K₁ : ℕ := O₁ - D
  let K₀ : ℕ := O₀ - D
  let K : ℕ := K₁ + K₀
  let V : ℕ := 3 * (D + 1) + (D - O₃) + (D - O₂)
  let VK : ℕ := V - K
  let S₁ : ℕ := ∑ v ∈ Finset.Ico (D + 1) (O₁ + 1), v
  let S₀ : ℕ := ∑ v ∈ Finset.Ico (D + 1) (O₀ + 1), v
  let S_img : ℕ := S₁ + S₀
  let S_full : ℕ := ∑ m : Fin (D + 1), (m : ℕ)
  let S₃_dom : ℕ := ∑ m ∈ Finset.Ico (O₃ + 1) (D + 1), m
  let S₂_dom : ℕ := ∑ m ∈ Finset.Ico (O₂ + 1) (D + 1), m
  let S_box : ℕ := 3 * S_full + S₃_dom + S₂_dom
  have hO₃_lt : O₃ < D := by dsimp [O₃]; omega
  have hO₂_lt : O₂ < D := by dsimp [O₂]; omega
  have hDO₁ : D ≤ O₁ := by dsimp [O₁]; omega
  have hDO₀ : D ≤ O₀ := by dsimp [O₀]; omega
  have hW_pos : 1 ≤ W := by dsimp [W]; omega
  have hA_pos : 1 ≤ A_coef := by
    dsimp [A_coef]
    exact Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.one_le_pow 4 (D + 1) (by omega)))
      (Nat.one_le_pow (6 * M) 2 (by decide))
  have hX₀_eq : X₀ = A_coef * r ^ (2 * D) := rfl
  have hX₀_pos : 1 ≤ X₀ := by
    rw [hX₀_eq]
    exact Nat.mul_pos hA_pos (Nat.one_le_pow (2 * D) r (by omega))
  have hfactor : ∀ v : ℕ, 2 * C_img v + 1 ≤ (A_coef * X₀) * R ^ v * W ^ v := by
    intro v
    have hC_pos : 1 ≤ C_img v := by
      dsimp [C_img]
      exact Nat.mul_pos
        (Nat.mul_pos
          (Nat.mul_pos
            (Nat.mul_pos
              (Nat.mul_pos (by decide) (Nat.one_le_pow 4 (D + 1) (by omega)))
              (Nat.one_le_pow (6 * M) 2 (by decide)))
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
      (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1)) *
          (∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1)) ≤
        X₀ ^ K * A_coef ^ K * r ^ (2 * S_img) * W ^ S_img := by
    have h1 :
        ∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1) ≤
          (A_coef * X₀) ^ K₁ * R ^ S₁ * W ^ S₁ :=
      k1_prod_Ico_const_pow_bound hDO₁ (fun v _ => hfactor v)
    have h0 :
        ∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1) ≤
          (A_coef * X₀) ^ K₀ * R ^ S₀ * W ^ S₀ :=
      k1_prod_Ico_const_pow_bound hDO₀ (fun v _ => hfactor v)
    calc (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1)) *
            (∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1))
        ≤ ((A_coef * X₀) ^ K₁ * R ^ S₁ * W ^ S₁) *
            ((A_coef * X₀) ^ K₀ * R ^ S₀ * W ^ S₀) := Nat.mul_le_mul h1 h0
      _ = ((A_coef * X₀) ^ K₁ * (A_coef * X₀) ^ K₀) *
            (R ^ S₁ * R ^ S₀) * (W ^ S₁ * W ^ S₀) := by ring
      _ = (A_coef * X₀) ^ K * R ^ S_img * W ^ S_img := by
          rw [← pow_add, ← pow_add, ← pow_add]
      _ = X₀ ^ K * A_coef ^ K * r ^ (2 * S_img) * W ^ S_img := by
          dsimp [R]
          rw [mul_pow, ← pow_mul]
          ring
  -- Step 2: Lower-bound RHS strictly over `K1Dom D`
  have hrhs :
      X₀ ^ V * W ^ S_box <
        ∏ idx : K1Dom D, (X₀ * W ^ (k1DomDeg D idx) + 1) := by
    have hne : (Finset.univ : Finset (K1Dom D)).Nonempty :=
      ⟨Sum.inl (0, ⟨0, Nat.succ_pos D⟩), Finset.mem_univ _⟩
    have hlt :
        ∏ idx : K1Dom D, (X₀ * W ^ (k1DomDeg D idx)) <
          ∏ idx : K1Dom D, (X₀ * W ^ (k1DomDeg D idx) + 1) :=
      prod_lt_prod_succ Finset.univ hne (fun idx : K1Dom D => X₀ * W ^ (k1DomDeg D idx))
        (fun idx _ => Nat.mul_pos hX₀_pos (Nat.one_le_pow _ W hW_pos))
    have hcard_eq : Fintype.card (K1Dom D) = V := by
      rw [Fintype.card_sum, Fintype.card_sum, Fintype.card_prod, Fintype.card_fin,
        Fintype.card_fin, Fintype.card_coe, Fintype.card_coe, Nat.card_Ico, Nat.card_Ico]
      change 3 * (D + 1) + ((D + 1 - (O₃ + 1)) + (D + 1 - (O₂ + 1))) =
        3 * (D + 1) + (D - O₃) + (D - O₂)
      omega
    have hsum_eq : (∑ idx : K1Dom D, k1DomDeg D idx) = S_box := by
      rw [Fintype.sum_sum_type, Fintype.sum_sum_type, Fintype.sum_prod_type]
      dsimp only [k1DomDeg]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_coe_sort (Finset.Ico ((3 * D) / 10 + 1) (D + 1)) (fun m => m),
        Finset.sum_coe_sort (Finset.Ico ((17 * D) / 20 + 1) (D + 1)) (fun m => m)]
      change 3 * S_full + (S₃_dom + S₂_dom) = 3 * S_full + S₃_dom + S₂_dom
      omega
    have hprod_eq :
        ∏ idx : K1Dom D, (X₀ * W ^ (k1DomDeg D idx)) = X₀ ^ V * W ^ S_box := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_eq,
        Finset.prod_pow_eq_pow_sum, hsum_eq]
    rwa [← hprod_eq]
  -- Step 3: Pure-`ℕ` exponent dominance (`K ≤ V - K`, `2 * S_img ≤ 2 * D * (V - K)`, `S_img ≤ S_box`)
  have hKV : K ≤ V := by dsimp [K, K₁, K₀, O₁, O₀, V, O₃, O₂]; omega
  have hK_le_VK : K ≤ VK := by dsimp [VK, K, K₁, K₀, O₁, O₀, V, O₃, O₂]; omega
  have hVK_lo : 24 * D + 30 ≤ 10 * VK := by dsimp [VK, K, K₁, K₀, O₁, O₀, V, O₃, O₂]; omega
  have hS1_eq : D * (D + 1) + 2 * S₁ = O₁ * (O₁ + 1) := k1_two_mul_sum_Ico_succ hDO₁
  have hS0_eq : D * (D + 1) + 2 * S₀ = O₀ * (O₀ + 1) := k1_two_mul_sum_Ico_succ hDO₀
  have hS3_eq : O₃ * (O₃ + 1) + 2 * S₃_dom = D * (D + 1) :=
    k1_two_mul_sum_Ico_succ (Nat.le_of_lt hO₃_lt)
  have hS2_eq : O₂ * (O₂ + 1) + 2 * S₂_dom = D * (D + 1) :=
    k1_two_mul_sum_Ico_succ (Nat.le_of_lt hO₂_lt)
  have hSfull_eq : 2 * S_full = D * (D + 1) := by
    dsimp [S_full]
    rw [Fin.sum_univ_eq_sum_range (fun m => m) (D + 1)]
    have h2 := Finset.sum_range_id_mul_two (D + 1)
    simp only [add_tsub_cancel_right] at h2
    linarith only [h2]
  have hO0_def : O₀ = 2 * D := rfl
  have hO1_hi : 20 * O₁ ≤ 29 * D := by dsimp [O₁]; omega
  have hO2_hi : 20 * O₂ ≤ 17 * D := by dsimp [O₂]; omega
  have hO3_hi : 20 * O₃ ≤ 6 * D := by dsimp [O₃]; omega
  have hO1_sq : (20 * O₁) * (20 * O₁ + 20) ≤ (29 * D) * (29 * D + 20) :=
    Nat.mul_le_mul hO1_hi (by omega)
  have hO2_sq : (20 * O₂) * (20 * O₂ + 20) ≤ (17 * D) * (17 * D + 20) :=
    Nat.mul_le_mul hO2_hi (by omega)
  have hO3_sq : (20 * O₃) * (20 * O₃ + 20) ≤ (6 * D) * (6 * D + 20) :=
    Nat.mul_le_mul hO3_hi (by omega)
  have hS_img_def : S_img = S₁ + S₀ := rfl
  have hS_box_def : S_box = 3 * S_full + S₃_dom + S₂_dom := rfl
  have hS_img_ub : 400 * (2 * S_img) ≤ 1641 * D ^ 2 + 580 * D := by
    nlinarith only [hS1_eq, hS0_eq, hO0_def, hO1_sq, hS_img_def]
  have hr_exp_le : 2 * S_img ≤ 2 * D * VK := by
    have h400 : 400 * (2 * S_img) ≤ 400 * (2 * D * VK) := by
      have hmul := Nat.mul_le_mul_left (80 * D) hVK_lo
      nlinarith only [hS_img_ub, hmul]
    omega
  have hW_exp_le : S_img ≤ S_box := by
    have h800 : 800 * S_img ≤ 800 * S_box := by
      nlinarith only [hS1_eq, hS0_eq, hS3_eq, hS2_eq, hSfull_eq,
        hO0_def, hO1_sq, hO2_sq, hO3_sq, hS_img_def, hS_box_def]
    omega
  -- Step 4: Combine factor-by-factor in `ℕ`
  have hmid :
      X₀ ^ K * A_coef ^ K * r ^ (2 * S_img) * W ^ S_img ≤
        X₀ ^ V * W ^ S_box := by
    have hXV_split : X₀ ^ V = X₀ ^ K * X₀ ^ VK := by
      dsimp only [VK]
      conv_lhs => rw [(Nat.add_sub_of_le hKV).symm]
      exact pow_add X₀ K (V - K)
    have hXVK : X₀ ^ VK = A_coef ^ VK * r ^ (2 * D * VK) := by
      rw [hX₀_eq, mul_pow, ← pow_mul]
    have hXV_expand :
        X₀ ^ V * W ^ S_box =
          X₀ ^ K * A_coef ^ VK * r ^ (2 * D * VK) * W ^ S_box := by
      rw [hXV_split, hXVK]
      ring
    rw [hXV_expand]
    refine Nat.mul_le_mul (Nat.mul_le_mul (Nat.mul_le_mul_left (X₀ ^ K) ?_) ?_) ?_
    · exact Nat.pow_le_pow_right hA_pos hK_le_VK
    · exact Nat.pow_le_pow_right (by omega : 0 < r) hr_exp_le
    · exact Nat.pow_le_pow_right hW_pos hW_exp_le
  exact lt_of_le_of_lt (hlhs.trans hmid) hrhs

/-! ### Private Stage Maps & Helpers for `k1_partial_tier_init_construction` -/

private def k1TopIdx (t : Fin 3) : Fin 7 := ⟨4 + t.val, by omega⟩

private lemma k1TopIdx_val (t : Fin 3) : (k1TopIdx t).val = 4 + t.val := rfl

private lemma k1_sum_fin7_tiers {α : Type*} [AddCommMonoid α] (g : Fin 7 → α) :
    (∑ s : Fin 7, g s) =
      g 0 + g 1 + g 2 + g 3 + ∑ t : Fin 3, g (k1TopIdx t) := by
  have h0 : k1TopIdx 0 = 4 := rfl
  have h1 : k1TopIdx 1 = 5 := rfl
  have h2 : k1TopIdx 2 = 6 := rfl
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  have e1 : Fin.succ (0 : Fin 6) = (1 : Fin 7) := rfl
  have e2 : Fin.succ (Fin.succ (0 : Fin 5)) = (2 : Fin 7) := rfl
  have e3 : Fin.succ (Fin.succ (Fin.succ (0 : Fin 4))) = (3 : Fin 7) := rfl
  have e4 : Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 3)))) = (4 : Fin 7) := rfl
  have e5 : Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2))))) = (5 : Fin 7) := rfl
  have e6 :
      Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1)))))) = (6 : Fin 7) :=
    rfl
  rw [e1, e2, e3, e4, e5, e6]
  abel

private abbrev K1Vec (D : ℕ) := K1Dom D → ℤ

private def k1QTop (r D : ℕ) (t : Fin 3) (m : Fin (D + 1)) : K1Vec D →ₗ[ℤ] ℤ :=
  ((r : ℤ) ^ (2 * (m : ℕ))) • LinearMap.proj (R := ℤ) (Sum.inl (t, m))

private def k1L3 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (v : ℕ) : K1Vec D →ₗ[ℤ] ℤ :=
  ∑ t : Fin 3,
    (Nat.choose (4 + t.val) 3 : ℤ) •
      ∑ m : Fin (D + 1),
        if (m : ℕ) ≤ v then
          (φ_int (fun _ => (4 + t.val) - 3) (v - (m : ℕ)) : ℤ) • k1QTop r D t m
        else 0

private def k1Q3 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (u : Fin (D + 1)) : K1Vec D →ₗ[ℤ] ℤ :=
  if hu : (u : ℕ) < (3 * D) / 10 + 1 then
    -k1L3 r D φ_int (u : ℕ)
  else
    ((r : ℤ) ^ (2 * (u : ℕ))) •
      LinearMap.proj (R := ℤ)
        (Sum.inr (Sum.inl ⟨(u : ℕ), Finset.mem_Ico.mpr ⟨by omega, u.isLt⟩⟩))

private def k1L2 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (v : ℕ) : K1Vec D →ₗ[ℤ] ℤ :=
  ((Nat.choose 3 2 : ℤ) •
    ∑ m : Fin (D + 1),
      if (m : ℕ) ≤ v then
        (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) • k1Q3 r D φ_int m
      else 0) +
  (∑ t : Fin 3,
    (Nat.choose (4 + t.val) 2 : ℤ) •
      ∑ m : Fin (D + 1),
        if (m : ℕ) ≤ v then
          (φ_int (fun _ => (4 + t.val) - 2) (v - (m : ℕ)) : ℤ) • k1QTop r D t m
        else 0)

private def k1Q2 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (u : Fin (D + 1)) : K1Vec D →ₗ[ℤ] ℤ :=
  if hu : (u : ℕ) < (17 * D) / 20 + 1 then
    -k1L2 r D φ_int (u : ℕ)
  else
    ((r : ℤ) ^ (2 * (u : ℕ))) •
      LinearMap.proj (R := ℤ)
        (Sum.inr (Sum.inr ⟨(u : ℕ), Finset.mem_Ico.mpr ⟨by omega, u.isLt⟩⟩))

private def k1L1 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (v : ℕ) : K1Vec D →ₗ[ℤ] ℤ :=
  ((Nat.choose 2 1 : ℤ) •
    ∑ m : Fin (D + 1),
      if (m : ℕ) ≤ v then
        (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) • k1Q2 r D φ_int m
      else 0) +
  ((Nat.choose 3 1 : ℤ) •
    ∑ m : Fin (D + 1),
      if (m : ℕ) ≤ v then
        (φ_int (fun _ => 2) (v - (m : ℕ)) : ℤ) • k1Q3 r D φ_int m
      else 0) +
  (∑ t : Fin 3,
    (Nat.choose (4 + t.val) 1 : ℤ) •
      ∑ m : Fin (D + 1),
        if (m : ℕ) ≤ v then
          (φ_int (fun _ => (4 + t.val) - 1) (v - (m : ℕ)) : ℤ) • k1QTop r D t m
        else 0)

private def k1Q1 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (u : Fin (D + 1)) : K1Vec D →ₗ[ℤ] ℤ :=
  -k1L1 r D φ_int (u : ℕ)

private def k1L0 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (v : ℕ) : K1Vec D →ₗ[ℤ] ℤ :=
  (∑ m : Fin (D + 1),
    if (m : ℕ) ≤ v then
      (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) • k1Q1 r D φ_int m
    else 0) +
  (∑ m : Fin (D + 1),
    if (m : ℕ) ≤ v then
      (φ_int (fun _ => 2) (v - (m : ℕ)) : ℤ) • k1Q2 r D φ_int m
    else 0) +
  (∑ m : Fin (D + 1),
    if (m : ℕ) ≤ v then
      (φ_int (fun _ => 3) (v - (m : ℕ)) : ℤ) • k1Q3 r D φ_int m
    else 0) +
  (∑ t : Fin 3,
    ∑ m : Fin (D + 1),
      if (m : ℕ) ≤ v then
        (φ_int (fun _ => 4 + t.val) (v - (m : ℕ)) : ℤ) • k1QTop r D t m
      else 0)

private def k1Q0 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (u : Fin (D + 1)) : K1Vec D →ₗ[ℤ] ℤ :=
  -k1L0 r D φ_int (u : ℕ)

private def k1QAllMap {D : ℕ}
    (q0 q1 q2 q3 : Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (s : Fin 7) (v : Fin (D + 1)) : K1Vec D →ₗ[ℤ] ℤ :=
  if _ : s.val = 0 then q0 v
  else if _ : s.val = 1 then q1 v
  else if _ : s.val = 2 then q2 v
  else if _ : s.val = 3 then q3 v
  else q_top ⟨s.val - 4, by omega⟩ v

private lemma k1QAllMap_zero {D : ℕ}
    (q0 q1 q2 q3 : Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (v : Fin (D + 1)) :
    k1QAllMap q0 q1 q2 q3 q_top 0 v = q0 v := by
  simp [k1QAllMap]

private lemma k1QAllMap_one {D : ℕ}
    (q0 q1 q2 q3 : Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (v : Fin (D + 1)) :
    k1QAllMap q0 q1 q2 q3 q_top 1 v = q1 v := by
  simp [k1QAllMap]

private lemma k1QAllMap_two {D : ℕ}
    (q0 q1 q2 q3 : Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (v : Fin (D + 1)) :
    k1QAllMap q0 q1 q2 q3 q_top 2 v = q2 v := by
  simp [k1QAllMap]

private lemma k1QAllMap_three {D : ℕ}
    (q0 q1 q2 q3 : Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (v : Fin (D + 1)) :
    k1QAllMap q0 q1 q2 q3 q_top 3 v = q3 v := by
  simp [k1QAllMap]

private lemma k1QAllMap_top {D : ℕ}
    (q0 q1 q2 q3 : Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1Vec D →ₗ[ℤ] ℤ)
    (t : Fin 3) (v : Fin (D + 1)) :
    k1QAllMap q0 q1 q2 q3 q_top (k1TopIdx t) v = q_top t v := by
  have h0 : ¬ (k1TopIdx t).val = 0 := by dsimp [k1TopIdx]; omega
  have h1 : ¬ (k1TopIdx t).val = 1 := by dsimp [k1TopIdx]; omega
  have h2 : ¬ (k1TopIdx t).val = 2 := by dsimp [k1TopIdx]; omega
  have h3 : ¬ (k1TopIdx t).val = 3 := by dsimp [k1TopIdx]; omega
  simp only [k1QAllMap, h0, h1, h2, h3, ↓reduceDIte]
  congr 1
  ext
  dsimp [k1TopIdx]
  omega

private lemma k1_linearMap_apply_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℤ) →ₗ[ℤ] ℤ) (x : ι → ℤ) :
    L x = ∑ i : ι, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma k1_linearMap_natAbs_sum_le_of_box_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    rw [k1_linearMap_apply_eq_sum_single L x_star]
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

private lemma k1_coeff_poly_fin_sum_mul_ps (D : ℕ) (g_fn : Fin (D + 1) → ℤ)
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

/-- **4-Stage Partial-Tier Elimination Initial Kummer Jet-Padé Construction (`k = 1, L = 6`,
`K1_N23_MATH.md` §1.3–§1.5)**:
For any `r ≥ 7`, `M ≥ 1`, `D ≥ 18`, and single shift `B : Fin 1 → ℕ` (`∀ i, B i ≤ M`),
there exist 7 integer polynomials `P : Fin 7 → Polynomial ℤ` of degree `≤ D` such that:
- (a) at least one polynomial in tiers `s ∈ {2, 3, 4, 5, 6}` is nonzero (`∃ s, 2 ≤ s.val ∧ P s ≠ 0`),
- (b) every coefficient satisfies `|[z^v] P_s| ≤ B₀ * (2 M)^v` with
  `B₀ = 4096^M * (8 * r^4)^D` (exact `α = 0`, zero `M^α` factor),
- (c) `ord_0 R_3 ≥ ⌊3 D / 10⌋ + 1`, `ord_0 R_2 ≥ ⌊17 D / 20⌋ + 1`,
  `ord_0 R_1 ≥ ⌊29 D / 20⌋ + 1`, and `ord_0 R_0 ≥ 2 D + 1`. -/
theorem k1_partial_tier_init_construction {r M D : ℕ}
    (hr : 7 ≤ r) (hM : 1 ≤ M) (hD : 18 ≤ D)
    (B : Fin 1 → ℕ) (hBM : ∀ i : Fin 1, B i ≤ M) :
    let O₃ : ℕ := (3 * D) / 10
    let O₂ : ℕ := (17 * D) / 20
    let O₁ : ℕ := (29 * D) / 20
    let O₀ : ℕ := 2 * D
    let B₀ : ℝ := (4096 : ℝ) ^ M * (8 * (r : ℝ) ^ 4) ^ D
    ∃ P : Fin 7 → Polynomial ℤ,
      (∀ s : Fin 7, (P s).natDegree ≤ D) ∧
      (∃ s : Fin 7, 2 ≤ s.val ∧ P s ≠ 0) ∧
      (∀ (s : Fin 7), ∀ v ≤ D,
        |(((P s).coeff v : ℤ) : ℝ)| ≤ B₀ * (2 * (M : ℝ)) ^ v) ∧
      (∀ m < O₃ + 1,
        PowerSeries.coeff m (kummerJetSeries r B k1Deg6Exponents P (k1Deg6Exponents 3)) = 0) ∧
      (∀ m < O₂ + 1,
        PowerSeries.coeff m (kummerJetSeries r B k1Deg6Exponents P (k1Deg6Exponents 2)) = 0) ∧
      (∀ m < O₁ + 1,
        PowerSeries.coeff m (kummerJetSeries r B k1Deg6Exponents P (k1Deg6Exponents 1)) = 0) ∧
      (∀ m < O₀ + 1,
        PowerSeries.coeff m (kummerJetSeries r B k1Deg6Exponents P (k1Deg6Exponents 0)) = 0) := by
  classical
  intro O₃ O₂ O₁ O₀ B₀
  have hr1 : 1 ≤ r := by omega
  have hD1 : 1 ≤ D := by omega
  have hO₃_lt : O₃ < D := by dsimp [O₃]; omega
  have hO₂_lt : O₂ < D := by dsimp [O₂]; omega
  let X₀ : ℕ := 1680 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * D)
  let C_img : ℕ → ℕ := fun v =>
    560 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
  -- Step 1: Extract nonnegative integer scaled Taylor coefficients `φ_int e ℓ = r^{2ℓ} [z^ℓ] Φ_e(z)`
  have hφ_exists :
      ∀ (e : Fin 1 → ℕ) (ℓ : ℕ),
        ∃ z : ℕ, ((r ^ (2 * ℓ) : ℕ) : ℚ) * PowerSeries.coeff ℓ (kummerSeries r B e) = (z : ℚ) :=
    fun e ℓ => (kummer_taylor_coeff_int_and_bound hr1 B hBM e (le_refl _) ℓ).1
  choose φ_int hφ_int_eq using hφ_exists
  have hφ_int_le :
      ∀ {d_exp L : ℕ}, d_exp ≤ L → ∀ ℓ : ℕ,
        φ_int (fun _ => d_exp) ℓ ≤ r ^ (2 * ℓ) * 2 ^ (L * M) * (2 * M) ^ ℓ := by
    intro d_exp L hdL ℓ
    have heL : ∑ _j : Fin 1, d_exp ≤ L := by simpa using hdL
    have hub := (kummer_taylor_coeff_int_and_bound hr1 B hBM (fun _ => d_exp) heL ℓ).2.2
    have hmulQ :
        (φ_int (fun _ => d_exp) ℓ : ℚ) ≤ ((r ^ (2 * ℓ) * 2 ^ (L * M) * (2 * M) ^ ℓ : ℕ) : ℚ) := by
      rw [← hφ_int_eq (fun _ => d_exp) ℓ]
      calc ((r ^ (2 * ℓ) : ℕ) : ℚ) * PowerSeries.coeff ℓ (kummerSeries r B (fun _ => d_exp))
          ≤ ((r ^ (2 * ℓ) : ℕ) : ℚ) * ((2 : ℚ) ^ (L * M) * (2 * (M : ℚ)) ^ ℓ) :=
            mul_le_mul_of_nonneg_left hub (by positivity)
        _ = ((r ^ (2 * ℓ) * 2 ^ (L * M) * (2 * M) ^ ℓ : ℕ) : ℚ) := by
            push_cast; ring
    exact_mod_cast hmulQ
  have hφ_int_zero :
      ∀ ℓ : ℕ, φ_int (fun _ => 0) ℓ = if ℓ = 0 then 1 else 0 := by
    intro ℓ
    have hkummer1 : kummerSeries r B (fun _ => 0) = 1 := by
      unfold kummerSeries
      refine Finset.prod_eq_one fun _ _ => ?_
      rw [pow_zero]
    have hQ : (φ_int (fun _ => 0) ℓ : ℚ) = (((if ℓ = 0 then 1 else 0 : ℕ) : ℚ)) := by
      rw [← hφ_int_eq (fun _ => 0) ℓ, hkummer1, PowerSeries.coeff_one]
      split_ifs with hℓ
      · subst hℓ; simp
      · simp
    exact_mod_cast hQ
  have hsum_mul_φ_zero :
      ∀ (f : Fin (D + 1) → ℤ) (m : ℕ),
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then f v * (φ_int (fun _ => 0) (m - (v : ℕ)) : ℤ) else 0) =
        if hm : m < D + 1 then f ⟨m, hm⟩ else 0 := by
    intro f m
    by_cases hm : m < D + 1
    · simp only [hm, ↓reduceDIte]
      rw [Finset.sum_eq_single ⟨m, hm⟩]
      · simp [hφ_int_zero 0]
      · intro v _ hv
        split_ifs with hvm
        · have hv_ne : (v : ℕ) ≠ m := fun hval => hv (Fin.ext hval)
          have hne : m - (v : ℕ) ≠ 0 := by omega
          simp [hφ_int_zero (m - (v : ℕ)), hne]
        · rfl
      · intro hmem
        exact absurd (Finset.mem_univ _) hmem
    · simp only [hm, ↓reduceDIte]
      refine Finset.sum_eq_zero fun v _ => ?_
      split_ifs with hvm
      · have hne : m - (v : ℕ) ≠ 0 := by
          have hvlt := v.isLt
          omega
        simp [hφ_int_zero (m - (v : ℕ)), hne]
      · rfl
  -- Step 2: Reference the 4-stage Partial-Tier Elimination `ℤ`-linear maps on `K1Vec D`
  let E := k1Deg6Exponents
  let b_dom : K1Dom D → ℕ := fun idx => X₀ * (2 * M) ^ (k1DomDeg D idx)
  -- Step 3: Stage-by-stage triangle inequality bounds on `|x idx| ≤ X₀ * (2M)^{k1DomDeg D idx}`
  have hq_top_bound :
      ∀ (x : K1Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ (t : Fin 3) (m : Fin (D + 1)),
          |k1QTop r D t m x| ≤ ((1 * r ^ (2 * (m : ℕ)) * (2 * M) ^ (m : ℕ) * X₀ : ℕ) : ℤ) := by
    intro x hx t m
    unfold k1QTop
    rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (r : ℤ) ^ (2 * (m : ℕ)))]
    calc (r : ℤ) ^ (2 * (m : ℕ)) * |x (Sum.inl (t, m))|
        ≤ (r : ℤ) ^ (2 * (m : ℕ)) * (b_dom (Sum.inl (t, m)) : ℤ) :=
          mul_le_mul_of_nonneg_left (hx (Sum.inl (t, m))) (by positivity)
      _ = ((1 * r ^ (2 * (m : ℕ)) * (2 * M) ^ (m : ℕ) * X₀ : ℕ) : ℤ) := by
          dsimp [b_dom, k1DomDeg]; ring
  have hconv_step :
      ∀ {K_coef d_exp L_deg v : ℕ} {q_fn : Fin (D + 1) → ℤ},
        d_exp ≤ L_deg →
        (∀ u : Fin (D + 1),
          |q_fn u| ≤ ((K_coef * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ)) →
        |∑ u : Fin (D + 1),
          if (u : ℕ) ≤ v then
            (φ_int (fun _ => d_exp) (v - (u : ℕ)) : ℤ) * q_fn u
          else 0| ≤
          (((D + 1) * K_coef * 2 ^ (L_deg * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
    intro K_coef d_exp L_deg v q_fn hdL hq_fn
    calc |∑ u : Fin (D + 1),
            if (u : ℕ) ≤ v then (φ_int (fun _ => d_exp) (v - (u : ℕ)) : ℤ) * q_fn u else 0|
        ≤ ∑ u : Fin (D + 1),
            |if (u : ℕ) ≤ v then (φ_int (fun _ => d_exp) (v - (u : ℕ)) : ℤ) * q_fn u else 0| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _u : Fin (D + 1),
            ((K_coef * 2 ^ (L_deg * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun u _ => ?_
          split_ifs with huv
          · rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            have hφZ :
                (φ_int (fun _ => d_exp) (v - (u : ℕ)) : ℤ) ≤
                  ((r ^ (2 * (v - (u : ℕ))) * 2 ^ (L_deg * M) *
                    (2 * M) ^ (v - (u : ℕ)) : ℕ) : ℤ) := by
              exact_mod_cast hφ_int_le hdL (v - (u : ℕ))
            calc (φ_int (fun _ => d_exp) (v - (u : ℕ)) : ℤ) * |q_fn u|
                ≤ ((r ^ (2 * (v - (u : ℕ))) * 2 ^ (L_deg * M) *
                      (2 * M) ^ (v - (u : ℕ)) : ℕ) : ℤ) *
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
  have hL3_bound :
      ∀ (x : K1Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ v : ℕ,
          |k1L3 r D φ_int v x| ≤
            ((34 * (D + 1) * 2 ^ (3 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
    intro x hx v
    have happly :
        k1L3 r D φ_int v x =
          ∑ t : Fin 3,
            (Nat.choose (4 + t.val) 3 : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => (4 + t.val) - 3) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                else 0 := by
      unfold k1L3
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    rw [happly]
    calc |∑ t : Fin 3,
            (Nat.choose (4 + t.val) 3 : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => (4 + t.val) - 3) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                else 0|
        ≤ ∑ t : Fin 3,
            |(Nat.choose (4 + t.val) 3 : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => (4 + t.val) - 3) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin 3,
            (Nat.choose (4 + t.val) 3 : ℤ) *
              (((D + 1) * 1 * 2 ^ (3 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact hconv_step (by omega : (4 + t.val) - 3 ≤ 3) (hq_top_bound x hx t)
      _ = ((34 * (D + 1) * 2 ^ (3 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
          rw [← Finset.sum_mul]
          have hsum34 : (∑ t : Fin 3, (Nat.choose (4 + t.val) 3 : ℤ)) = 34 := by decide
          rw [hsum34]
          push_cast; ring
  have hq3_bound :
      ∀ (x : K1Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ u : Fin (D + 1),
          |k1Q3 r D φ_int u x| ≤
            ((34 * (D + 1) * 2 ^ (3 * M) * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
    intro x hx u
    unfold k1Q3
    split_ifs with hu
    · rw [LinearMap.neg_apply, abs_neg]
      exact hL3_bound x hx (u : ℕ)
    · rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (r : ℤ) ^ (2 * (u : ℕ)))]
      let idx_u : K1Dom D :=
        Sum.inr (Sum.inl ⟨(u : ℕ), Finset.mem_Ico.mpr ⟨by omega, u.isLt⟩⟩)
      have hfree :
          (r : ℤ) ^ (2 * (u : ℕ)) * |x idx_u| ≤
            ((1 * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
        calc (r : ℤ) ^ (2 * (u : ℕ)) * |x idx_u|
            ≤ (r : ℤ) ^ (2 * (u : ℕ)) * (b_dom idx_u : ℤ) :=
              mul_le_mul_of_nonneg_left (hx idx_u) (by positivity)
          _ = ((1 * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
              dsimp [b_dom, k1DomDeg, idx_u]; ring
      refine hfree.trans ?_
      have h1_le : 1 ≤ 34 * (D + 1) * 2 ^ (3 * M) :=
        Nat.mul_pos
          (Nat.mul_pos (by decide) (by omega))
          (Nat.one_le_pow (3 * M) 2 (by decide))
      have hnat :
          1 * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ ≤
            34 * (D + 1) * 2 ^ (3 * M) * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ :=
        Nat.mul_le_mul_right X₀
          (Nat.mul_le_mul_right ((2 * M) ^ (u : ℕ))
            (Nat.mul_le_mul_right (r ^ (2 * (u : ℕ))) h1_le))
      exact_mod_cast hnat
  have hL2_bound :
      ∀ (x : K1Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ v : ℕ,
          |k1L2 r D φ_int v x| ≤
            ((133 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
    intro x hx v
    have happly :
        k1L2 r D φ_int v x =
          (Nat.choose 3 2 : ℤ) *
            (∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1Q3 r D φ_int m x
              else 0) +
          (∑ t : Fin 3,
            (Nat.choose (4 + t.val) 2 : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => (4 + t.val) - 2) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                else 0) := by
      unfold k1L2
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
      · refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
    have hpart3 :
        |(Nat.choose 3 2 : ℤ) *
          ∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1Q3 r D φ_int m x
            else 0| ≤
          ((102 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hconv := hconv_step (le_refl 1) (hq3_bound x hx) (v := v)
      calc (Nat.choose 3 2 : ℤ) *
            |∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1Q3 r D φ_int m x
              else 0|
          ≤ (3 : ℤ) *
              (((D + 1) * (34 * (D + 1) * 2 ^ (3 * M)) * 2 ^ (1 * M) *
                r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left hconv (by decide)
        _ = ((102 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            have h4M : 2 ^ (3 * M) * 2 ^ (1 * M) = 2 ^ (4 * M) := by
              rw [← pow_add]; congr 1; omega
            have hnat :
                3 * ((D + 1) * (34 * (D + 1) * 2 ^ (3 * M)) * 2 ^ (1 * M) *
                    r ^ (2 * v) * (2 * M) ^ v * X₀) =
                  102 * (D + 1) ^ 2 * (2 ^ (3 * M) * 2 ^ (1 * M)) *
                    r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
            have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
            rw [h4M] at hZ
            simpa using hZ
    have hpart_top :
        |∑ t : Fin 3,
          (Nat.choose (4 + t.val) 2 : ℤ) *
            ∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => (4 + t.val) - 2) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
              else 0| ≤
          ((31 * (D + 1) * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      calc |∑ t : Fin 3,
              (Nat.choose (4 + t.val) 2 : ℤ) *
                ∑ m : Fin (D + 1),
                  if (m : ℕ) ≤ v then
                    (φ_int (fun _ => (4 + t.val) - 2) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                  else 0|
          ≤ ∑ t : Fin 3,
              |(Nat.choose (4 + t.val) 2 : ℤ) *
                ∑ m : Fin (D + 1),
                  if (m : ℕ) ≤ v then
                    (φ_int (fun _ => (4 + t.val) - 2) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                  else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin 3,
              (Nat.choose (4 + t.val) 2 : ℤ) *
                (((D + 1) * 1 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact hconv_step (by omega : (4 + t.val) - 2 ≤ 4) (hq_top_bound x hx t)
        _ = ((31 * (D + 1) * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            rw [← Finset.sum_mul]
            have hsum31 : (∑ t : Fin 3, (Nat.choose (4 + t.val) 2 : ℤ)) = 31 := by decide
            rw [hsum31]
            push_cast; ring
    rw [happly]
    refine (abs_add_le _ _).trans ((add_le_add hpart3 hpart_top).trans ?_)
    have hcoef : 102 * (D + 1) ^ 2 + 31 * (D + 1) ≤ 133 * (D + 1) ^ 2 := by
      nlinarith only [hD1]
    have hnat :
        102 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
            31 * (D + 1) * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ ≤
          133 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ := by
      calc 102 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
              31 * (D + 1) * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
          = (102 * (D + 1) ^ 2 + 31 * (D + 1)) *
              (2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) := by ring
        _ ≤ (133 * (D + 1) ^ 2) * (2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) :=
            Nat.mul_le_mul_right _ hcoef
        _ = 133 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
    exact_mod_cast hnat
  have hq2_bound :
      ∀ (x : K1Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ u : Fin (D + 1),
          |k1Q2 r D φ_int u x| ≤
            ((133 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * (u : ℕ)) *
              (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
    intro x hx u
    unfold k1Q2
    split_ifs with hu
    · rw [LinearMap.neg_apply, abs_neg]
      exact hL2_bound x hx (u : ℕ)
    · rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (r : ℤ) ^ (2 * (u : ℕ)))]
      let idx_u : K1Dom D :=
        Sum.inr (Sum.inr ⟨(u : ℕ), Finset.mem_Ico.mpr ⟨by omega, u.isLt⟩⟩)
      have hfree :
          (r : ℤ) ^ (2 * (u : ℕ)) * |x idx_u| ≤
            ((1 * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
        calc (r : ℤ) ^ (2 * (u : ℕ)) * |x idx_u|
            ≤ (r : ℤ) ^ (2 * (u : ℕ)) * (b_dom idx_u : ℤ) :=
              mul_le_mul_of_nonneg_left (hx idx_u) (by positivity)
          _ = ((1 * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
              dsimp [b_dom, k1DomDeg, idx_u]; ring
      refine hfree.trans ?_
      have h1_le : 1 ≤ 133 * (D + 1) ^ 2 * 2 ^ (4 * M) :=
        Nat.mul_pos
          (Nat.mul_pos (by decide) (Nat.one_le_pow 2 (D + 1) (by omega)))
          (Nat.one_le_pow (4 * M) 2 (by decide))
      have hnat :
          1 * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ ≤
            133 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ :=
        Nat.mul_le_mul_right X₀
          (Nat.mul_le_mul_right ((2 * M) ^ (u : ℕ))
            (Nat.mul_le_mul_right (r ^ (2 * (u : ℕ))) h1_le))
      exact_mod_cast hnat
  have hL1_bound :
      ∀ (x : K1Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ v : ℕ,
          |k1L1 r D φ_int v x| ≤
            ((383 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
    intro x hx v
    have happly :
        k1L1 r D φ_int v x =
          (Nat.choose 2 1 : ℤ) *
            (∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1Q2 r D φ_int m x
              else 0) +
          (Nat.choose 3 1 : ℤ) *
            (∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => 2) (v - (m : ℕ)) : ℤ) * k1Q3 r D φ_int m x
              else 0) +
          (∑ t : Fin 3,
            (Nat.choose (4 + t.val) 1 : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => (4 + t.val) - 1) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                else 0) := by
      unfold k1L1
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      · congr 1
        · congr 1; refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
        · congr 1; refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
      · refine Finset.sum_congr rfl fun t _ => ?_
        congr 1; refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
    have hpart2 :
        |(Nat.choose 2 1 : ℤ) *
          ∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1Q2 r D φ_int m x
            else 0| ≤
          ((266 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hconv := hconv_step (le_refl 1) (hq2_bound x hx) (v := v)
      calc (Nat.choose 2 1 : ℤ) *
            |∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1Q2 r D φ_int m x
              else 0|
          ≤ (2 : ℤ) *
              (((D + 1) * (133 * (D + 1) ^ 2 * 2 ^ (4 * M)) * 2 ^ (1 * M) *
                r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left hconv (by decide)
        _ = ((266 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            have h5M : 2 ^ (4 * M) * 2 ^ (1 * M) = 2 ^ (5 * M) := by
              rw [← pow_add]; congr 1; omega
            have hnat :
                2 * ((D + 1) * (133 * (D + 1) ^ 2 * 2 ^ (4 * M)) * 2 ^ (1 * M) *
                    r ^ (2 * v) * (2 * M) ^ v * X₀) =
                  266 * (D + 1) ^ 3 * (2 ^ (4 * M) * 2 ^ (1 * M)) *
                    r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
            have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
            rw [h5M] at hZ
            simpa using hZ
    have hpart3 :
        |(Nat.choose 3 1 : ℤ) *
          ∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 2) (v - (m : ℕ)) : ℤ) * k1Q3 r D φ_int m x
            else 0| ≤
          ((102 * (D + 1) ^ 2 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hconv := hconv_step (le_refl 2) (hq3_bound x hx) (v := v)
      calc (Nat.choose 3 1 : ℤ) *
            |∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => 2) (v - (m : ℕ)) : ℤ) * k1Q3 r D φ_int m x
              else 0|
          ≤ (3 : ℤ) *
              (((D + 1) * (34 * (D + 1) * 2 ^ (3 * M)) * 2 ^ (2 * M) *
                r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left hconv (by decide)
        _ = ((102 * (D + 1) ^ 2 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            have h5M : 2 ^ (3 * M) * 2 ^ (2 * M) = 2 ^ (5 * M) := by
              rw [← pow_add]; congr 1; omega
            have hnat :
                3 * ((D + 1) * (34 * (D + 1) * 2 ^ (3 * M)) * 2 ^ (2 * M) *
                    r ^ (2 * v) * (2 * M) ^ v * X₀) =
                  102 * (D + 1) ^ 2 * (2 ^ (3 * M) * 2 ^ (2 * M)) *
                    r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
            have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
            rw [h5M] at hZ
            simpa using hZ
    have hpart_top :
        |∑ t : Fin 3,
          (Nat.choose (4 + t.val) 1 : ℤ) *
            ∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => (4 + t.val) - 1) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
              else 0| ≤
          ((15 * (D + 1) * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      calc |∑ t : Fin 3,
              (Nat.choose (4 + t.val) 1 : ℤ) *
                ∑ m : Fin (D + 1),
                  if (m : ℕ) ≤ v then
                    (φ_int (fun _ => (4 + t.val) - 1) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                  else 0|
          ≤ ∑ t : Fin 3,
              |(Nat.choose (4 + t.val) 1 : ℤ) *
                ∑ m : Fin (D + 1),
                  if (m : ℕ) ≤ v then
                    (φ_int (fun _ => (4 + t.val) - 1) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                  else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin 3,
              (Nat.choose (4 + t.val) 1 : ℤ) *
                (((D + 1) * 1 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact hconv_step (by omega : (4 + t.val) - 1 ≤ 5) (hq_top_bound x hx t)
        _ = ((15 * (D + 1) * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            rw [← Finset.sum_mul]
            have hsum15 : (∑ t : Fin 3, (Nat.choose (4 + t.val) 1 : ℤ)) = 15 := by decide
            rw [hsum15]
            push_cast; ring
    rw [happly]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans
      ((add_le_add (add_le_add hpart2 hpart3) hpart_top).trans ?_)
    have hsq : 1 ≤ (D + 1) ^ 2 := by nlinarith only [hD1]
    have hcoef :
        266 * (D + 1) ^ 3 + 102 * (D + 1) ^ 2 + 15 * (D + 1) ≤ 383 * (D + 1) ^ 3 := by
      nlinarith only [hD1, hsq]
    have hnat :
        266 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
            102 * (D + 1) ^ 2 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
            15 * (D + 1) * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ ≤
          383 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ := by
      calc 266 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
              102 * (D + 1) ^ 2 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
              15 * (D + 1) * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
          = (266 * (D + 1) ^ 3 + 102 * (D + 1) ^ 2 + 15 * (D + 1)) *
              (2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) := by ring
        _ ≤ (383 * (D + 1) ^ 3) * (2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) :=
            Nat.mul_le_mul_right _ hcoef
        _ = 383 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
    exact_mod_cast hnat
  have hq1_bound :
      ∀ (x : K1Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ u : Fin (D + 1),
          |k1Q1 r D φ_int u x| ≤
            ((383 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * (u : ℕ)) *
              (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
    intro x hx u
    unfold k1Q1
    rw [LinearMap.neg_apply, abs_neg]
    exact hL1_bound x hx (u : ℕ)
  have hL0_bound :
      ∀ (x : K1Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ v : ℕ, |k1L0 r D φ_int v x| ≤ (C_img v : ℤ) := by
    intro x hx v
    have happly :
        k1L0 r D φ_int v x =
          (∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1Q1 r D φ_int m x
            else 0) +
          (∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 2) (v - (m : ℕ)) : ℤ) * k1Q2 r D φ_int m x
            else 0) +
          (∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 3) (v - (m : ℕ)) : ℤ) * k1Q3 r D φ_int m x
            else 0) +
          (∑ t : Fin 3,
            ∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => 4 + t.val) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
              else 0) := by
      unfold k1L0
      simp only [LinearMap.add_apply, LinearMap.sum_apply]
      congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
          · refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
        · refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
      · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
    have h1 :
        |∑ m : Fin (D + 1),
          if (m : ℕ) ≤ v then
            (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1Q1 r D φ_int m x
          else 0| ≤
          ((383 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      refine (hconv_step (le_refl 1) (hq1_bound x hx) (v := v)).trans (le_of_eq ?_)
      have h6M : 2 ^ (5 * M) * 2 ^ (1 * M) = 2 ^ (6 * M) := by
        rw [← pow_add]; congr 1; omega
      have hnat :
          (D + 1) * (383 * (D + 1) ^ 3 * 2 ^ (5 * M)) * 2 ^ (1 * M) *
              r ^ (2 * v) * (2 * M) ^ v * X₀ =
            383 * (D + 1) ^ 4 * (2 ^ (5 * M) * 2 ^ (1 * M)) *
              r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
      have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
      rw [h6M] at hZ
      simpa using hZ
    have h2 :
        |∑ m : Fin (D + 1),
          if (m : ℕ) ≤ v then
            (φ_int (fun _ => 2) (v - (m : ℕ)) : ℤ) * k1Q2 r D φ_int m x
          else 0| ≤
          ((133 * (D + 1) ^ 3 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      refine (hconv_step (le_refl 2) (hq2_bound x hx) (v := v)).trans (le_of_eq ?_)
      have h6M : 2 ^ (4 * M) * 2 ^ (2 * M) = 2 ^ (6 * M) := by
        rw [← pow_add]; congr 1; omega
      have hnat :
          (D + 1) * (133 * (D + 1) ^ 2 * 2 ^ (4 * M)) * 2 ^ (2 * M) *
              r ^ (2 * v) * (2 * M) ^ v * X₀ =
            133 * (D + 1) ^ 3 * (2 ^ (4 * M) * 2 ^ (2 * M)) *
              r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
      have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
      rw [h6M] at hZ
      simpa using hZ
    have h3 :
        |∑ m : Fin (D + 1),
          if (m : ℕ) ≤ v then
            (φ_int (fun _ => 3) (v - (m : ℕ)) : ℤ) * k1Q3 r D φ_int m x
          else 0| ≤
          ((34 * (D + 1) ^ 2 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      refine (hconv_step (le_refl 3) (hq3_bound x hx) (v := v)).trans (le_of_eq ?_)
      have h6M : 2 ^ (3 * M) * 2 ^ (3 * M) = 2 ^ (6 * M) := by
        rw [← pow_add]; congr 1; omega
      have hnat :
          (D + 1) * (34 * (D + 1) * 2 ^ (3 * M)) * 2 ^ (3 * M) *
              r ^ (2 * v) * (2 * M) ^ v * X₀ =
            34 * (D + 1) ^ 2 * (2 ^ (3 * M) * 2 ^ (3 * M)) *
              r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
      have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
      rw [h6M] at hZ
      simpa using hZ
    have htop :
        |∑ t : Fin 3,
          ∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 4 + t.val) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
            else 0| ≤
          ((3 * (D + 1) * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      calc |∑ t : Fin 3,
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => 4 + t.val) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                else 0|
          ≤ ∑ t : Fin 3,
              |∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => 4 + t.val) (v - (m : ℕ)) : ℤ) * k1QTop r D t m x
                else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin 3,
              (((D + 1) * 1 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) :=
            Finset.sum_le_sum fun t _ =>
              hconv_step (by omega : 4 + t.val ≤ 6) (hq_top_bound x hx t)
        _ = ((3 * (D + 1) * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    rw [happly]
    have habs4 :
        ∀ a b c d : ℤ, |a + b + c + d| ≤ |a| + |b| + |c| + |d| := by
      intro a b c d
      exact (abs_add_le _ _).trans
        (add_le_add ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))) (le_refl _))
    refine (habs4 _ _ _ _).trans ((add_le_add (add_le_add (add_le_add h1 h2) h3) htop).trans ?_)
    have hsq : 1 ≤ (D + 1) ^ 2 := by nlinarith only [hD1]
    have hcube : (D + 1) ≤ (D + 1) ^ 3 := by nlinarith only [hD1, hsq]
    have hcoef :
        383 * (D + 1) ^ 4 + 133 * (D + 1) ^ 3 + 34 * (D + 1) ^ 2 + 3 * (D + 1) ≤
          560 * (D + 1) ^ 4 := by
      nlinarith only [hD1, hsq, hcube]
    have hnat :
        383 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
            133 * (D + 1) ^ 3 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
            34 * (D + 1) ^ 2 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
            3 * (D + 1) * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ ≤
          C_img v := by
      dsimp [C_img]
      calc 383 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
              133 * (D + 1) ^ 3 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
              34 * (D + 1) ^ 2 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
              3 * (D + 1) * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
          = (383 * (D + 1) ^ 4 + 133 * (D + 1) ^ 3 + 34 * (D + 1) ^ 2 + 3 * (D + 1)) *
              (2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) := by ring
        _ ≤ (560 * (D + 1) ^ 4) * (2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) :=
            Nat.mul_le_mul_right _ hcoef
        _ = 560 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
    exact_mod_cast hnat
  have hL1_le_C_img :
      ∀ (x : K1Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ v : ℕ, |k1L1 r D φ_int v x| ≤ (C_img v : ℤ) := by
    intro x hx v
    refine (hL1_bound x hx v).trans ?_
    have h1 : 383 * (D + 1) ^ 3 ≤ 560 * (D + 1) ^ 4 := by
      calc 383 * (D + 1) ^ 3
          ≤ 560 * (D + 1) ^ 3 := Nat.mul_le_mul_right _ (by decide)
        _ = 560 * (D + 1) ^ 3 * 1 := (Nat.mul_one _).symm
        _ ≤ 560 * (D + 1) ^ 3 * (D + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 560 * (D + 1) ^ 4 := by ring
    have h2 : 2 ^ (5 * M) ≤ 2 ^ (6 * M) := Nat.pow_le_pow_right (by decide) (by omega)
    have hnat :
        383 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ ≤ C_img v := by
      dsimp [C_img]
      exact Nat.mul_le_mul_right X₀
        (Nat.mul_le_mul_right ((2 * M) ^ v)
          (Nat.mul_le_mul_right (r ^ (2 * v)) (Nat.mul_le_mul h1 h2)))
    exact_mod_cast hnat
  -- Step 4: Apply `siegel_weighted_box_int` + `k1_partial_tier_weighted_box_card_lt`
  let κ_idx := ↥(Finset.Ico (D + 1) (O₁ + 1)) ⊕ ↥(Finset.Ico (D + 1) (O₀ + 1))
  let L_sys : κ_idx → K1Vec D →ₗ[ℤ] ℤ := fun w =>
    match w with
    | Sum.inl v => k1L1 r D φ_int (v : ℕ)
    | Sum.inr v => k1L0 r D φ_int (v : ℕ)
  let C_sys : κ_idx → ℕ := fun w =>
    match w with
    | Sum.inl v => C_img (v : ℕ)
    | Sum.inr v => C_img (v : ℕ)
  let A_sys : κ_idx → K1Dom D → ℤ :=
    fun w idx => L_sys w (Pi.single idx 1)
  have hC_sys : ∀ w : κ_idx, ∑ idx, (A_sys w idx).natAbs * b_dom idx ≤ C_sys w := by
    intro w
    refine k1_linearMap_natAbs_sum_le_of_box_bound (L_sys w) b_dom (C_sys w) ?_
    cases w with
    | inl v => exact fun x hx => hL1_le_C_img x hx (v : ℕ)
    | inr v => exact fun x hx => hL0_bound x hx (v : ℕ)
  have hcard_lt :
      ∏ w : κ_idx, (2 * C_sys w + 1) < ∏ idx : K1Dom D, (b_dom idx + 1) := by
    have hlhs_eq :
        ∏ w : κ_idx, (2 * C_sys w + 1) =
          (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1)) *
            (∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1)) := by
      rw [Fintype.prod_sum_type]
      dsimp only [C_sys]
      rw [Finset.prod_coe_sort (Finset.Ico (D + 1) (O₁ + 1)) (fun v => 2 * C_img v + 1),
        Finset.prod_coe_sort (Finset.Ico (D + 1) (O₀ + 1)) (fun v => 2 * C_img v + 1)]
    rw [hlhs_eq]
    exact k1_partial_tier_weighted_box_card_lt hr hM hD1
  obtain ⟨x, hx_ne, hx_bound, hx_vanish⟩ :=
    siegel_weighted_box_int A_sys b_dom C_sys hC_sys hcard_lt
  have hx_L1_zero : ∀ v : ℕ, v ∈ Finset.Ico (D + 1) (O₁ + 1) → k1L1 r D φ_int v x = 0 := by
    intro v hv
    have hvan := hx_vanish (Sum.inl ⟨v, hv⟩)
    rwa [← k1_linearMap_apply_eq_sum_single (L_sys (Sum.inl ⟨v, hv⟩)) x] at hvan
  have hx_L0_zero : ∀ v : ℕ, v ∈ Finset.Ico (D + 1) (O₀ + 1) → k1L0 r D φ_int v x = 0 := by
    intro v hv
    have hvan := hx_vanish (Sum.inr ⟨v, hv⟩)
    rwa [← k1_linearMap_apply_eq_sum_single (L_sys (Sum.inr ⟨v, hv⟩)) x] at hvan
  -- Step 5: Construct the 7 integer polynomials `P : Fin 7 → Polynomial ℤ` via `r^{2D - 2v}`
  let q_all : Fin 7 → Fin (D + 1) → ℤ :=
    fun s v =>
      k1QAllMap (k1Q0 r D φ_int) (k1Q1 r D φ_int) (k1Q2 r D φ_int) (k1Q3 r D φ_int)
        (k1QTop r D) s v x
  let p_coeff : Fin 7 → Fin (D + 1) → ℤ :=
    fun s v => (r : ℤ) ^ (2 * D - 2 * (v : ℕ)) * q_all s v
  let P : Fin 7 → Polynomial ℤ :=
    fun s => ∑ v : Fin (D + 1), C (p_coeff s v) * X ^ (v : ℕ)
  -- (1) Degree `≤ D`
  have hP_deg : ∀ s : Fin 7, (P s).natDegree ≤ D := by
    intro s
    refine Polynomial.natDegree_le_iff_coeff_eq_zero.mpr fun n hn => ?_
    have hnot : ¬ n < D + 1 := by omega
    dsimp [P]
    rw [coeff_sum_fin_C_mul_X_pow]
    simp [hnot]
  -- (2) Nonzero polynomial in free tiers `s ∈ {2, 3, 4, 5, 6}`
  have hP_ne_free : ∃ s : Fin 7, 2 ≤ s.val ∧ P s ≠ 0 := by
    have ⟨idx, hidx_ne⟩ : ∃ idx : K1Dom D, x idx ≠ 0 := by
      by_contra hall0
      simp only [not_exists, not_ne_iff] at hall0
      exact hx_ne (funext hall0)
    rcases idx with ⟨t, m⟩ | (m3 | m2)
    · refine ⟨k1TopIdx t, by dsimp [k1TopIdx]; omega, ?_⟩
      intro hP0
      have hcoeff0 := congr_arg (fun f => f.coeff (m : ℕ)) hP0
      dsimp [P] at hcoeff0
      rw [coeff_sum_fin_C_mul_X_pow] at hcoeff0
      simp only [m.isLt, ↓reduceDIte] at hcoeff0
      have hq_eq : q_all (k1TopIdx t) m = (r : ℤ) ^ (2 * (m : ℕ)) * x (Sum.inl (t, m)) := by
        dsimp only [q_all]
        rw [k1QAllMap_top]
        unfold k1QTop
        simp
      dsimp [p_coeff] at hcoeff0
      rw [hq_eq] at hcoeff0
      have hr_ne1 : (r : ℤ) ^ (2 * D - 2 * (m : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
      have hr_ne2 : (r : ℤ) ^ (2 * (m : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
      have hx0 : x (Sum.inl (t, m)) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left hr_ne1)).resolve_left hr_ne2
      exact hidx_ne hx0
    · have hm3_mem := Finset.mem_Ico.mp m3.2
      have hm3_not_lt : ¬ (m3 : ℕ) < (3 * D) / 10 + 1 := by omega
      let m : Fin (D + 1) := ⟨(m3 : ℕ), hm3_mem.2⟩
      refine ⟨3, by decide, ?_⟩
      intro hP0
      have hcoeff0 := congr_arg (fun f => f.coeff (m : ℕ)) hP0
      dsimp [P] at hcoeff0
      rw [coeff_sum_fin_C_mul_X_pow] at hcoeff0
      simp only [m.isLt, ↓reduceDIte] at hcoeff0
      have hq_eq : q_all 3 m = (r : ℤ) ^ (2 * (m : ℕ)) * x (Sum.inr (Sum.inl m3)) := by
        dsimp only [q_all]
        rw [k1QAllMap_three]
        unfold k1Q3
        dsimp only [m]
        simp only [hm3_not_lt, ↓reduceDIte, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.proj_apply]
      dsimp [p_coeff] at hcoeff0
      rw [hq_eq] at hcoeff0
      have hr_ne1 : (r : ℤ) ^ (2 * D - 2 * (m : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
      have hr_ne2 : (r : ℤ) ^ (2 * (m : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
      have hx0 : x (Sum.inr (Sum.inl m3)) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left hr_ne1)).resolve_left hr_ne2
      exact hidx_ne hx0
    · have hm2_mem := Finset.mem_Ico.mp m2.2
      have hm2_not_lt : ¬ (m2 : ℕ) < (17 * D) / 20 + 1 := by omega
      let m : Fin (D + 1) := ⟨(m2 : ℕ), hm2_mem.2⟩
      refine ⟨2, by decide, ?_⟩
      intro hP0
      have hcoeff0 := congr_arg (fun f => f.coeff (m : ℕ)) hP0
      dsimp [P] at hcoeff0
      rw [coeff_sum_fin_C_mul_X_pow] at hcoeff0
      simp only [m.isLt, ↓reduceDIte] at hcoeff0
      have hq_eq : q_all 2 m = (r : ℤ) ^ (2 * (m : ℕ)) * x (Sum.inr (Sum.inr m2)) := by
        dsimp only [q_all]
        rw [k1QAllMap_two]
        unfold k1Q2
        dsimp only [m]
        simp only [hm2_not_lt, ↓reduceDIte, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.proj_apply]
      dsimp [p_coeff] at hcoeff0
      rw [hq_eq] at hcoeff0
      have hr_ne1 : (r : ℤ) ^ (2 * D - 2 * (m : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
      have hr_ne2 : (r : ℤ) ^ (2 * (m : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
      have hx0 : x (Sum.inr (Sum.inr m2)) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left hr_ne1)).resolve_left hr_ne2
      exact hidx_ne hx0
  -- (3) Uniform coefficient bound `|[z^v] P_s| ≤ B₀ * (2M)^v` with `B₀ = 4096^M * (8 * r^4)^D`
  have hq_all_bound :
      ∀ (s : Fin 7) (v : Fin (D + 1)), |q_all s v| ≤ (C_img (v : ℕ) : ℤ) := by
    intro s v
    dsimp only [q_all, k1QAllMap]
    split_ifs with hs0 hs1 hs2 hs3
    · unfold k1Q0; rw [LinearMap.neg_apply, abs_neg]; exact hL0_bound x hx_bound (v : ℕ)
    · unfold k1Q1; rw [LinearMap.neg_apply, abs_neg]; exact hL1_le_C_img x hx_bound (v : ℕ)
    · refine (hq2_bound x hx_bound v).trans ?_
      have h1 : 133 * (D + 1) ^ 2 ≤ 560 * (D + 1) ^ 4 := by
        have hsq : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow 2 (D + 1) (by omega)
        calc 133 * (D + 1) ^ 2
            ≤ 560 * (D + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
          _ = 560 * (D + 1) ^ 2 * 1 := (Nat.mul_one _).symm
          _ ≤ 560 * (D + 1) ^ 2 * (D + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = 560 * (D + 1) ^ 4 := by ring
      have h2 : 2 ^ (4 * M) ≤ 2 ^ (6 * M) := Nat.pow_le_pow_right (by decide) (by omega)
      have hnat :
          133 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀ ≤
            C_img (v : ℕ) := by
        dsimp [C_img]
        exact Nat.mul_le_mul_right X₀
          (Nat.mul_le_mul_right ((2 * M) ^ (v : ℕ))
            (Nat.mul_le_mul_right (r ^ (2 * (v : ℕ))) (Nat.mul_le_mul h1 h2)))
      exact_mod_cast hnat
    · refine (hq3_bound x hx_bound v).trans ?_
      have h1 : 34 * (D + 1) ≤ 560 * (D + 1) ^ 4 := by
        have hcube : 1 ≤ (D + 1) ^ 3 := Nat.one_le_pow 3 (D + 1) (by omega)
        calc 34 * (D + 1)
            ≤ 560 * (D + 1) := Nat.mul_le_mul_right _ (by decide)
          _ = 560 * (D + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ 560 * (D + 1) * (D + 1) ^ 3 := Nat.mul_le_mul_left _ hcube
          _ = 560 * (D + 1) ^ 4 := by ring
      have h2 : 2 ^ (3 * M) ≤ 2 ^ (6 * M) := Nat.pow_le_pow_right (by decide) (by omega)
      have hnat :
          34 * (D + 1) * 2 ^ (3 * M) * r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀ ≤
            C_img (v : ℕ) := by
        dsimp [C_img]
        exact Nat.mul_le_mul_right X₀
          (Nat.mul_le_mul_right ((2 * M) ^ (v : ℕ))
            (Nat.mul_le_mul_right (r ^ (2 * (v : ℕ))) (Nat.mul_le_mul h1 h2)))
      exact_mod_cast hnat
    · refine (hq_top_bound x hx_bound _ v).trans ?_
      have h1 : 1 ≤ 560 * (D + 1) ^ 4 * 2 ^ (6 * M) :=
        Nat.mul_pos
          (Nat.mul_pos (by decide) (Nat.one_le_pow 4 (D + 1) (by omega)))
          (Nat.one_le_pow (6 * M) 2 (by decide))
      have hnat :
          1 * r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀ ≤ C_img (v : ℕ) := by
        dsimp [C_img]
        calc 1 * r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀
            = 1 * (r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀) := by ring
          _ ≤ (560 * (D + 1) ^ 4 * 2 ^ (6 * M)) *
                (r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀) := Nat.mul_le_mul_right _ h1
          _ = 560 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀ := by
              ring
      exact_mod_cast hnat
  let B₀_nat : ℕ := 560 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * D) * X₀
  have hB₀_nat_le_B₀ : (B₀_nat : ℝ) ≤ B₀ := by
    have hB₀_nat_le : B₀_nat ≤ 4096 ^ M * (8 * r ^ 4) ^ D := by
      have h4096 : 2 ^ (6 * M) * 2 ^ (6 * M) = 4096 ^ M := by
        rw [pow_mul, ← mul_pow]
        norm_num
      have hr4 : r ^ (2 * D) * r ^ (2 * D) = (r ^ 4) ^ D := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      have hB₀_eq : B₀_nat = (940800 * (D + 1) ^ 8) * 4096 ^ M * (r ^ 4) ^ D := by
        dsimp [B₀_nat, X₀]
        calc 560 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * D) *
                (1680 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * D))
            = (940800 * (D + 1) ^ 8) * (2 ^ (6 * M) * 2 ^ (6 * M)) *
                (r ^ (2 * D) * r ^ (2 * D)) := by ring
          _ = (940800 * (D + 1) ^ 8) * 4096 ^ M * (r ^ 4) ^ D := by rw [h4096, hr4]
      rw [hB₀_eq]
      calc (940800 * (D + 1) ^ 8) * 4096 ^ M * (r ^ 4) ^ D
          ≤ 8 ^ D * 4096 ^ M * (r ^ 4) ^ D :=
            Nat.mul_le_mul_right ((r ^ 4) ^ D)
              (Nat.mul_le_mul_right (4096 ^ M) (k1_poly_factor_le_eight_pow hD))
        _ = 4096 ^ M * (8 ^ D * (r ^ 4) ^ D) := by ring
        _ = 4096 ^ M * (8 * r ^ 4) ^ D := by rw [← mul_pow]
    have hR : (B₀_nat : ℝ) ≤ ((4096 ^ M * (8 * r ^ 4) ^ D : ℕ) : ℝ) := by
      exact_mod_cast hB₀_nat_le
    refine hR.trans (le_of_eq ?_)
    dsimp [B₀]
    push_cast
    rfl
  have hP_coeff_bound :
      ∀ (s : Fin 7), ∀ v ≤ D,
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
                    (560 * (D + 1) ^ 4 * 2 ^ (6 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) =
                  560 * (D + 1) ^ 4 * 2 ^ (6 * M) * (r ^ (2 * D - 2 * v) * r ^ (2 * v)) *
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
  -- Step 6: Master scaled Cauchy convolution identity (`r^{2m} * r^{2D - 2v} = r^{2D} * r^{2(m - v)}`)
  have hjet_scaled :
      ∀ (t_tier : Fin 7) (m : ℕ),
        ((r ^ (2 * m) : ℕ) : ℚ) *
            PowerSeries.coeff m (kummerJetSeries r B E P (E t_tier)) =
          ((r ^ (2 * D) : ℕ) : ℚ) *
            ((∑ s : Fin 7,
              (Nat.choose s.val t_tier.val : ℤ) *
                ∑ v : Fin (D + 1),
                  if (v : ℕ) ≤ m then
                    q_all s v * (φ_int (fun _ => s.val - t_tier.val) (m - (v : ℕ)) : ℤ)
                  else 0 : ℤ) : ℚ) := by
    intro t_tier m
    have hterm :
        ∀ s : Fin 7,
          ((r ^ (2 * m) : ℕ) : ℚ) *
              PowerSeries.coeff m
                ((multiBinom (E s) (E t_tier) : ℚ) •
                  (polyToPS ((P s).map (Int.castRingHom ℚ)) *
                    kummerSeries r B (fun j => E s j - E t_tier j))) =
            ((r ^ (2 * D) : ℕ) : ℚ) *
              (((Nat.choose s.val t_tier.val : ℤ) *
                ∑ v : Fin (D + 1),
                  if (v : ℕ) ≤ m then
                    q_all s v * (φ_int (fun _ => s.val - t_tier.val) (m - (v : ℕ)) : ℤ)
                  else 0 : ℤ) : ℚ) := by
      intro s
      have hmb_eq : multiBinom (E s) (E t_tier) = Nat.choose s.val t_tier.val :=
        multiBinom_k1Deg6Exponents s t_tier
      have hdiff_eq : (fun j : Fin 1 => E s j - E t_tier j) = (fun _ : Fin 1 => s.val - t_tier.val) :=
        rfl
      rw [hmb_eq, hdiff_eq, PowerSeries.coeff_smul, smul_eq_mul, k1_coeff_poly_fin_sum_mul_ps,
        Int.cast_mul, Int.cast_natCast, Int.cast_sum]
      have hinner :
          ((r ^ (2 * m) : ℕ) : ℚ) *
              (∑ v : Fin (D + 1),
                if (v : ℕ) ≤ m then
                  (p_coeff s v : ℚ) *
                    PowerSeries.coeff (m - (v : ℕ))
                      (kummerSeries r B (fun _ => s.val - t_tier.val))
                else 0) =
            ((r ^ (2 * D) : ℕ) : ℚ) *
              (∑ v : Fin (D + 1),
                ((if (v : ℕ) ≤ m then
                  q_all s v * (φ_int (fun _ => s.val - t_tier.val) (m - (v : ℕ)) : ℤ)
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
                    (kummerSeries r B (fun _ => s.val - t_tier.val)) =
                (φ_int (fun _ => s.val - t_tier.val) (m - (v : ℕ)) : ℚ) := by
            simpa using hφ_int_eq (fun _ => s.val - t_tier.val) (m - (v : ℕ))
          calc (r : ℚ) ^ (2 * m) *
                (((r : ℚ) ^ (2 * D - 2 * (v : ℕ)) * (q_all s v : ℚ)) *
                  PowerSeries.coeff (m - (v : ℕ))
                    (kummerSeries r B (fun _ => s.val - t_tier.val)))
              = ((r : ℚ) ^ (2 * m) * (r : ℚ) ^ (2 * D - 2 * (v : ℕ))) *
                  (q_all s v : ℚ) *
                  PowerSeries.coeff (m - (v : ℕ))
                    (kummerSeries r B (fun _ => s.val - t_tier.val)) := by ring
            _ = (r : ℚ) ^ (2 * D) * (q_all s v : ℚ) *
                  ((r : ℚ) ^ (2 * (m - (v : ℕ))) *
                    PowerSeries.coeff (m - (v : ℕ))
                      (kummerSeries r B (fun _ => s.val - t_tier.val))) := by
                rw [hr_split]; ring
            _ = (r : ℚ) ^ (2 * D) *
                  ((q_all s v : ℚ) *
                    (φ_int (fun _ => s.val - t_tier.val) (m - (v : ℕ)) : ℚ)) := by
                rw [hφQ]; ring
        · simp
      calc ((r ^ (2 * m) : ℕ) : ℚ) *
              ((Nat.choose s.val t_tier.val : ℚ) *
                ∑ v : Fin (D + 1),
                  if (v : ℕ) ≤ m then
                    (p_coeff s v : ℚ) *
                      PowerSeries.coeff (m - (v : ℕ))
                        (kummerSeries r B (fun _ => s.val - t_tier.val))
                  else 0)
          = (Nat.choose s.val t_tier.val : ℚ) *
              (((r ^ (2 * m) : ℕ) : ℚ) *
                ∑ v : Fin (D + 1),
                  if (v : ℕ) ≤ m then
                    (p_coeff s v : ℚ) *
                      PowerSeries.coeff (m - (v : ℕ))
                        (kummerSeries r B (fun _ => s.val - t_tier.val))
                  else 0) := by ring
        _ = (Nat.choose s.val t_tier.val : ℚ) *
              (((r ^ (2 * D) : ℕ) : ℚ) *
                ∑ v : Fin (D + 1),
                  ((if (v : ℕ) ≤ m then
                    q_all s v * (φ_int (fun _ => s.val - t_tier.val) (m - (v : ℕ)) : ℤ)
                  else 0 : ℤ) : ℚ)) := by rw [hinner]
        _ = ((r ^ (2 * D) : ℕ) : ℚ) *
              ((Nat.choose s.val t_tier.val : ℚ) *
                ∑ v : Fin (D + 1),
                  ((if (v : ℕ) ≤ m then
                    q_all s v * (φ_int (fun _ => s.val - t_tier.val) (m - (v : ℕ)) : ℤ)
                  else 0 : ℤ) : ℚ)) := by ring
    unfold kummerJetSeries
    rw [map_sum, Finset.mul_sum, Int.cast_sum, Finset.mul_sum]
    exact Finset.sum_congr rfl fun s _ => hterm s
  have hjet_eq_zero_of_int_sum :
      ∀ (t_tier : Fin 7) (m : ℕ),
        (∑ s : Fin 7,
          (Nat.choose s.val t_tier.val : ℤ) *
            ∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all s v * (φ_int (fun _ => s.val - t_tier.val) (m - (v : ℕ)) : ℤ)
              else 0) = 0 →
        PowerSeries.coeff m (kummerJetSeries r B E P (E t_tier)) = 0 := by
    intro t_tier m hsum0
    have hsc := hjet_scaled t_tier m
    rw [hsum0, Int.cast_zero, mul_zero] at hsc
    have hr_ne : ((r ^ (2 * m) : ℕ) : ℚ) ≠ 0 := by
      have : 1 ≤ r ^ (2 * m) := Nat.one_le_pow _ r hr1
      exact_mod_cast (by omega : r ^ (2 * m) ≠ 0)
    exact (mul_eq_zero.mp hsc).resolve_left hr_ne
  -- Step 7: Prove all 4 vanishing-order conditions (`t = 3`, `t = 2`, `t = 1`, `t = 0`)
  have hv0 : (0 : Fin 7).val = 0 := rfl
  have hv1 : (1 : Fin 7).val = 1 := rfl
  have hv2 : (2 : Fin 7).val = 2 := rfl
  have hv3 : (3 : Fin 7).val = 3 := rfl
  have hvanish_tier3 :
      ∀ m < O₃ + 1, PowerSeries.coeff m (kummerJetSeries r B E P (E 3)) = 0 := by
    intro m hmO3
    have hmD : m < D + 1 := by omega
    refine hjet_eq_zero_of_int_sum 3 m ?_
    rw [k1_sum_fin7_tiers, hv0, hv1, hv2, hv3]
    simp only [k1TopIdx_val]
    have hc0 : (Nat.choose 0 3 : ℤ) = 0 := by decide
    have hc1 : (Nat.choose 1 3 : ℤ) = 0 := by decide
    have hc2 : (Nat.choose 2 3 : ℤ) = 0 := by decide
    have hc3 : (Nat.choose 3 3 : ℤ) = 1 := by decide
    rw [hc0, hc1, hc2, hc3]
    simp only [zero_mul, zero_add, one_mul, Nat.sub_self]
    have h3 :
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 3 v * (φ_int (fun _ => 0) (m - (v : ℕ)) : ℤ) else 0) =
        -k1L3 r D φ_int m x := by
      rw [hsum_mul_φ_zero]
      simp only [hmD, ↓reduceDIte]
      dsimp only [q_all]
      rw [k1QAllMap_three]
      unfold k1Q3
      have hm_lt : m < (3 * D) / 10 + 1 := hmO3
      simp [hm_lt]
    have htop :
        (∑ t : Fin 3,
          (Nat.choose (4 + t.val) 3 : ℤ) *
            ∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all (k1TopIdx t) v *
                  (φ_int (fun _ => (4 + t.val) - 3) (m - (v : ℕ)) : ℤ)
              else 0) = k1L3 r D φ_int m x := by
      unfold k1L3
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hvm
      · rw [LinearMap.smul_apply, smul_eq_mul]
        dsimp only [q_all]
        rw [k1QAllMap_top]
        exact mul_comm _ _
      · rfl
    rw [h3, htop]
    ring
  have hvanish_tier2 :
      ∀ m < O₂ + 1, PowerSeries.coeff m (kummerJetSeries r B E P (E 2)) = 0 := by
    intro m hmO2
    have hmD : m < D + 1 := by omega
    refine hjet_eq_zero_of_int_sum 2 m ?_
    rw [k1_sum_fin7_tiers, hv0, hv1, hv2, hv3]
    simp only [k1TopIdx_val]
    have hc0 : (Nat.choose 0 2 : ℤ) = 0 := by decide
    have hc1 : (Nat.choose 1 2 : ℤ) = 0 := by decide
    have hc2 : (Nat.choose 2 2 : ℤ) = 1 := by decide
    have hsub32 : 3 - 2 = 1 := rfl
    rw [hc0, hc1, hc2, hsub32]
    simp only [zero_mul, zero_add, one_mul, Nat.sub_self]
    have h2 :
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 2 v * (φ_int (fun _ => 0) (m - (v : ℕ)) : ℤ) else 0) =
        -k1L2 r D φ_int m x := by
      rw [hsum_mul_φ_zero]
      simp only [hmD, ↓reduceDIte]
      dsimp only [q_all]
      rw [k1QAllMap_two]
      unfold k1Q2
      have hm_lt : m < (17 * D) / 20 + 1 := hmO2
      simp [hm_lt]
    have h3_top :
        (Nat.choose 3 2 : ℤ) *
          (∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then
              q_all 3 v * (φ_int (fun _ => 1) (m - (v : ℕ)) : ℤ)
            else 0) +
        (∑ t : Fin 3,
          (Nat.choose (4 + t.val) 2 : ℤ) *
            ∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all (k1TopIdx t) v *
                  (φ_int (fun _ => (4 + t.val) - 2) (m - (v : ℕ)) : ℤ)
              else 0) = k1L2 r D φ_int m x := by
      unfold k1L2
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvm
        · rw [LinearMap.smul_apply, smul_eq_mul]
          dsimp only [q_all]
          rw [k1QAllMap_three]
          exact mul_comm _ _
        · rfl
      · refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvm
        · rw [LinearMap.smul_apply, smul_eq_mul]
          dsimp only [q_all]
          rw [k1QAllMap_top]
          exact mul_comm _ _
        · rfl
    rw [add_assoc, h2, h3_top]
    ring
  have hvanish_tier1 :
      ∀ m < O₁ + 1, PowerSeries.coeff m (kummerJetSeries r B E P (E 1)) = 0 := by
    intro m hmO1
    refine hjet_eq_zero_of_int_sum 1 m ?_
    rw [k1_sum_fin7_tiers, hv0, hv1, hv2, hv3]
    simp only [k1TopIdx_val]
    have hc0 : (Nat.choose 0 1 : ℤ) = 0 := by decide
    have hc1 : (Nat.choose 1 1 : ℤ) = 1 := by decide
    have hsub21 : 2 - 1 = 1 := rfl
    have hsub31 : 3 - 1 = 2 := rfl
    rw [hc0, hc1, hsub21, hsub31]
    simp only [zero_mul, zero_add, one_mul, Nat.sub_self]
    have h1 :
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 1 v * (φ_int (fun _ => 0) (m - (v : ℕ)) : ℤ) else 0) =
        if hmD : m < D + 1 then -k1L1 r D φ_int m x else 0 := by
      rw [hsum_mul_φ_zero]
      split_ifs with hmD
      · dsimp only [q_all]
        rw [k1QAllMap_one]
        unfold k1Q1
        rfl
      · rfl
    have h23_top :
        (Nat.choose 2 1 : ℤ) *
          (∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then
              q_all 2 v * (φ_int (fun _ => 1) (m - (v : ℕ)) : ℤ)
            else 0) +
        (Nat.choose 3 1 : ℤ) *
          (∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then
              q_all 3 v * (φ_int (fun _ => 2) (m - (v : ℕ)) : ℤ)
            else 0) +
        (∑ t : Fin 3,
          (Nat.choose (4 + t.val) 1 : ℤ) *
            ∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all (k1TopIdx t) v *
                  (φ_int (fun _ => (4 + t.val) - 1) (m - (v : ℕ)) : ℤ)
              else 0) = k1L1 r D φ_int m x := by
      unfold k1L1
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      · congr 1
        · congr 1
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs with hvm
          · rw [LinearMap.smul_apply, smul_eq_mul]
            dsimp only [q_all]
            rw [k1QAllMap_two]
            exact mul_comm _ _
          · rfl
        · congr 1
          refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs with hvm
          · rw [LinearMap.smul_apply, smul_eq_mul]
            dsimp only [q_all]
            rw [k1QAllMap_three]
            exact mul_comm _ _
          · rfl
      · refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvm
        · rw [LinearMap.smul_apply, smul_eq_mul]
          dsimp only [q_all]
          rw [k1QAllMap_top]
          exact mul_comm _ _
        · rfl
    have reassoc : ∀ a b c d : ℤ, a + b + c + d = a + (b + c + d) := by intros; ring
    rw [reassoc, h1, h23_top]
    split_ifs with hmD
    · ring
    · rw [zero_add]
      exact hx_L1_zero m (Finset.mem_Ico.mpr ⟨by omega, hmO1⟩)
  have hvanish_tier0 :
      ∀ m < O₀ + 1, PowerSeries.coeff m (kummerJetSeries r B E P (E 0)) = 0 := by
    intro m hmO0
    refine hjet_eq_zero_of_int_sum 0 m ?_
    have hch0 :
        ∀ s : Fin 7,
          (Nat.choose s.val (0 : Fin 7).val : ℤ) *
            (∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all s v * (φ_int (fun _ => s.val - (0 : Fin 7).val) (m - (v : ℕ)) : ℤ)
              else 0) =
          ∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then q_all s v * (φ_int (fun _ => s.val) (m - (v : ℕ)) : ℤ) else 0 := by
      intro s
      simp
    simp only [hch0]
    rw [k1_sum_fin7_tiers, hv0, hv1, hv2, hv3]
    simp only [k1TopIdx_val]
    have h0 :
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 0 v * (φ_int (fun _ => 0) (m - (v : ℕ)) : ℤ) else 0) =
        if hmD : m < D + 1 then -k1L0 r D φ_int m x else 0 := by
      rw [hsum_mul_φ_zero]
      split_ifs with hmD
      · dsimp only [q_all]
        rw [k1QAllMap_zero]
        unfold k1Q0
        rfl
      · rfl
    have h123_top :
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 1 v * (φ_int (fun _ => 1) (m - (v : ℕ)) : ℤ) else 0) +
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 2 v * (φ_int (fun _ => 2) (m - (v : ℕ)) : ℤ) else 0) +
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 3 v * (φ_int (fun _ => 3) (m - (v : ℕ)) : ℤ) else 0) +
        (∑ t : Fin 3,
          ∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then
              q_all (k1TopIdx t) v * (φ_int (fun _ => 4 + t.val) (m - (v : ℕ)) : ℤ)
            else 0) = k1L0 r D φ_int m x := by
      unfold k1L0
      simp only [LinearMap.add_apply, LinearMap.sum_apply]
      congr 1
      · congr 1
        · congr 1
          · refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs with hvm
            · rw [LinearMap.smul_apply, smul_eq_mul]
              dsimp only [q_all]
              rw [k1QAllMap_one]
              exact mul_comm _ _
            · rfl
          · refine Finset.sum_congr rfl fun v _ => ?_
            split_ifs with hvm
            · rw [LinearMap.smul_apply, smul_eq_mul]
              dsimp only [q_all]
              rw [k1QAllMap_two]
              exact mul_comm _ _
            · rfl
        · refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs with hvm
          · rw [LinearMap.smul_apply, smul_eq_mul]
            dsimp only [q_all]
            rw [k1QAllMap_three]
            exact mul_comm _ _
          · rfl
      · refine Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvm
        · rw [LinearMap.smul_apply, smul_eq_mul]
          dsimp only [q_all]
          rw [k1QAllMap_top]
          exact mul_comm _ _
        · rfl
    have reassoc5 : ∀ a b c d e : ℤ, a + b + c + d + e = a + (b + c + d + e) := by intros; ring
    rw [reassoc5, h0, h123_top]
    split_ifs with hmD
    · ring
    · rw [zero_add]
      exact hx_L0_zero m (Finset.mem_Ico.mpr ⟨by omega, hmO0⟩)
  exact ⟨P, hP_deg, hP_ne_free, hP_coeff_bound,
    hvanish_tier3, hvanish_tier2, hvanish_tier1, hvanish_tier0⟩

end PadeLean
