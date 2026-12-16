import PadeLean.KummerTaylor
import PadeLean.KummerNagata
import PadeLean.CubicJetSiegel

namespace PadeLean

open Finset Polynomial

/-!
# Three-Stage Partial-Tier Elimination Weighted-Box Siegel Construction (`k = 1, L = 5`, `r ≥ 6`)

Zero-loss (`α = 0`, `e_W = 0`) 3-stage partial-tier elimination Kummer Jet-Padé initial
construction for sparse depressed gap `d ≥ 6` (`k = 1, L = 5, q = 6`, `θ = 33 / 125`):
- Monomials `k1Deg5Exponents : Fin 6 → (Fin 1 → ℕ)` (`s ↦ (fun _ => s.val)`, `s ∈ {0..5}`);
- Vanishing orders `O₀ = (39 * D) / 20`, `O₁ = (13 * D) / 10`, `O₂ = (3 * D) / 5`;
- Free domain `K1D6Dom D` with `V = 4 * D + 3 - O₂` unknowns and exact `α = 0` (`e_W = 0`)
  weighted-box cardinality dominance `S_img ≤ S_box` for all `D ≥ 1`;
- `r^{2 D}` single-stage lag conservation across all 3 elimination stages, producing 6 integer
  polynomials `P : Fin 6 → Polynomial ℤ` bounded by `B₀ = 1024^M * (8 * r^4)^D` for `D ≥ 13`.
-/

/-- Univariate degree-`≤ 5` Kummer exponent tuple `E_s = (s)` (`s ∈ {0, 1, 2, 3, 4, 5}`). -/
def k1Deg5Exponents (s : Fin 6) : Fin 1 → ℕ :=
  fun _ => s.val

@[simp]
theorem k1Deg5Exponents_apply (s : Fin 6) (i : Fin 1) :
    k1Deg5Exponents s i = s.val :=
  rfl

theorem k1Deg5Exponents_zero_eq :
    k1Deg5Exponents 0 = ![0] := by
  funext i
  fin_cases i
  rfl

theorem k1Deg5Exponents_injective : Function.Injective k1Deg5Exponents := by
  intro s₁ s₂ h
  exact Fin.ext (congr_fun h 0)

theorem k1Deg5Exponents_sum_eq (s : Fin 6) :
    ∑ i : Fin 1, k1Deg5Exponents s i = s.val := by
  simp [k1Deg5Exponents]

theorem k1Deg5Exponents_sum_le_five (s : Fin 6) :
    ∑ i : Fin 1, k1Deg5Exponents s i ≤ 5 := by
  rw [k1Deg5Exponents_sum_eq]
  omega

theorem k1Deg5Exponents_lt_of_six_le {r : ℕ} (hr : 6 ≤ r) (s : Fin 6) (i : Fin 1) :
    k1Deg5Exponents s i < r := by
  dsimp [k1Deg5Exponents]
  omega

theorem multiBinom_k1Deg5Exponents (s t : Fin 6) :
    multiBinom (k1Deg5Exponents s) (k1Deg5Exponents t) = Nat.choose s.val t.val := by
  unfold multiBinom
  simp [k1Deg5Exponents]

/-- Combinatorial stage-sum identities for `k = 1, L = 5`:
`binom(3,2) + binom(4,2) + binom(5,2) = 19` and
`binom(3,1) + binom(4,1) + binom(5,1) = 12`. -/
theorem k1_d6_stage_binom_sums :
    Nat.choose 3 2 + Nat.choose 4 2 + Nat.choose 5 2 = 19 ∧
    Nat.choose 3 1 + Nat.choose 4 1 + Nat.choose 5 1 = 12 := by
  decide

/-- Vanishing-order ordering for all `D ≥ 1`: `O₂ < D ≤ O₁ ≤ O₀`. -/
theorem k1_d6_vanishing_order_bounds {D : ℕ} (hD : 1 ≤ D) :
    (3 * D) / 5 < D ∧ D ≤ (13 * D) / 10 ∧ (13 * D) / 10 ≤ (39 * D) / 20 := by
  omega

/-- Codimension dominance for all `D ≥ 1`: with `V = 4 * D + 3 - O₂` and
`K = (O₁ - D) + (O₀ - D)`, both `K ≤ V - K` and `43 * D + 60 ≤ 20 * (V - K)` hold. -/
theorem k1_d6_codimension_bounds {D : ℕ} (hD : 1 ≤ D) :
    let O₂ : ℕ := (3 * D) / 5
    let O₁ : ℕ := (13 * D) / 10
    let O₀ : ℕ := (39 * D) / 20
    let V : ℕ := 3 * (D + 1) + (D - O₂)
    let K : ℕ := (O₁ - D) + (O₀ - D)
    V = 4 * D + 3 - O₂ ∧ K ≤ V - K ∧ 43 * D + 60 ≤ 20 * (V - K) := by
  dsimp only
  omega

/-- Domain of free unknowns `K1D6Dom D` in the 3-stage partial-tier elimination:
- `Sum.inl (t, m)`: full free tiers `s = 3 + t` (`t ∈ Fin 3`, `0 ≤ m ≤ D`);
- `Sum.inr m`: partial free tier `s = 2` (`O₂ + 1 ≤ m ≤ D`). -/
abbrev K1D6Dom (D : ℕ) : Type :=
  (Fin 3 × Fin (D + 1)) ⊕ ↥(Finset.Ico ((3 * D) / 5 + 1) (D + 1))

/-- Polynomial degree `m ∈ {0, ..., D}` associated to a free unknown `idx : K1D6Dom D`. -/
def k1D6DomDeg (D : ℕ) : K1D6Dom D → ℕ
  | Sum.inl (_, m) => (m : ℕ)
  | Sum.inr m => (m : ℕ)

/-- Explicit polynomial-factor absorption `15552 * (D + 1)^6 ≤ 8^D` for all `D ≥ 13`. -/
theorem k1_d6_poly_factor_le_eight_pow {D : ℕ} (hD : 13 ≤ D) :
    15552 * (D + 1) ^ 6 ≤ 8 ^ D := by
  obtain ⟨k, rfl⟩ := Nat.exists_eq_add_of_le hD
  induction k with
  | zero => decide
  | succ n ih =>
      set d : ℕ := 13 + n
      have h34 : 3 * (d + 2) ≤ 4 * (d + 1) := by dsimp [d]; omega
      have hpow : (3 * (d + 2)) ^ 6 ≤ (4 * (d + 1)) ^ 6 := Nat.pow_le_pow_left h34 6
      have h46 : 4 ^ 6 ≤ 8 * 3 ^ 6 := by decide
      have hstep : (d + 2) ^ 6 * 3 ^ 6 ≤ 8 * 3 ^ 6 * (d + 1) ^ 6 := by
        calc (d + 2) ^ 6 * 3 ^ 6
            = (3 * (d + 2)) ^ 6 := by rw [mul_pow]; ring
          _ ≤ (4 * (d + 1)) ^ 6 := hpow
          _ = 4 ^ 6 * (d + 1) ^ 6 := by rw [mul_pow]
          _ ≤ (8 * 3 ^ 6) * (d + 1) ^ 6 := Nat.mul_le_mul_right _ h46
      have hstep_div : (d + 2) ^ 6 ≤ 8 * (d + 1) ^ 6 := by
        have hmul : (d + 2) ^ 6 * 3 ^ 6 ≤ (8 * (d + 1) ^ 6) * 3 ^ 6 := by
          calc (d + 2) ^ 6 * 3 ^ 6 ≤ (8 * 3 ^ 6) * (d + 1) ^ 6 := hstep
            _ = (8 * (d + 1) ^ 6) * 3 ^ 6 := by ring
        exact Nat.le_of_mul_le_mul_right hmul (by decide : 0 < 3 ^ 6)
      have hd_eq : 13 + (n + 1) = d + 1 := by dsimp [d]; omega
      have ih_d : 15552 * (d + 1) ^ 6 ≤ 8 ^ d := ih (by omega)
      rw [hd_eq]
      calc 15552 * (d + 1 + 1) ^ 6
          = 15552 * (d + 2) ^ 6 := rfl
        _ ≤ 15552 * (8 * (d + 1) ^ 6) := Nat.mul_le_mul_left 15552 hstep_div
        _ = 8 * (15552 * (d + 1) ^ 6) := by ring
        _ ≤ 8 * 8 ^ d := Nat.mul_le_mul_left 8 ih_d
        _ = 8 ^ (d + 1) := (pow_succ' 8 d).symm

/-! ### Private Combinatorial, Linear-Algebraic, and Power-Series Helpers -/

private lemma k1_d6_two_mul_sum_Ico_succ {a b : ℕ} (hab : a ≤ b) :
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

private lemma k1_d6_prod_Ico_const_pow_bound {D O A R W : ℕ} (hDO : D ≤ O)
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

/-- **Exact `α = 0` (`e_W = 0`) Weighted-Box Cardinality Dominance for `d ≥ 6` 3-Stage Partial-Tier
Elimination**:
For all `r ≥ 6`, `M ≥ 1`, and `D ≥ 1`, with `O₀ = (39 * D) / 20`, `O₁ = (13 * D) / 10`,
`O₂ = (3 * D) / 5`, and `X₀ = 216 * (D + 1)^3 * 2^{5 M} * r^{2 D}` (zero `(2 M)^{e_W}` factor!),
the weighted domain box over `K1D6Dom D` strictly dominates the signed Stage 2 & Stage 3 image box. -/
theorem k1_d6_weighted_box_card_lt {r M D : ℕ}
    (hr : 6 ≤ r) (hM : 1 ≤ M) (hD : 1 ≤ D) :
    let O₀ : ℕ := (39 * D) / 20
    let O₁ : ℕ := (13 * D) / 10
    let X₀ : ℕ := 216 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * D)
    let C_img : ℕ → ℕ := fun v =>
      72 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
    (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1)) *
        (∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1)) <
      ∏ idx : K1D6Dom D, (X₀ * (2 * M) ^ (k1D6DomDeg D idx) + 1) := by
  intro O₀ O₁ X₀ C_img
  let O₂ : ℕ := (3 * D) / 5
  let A_coef : ℕ := 216 * (D + 1) ^ 3 * 2 ^ (5 * M)
  let W : ℕ := 2 * M
  let R : ℕ := r ^ 2
  let K₁ : ℕ := O₁ - D
  let K₀ : ℕ := O₀ - D
  let K : ℕ := K₁ + K₀
  let V : ℕ := 3 * (D + 1) + (D - O₂)
  let VK : ℕ := V - K
  let S₁ : ℕ := ∑ v ∈ Finset.Ico (D + 1) (O₁ + 1), v
  let S₀ : ℕ := ∑ v ∈ Finset.Ico (D + 1) (O₀ + 1), v
  let S_img : ℕ := S₁ + S₀
  let S_full : ℕ := ∑ m : Fin (D + 1), (m : ℕ)
  let S₂_dom : ℕ := ∑ m ∈ Finset.Ico (O₂ + 1) (D + 1), m
  let S_box : ℕ := 3 * S_full + S₂_dom
  have hO₂_lt : O₂ < D := by dsimp [O₂]; omega
  have hDO₁ : D ≤ O₁ := by dsimp [O₁]; omega
  have hDO₀ : D ≤ O₀ := by dsimp [O₀]; omega
  have hW_pos : 1 ≤ W := by dsimp [W]; omega
  have hA_pos : 1 ≤ A_coef := by
    dsimp [A_coef]
    exact Nat.mul_pos
      (Nat.mul_pos (by decide) (Nat.one_le_pow 3 (D + 1) (by omega)))
      (Nat.one_le_pow (5 * M) 2 (by decide))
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
              (Nat.mul_pos (by decide) (Nat.one_le_pow 3 (D + 1) (by omega)))
              (Nat.one_le_pow (5 * M) 2 (by decide)))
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
      k1_d6_prod_Ico_const_pow_bound hDO₁ (fun v _ => hfactor v)
    have h0 :
        ∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1) ≤
          (A_coef * X₀) ^ K₀ * R ^ S₀ * W ^ S₀ :=
      k1_d6_prod_Ico_const_pow_bound hDO₀ (fun v _ => hfactor v)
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
  -- Step 2: Lower-bound RHS strictly over `K1D6Dom D`
  have hrhs :
      X₀ ^ V * W ^ S_box <
        ∏ idx : K1D6Dom D, (X₀ * W ^ (k1D6DomDeg D idx) + 1) := by
    have hne : (Finset.univ : Finset (K1D6Dom D)).Nonempty :=
      ⟨Sum.inl (0, ⟨0, Nat.succ_pos D⟩), Finset.mem_univ _⟩
    have hlt :
        ∏ idx : K1D6Dom D, (X₀ * W ^ (k1D6DomDeg D idx)) <
          ∏ idx : K1D6Dom D, (X₀ * W ^ (k1D6DomDeg D idx) + 1) :=
      prod_lt_prod_succ Finset.univ hne (fun idx : K1D6Dom D => X₀ * W ^ (k1D6DomDeg D idx))
        (fun idx _ => Nat.mul_pos hX₀_pos (Nat.one_le_pow _ W hW_pos))
    have hcard_eq : Fintype.card (K1D6Dom D) = V := by
      rw [Fintype.card_sum, Fintype.card_prod, Fintype.card_fin, Fintype.card_fin,
        Fintype.card_coe, Nat.card_Ico]
      change 3 * (D + 1) + (D + 1 - (O₂ + 1)) = 3 * (D + 1) + (D - O₂)
      omega
    have hsum_eq : (∑ idx : K1D6Dom D, k1D6DomDeg D idx) = S_box := by
      rw [Fintype.sum_sum_type, Fintype.sum_prod_type]
      dsimp only [k1D6DomDeg]
      rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul,
        Finset.sum_coe_sort (Finset.Ico ((3 * D) / 5 + 1) (D + 1)) (fun m => m)]
      change 3 * S_full + S₂_dom = 3 * S_full + S₂_dom
      rfl
    have hprod_eq :
        ∏ idx : K1D6Dom D, (X₀ * W ^ (k1D6DomDeg D idx)) = X₀ ^ V * W ^ S_box := by
      rw [Finset.prod_mul_distrib, Finset.prod_const, Finset.card_univ, hcard_eq,
        Finset.prod_pow_eq_pow_sum, hsum_eq]
    rwa [← hprod_eq]
  -- Step 3: Pure-`ℕ` exponent dominance (`K ≤ V - K`, `2 * S_img ≤ 2 * D * (V - K)`, `S_img ≤ S_box`)
  have hKV : K ≤ V := by dsimp [K, K₁, K₀, O₁, O₀, V, O₂]; omega
  have hK_le_VK : K ≤ VK := by dsimp [VK, K, K₁, K₀, O₁, O₀, V, O₂]; omega
  have hVK_lo : 43 * D + 60 ≤ 20 * VK := by dsimp [VK, K, K₁, K₀, O₁, O₀, V, O₂]; omega
  have hS1_eq : D * (D + 1) + 2 * S₁ = O₁ * (O₁ + 1) := k1_d6_two_mul_sum_Ico_succ hDO₁
  have hS0_eq : D * (D + 1) + 2 * S₀ = O₀ * (O₀ + 1) := k1_d6_two_mul_sum_Ico_succ hDO₀
  have hS2_eq : O₂ * (O₂ + 1) + 2 * S₂_dom = D * (D + 1) :=
    k1_d6_two_mul_sum_Ico_succ (Nat.le_of_lt hO₂_lt)
  have hSfull_eq : 2 * S_full = D * (D + 1) := by
    dsimp [S_full]
    rw [Fin.sum_univ_eq_sum_range (fun m => m) (D + 1)]
    have h2 := Finset.sum_range_id_mul_two (D + 1)
    simp only [add_tsub_cancel_right] at h2
    linarith only [h2]
  have hO0_hi : 20 * O₀ ≤ 39 * D := by dsimp [O₀]; omega
  have hO1_hi : 20 * O₁ ≤ 26 * D := by dsimp [O₁]; omega
  have hO2_hi : 20 * O₂ ≤ 12 * D := by dsimp [O₂]; omega
  have hO0_sq : (20 * O₀) * (20 * O₀ + 20) ≤ (39 * D) * (39 * D + 20) :=
    Nat.mul_le_mul hO0_hi (by omega)
  have hO1_sq : (20 * O₁) * (20 * O₁ + 20) ≤ (26 * D) * (26 * D + 20) :=
    Nat.mul_le_mul hO1_hi (by omega)
  have hO2_sq : (20 * O₂) * (20 * O₂ + 20) ≤ (12 * D) * (12 * D + 20) :=
    Nat.mul_le_mul hO2_hi (by omega)
  have hS_img_def : S_img = S₁ + S₀ := rfl
  have hS_box_def : S_box = 3 * S_full + S₂_dom := rfl
  have hS_img_ub : 400 * (2 * S_img) ≤ 1397 * D ^ 2 + 500 * D := by
    nlinarith only [hS1_eq, hS0_eq, hO0_sq, hO1_sq, hS_img_def]
  have hr_exp_le : 2 * S_img ≤ 2 * D * VK := by
    have h400 : 400 * (2 * S_img) ≤ 400 * (2 * D * VK) := by
      have hmul := Nat.mul_le_mul_left (40 * D) hVK_lo
      nlinarith only [hS_img_ub, hmul]
    omega
  have hW_exp_le : S_img ≤ S_box := by
    have h800 : 800 * S_img ≤ 800 * S_box := by
      nlinarith only [hS1_eq, hS0_eq, hS2_eq, hSfull_eq,
        hO0_sq, hO1_sq, hO2_sq, hS_img_def, hS_box_def]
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

/-! ### Private Stage Maps & Helpers for `k1_d6_init_construction` -/

private def k1D6TopIdx (t : Fin 3) : Fin 6 := ⟨3 + t.val, by omega⟩

private lemma k1D6TopIdx_val (t : Fin 3) : (k1D6TopIdx t).val = 3 + t.val := rfl

private lemma k1_d6_sum_fin6_tiers {α : Type*} [AddCommMonoid α] (g : Fin 6 → α) :
    (∑ s : Fin 6, g s) =
      g 0 + g 1 + g 2 + ∑ t : Fin 3, g (k1D6TopIdx t) := by
  have h0 : k1D6TopIdx 0 = 3 := rfl
  have h1 : k1D6TopIdx 1 = 4 := rfl
  have h2 : k1D6TopIdx 2 = 5 := rfl
  rw [Fin.sum_univ_three, h0, h1, h2]
  simp only [Fin.sum_univ_succ, Fin.sum_univ_zero]
  have e1 : Fin.succ (0 : Fin 5) = (1 : Fin 6) := rfl
  have e2 : Fin.succ (Fin.succ (0 : Fin 4)) = (2 : Fin 6) := rfl
  have e3 : Fin.succ (Fin.succ (Fin.succ (0 : Fin 3))) = (3 : Fin 6) := rfl
  have e4 : Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 2)))) = (4 : Fin 6) := rfl
  have e5 : Fin.succ (Fin.succ (Fin.succ (Fin.succ (Fin.succ (0 : Fin 1))))) = (5 : Fin 6) := rfl
  rw [e1, e2, e3, e4, e5]
  abel

private abbrev K1D6Vec (D : ℕ) := K1D6Dom D → ℤ

private def k1D6QTop (r D : ℕ) (t : Fin 3) (m : Fin (D + 1)) : K1D6Vec D →ₗ[ℤ] ℤ :=
  ((r : ℤ) ^ (2 * (m : ℕ))) • LinearMap.proj (R := ℤ) (Sum.inl (t, m))

private def k1D6L2 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (v : ℕ) : K1D6Vec D →ₗ[ℤ] ℤ :=
  ∑ t : Fin 3,
    (Nat.choose (3 + t.val) 2 : ℤ) •
      ∑ m : Fin (D + 1),
        if (m : ℕ) ≤ v then
          (φ_int (fun _ => (3 + t.val) - 2) (v - (m : ℕ)) : ℤ) • k1D6QTop r D t m
        else 0

private def k1D6Q2 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (u : Fin (D + 1)) : K1D6Vec D →ₗ[ℤ] ℤ :=
  if hu : (u : ℕ) < (3 * D) / 5 + 1 then
    -k1D6L2 r D φ_int (u : ℕ)
  else
    ((r : ℤ) ^ (2 * (u : ℕ))) •
      LinearMap.proj (R := ℤ)
        (Sum.inr ⟨(u : ℕ), Finset.mem_Ico.mpr ⟨by omega, u.isLt⟩⟩)

private def k1D6L1 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (v : ℕ) : K1D6Vec D →ₗ[ℤ] ℤ :=
  ((Nat.choose 2 1 : ℤ) •
    ∑ m : Fin (D + 1),
      if (m : ℕ) ≤ v then
        (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) • k1D6Q2 r D φ_int m
      else 0) +
  (∑ t : Fin 3,
    (Nat.choose (3 + t.val) 1 : ℤ) •
      ∑ m : Fin (D + 1),
        if (m : ℕ) ≤ v then
          (φ_int (fun _ => (3 + t.val) - 1) (v - (m : ℕ)) : ℤ) • k1D6QTop r D t m
        else 0)

private def k1D6Q1 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (u : Fin (D + 1)) : K1D6Vec D →ₗ[ℤ] ℤ :=
  -k1D6L1 r D φ_int (u : ℕ)

private def k1D6L0 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (v : ℕ) : K1D6Vec D →ₗ[ℤ] ℤ :=
  (∑ m : Fin (D + 1),
    if (m : ℕ) ≤ v then
      (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) • k1D6Q1 r D φ_int m
    else 0) +
  (∑ m : Fin (D + 1),
    if (m : ℕ) ≤ v then
      (φ_int (fun _ => 2) (v - (m : ℕ)) : ℤ) • k1D6Q2 r D φ_int m
    else 0) +
  (∑ t : Fin 3,
    ∑ m : Fin (D + 1),
      if (m : ℕ) ≤ v then
        (φ_int (fun _ => 3 + t.val) (v - (m : ℕ)) : ℤ) • k1D6QTop r D t m
      else 0)

private def k1D6Q0 (r D : ℕ) (φ_int : (Fin 1 → ℕ) → ℕ → ℕ) (u : Fin (D + 1)) : K1D6Vec D →ₗ[ℤ] ℤ :=
  -k1D6L0 r D φ_int (u : ℕ)

private def k1D6QAllMap {D : ℕ}
    (q0 q1 q2 : Fin (D + 1) → K1D6Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1D6Vec D →ₗ[ℤ] ℤ)
    (s : Fin 6) (v : Fin (D + 1)) : K1D6Vec D →ₗ[ℤ] ℤ :=
  if _ : s.val = 0 then q0 v
  else if _ : s.val = 1 then q1 v
  else if _ : s.val = 2 then q2 v
  else q_top ⟨s.val - 3, by omega⟩ v

private lemma k1D6QAllMap_zero {D : ℕ}
    (q0 q1 q2 : Fin (D + 1) → K1D6Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1D6Vec D →ₗ[ℤ] ℤ)
    (v : Fin (D + 1)) :
    k1D6QAllMap q0 q1 q2 q_top 0 v = q0 v := by
  simp [k1D6QAllMap]

private lemma k1D6QAllMap_one {D : ℕ}
    (q0 q1 q2 : Fin (D + 1) → K1D6Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1D6Vec D →ₗ[ℤ] ℤ)
    (v : Fin (D + 1)) :
    k1D6QAllMap q0 q1 q2 q_top 1 v = q1 v := by
  simp [k1D6QAllMap]

private lemma k1D6QAllMap_two {D : ℕ}
    (q0 q1 q2 : Fin (D + 1) → K1D6Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1D6Vec D →ₗ[ℤ] ℤ)
    (v : Fin (D + 1)) :
    k1D6QAllMap q0 q1 q2 q_top 2 v = q2 v := by
  simp [k1D6QAllMap]

private lemma k1D6QAllMap_top {D : ℕ}
    (q0 q1 q2 : Fin (D + 1) → K1D6Vec D →ₗ[ℤ] ℤ)
    (q_top : Fin 3 → Fin (D + 1) → K1D6Vec D →ₗ[ℤ] ℤ)
    (t : Fin 3) (v : Fin (D + 1)) :
    k1D6QAllMap q0 q1 q2 q_top (k1D6TopIdx t) v = q_top t v := by
  have h0 : ¬ (k1D6TopIdx t).val = 0 := by dsimp [k1D6TopIdx]; omega
  have h1 : ¬ (k1D6TopIdx t).val = 1 := by dsimp [k1D6TopIdx]; omega
  have h2 : ¬ (k1D6TopIdx t).val = 2 := by dsimp [k1D6TopIdx]; omega
  simp only [k1D6QAllMap, h0, h1, h2, ↓reduceDIte]
  congr 1
  ext
  dsimp [k1D6TopIdx]
  omega

private lemma k1_d6_linearMap_apply_eq_sum_single {ι : Type*} [Fintype ι] [DecidableEq ι]
    (L : (ι → ℤ) →ₗ[ℤ] ℤ) (x : ι → ℤ) :
    L x = ∑ i : ι, L (Pi.single i 1) * x i := by
  have hx : x = ∑ i : ι, x i • Pi.single i (1 : ℤ) := by
    funext j
    simp [Finset.sum_apply, Pi.single_apply]
  conv_lhs => rw [hx]
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [map_smul, smul_eq_mul, mul_comm]

private lemma k1_d6_linearMap_natAbs_sum_le_of_box_bound {ι : Type*} [Fintype ι] [DecidableEq ι]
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
    rw [k1_d6_linearMap_apply_eq_sum_single L x_star]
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

private lemma k1_d6_coeff_poly_fin_sum_mul_ps (D : ℕ) (g_fn : Fin (D + 1) → ℤ)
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

/-- **3-Stage Partial-Tier Elimination Initial Kummer Jet-Padé Construction (`k = 1, L = 5`, `d ≥ 6`)**:
For any `r ≥ 6`, `M ≥ 1`, `D ≥ 13`, and single shift `B : Fin 1 → ℕ` (`∀ i, B i ≤ M`),
there exist 6 integer polynomials `P : Fin 6 → Polynomial ℤ` of degree `≤ D` such that:
- (a) at least one polynomial in tiers `s ∈ {2, 3, 4, 5}` is nonzero (`∃ s, 2 ≤ s.val ∧ P s ≠ 0`),
- (b) every coefficient satisfies `|[z^v] P_s| ≤ B₀ * (2 M)^v` with
  `B₀ = 1024^M * (8 * r^4)^D` (exact `α = 0`, zero `M^α` factor),
- (c) `ord_0 R_2 ≥ ⌊3 D / 5⌋ + 1`, `ord_0 R_1 ≥ ⌊13 D / 10⌋ + 1`, and
  `ord_0 R_0 ≥ ⌊39 D / 20⌋ + 1`. -/
theorem k1_d6_init_construction {r M D : ℕ}
    (hr : 6 ≤ r) (hM : 1 ≤ M) (hD : 13 ≤ D)
    (B : Fin 1 → ℕ) (hBM : ∀ i : Fin 1, B i ≤ M) :
    let O₂ : ℕ := (3 * D) / 5
    let O₁ : ℕ := (13 * D) / 10
    let O₀ : ℕ := (39 * D) / 20
    let B₀ : ℝ := (1024 : ℝ) ^ M * (8 * (r : ℝ) ^ 4) ^ D
    ∃ P : Fin 6 → Polynomial ℤ,
      (∀ s : Fin 6, (P s).natDegree ≤ D) ∧
      (∃ s : Fin 6, 2 ≤ s.val ∧ P s ≠ 0) ∧
      (∀ (s : Fin 6), ∀ v ≤ D,
        |(((P s).coeff v : ℤ) : ℝ)| ≤ B₀ * (2 * (M : ℝ)) ^ v) ∧
      (∀ m < O₂ + 1,
        PowerSeries.coeff m (kummerJetSeries r B k1Deg5Exponents P (k1Deg5Exponents 2)) = 0) ∧
      (∀ m < O₁ + 1,
        PowerSeries.coeff m (kummerJetSeries r B k1Deg5Exponents P (k1Deg5Exponents 1)) = 0) ∧
      (∀ m < O₀ + 1,
        PowerSeries.coeff m (kummerJetSeries r B k1Deg5Exponents P (k1Deg5Exponents 0)) = 0) := by
  classical
  intro O₂ O₁ O₀ B₀
  have hr1 : 1 ≤ r := by omega
  have hD1 : 1 ≤ D := by omega
  have hO₂_lt : O₂ < D := by dsimp [O₂]; omega
  let X₀ : ℕ := 216 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * D)
  let C_img : ℕ → ℕ := fun v =>
    72 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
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
  -- Step 2: Reference the 3-stage Partial-Tier Elimination `ℤ`-linear maps on `K1D6Vec D`
  let E := k1Deg5Exponents
  let b_dom : K1D6Dom D → ℕ := fun idx => X₀ * (2 * M) ^ (k1D6DomDeg D idx)
  -- Step 3: Stage-by-stage triangle inequality bounds on `|x idx| ≤ X₀ * (2M)^{k1D6DomDeg D idx}`
  have hq_top_bound :
      ∀ (x : K1D6Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ (t : Fin 3) (m : Fin (D + 1)),
          |k1D6QTop r D t m x| ≤ ((1 * r ^ (2 * (m : ℕ)) * (2 * M) ^ (m : ℕ) * X₀ : ℕ) : ℤ) := by
    intro x hx t m
    unfold k1D6QTop
    rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
      abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (r : ℤ) ^ (2 * (m : ℕ)))]
    calc (r : ℤ) ^ (2 * (m : ℕ)) * |x (Sum.inl (t, m))|
        ≤ (r : ℤ) ^ (2 * (m : ℕ)) * (b_dom (Sum.inl (t, m)) : ℤ) :=
          mul_le_mul_of_nonneg_left (hx (Sum.inl (t, m))) (by positivity)
      _ = ((1 * r ^ (2 * (m : ℕ)) * (2 * M) ^ (m : ℕ) * X₀ : ℕ) : ℤ) := by
          dsimp [b_dom, k1D6DomDeg]; ring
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
  have hL2_bound :
      ∀ (x : K1D6Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ v : ℕ,
          |k1D6L2 r D φ_int v x| ≤
            ((19 * (D + 1) * 2 ^ (3 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
    intro x hx v
    have happly :
        k1D6L2 r D φ_int v x =
          ∑ t : Fin 3,
            (Nat.choose (3 + t.val) 2 : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => (3 + t.val) - 2) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
                else 0 := by
      unfold k1D6L2
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun m _ => ?_
      split_ifs <;> simp
    rw [happly]
    calc |∑ t : Fin 3,
            (Nat.choose (3 + t.val) 2 : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => (3 + t.val) - 2) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
                else 0|
        ≤ ∑ t : Fin 3,
            |(Nat.choose (3 + t.val) 2 : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => (3 + t.val) - 2) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
                else 0| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ t : Fin 3,
            (Nat.choose (3 + t.val) 2 : ℤ) *
              (((D + 1) * 1 * 2 ^ (3 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
          refine Finset.sum_le_sum fun t _ => ?_
          rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
          refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
          exact hconv_step (by omega : (3 + t.val) - 2 ≤ 3) (hq_top_bound x hx t)
      _ = ((19 * (D + 1) * 2 ^ (3 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
          rw [← Finset.sum_mul]
          have hsum19 : (∑ t : Fin 3, (Nat.choose (3 + t.val) 2 : ℤ)) = 19 := by decide
          rw [hsum19]
          push_cast; ring
  have hq2_bound :
      ∀ (x : K1D6Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ u : Fin (D + 1),
          |k1D6Q2 r D φ_int u x| ≤
            ((19 * (D + 1) * 2 ^ (3 * M) * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
    intro x hx u
    unfold k1D6Q2
    split_ifs with hu
    · rw [LinearMap.neg_apply, abs_neg]
      exact hL2_bound x hx (u : ℕ)
    · rw [LinearMap.smul_apply, smul_eq_mul, LinearMap.proj_apply,
        abs_mul, abs_of_nonneg (by positivity : (0 : ℤ) ≤ (r : ℤ) ^ (2 * (u : ℕ)))]
      let idx_u : K1D6Dom D :=
        Sum.inr ⟨(u : ℕ), Finset.mem_Ico.mpr ⟨by omega, u.isLt⟩⟩
      have hfree :
          (r : ℤ) ^ (2 * (u : ℕ)) * |x idx_u| ≤
            ((1 * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
        calc (r : ℤ) ^ (2 * (u : ℕ)) * |x idx_u|
            ≤ (r : ℤ) ^ (2 * (u : ℕ)) * (b_dom idx_u : ℤ) :=
              mul_le_mul_of_nonneg_left (hx idx_u) (by positivity)
          _ = ((1 * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
              dsimp [b_dom, k1D6DomDeg, idx_u]; ring
      refine hfree.trans ?_
      have h1_le : 1 ≤ 19 * (D + 1) * 2 ^ (3 * M) :=
        Nat.mul_pos
          (Nat.mul_pos (by decide) (by omega))
          (Nat.one_le_pow (3 * M) 2 (by decide))
      have hnat :
          1 * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ ≤
            19 * (D + 1) * 2 ^ (3 * M) * r ^ (2 * (u : ℕ)) * (2 * M) ^ (u : ℕ) * X₀ :=
        Nat.mul_le_mul_right X₀
          (Nat.mul_le_mul_right ((2 * M) ^ (u : ℕ))
            (Nat.mul_le_mul_right (r ^ (2 * (u : ℕ))) h1_le))
      exact_mod_cast hnat
  have hL1_bound :
      ∀ (x : K1D6Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ v : ℕ,
          |k1D6L1 r D φ_int v x| ≤
            ((50 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
    intro x hx v
    have happly :
        k1D6L1 r D φ_int v x =
          (Nat.choose 2 1 : ℤ) *
            (∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1D6Q2 r D φ_int m x
              else 0) +
          (∑ t : Fin 3,
            (Nat.choose (3 + t.val) 1 : ℤ) *
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => (3 + t.val) - 1) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
                else 0) := by
      unfold k1D6L1
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
      · refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
    have hpart2 :
        |(Nat.choose 2 1 : ℤ) *
          ∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1D6Q2 r D φ_int m x
            else 0| ≤
          ((38 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
      have hconv := hconv_step (le_refl 1) (hq2_bound x hx) (v := v)
      calc (Nat.choose 2 1 : ℤ) *
            |∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1D6Q2 r D φ_int m x
              else 0|
          ≤ (2 : ℤ) *
              (((D + 1) * (19 * (D + 1) * 2 ^ (3 * M)) * 2 ^ (1 * M) *
                r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) :=
            mul_le_mul_of_nonneg_left hconv (by decide)
        _ = ((38 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            have h4M : 2 ^ (3 * M) * 2 ^ (1 * M) = 2 ^ (4 * M) := by
              rw [← pow_add]; congr 1; omega
            have hnat :
                2 * ((D + 1) * (19 * (D + 1) * 2 ^ (3 * M)) * 2 ^ (1 * M) *
                    r ^ (2 * v) * (2 * M) ^ v * X₀) =
                  38 * (D + 1) ^ 2 * (2 ^ (3 * M) * 2 ^ (1 * M)) *
                    r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
            have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
            rw [h4M] at hZ
            simpa using hZ
    have hpart_top :
        |∑ t : Fin 3,
          (Nat.choose (3 + t.val) 1 : ℤ) *
            ∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => (3 + t.val) - 1) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
              else 0| ≤
          ((12 * (D + 1) * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      calc |∑ t : Fin 3,
              (Nat.choose (3 + t.val) 1 : ℤ) *
                ∑ m : Fin (D + 1),
                  if (m : ℕ) ≤ v then
                    (φ_int (fun _ => (3 + t.val) - 1) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
                  else 0|
          ≤ ∑ t : Fin 3,
              |(Nat.choose (3 + t.val) 1 : ℤ) *
                ∑ m : Fin (D + 1),
                  if (m : ℕ) ≤ v then
                    (φ_int (fun _ => (3 + t.val) - 1) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
                  else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ t : Fin 3,
              (Nat.choose (3 + t.val) 1 : ℤ) *
                (((D + 1) * 1 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            refine Finset.sum_le_sum fun t _ => ?_
            rw [abs_mul, abs_of_nonneg (Nat.cast_nonneg _)]
            refine mul_le_mul_of_nonneg_left ?_ (Nat.cast_nonneg _)
            exact hconv_step (by omega : (3 + t.val) - 1 ≤ 4) (hq_top_bound x hx t)
        _ = ((12 * (D + 1) * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            rw [← Finset.sum_mul]
            have hsum12 : (∑ t : Fin 3, (Nat.choose (3 + t.val) 1 : ℤ)) = 12 := by decide
            rw [hsum12]
            push_cast; ring
    rw [happly]
    refine (abs_add_le _ _).trans ((add_le_add hpart2 hpart_top).trans ?_)
    have hcoef : 38 * (D + 1) ^ 2 + 12 * (D + 1) ≤ 50 * (D + 1) ^ 2 := by
      nlinarith only [hD1]
    have hnat :
        38 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
            12 * (D + 1) * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ ≤
          50 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ := by
      calc 38 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
              12 * (D + 1) * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
          = (38 * (D + 1) ^ 2 + 12 * (D + 1)) *
              (2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) := by ring
        _ ≤ (50 * (D + 1) ^ 2) * (2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) :=
            Nat.mul_le_mul_right _ hcoef
        _ = 50 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
    exact_mod_cast hnat
  have hq1_bound :
      ∀ (x : K1D6Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ u : Fin (D + 1),
          |k1D6Q1 r D φ_int u x| ≤
            ((50 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * (u : ℕ)) *
              (2 * M) ^ (u : ℕ) * X₀ : ℕ) : ℤ) := by
    intro x hx u
    unfold k1D6Q1
    rw [LinearMap.neg_apply, abs_neg]
    exact hL1_bound x hx (u : ℕ)
  have hL0_bound :
      ∀ (x : K1D6Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ v : ℕ, |k1D6L0 r D φ_int v x| ≤ (C_img v : ℤ) := by
    intro x hx v
    have happly :
        k1D6L0 r D φ_int v x =
          (∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1D6Q1 r D φ_int m x
            else 0) +
          (∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 2) (v - (m : ℕ)) : ℤ) * k1D6Q2 r D φ_int m x
            else 0) +
          (∑ t : Fin 3,
            ∑ m : Fin (D + 1),
              if (m : ℕ) ≤ v then
                (φ_int (fun _ => 3 + t.val) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
              else 0) := by
      unfold k1D6L0
      simp only [LinearMap.add_apply, LinearMap.sum_apply]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
        · refine Finset.sum_congr rfl fun m _ => ?_; split_ifs <;> simp
      · refine Finset.sum_congr rfl fun t _ => Finset.sum_congr rfl fun m _ => ?_
        split_ifs <;> simp
    have h1 :
        |∑ m : Fin (D + 1),
          if (m : ℕ) ≤ v then
            (φ_int (fun _ => 1) (v - (m : ℕ)) : ℤ) * k1D6Q1 r D φ_int m x
          else 0| ≤
          ((50 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      refine (hconv_step (le_refl 1) (hq1_bound x hx) (v := v)).trans (le_of_eq ?_)
      have h5M : 2 ^ (4 * M) * 2 ^ (1 * M) = 2 ^ (5 * M) := by
        rw [← pow_add]; congr 1; omega
      have hnat :
          (D + 1) * (50 * (D + 1) ^ 2 * 2 ^ (4 * M)) * 2 ^ (1 * M) *
              r ^ (2 * v) * (2 * M) ^ v * X₀ =
            50 * (D + 1) ^ 3 * (2 ^ (4 * M) * 2 ^ (1 * M)) *
              r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
      have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
      rw [h5M] at hZ
      simpa using hZ
    have h2 :
        |∑ m : Fin (D + 1),
          if (m : ℕ) ≤ v then
            (φ_int (fun _ => 2) (v - (m : ℕ)) : ℤ) * k1D6Q2 r D φ_int m x
          else 0| ≤
          ((19 * (D + 1) ^ 2 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      refine (hconv_step (le_refl 2) (hq2_bound x hx) (v := v)).trans (le_of_eq ?_)
      have h5M : 2 ^ (3 * M) * 2 ^ (2 * M) = 2 ^ (5 * M) := by
        rw [← pow_add]; congr 1; omega
      have hnat :
          (D + 1) * (19 * (D + 1) * 2 ^ (3 * M)) * 2 ^ (2 * M) *
              r ^ (2 * v) * (2 * M) ^ v * X₀ =
            19 * (D + 1) ^ 2 * (2 ^ (3 * M) * 2 ^ (2 * M)) *
              r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
      have hZ := congr_arg (Nat.cast (R := ℤ)) hnat
      rw [h5M] at hZ
      simpa using hZ
    have htop :
        |∑ t : Fin 3,
          ∑ m : Fin (D + 1),
            if (m : ℕ) ≤ v then
              (φ_int (fun _ => 3 + t.val) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
            else 0| ≤
          ((3 * (D + 1) * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
      calc |∑ t : Fin 3,
              ∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => 3 + t.val) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
                else 0|
          ≤ ∑ t : Fin 3,
              |∑ m : Fin (D + 1),
                if (m : ℕ) ≤ v then
                  (φ_int (fun _ => 3 + t.val) (v - (m : ℕ)) : ℤ) * k1D6QTop r D t m x
                else 0| := Finset.abs_sum_le_sum_abs _ _
        _ ≤ ∑ _t : Fin 3,
              (((D + 1) * 1 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) :=
            Finset.sum_le_sum fun t _ =>
              hconv_step (by omega : 3 + t.val ≤ 5) (hq_top_bound x hx t)
        _ = ((3 * (D + 1) * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ : ℕ) : ℤ) := by
            simp only [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            push_cast; ring
    rw [happly]
    refine ((abs_add_le _ _).trans (add_le_add (abs_add_le _ _) (le_refl _))).trans
      ((add_le_add (add_le_add h1 h2) htop).trans ?_)
    have hsq : 1 ≤ (D + 1) ^ 2 := by nlinarith only [hD1]
    have hcoef :
        50 * (D + 1) ^ 3 + 19 * (D + 1) ^ 2 + 3 * (D + 1) ≤ 72 * (D + 1) ^ 3 := by
      nlinarith only [hD1, hsq]
    have hnat :
        50 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
            19 * (D + 1) ^ 2 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
            3 * (D + 1) * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ ≤
          C_img v := by
      dsimp [C_img]
      calc 50 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
              19 * (D + 1) ^ 2 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ +
              3 * (D + 1) * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀
          = (50 * (D + 1) ^ 3 + 19 * (D + 1) ^ 2 + 3 * (D + 1)) *
              (2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) := by ring
        _ ≤ (72 * (D + 1) ^ 3) * (2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) :=
            Nat.mul_le_mul_right _ hcoef
        _ = 72 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ := by ring
    exact_mod_cast hnat
  have hL1_le_C_img :
      ∀ (x : K1D6Vec D), (∀ idx, |x idx| ≤ (b_dom idx : ℤ)) →
        ∀ v : ℕ, |k1D6L1 r D φ_int v x| ≤ (C_img v : ℤ) := by
    intro x hx v
    refine (hL1_bound x hx v).trans ?_
    have h1 : 50 * (D + 1) ^ 2 ≤ 72 * (D + 1) ^ 3 := by
      calc 50 * (D + 1) ^ 2
          ≤ 72 * (D + 1) ^ 2 := Nat.mul_le_mul_right _ (by decide)
        _ = 72 * (D + 1) ^ 2 * 1 := (Nat.mul_one _).symm
        _ ≤ 72 * (D + 1) ^ 2 * (D + 1) := Nat.mul_le_mul_left _ (by omega)
        _ = 72 * (D + 1) ^ 3 := by ring
    have h2 : 2 ^ (4 * M) ≤ 2 ^ (5 * M) := Nat.pow_le_pow_right (by decide) (by omega)
    have hnat :
        50 * (D + 1) ^ 2 * 2 ^ (4 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀ ≤ C_img v := by
      dsimp [C_img]
      exact Nat.mul_le_mul_right X₀
        (Nat.mul_le_mul_right ((2 * M) ^ v)
          (Nat.mul_le_mul_right (r ^ (2 * v)) (Nat.mul_le_mul h1 h2)))
    exact_mod_cast hnat
  -- Step 4: Apply `siegel_weighted_box_int` + `k1_d6_weighted_box_card_lt`
  let κ_idx := ↥(Finset.Ico (D + 1) (O₁ + 1)) ⊕ ↥(Finset.Ico (D + 1) (O₀ + 1))
  let L_sys : κ_idx → K1D6Vec D →ₗ[ℤ] ℤ := fun w =>
    match w with
    | Sum.inl v => k1D6L1 r D φ_int (v : ℕ)
    | Sum.inr v => k1D6L0 r D φ_int (v : ℕ)
  let C_sys : κ_idx → ℕ := fun w =>
    match w with
    | Sum.inl v => C_img (v : ℕ)
    | Sum.inr v => C_img (v : ℕ)
  let A_sys : κ_idx → K1D6Dom D → ℤ :=
    fun w idx => L_sys w (Pi.single idx 1)
  have hC_sys : ∀ w : κ_idx, ∑ idx, (A_sys w idx).natAbs * b_dom idx ≤ C_sys w := by
    intro w
    refine k1_d6_linearMap_natAbs_sum_le_of_box_bound (L_sys w) b_dom (C_sys w) ?_
    cases w with
    | inl v => exact fun x hx => hL1_le_C_img x hx (v : ℕ)
    | inr v => exact fun x hx => hL0_bound x hx (v : ℕ)
  have hcard_lt :
      ∏ w : κ_idx, (2 * C_sys w + 1) < ∏ idx : K1D6Dom D, (b_dom idx + 1) := by
    have hlhs_eq :
        ∏ w : κ_idx, (2 * C_sys w + 1) =
          (∏ v ∈ Finset.Ico (D + 1) (O₁ + 1), (2 * C_img v + 1)) *
            (∏ v ∈ Finset.Ico (D + 1) (O₀ + 1), (2 * C_img v + 1)) := by
      rw [Fintype.prod_sum_type]
      dsimp only [C_sys]
      rw [Finset.prod_coe_sort (Finset.Ico (D + 1) (O₁ + 1)) (fun v => 2 * C_img v + 1),
        Finset.prod_coe_sort (Finset.Ico (D + 1) (O₀ + 1)) (fun v => 2 * C_img v + 1)]
    rw [hlhs_eq]
    exact k1_d6_weighted_box_card_lt hr hM hD1
  obtain ⟨x, hx_ne, hx_bound, hx_vanish⟩ :=
    siegel_weighted_box_int A_sys b_dom C_sys hC_sys hcard_lt
  have hx_L1_zero : ∀ v : ℕ, v ∈ Finset.Ico (D + 1) (O₁ + 1) → k1D6L1 r D φ_int v x = 0 := by
    intro v hv
    have hvan := hx_vanish (Sum.inl ⟨v, hv⟩)
    rwa [← k1_d6_linearMap_apply_eq_sum_single (L_sys (Sum.inl ⟨v, hv⟩)) x] at hvan
  have hx_L0_zero : ∀ v : ℕ, v ∈ Finset.Ico (D + 1) (O₀ + 1) → k1D6L0 r D φ_int v x = 0 := by
    intro v hv
    have hvan := hx_vanish (Sum.inr ⟨v, hv⟩)
    rwa [← k1_d6_linearMap_apply_eq_sum_single (L_sys (Sum.inr ⟨v, hv⟩)) x] at hvan
  -- Step 5: Construct the 6 integer polynomials `P : Fin 6 → Polynomial ℤ` via `r^{2D - 2v}`
  let q_all : Fin 6 → Fin (D + 1) → ℤ :=
    fun s v =>
      k1D6QAllMap (k1D6Q0 r D φ_int) (k1D6Q1 r D φ_int) (k1D6Q2 r D φ_int)
        (k1D6QTop r D) s v x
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
  -- (2) Nonzero polynomial in free tiers `s ∈ {2, 3, 4, 5}`
  have hP_ne_free : ∃ s : Fin 6, 2 ≤ s.val ∧ P s ≠ 0 := by
    have ⟨idx, hidx_ne⟩ : ∃ idx : K1D6Dom D, x idx ≠ 0 := by
      by_contra hall0
      simp only [not_exists, not_ne_iff] at hall0
      exact hx_ne (funext hall0)
    rcases idx with ⟨t, m⟩ | m2
    · refine ⟨k1D6TopIdx t, by dsimp [k1D6TopIdx]; omega, ?_⟩
      intro hP0
      have hcoeff0 := congr_arg (fun f => f.coeff (m : ℕ)) hP0
      dsimp [P] at hcoeff0
      rw [coeff_sum_fin_C_mul_X_pow] at hcoeff0
      simp only [m.isLt, ↓reduceDIte] at hcoeff0
      have hq_eq : q_all (k1D6TopIdx t) m = (r : ℤ) ^ (2 * (m : ℕ)) * x (Sum.inl (t, m)) := by
        dsimp only [q_all]
        rw [k1D6QAllMap_top]
        unfold k1D6QTop
        simp
      dsimp [p_coeff] at hcoeff0
      rw [hq_eq] at hcoeff0
      have hr_ne1 : (r : ℤ) ^ (2 * D - 2 * (m : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
      have hr_ne2 : (r : ℤ) ^ (2 * (m : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
      have hx0 : x (Sum.inl (t, m)) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left hr_ne1)).resolve_left hr_ne2
      exact hidx_ne hx0
    · have hm2_mem := Finset.mem_Ico.mp m2.2
      have hm2_not_lt : ¬ (m2 : ℕ) < (3 * D) / 5 + 1 := by omega
      let m : Fin (D + 1) := ⟨(m2 : ℕ), hm2_mem.2⟩
      refine ⟨2, by decide, ?_⟩
      intro hP0
      have hcoeff0 := congr_arg (fun f => f.coeff (m : ℕ)) hP0
      dsimp [P] at hcoeff0
      rw [coeff_sum_fin_C_mul_X_pow] at hcoeff0
      simp only [m.isLt, ↓reduceDIte] at hcoeff0
      have hq_eq : q_all 2 m = (r : ℤ) ^ (2 * (m : ℕ)) * x (Sum.inr m2) := by
        dsimp only [q_all]
        rw [k1D6QAllMap_two]
        unfold k1D6Q2
        dsimp only [m]
        simp only [hm2_not_lt, ↓reduceDIte, LinearMap.smul_apply, smul_eq_mul,
          LinearMap.proj_apply]
      dsimp [p_coeff] at hcoeff0
      rw [hq_eq] at hcoeff0
      have hr_ne1 : (r : ℤ) ^ (2 * D - 2 * (m : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
      have hr_ne2 : (r : ℤ) ^ (2 * (m : ℕ)) ≠ 0 := pow_ne_zero _ (by omega)
      have hx0 : x (Sum.inr m2) = 0 :=
        (mul_eq_zero.mp ((mul_eq_zero.mp hcoeff0).resolve_left hr_ne1)).resolve_left hr_ne2
      exact hidx_ne hx0
  -- (3) Uniform coefficient bound `|[z^v] P_s| ≤ B₀ * (2M)^v` with `B₀ = 1024^M * (8 * r^4)^D`
  have hq_all_bound :
      ∀ (s : Fin 6) (v : Fin (D + 1)), |q_all s v| ≤ (C_img (v : ℕ) : ℤ) := by
    intro s v
    dsimp only [q_all, k1D6QAllMap]
    split_ifs with hs0 hs1 hs2
    · unfold k1D6Q0; rw [LinearMap.neg_apply, abs_neg]; exact hL0_bound x hx_bound (v : ℕ)
    · unfold k1D6Q1; rw [LinearMap.neg_apply, abs_neg]; exact hL1_le_C_img x hx_bound (v : ℕ)
    · refine (hq2_bound x hx_bound v).trans ?_
      have h1 : 19 * (D + 1) ≤ 72 * (D + 1) ^ 3 := by
        have hsq : 1 ≤ (D + 1) ^ 2 := Nat.one_le_pow 2 (D + 1) (by omega)
        calc 19 * (D + 1)
            ≤ 72 * (D + 1) := Nat.mul_le_mul_right _ (by decide)
          _ = 72 * (D + 1) * 1 := (Nat.mul_one _).symm
          _ ≤ 72 * (D + 1) * (D + 1) ^ 2 := Nat.mul_le_mul_left _ hsq
          _ = 72 * (D + 1) ^ 3 := by ring
      have h2 : 2 ^ (3 * M) ≤ 2 ^ (5 * M) := Nat.pow_le_pow_right (by decide) (by omega)
      have hnat :
          19 * (D + 1) * 2 ^ (3 * M) * r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀ ≤
            C_img (v : ℕ) := by
        dsimp [C_img]
        exact Nat.mul_le_mul_right X₀
          (Nat.mul_le_mul_right ((2 * M) ^ (v : ℕ))
            (Nat.mul_le_mul_right (r ^ (2 * (v : ℕ))) (Nat.mul_le_mul h1 h2)))
      exact_mod_cast hnat
    · refine (hq_top_bound x hx_bound _ v).trans ?_
      have h1 : 1 ≤ 72 * (D + 1) ^ 3 * 2 ^ (5 * M) :=
        Nat.mul_pos
          (Nat.mul_pos (by decide) (Nat.one_le_pow 3 (D + 1) (by omega)))
          (Nat.one_le_pow (5 * M) 2 (by decide))
      have hnat :
          1 * r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀ ≤ C_img (v : ℕ) := by
        dsimp [C_img]
        calc 1 * r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀
            = 1 * (r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀) := by ring
          _ ≤ (72 * (D + 1) ^ 3 * 2 ^ (5 * M)) *
                (r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀) := Nat.mul_le_mul_right _ h1
          _ = 72 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * (v : ℕ)) * (2 * M) ^ (v : ℕ) * X₀ := by
              ring
      exact_mod_cast hnat
  let B₀_nat : ℕ := 72 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * D) * X₀
  have hB₀_nat_le_B₀ : (B₀_nat : ℝ) ≤ B₀ := by
    have hB₀_nat_le : B₀_nat ≤ 1024 ^ M * (8 * r ^ 4) ^ D := by
      have h1024 : 2 ^ (5 * M) * 2 ^ (5 * M) = 1024 ^ M := by
        rw [pow_mul, ← mul_pow]
        norm_num
      have hr4 : r ^ (2 * D) * r ^ (2 * D) = (r ^ 4) ^ D := by
        rw [← pow_add, ← pow_mul]
        congr 1; omega
      have hB₀_eq : B₀_nat = (15552 * (D + 1) ^ 6) * 1024 ^ M * (r ^ 4) ^ D := by
        dsimp [B₀_nat, X₀]
        calc 72 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * D) *
                (216 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * D))
            = (15552 * (D + 1) ^ 6) * (2 ^ (5 * M) * 2 ^ (5 * M)) *
                (r ^ (2 * D) * r ^ (2 * D)) := by ring
          _ = (15552 * (D + 1) ^ 6) * 1024 ^ M * (r ^ 4) ^ D := by rw [h1024, hr4]
      rw [hB₀_eq]
      calc (15552 * (D + 1) ^ 6) * 1024 ^ M * (r ^ 4) ^ D
          ≤ 8 ^ D * 1024 ^ M * (r ^ 4) ^ D :=
            Nat.mul_le_mul_right ((r ^ 4) ^ D)
              (Nat.mul_le_mul_right (1024 ^ M) (k1_d6_poly_factor_le_eight_pow hD))
        _ = 1024 ^ M * (8 ^ D * (r ^ 4) ^ D) := by ring
        _ = 1024 ^ M * (8 * r ^ 4) ^ D := by rw [← mul_pow]
    have hR : (B₀_nat : ℝ) ≤ ((1024 ^ M * (8 * r ^ 4) ^ D : ℕ) : ℝ) := by
      exact_mod_cast hB₀_nat_le
    refine hR.trans (le_of_eq ?_)
    dsimp [B₀]
    push_cast
    rfl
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
                    (72 * (D + 1) ^ 3 * 2 ^ (5 * M) * r ^ (2 * v) * (2 * M) ^ v * X₀) =
                  72 * (D + 1) ^ 3 * 2 ^ (5 * M) * (r ^ (2 * D - 2 * v) * r ^ (2 * v)) *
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
      ∀ (t_tier : Fin 6) (m : ℕ),
        ((r ^ (2 * m) : ℕ) : ℚ) *
            PowerSeries.coeff m (kummerJetSeries r B E P (E t_tier)) =
          ((r ^ (2 * D) : ℕ) : ℚ) *
            ((∑ s : Fin 6,
              (Nat.choose s.val t_tier.val : ℤ) *
                ∑ v : Fin (D + 1),
                  if (v : ℕ) ≤ m then
                    q_all s v * (φ_int (fun _ => s.val - t_tier.val) (m - (v : ℕ)) : ℤ)
                  else 0 : ℤ) : ℚ) := by
    intro t_tier m
    have hterm :
        ∀ s : Fin 6,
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
        multiBinom_k1Deg5Exponents s t_tier
      have hdiff_eq : (fun j : Fin 1 => E s j - E t_tier j) = (fun _ : Fin 1 => s.val - t_tier.val) :=
        rfl
      rw [hmb_eq, hdiff_eq, PowerSeries.coeff_smul, smul_eq_mul, k1_d6_coeff_poly_fin_sum_mul_ps,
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
      ∀ (t_tier : Fin 6) (m : ℕ),
        (∑ s : Fin 6,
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
  -- Step 7: Prove all 3 vanishing-order conditions (`t = 2`, `t = 1`, `t = 0`)
  have hv0 : (0 : Fin 6).val = 0 := rfl
  have hv1 : (1 : Fin 6).val = 1 := rfl
  have hv2 : (2 : Fin 6).val = 2 := rfl
  have hvanish_tier2 :
      ∀ m < O₂ + 1, PowerSeries.coeff m (kummerJetSeries r B E P (E 2)) = 0 := by
    intro m hmO2
    have hmD : m < D + 1 := by omega
    refine hjet_eq_zero_of_int_sum 2 m ?_
    rw [k1_d6_sum_fin6_tiers, hv0, hv1, hv2]
    simp only [k1D6TopIdx_val]
    have hc0 : (Nat.choose 0 2 : ℤ) = 0 := by decide
    have hc1 : (Nat.choose 1 2 : ℤ) = 0 := by decide
    have hc2 : (Nat.choose 2 2 : ℤ) = 1 := by decide
    rw [hc0, hc1, hc2]
    simp only [zero_mul, zero_add, one_mul, Nat.sub_self]
    have h2 :
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 2 v * (φ_int (fun _ => 0) (m - (v : ℕ)) : ℤ) else 0) =
        -k1D6L2 r D φ_int m x := by
      rw [hsum_mul_φ_zero]
      simp only [hmD, ↓reduceDIte]
      dsimp only [q_all]
      rw [k1D6QAllMap_two]
      unfold k1D6Q2
      have hm_lt : m < (3 * D) / 5 + 1 := hmO2
      simp [hm_lt]
    have htop :
        (∑ t : Fin 3,
          (Nat.choose (3 + t.val) 2 : ℤ) *
            ∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all (k1D6TopIdx t) v *
                  (φ_int (fun _ => (3 + t.val) - 2) (m - (v : ℕ)) : ℤ)
              else 0) = k1D6L2 r D φ_int m x := by
      unfold k1D6L2
      simp only [LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      refine Finset.sum_congr rfl fun t _ => ?_
      congr 1
      refine Finset.sum_congr rfl fun v _ => ?_
      split_ifs with hvm
      · rw [LinearMap.smul_apply, smul_eq_mul]
        dsimp only [q_all]
        rw [k1D6QAllMap_top]
        exact mul_comm _ _
      · rfl
    rw [h2, htop]
    ring
  have hvanish_tier1 :
      ∀ m < O₁ + 1, PowerSeries.coeff m (kummerJetSeries r B E P (E 1)) = 0 := by
    intro m hmO1
    refine hjet_eq_zero_of_int_sum 1 m ?_
    rw [k1_d6_sum_fin6_tiers, hv0, hv1, hv2]
    simp only [k1D6TopIdx_val]
    have hc0 : (Nat.choose 0 1 : ℤ) = 0 := by decide
    have hc1 : (Nat.choose 1 1 : ℤ) = 1 := by decide
    have hsub21 : 2 - 1 = 1 := rfl
    rw [hc0, hc1, hsub21]
    simp only [zero_mul, zero_add, one_mul, Nat.sub_self]
    have h1 :
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 1 v * (φ_int (fun _ => 0) (m - (v : ℕ)) : ℤ) else 0) =
        if hmD : m < D + 1 then -k1D6L1 r D φ_int m x else 0 := by
      rw [hsum_mul_φ_zero]
      split_ifs with hmD
      · dsimp only [q_all]
        rw [k1D6QAllMap_one]
        unfold k1D6Q1
        rfl
      · rfl
    have h2_top :
        (Nat.choose 2 1 : ℤ) *
          (∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then
              q_all 2 v * (φ_int (fun _ => 1) (m - (v : ℕ)) : ℤ)
            else 0) +
        (∑ t : Fin 3,
          (Nat.choose (3 + t.val) 1 : ℤ) *
            ∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all (k1D6TopIdx t) v *
                  (φ_int (fun _ => (3 + t.val) - 1) (m - (v : ℕ)) : ℤ)
              else 0) = k1D6L1 r D φ_int m x := by
      unfold k1D6L1
      simp only [LinearMap.add_apply, LinearMap.sum_apply, LinearMap.smul_apply, smul_eq_mul]
      congr 1
      · congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvm
        · rw [LinearMap.smul_apply, smul_eq_mul]
          dsimp only [q_all]
          rw [k1D6QAllMap_two]
          exact mul_comm _ _
        · rfl
      · refine Finset.sum_congr rfl fun t _ => ?_
        congr 1
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvm
        · rw [LinearMap.smul_apply, smul_eq_mul]
          dsimp only [q_all]
          rw [k1D6QAllMap_top]
          exact mul_comm _ _
        · rfl
    rw [add_assoc, h1, h2_top]
    split_ifs with hmD
    · ring
    · rw [zero_add]
      exact hx_L1_zero m (Finset.mem_Ico.mpr ⟨by omega, hmO1⟩)
  have hvanish_tier0 :
      ∀ m < O₀ + 1, PowerSeries.coeff m (kummerJetSeries r B E P (E 0)) = 0 := by
    intro m hmO0
    refine hjet_eq_zero_of_int_sum 0 m ?_
    have hch0 :
        ∀ s : Fin 6,
          (Nat.choose s.val (0 : Fin 6).val : ℤ) *
            (∑ v : Fin (D + 1),
              if (v : ℕ) ≤ m then
                q_all s v * (φ_int (fun _ => s.val - (0 : Fin 6).val) (m - (v : ℕ)) : ℤ)
              else 0) =
          ∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then q_all s v * (φ_int (fun _ => s.val) (m - (v : ℕ)) : ℤ) else 0 := by
      intro s
      simp
    simp only [hch0]
    rw [k1_d6_sum_fin6_tiers, hv0, hv1, hv2]
    simp only [k1D6TopIdx_val]
    have h0 :
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 0 v * (φ_int (fun _ => 0) (m - (v : ℕ)) : ℤ) else 0) =
        if hmD : m < D + 1 then -k1D6L0 r D φ_int m x else 0 := by
      rw [hsum_mul_φ_zero]
      split_ifs with hmD
      · dsimp only [q_all]
        rw [k1D6QAllMap_zero]
        unfold k1D6Q0
        rfl
      · rfl
    have h12_top :
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 1 v * (φ_int (fun _ => 1) (m - (v : ℕ)) : ℤ) else 0) +
        (∑ v : Fin (D + 1),
          if (v : ℕ) ≤ m then q_all 2 v * (φ_int (fun _ => 2) (m - (v : ℕ)) : ℤ) else 0) +
        (∑ t : Fin 3,
          ∑ v : Fin (D + 1),
            if (v : ℕ) ≤ m then
              q_all (k1D6TopIdx t) v * (φ_int (fun _ => 3 + t.val) (m - (v : ℕ)) : ℤ)
            else 0) = k1D6L0 r D φ_int m x := by
      unfold k1D6L0
      simp only [LinearMap.add_apply, LinearMap.sum_apply]
      congr 1
      · congr 1
        · refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs with hvm
          · rw [LinearMap.smul_apply, smul_eq_mul]
            dsimp only [q_all]
            rw [k1D6QAllMap_one]
            exact mul_comm _ _
          · rfl
        · refine Finset.sum_congr rfl fun v _ => ?_
          split_ifs with hvm
          · rw [LinearMap.smul_apply, smul_eq_mul]
            dsimp only [q_all]
            rw [k1D6QAllMap_two]
            exact mul_comm _ _
          · rfl
      · refine Finset.sum_congr rfl fun t _ => ?_
        refine Finset.sum_congr rfl fun v _ => ?_
        split_ifs with hvm
        · rw [LinearMap.smul_apply, smul_eq_mul]
          dsimp only [q_all]
          rw [k1D6QAllMap_top]
          exact mul_comm _ _
        · rfl
    have reassoc4 : ∀ a b c d : ℤ, a + b + c + d = a + (b + c + d) := by intros; ring
    rw [reassoc4, h0, h12_top]
    split_ifs with hmD
    · ring
    · rw [zero_add]
      exact hx_L0_zero m (Finset.mem_Ico.mpr ⟨by omega, hmO0⟩)
  exact ⟨P, hP_deg, hP_ne_free, hP_coeff_bound,
    hvanish_tier2, hvanish_tier1, hvanish_tier0⟩

end PadeLean
