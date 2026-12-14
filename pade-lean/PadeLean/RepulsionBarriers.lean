import PadeLean.JetKummerBreakthrough
import PadeLean.PowerSeriesBridge

namespace PadeLean

open Finset Polynomial

/-!
# Shift-Window Wide/Narrow Tuple Repulsion Barriers and `r = 2` Kummer Power Collapse

This module proves unconditional structural lower barriers for shift-window `M = N^θ`
wide/narrow `(k + 1)`-tuple repulsion arguments on `[N, 2N)` and formalizes the exact
`r = 2` Kummer square-collapse obstructions:

1. **Wide/Narrow Repulsion Functional Lower Bound (`wide_narrow_sum_ge_rpow`,
   `wide_narrow_sum_ge_sqrt`, `nagata_coupled_wide_narrow_ge_rpow`,
   `nagata_coupled_wide_narrow_ge_two_thirds`)**:
   For every `k ≥ 1`, `N ≥ 1`, `M > 0`, and per-shift narrow fiber bound `R_max ≥ 1`,
   `N / M + M^k * R_max ≥ N^{k / (k + 1)} ≥ N^{1 / 2}`.
   Moreover, whenever single-center Wronskian root-multiplicity + Nagata `T(z)^a` denominator
   control forces `M ≤ R_max`, `N / M + M^k * R_max ≥ N^{(k + 1) / (k + 2)} ≥ N^{2 / 3}`
   (and `≥ N^{4 / 5}` for `k ≥ 3`).

2. **Explicit Erdős–Turán (1941) Modular-Parabola Sidon Witness Set (`erdosTuranSidonSet`,
   `erdosTuranFn_diff_inj`, `erdosTuranSidonSet_shift_fiber_card_le_one`,
   `shift_repulsion_sqrt_lower_barrier`)**:
   Constructs inside a single residue class modulo `r` in `[N, 2N)` an explicit subset `S`
   of cardinality `≥ (1 / (4 * √(2r))) * N^{1/2}` whose shift fibers
   `{n ∈ S : ∀ i : Fin k, n - β i ∈ S}` have cardinality `≤ 1` simultaneously for **all**
   `k ≥ 1` and **all** shift tuples `β` with `β 0 ≥ 1` (independent of any window `M`).

3. **Nagata Derivative-Denominator Window Ceiling (`nagata_window_ceiling_ge_two_thirds`,
   `nagata_window_ceiling_d2_ge_four_fifths`)**:
   Whenever `θ ≤ 1 / (k + 2)` (`k ≥ 1`), `1 - θ ≥ 2 / 3 > 1 / 2` (and `1 - θ ≥ 4 / 5`
   for `k ≥ 3`).

4. **Concrete `r = 2` Kummer Power Collapse (`r2_kummer_square_poly_relation`,
   `r2_k1_three_monomials_lin_dep`, `r2_kummerSeries_parity_collapse`,
   `r2_kummer_lin_dep_of_card_gt_two_pow`, `r2_quadratic_jet_10_monomials_lin_dep`)**:
   Proves that at `r = 2`, `(∏_{j=1}^{β-1} (1 - j X)) * ω_β(X)^2 = 1` in `PowerSeries ℚ`,
   collapsing every multivariate Kummer monomial `Φ_e` modulo `ℚ(X)^×` to its parity vector
   `e mod 2 ∈ {0, 1}^k` (span dimension `≤ 2^k`), and exhibiting explicit nontrivial
   `ℚ[X]`-linear dependencies for `{1, ω_β, ω_β^2}` (`k = 1`) and for the 10-monomial
   Quadratic Jet-Padé basis `quadraticJet10Exponents` (`k = 3`).
-/

/-! ## Section 1: Wide/Narrow Repulsion Functional Algebraic Lower Bounds -/

/-- **Wide/Narrow Repulsion Functional Lower Bound (`wide_narrow_sum_ge_rpow`)**:
For any tuple arity `k ≥ 1`, dyadic scale `N ≥ 1`, shift window `M > 0`, and per-shift
narrow fiber bound `R_max ≥ 1`,
`N^{k / (k + 1)} ≤ N / M + M^k * R_max`. -/
theorem wide_narrow_sum_ge_rpow (k N : ℕ) (_hk : 1 ≤ k) (hN : 1 ≤ N)
    (M R_max : ℝ) (hM : 0 < M) (hR : 1 ≤ R_max) :
    (N : ℝ) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) ≤ (N : ℝ) / M + M ^ k * R_max := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hN_pos : (0 : ℝ) < (N : ℝ) := lt_of_lt_of_le zero_lt_one hN1
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hk1_ne : ((k + 1 : ℕ) : ℝ) ≠ 0 := ne_of_gt hk1_pos
  set M₀ : ℝ := (N : ℝ) ^ ((1 : ℝ) / ((k + 1 : ℕ) : ℝ))
  have hM₀_pos : 0 < M₀ := Real.rpow_pos_of_pos hN_pos _
  rcases le_or_gt M₀ M with h_ge | h_lt
  · have hM₀_pow : M₀ ^ k = (N : ℝ) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) := by
      dsimp [M₀]
      rw [← Real.rpow_natCast, ← Real.rpow_mul (le_of_lt hN_pos)]
      congr 1
      field_simp [hk1_ne]
    have hpow_le : M₀ ^ k ≤ M ^ k :=
      pow_le_pow_left₀ (le_of_lt hM₀_pos) h_ge k
    have hMk_nn : 0 ≤ M ^ k := pow_nonneg (le_of_lt hM) k
    have hmul_le : M ^ k ≤ M ^ k * R_max := le_mul_of_one_le_right hMk_nn hR
    have hdiv_nn : 0 ≤ (N : ℝ) / M := div_nonneg (le_of_lt hN_pos) (le_of_lt hM)
    linarith [hM₀_pow, hpow_le, hmul_le, hdiv_nn]
  · have hprod : (N : ℝ) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) * M₀ = (N : ℝ) := by
      dsimp [M₀]
      rw [← Real.rpow_add hN_pos]
      have hexp : (k : ℝ) / ((k + 1 : ℕ) : ℝ) + (1 : ℝ) / ((k + 1 : ℕ) : ℝ) = 1 := by
        field_simp [hk1_ne]
        push_cast
        ring
      rw [hexp, Real.rpow_one]
    have hN_div_M₀ : (N : ℝ) ^ ((k : ℝ) / ((k + 1 : ℕ) : ℝ)) = (N : ℝ) / M₀ := by
      rw [eq_div_iff (ne_of_gt hM₀_pos)]
      exact hprod
    have hdiv_le : (N : ℝ) / M₀ ≤ (N : ℝ) / M :=
      div_le_div_of_nonneg_left (le_of_lt hN_pos) hM (le_of_lt h_lt)
    have hnar_nn : 0 ≤ M ^ k * R_max :=
      mul_nonneg (pow_nonneg (le_of_lt hM) k) (le_trans zero_le_one hR)
    linarith [hN_div_M₀, hdiv_le, hnar_nn]

/-- **Universal `N^{1/2}` Lower Barrier for Wide/Narrow Tuple Sums (`wide_narrow_sum_ge_sqrt`)**:
For every `k ≥ 1`, `N ≥ 1`, `M > 0`, and `R_max ≥ 1`,
`N^{1 / 2} ≤ N / M + M^k * R_max`. -/
theorem wide_narrow_sum_ge_sqrt (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (M R_max : ℝ) (hM : 0 < M) (hR : 1 ≤ R_max) :
    (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / M + M ^ k * R_max := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk_R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk1_pos : (0 : ℝ) < ((k + 1 : ℕ) : ℝ) := by positivity
  have hexp : (1 : ℝ) / 2 ≤ (k : ℝ) / ((k + 1 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 2) hk1_pos]
    push_cast
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le hN1 hexp).trans
    (wide_narrow_sum_ge_rpow k N hk hN M R_max hM hR)

/-- **Nagata-Coupled Functional Lower Bound (`nagata_coupled_wide_narrow_ge_rpow`)**:
When root-multiplicity pigeonhole + Nagata derivative-denominator control forces `M ≤ R_max`,
the wide/narrow functional satisfies `N^{(k + 1) / (k + 2)} ≤ N / M + M^k * R_max`. -/
theorem nagata_coupled_wide_narrow_ge_rpow (k N : ℕ) (hN : 1 ≤ N)
    (M R_max : ℝ) (hM : 0 < M) (hMR : M ≤ R_max) :
    (N : ℝ) ^ (((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ)) ≤ (N : ℝ) / M + M ^ k * R_max := by
  have hbase := wide_narrow_sum_ge_rpow (k + 1) N (by omega) hN M 1 hM le_rfl
  have hnar : M ^ (k + 1) * (1 : ℝ) ≤ M ^ k * R_max := by
    rw [mul_one, pow_succ]
    exact mul_le_mul_of_nonneg_left hMR (pow_nonneg (le_of_lt hM) k)
  have hcast : ((k + 1 + 1 : ℕ) : ℝ) = ((k + 2 : ℕ) : ℝ) := by
    push_cast
    ring
  rw [hcast] at hbase
  linarith [hbase, hnar]

/-- **Nagata-Coupled `N^{2/3}` Lower Bound (`nagata_coupled_wide_narrow_ge_two_thirds`)**:
For every `k ≥ 1`, `N ≥ 1`, `M > 0`, and `M ≤ R_max`,
`N^{2 / 3} ≤ N / M + M^k * R_max`. -/
theorem nagata_coupled_wide_narrow_ge_two_thirds (k N : ℕ) (hk : 1 ≤ k) (hN : 1 ≤ N)
    (M R_max : ℝ) (hM : 0 < M) (hMR : M ≤ R_max) :
    (N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) / M + M ^ k * R_max := by
  have hN1 : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN
  have hk_R : (1 : ℝ) ≤ (k : ℝ) := by exact_mod_cast hk
  have hk2_pos : (0 : ℝ) < ((k + 2 : ℕ) : ℝ) := by positivity
  have hexp : (2 : ℝ) / 3 ≤ ((k + 1 : ℕ) : ℝ) / ((k + 2 : ℕ) : ℝ) := by
    rw [div_le_div_iff₀ (by norm_num : (0 : ℝ) < 3) hk2_pos]
    push_cast
    linarith
  exact (Real.rpow_le_rpow_of_exponent_le hN1 hexp).trans
    (nagata_coupled_wide_narrow_ge_rpow k N hN M R_max hM hMR)

/-! ## Section 2: Explicit Erdős–Turán (1941) Modular-Parabola Sidon Witness Set -/

/-- Erdős–Turán (1941) modular-parabola Sidon map `f_p(j) = 2 p j + (j^2 mod p)`. -/
def erdosTuranFn (p j : ℕ) : ℕ :=
  2 * p * j + (j ^ 2) % p

/-- Explicit single-residue-class mod-`r` Erdős–Turán witness set inside `[N, 2N)`:
`S_{N, r, p} = {N + r * (2 p j + (j^2 mod p)) : 0 ≤ j < p}`. -/
def erdosTuranSidonSet (N r p : ℕ) : Finset ℕ :=
  (Finset.range p).image (fun j => N + r * erdosTuranFn p j)

/-- `erdosTuranFn p` is strictly increasing on all of `ℕ` whenever `1 ≤ p`. -/
theorem erdosTuranFn_strictMono {p : ℕ} (hp : 1 ≤ p) :
    StrictMono (erdosTuranFn p) := by
  intro i j hij
  unfold erdosTuranFn
  have hmod : (i ^ 2) % p < p := Nat.mod_lt _ hp
  have hmul : 2 * p * (i + 1) ≤ 2 * p * j :=
    Nat.mul_le_mul_left (2 * p) hij
  rw [Nat.mul_add, mul_one] at hmul
  omega

/-- Exact cardinality `(erdosTuranSidonSet N r p).card = p` for `1 ≤ r` and `1 ≤ p`. -/
theorem erdosTuranSidonSet_card (N r p : ℕ) (hr : 1 ≤ r) (hp : 1 ≤ p) :
    (erdosTuranSidonSet N r p).card = p := by
  unfold erdosTuranSidonSet
  have hinj : Function.Injective (fun j => N + r * erdosTuranFn p j) := by
    intro i j hij
    have hmul : r * erdosTuranFn p i = r * erdosTuranFn p j :=
      Nat.add_left_cancel hij
    have hfn : erdosTuranFn p i = erdosTuranFn p j :=
      Nat.mul_left_cancel hr hmul
    exact (erdosTuranFn_strictMono hp).injective hfn
  rw [Finset.card_image_of_injective _ hinj, Finset.card_range]

/-- Whenever `1 ≤ r`, `1 ≤ p`, and `2 * r * p^2 ≤ N`, `erdosTuranSidonSet N r p ⊆ [N, 2N)`. -/
theorem erdosTuranSidonSet_subset_Ico {N r p : ℕ}
    (_hr : 1 ≤ r) (hp : 1 ≤ p) (hNp : 2 * r * p ^ 2 ≤ N) :
    erdosTuranSidonSet N r p ⊆ Finset.Ico N (2 * N) := by
  intro n hn
  unfold erdosTuranSidonSet at hn
  obtain ⟨j, hj_mem, rfl⟩ := Finset.mem_image.mp hn
  have hjp : j < p := Finset.mem_range.mp hj_mem
  have hmod : (j ^ 2) % p < p := Nat.mod_lt _ hp
  have hfn_lt : erdosTuranFn p j < 2 * p ^ 2 := by
    unfold erdosTuranFn
    have hmul : 2 * p * (j + 1) ≤ 2 * p * p := Nat.mul_le_mul_left (2 * p) hjp
    nlinarith
  have hr_lt : r * erdosTuranFn p j < N := by
    rcases Nat.eq_zero_or_pos r with rfl | hr_pos
    · simp at hNp ⊢
      nlinarith
    · calc r * erdosTuranFn p j
          < r * (2 * p ^ 2) := Nat.mul_lt_mul_of_pos_left hfn_lt hr_pos
        _ = 2 * r * p ^ 2 := by ring
        _ ≤ N := hNp
  exact Finset.mem_Ico.mpr ⟨Nat.le_add_right N _, by omega⟩

/-- Every element of `erdosTuranSidonSet N r p` lies in the fixed residue class `N mod r`. -/
theorem erdosTuranSidonSet_mod_eq (N r p : ℕ) :
    ∀ n ∈ erdosTuranSidonSet N r p, n % r = N % r := by
  intro n hn
  unfold erdosTuranSidonSet at hn
  obtain ⟨j, _, rfl⟩ := Finset.mem_image.mp hn
  exact Nat.add_mul_mod_self_left N r (erdosTuranFn p j)

/-- **Sidon / Unique Positive Difference Theorem (`erdosTuranFn_diff_inj`)**:
For any odd prime `p > 2`, distinct pairs `(i₁, j₁)` and `(i₂, j₂)` in `{0, ..., p - 1}`
with `i₁ < j₁` and `i₂ < j₂` have distinct positive differences `f_p(j) - f_p(i)`. -/
theorem erdosTuranFn_diff_inj {p i₁ j₁ i₂ j₂ : ℕ}
    (hp : Nat.Prime p) (hp_odd : 2 < p)
    (hij₁ : i₁ < j₁) (hj₁ : j₁ < p)
    (hij₂ : i₂ < j₂) (hj₂ : j₂ < p)
    (hdiff : erdosTuranFn p j₁ - erdosTuranFn p i₁ =
             erdosTuranFn p j₂ - erdosTuranFn p i₂) :
    i₁ = i₂ ∧ j₁ = j₂ := by
  have hp1 : 1 ≤ p := hp.one_lt.le
  have hle₁ : erdosTuranFn p i₁ ≤ erdosTuranFn p j₁ :=
    le_of_lt (erdosTuranFn_strictMono hp1 hij₁)
  have hle₂ : erdosTuranFn p i₂ ≤ erdosTuranFn p j₂ :=
    le_of_lt (erdosTuranFn_strictMono hp1 hij₂)
  have hdiffZ :
      (erdosTuranFn p j₁ : ℤ) - (erdosTuranFn p i₁ : ℤ) =
        (erdosTuranFn p j₂ : ℤ) - (erdosTuranFn p i₂ : ℤ) := by
    zify [hle₁, hle₂] at hdiff
    exact hdiff
  unfold erdosTuranFn at hdiffZ
  push_cast at hdiffZ
  have hrj₁ : (0 : ℤ) ≤ ((j₁ ^ 2 % p : ℕ) : ℤ) ∧ ((j₁ ^ 2 % p : ℕ) : ℤ) < (p : ℤ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt (j₁ ^ 2) hp.pos⟩
  have hri₁ : (0 : ℤ) ≤ ((i₁ ^ 2 % p : ℕ) : ℤ) ∧ ((i₁ ^ 2 % p : ℕ) : ℤ) < (p : ℤ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt (i₁ ^ 2) hp.pos⟩
  have hrj₂ : (0 : ℤ) ≤ ((j₂ ^ 2 % p : ℕ) : ℤ) ∧ ((j₂ ^ 2 % p : ℕ) : ℤ) < (p : ℤ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt (j₂ ^ 2) hp.pos⟩
  have hri₂ : (0 : ℤ) ≤ ((i₂ ^ 2 % p : ℕ) : ℤ) ∧ ((i₂ ^ 2 % p : ℕ) : ℤ) < (p : ℤ) :=
    ⟨Nat.cast_nonneg _, by exact_mod_cast Nat.mod_lt (i₂ ^ 2) hp.pos⟩
  set δ : ℤ := ((j₁ : ℤ) - (i₁ : ℤ)) - ((j₂ : ℤ) - (i₂ : ℤ))
  have h2pδ :
      2 * (p : ℤ) * δ =
        (((j₂ ^ 2 % p : ℕ) : ℤ) - ((i₂ ^ 2 % p : ℕ) : ℤ)) -
          (((j₁ ^ 2 % p : ℕ) : ℤ) - ((i₁ ^ 2 % p : ℕ) : ℤ)) := by
    dsimp [δ]
    linarith only [hdiffZ]
  have hδ_zero : δ = 0 := by
    by_cases hpos : 1 ≤ δ
    · nlinarith only [h2pδ, hpos, hrj₁.1, hrj₁.2, hri₁.1, hri₁.2, hrj₂.1, hrj₂.2, hri₂.1, hri₂.2]
    · by_cases hneg : δ ≤ -1
      · nlinarith only [h2pδ, hneg, hrj₁.1, hrj₁.2, hri₁.1, hri₁.2, hrj₂.1, hrj₂.2, hri₂.1, hri₂.2]
      · omega
  set d : ℕ := j₁ - i₁
  have hd_pos : 1 ≤ d := by dsimp [d]; omega
  have hd_lt : d < p := by dsimp [d]; omega
  have hj₁_eq : j₁ = i₁ + d := by dsimp [d]; omega
  have hj₂_eq : j₂ = i₂ + d := by
    have : (j₁ : ℤ) - (i₁ : ℤ) = (j₂ : ℤ) - (i₂ : ℤ) := by
      dsimp [δ] at hδ_zero
      omega
    dsimp [d]
    omega
  have hrem_eq :
      ((j₁ ^ 2 % p : ℕ) : ℤ) - ((i₁ ^ 2 % p : ℕ) : ℤ) =
        ((j₂ ^ 2 % p : ℕ) : ℤ) - ((i₂ ^ 2 % p : ℕ) : ℤ) := by
    rw [hδ_zero, mul_zero] at h2pδ
    linarith only [h2pδ]
  have hmod_id : ∀ m : ℕ, ((m ^ 2 % p : ℕ) : ℤ) = (m : ℤ) ^ 2 - (p : ℤ) * ((m ^ 2 / p : ℕ) : ℤ) := by
    intro m
    have hdm : p * (m ^ 2 / p) + m ^ 2 % p = m ^ 2 := Nat.div_add_mod (m ^ 2) p
    have hdmZ : (p : ℤ) * ((m ^ 2 / p : ℕ) : ℤ) + ((m ^ 2 % p : ℕ) : ℤ) = (m : ℤ) ^ 2 := by
      exact_mod_cast hdm
    linarith only [hdmZ]
  rw [hmod_id j₁, hmod_id i₁, hmod_id j₂, hmod_id i₂] at hrem_eq
  have hpoly_dvd :
      (p : ℤ) ∣ 2 * (d : ℤ) * ((i₁ : ℤ) - (i₂ : ℤ)) := by
    refine ⟨((j₁ ^ 2 / p : ℕ) : ℤ) - ((i₁ ^ 2 / p : ℕ) : ℤ) -
            ((j₂ ^ 2 / p : ℕ) : ℤ) + ((i₂ ^ 2 / p : ℕ) : ℤ), ?_⟩
    have hsq_diff :
        2 * (d : ℤ) * ((i₁ : ℤ) - (i₂ : ℤ)) =
          ((j₁ : ℤ) ^ 2 - (i₁ : ℤ) ^ 2) - ((j₂ : ℤ) ^ 2 - (i₂ : ℤ) ^ 2) := by
      rw [hj₁_eq, hj₂_eq]
      push_cast
      ring
    linarith only [hrem_eq, hsq_diff]
  have hnat_dvd : p ∣ 2 * (d * ((i₁ : ℤ) - (i₂ : ℤ)).natAbs) := by
    have h1 : p ∣ (2 * (d : ℤ) * ((i₁ : ℤ) - (i₂ : ℤ))).natAbs :=
      Int.natCast_dvd.mp hpoly_dvd
    simpa [Int.natAbs_mul, mul_assoc] using h1
  have hnot_p2 : ¬ (p ∣ 2) := by
    intro h2
    have := Nat.le_of_dvd (by decide) h2
    omega
  have hnot_pd : ¬ (p ∣ d) := by
    intro hd
    have := Nat.le_of_dvd hd_pos hd
    omega
  have hp_dvd_diff : p ∣ ((i₁ : ℤ) - (i₂ : ℤ)).natAbs := by
    rcases hp.dvd_mul.mp hnat_dvd with h2 | hrest
    · exact False.elim (hnot_p2 h2)
    · rcases hp.dvd_mul.mp hrest with hd | hdiff_abs
      · exact False.elim (hnot_pd hd)
      · exact hdiff_abs
  have hdiff_lt_p : ((i₁ : ℤ) - (i₂ : ℤ)).natAbs < p := by omega
  have hdiff_abs_zero : ((i₁ : ℤ) - (i₂ : ℤ)).natAbs = 0 := by
    by_contra hne
    have hpos : 0 < ((i₁ : ℤ) - (i₂ : ℤ)).natAbs := Nat.pos_of_ne_zero hne
    have := Nat.le_of_dvd hpos hp_dvd_diff
    omega
  have hi_eq : i₁ = i₂ := by omega
  exact ⟨hi_eq, by rw [hj₁_eq, hj₂_eq, hi_eq]⟩

/-- **Universal Shift-Tuple Repulsion `≤ 1` (`erdosTuranSidonSet_shift_fiber_card_le_one`)**:
For any `N ≥ 1`, `r ≥ 1`, odd prime `p > 2`, tuple shift count `k ≥ 1`, and **any** shift
tuple `β : Fin k → ℕ` with `1 ≤ β 0` (with **no** upper window restriction `β i ≤ M`),
at most one `n ∈ erdosTuranSidonSet N r p` satisfies `∀ i, n - β i ∈ erdosTuranSidonSet N r p`. -/
theorem erdosTuranSidonSet_shift_fiber_card_le_one
    (N r p k : ℕ) (hN : 1 ≤ N) (hr : 1 ≤ r) (hp : Nat.Prime p) (hp_odd : 2 < p)
    (hk : 1 ≤ k) (β : Fin k → ℕ) (hβ0 : 1 ≤ β ⟨0, hk⟩) :
    ((erdosTuranSidonSet N r p).filter
      (fun n => ∀ i : Fin k, n - β i ∈ erdosTuranSidonSet N r p)).card ≤ 1 := by
  refine Finset.card_le_one.mpr fun n₁ hn₁ n₂ hn₂ => ?_
  obtain ⟨hn₁_S, hn₁_sh⟩ := Finset.mem_filter.mp hn₁
  obtain ⟨hn₂_S, hn₂_sh⟩ := Finset.mem_filter.mp hn₂
  have hm₁_S : n₁ - β ⟨0, hk⟩ ∈ erdosTuranSidonSet N r p := hn₁_sh ⟨0, hk⟩
  have hm₂_S : n₂ - β ⟨0, hk⟩ ∈ erdosTuranSidonSet N r p := hn₂_sh ⟨0, hk⟩
  unfold erdosTuranSidonSet at hn₁_S hn₂_S hm₁_S hm₂_S
  obtain ⟨j₁, hj₁_mem, hn₁_eq⟩ := Finset.mem_image.mp hn₁_S
  obtain ⟨j₂, hj₂_mem, hn₂_eq⟩ := Finset.mem_image.mp hn₂_S
  obtain ⟨i₁, hi₁_mem, hm₁_eq⟩ := Finset.mem_image.mp hm₁_S
  obtain ⟨i₂, hi₂_mem, hm₂_eq⟩ := Finset.mem_image.mp hm₂_S
  have hj₁ : j₁ < p := Finset.mem_range.mp hj₁_mem
  have hj₂ : j₂ < p := Finset.mem_range.mp hj₂_mem
  have hi₁ : i₁ < p := Finset.mem_range.mp hi₁_mem
  have hi₂ : i₂ < p := Finset.mem_range.mp hi₂_mem
  -- Since `N ≥ 1`, `n - β 0 ≥ N ≥ 1`, preventing `ℕ` truncated subtraction from collapsing to `0`
  have hβ_lt_n₁ : β ⟨0, hk⟩ < n₁ := by
    have h1 : 1 ≤ n₁ - β ⟨0, hk⟩ := by
      rw [← hm₁_eq]
      omega
    omega
  have hβ_lt_n₂ : β ⟨0, hk⟩ < n₂ := by
    have h1 : 1 ≤ n₂ - β ⟨0, hk⟩ := by
      rw [← hm₂_eq]
      omega
    omega
  have hfn_lt₁ : erdosTuranFn p i₁ < erdosTuranFn p j₁ := by
    have hlt : N + r * erdosTuranFn p i₁ < N + r * erdosTuranFn p j₁ := by
      rw [hm₁_eq, hn₁_eq]
      omega
    have hmul : r * erdosTuranFn p i₁ < r * erdosTuranFn p j₁ := by omega
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le r)
  have hfn_lt₂ : erdosTuranFn p i₂ < erdosTuranFn p j₂ := by
    have hlt : N + r * erdosTuranFn p i₂ < N + r * erdosTuranFn p j₂ := by
      rw [hm₂_eq, hn₂_eq]
      omega
    have hmul : r * erdosTuranFn p i₂ < r * erdosTuranFn p j₂ := by omega
    exact lt_of_mul_lt_mul_left hmul (Nat.zero_le r)
  have hij₁ : i₁ < j₁ := by
    by_contra hge
    have hle : j₁ ≤ i₁ := not_lt.mp hge
    have hfn_le := (erdosTuranFn_strictMono hp.one_lt.le).monotone hle
    omega
  have hij₂ : i₂ < j₂ := by
    by_contra hge
    have hle : j₂ ≤ i₂ := not_lt.mp hge
    have hfn_le := (erdosTuranFn_strictMono hp.one_lt.le).monotone hle
    omega
  have hrdiff₁ : r * (erdosTuranFn p j₁ - erdosTuranFn p i₁) = β ⟨0, hk⟩ := by
    rw [Nat.mul_sub_left_distrib]
    have : N + r * erdosTuranFn p j₁ - (N + r * erdosTuranFn p i₁) = β ⟨0, hk⟩ := by
      rw [hn₁_eq, hm₁_eq]
      omega
    omega
  have hrdiff₂ : r * (erdosTuranFn p j₂ - erdosTuranFn p i₂) = β ⟨0, hk⟩ := by
    rw [Nat.mul_sub_left_distrib]
    have : N + r * erdosTuranFn p j₂ - (N + r * erdosTuranFn p i₂) = β ⟨0, hk⟩ := by
      rw [hn₂_eq, hm₂_eq]
      omega
    omega
  have hdiff_eq :
      erdosTuranFn p j₁ - erdosTuranFn p i₁ = erdosTuranFn p j₂ - erdosTuranFn p i₂ :=
    Nat.mul_left_cancel hr (hrdiff₁.trans hrdiff₂.symm)
  obtain ⟨_, hj_eq⟩ := erdosTuranFn_diff_inj hp hp_odd hij₁ hj₁ hij₂ hj₂ hdiff_eq
  rw [← hn₁_eq, ← hn₂_eq, hj_eq]

/-- **Asymptotic `Ω(N^{1/2})` Admissible Witness Set Theorem (`shift_repulsion_sqrt_lower_barrier`)**:
For every `r ≥ 1` and every `N ≥ 72 * r`, there exists a subset `S ⊆ [N, 2N)` lying in a single
residue class `N mod r` whose shift fibers have size `≤ 1` for **all** `k ≥ 1` and **all**
positive shift vectors `β`, while `|S| ≥ (1 / (4 * √(2 r))) * N^{1/2}`. -/
theorem shift_repulsion_sqrt_lower_barrier (r N : ℕ) (hr : 1 ≤ r) (hN : 72 * r ≤ N) :
    ∃ S : Finset ℕ,
      S ⊆ Finset.Ico N (2 * N) ∧
      (∀ n ∈ S, n % r = N % r) ∧
      (∀ (k : ℕ) (hk : 1 ≤ k) (β : Fin k → ℕ),
        1 ≤ β ⟨0, hk⟩ →
        ((S.filter (fun n => ∀ i : Fin k, n - β i ∈ S)).card) ≤ 1) ∧
      ((1 : ℝ) / (4 * Real.sqrt (2 * (r : ℝ)))) * (N : ℝ) ^ ((1 : ℝ) / 2) ≤ (S.card : ℝ) := by
  let q : ℕ := N / (2 * r)
  have h2r_pos : 0 < 2 * r := by omega
  have hq36 : 36 ≤ q := by
    dsimp [q]
    exact (Nat.le_div_iff_mul_le h2r_pos).mpr (by omega)
  let s : ℕ := Nat.sqrt q
  have hs6 : 6 ≤ s := by
    dsimp [s]
    exact Nat.le_sqrt.mpr (by omega : 6 * 6 ≤ q)
  let m : ℕ := s / 2
  have hm3 : 3 ≤ m := by dsimp [m]; omega
  obtain ⟨p, hp, hmp, hp2m⟩ := Nat.exists_prime_lt_and_le_two_mul m (by omega : m ≠ 0)
  have hp_odd : 2 < p := by omega
  have hps : p ≤ s := by dsimp [m] at hp2m; omega
  have hNp : 2 * r * p ^ 2 ≤ N := by
    have hp2_le_s2 : p ^ 2 ≤ s ^ 2 := Nat.pow_le_pow_left hps 2
    have hs2_le_q : s ^ 2 ≤ q := by
      dsimp [s]
      simpa [sq] using Nat.sqrt_le q
    calc 2 * r * p ^ 2
        ≤ 2 * r * q := Nat.mul_le_mul_left (2 * r) (hp2_le_s2.trans hs2_le_q)
      _ ≤ N := Nat.mul_div_le N (2 * r)
  refine ⟨erdosTuranSidonSet N r p,
    erdosTuranSidonSet_subset_Ico hr hp.one_lt.le hNp,
    erdosTuranSidonSet_mod_eq N r p,
    fun k hk β hβ0 =>
      erdosTuranSidonSet_shift_fiber_card_le_one N r p k (by omega) hr hp hp_odd hk β hβ0,
    ?_⟩
  rw [erdosTuranSidonSet_card N r p hr hp.one_lt.le]
  have hs1_le_2p : s + 1 ≤ 2 * p := by dsimp [m] at hmp; omega
  have hq1_le_4p2 : q + 1 ≤ 4 * p ^ 2 := by
    have hlt : q < (s + 1) ^ 2 := by
      dsimp [s]
      simpa [sq] using Nat.lt_succ_sqrt q
    have hsq : (s + 1) ^ 2 ≤ (2 * p) ^ 2 := Nat.pow_le_pow_left hs1_le_2p 2
    have h2p2 : (2 * p) ^ 2 = 4 * p ^ 2 := by ring
    omega
  have hN_lt_q1 : N < 2 * r * (q + 1) := by
    dsimp [q]
    have hdm := Nat.div_add_mod N (2 * r)
    have hmod := Nat.mod_lt N h2r_pos
    linarith
  have hN_le_32 : N ≤ 32 * r * p ^ 2 := by
    calc N ≤ 2 * r * (q + 1) := le_of_lt hN_lt_q1
      _ ≤ 2 * r * (4 * p ^ 2) := Nat.mul_le_mul_left (2 * r) hq1_le_4p2
      _ = 8 * r * p ^ 2 := by ring
      _ ≤ 32 * r * p ^ 2 := by nlinarith
  have hN_le_32_R : (N : ℝ) ≤ 32 * (r : ℝ) * (p : ℝ) ^ 2 := by exact_mod_cast hN_le_32
  have h2r_nn : (0 : ℝ) ≤ 2 * (r : ℝ) := by positivity
  have hden_pos : 0 < 4 * Real.sqrt (2 * (r : ℝ)) := by
    have : (0 : ℝ) < 2 * (r : ℝ) := by positivity
    exact mul_pos (by norm_num) (Real.sqrt_pos.mpr this)
  rw [← Real.sqrt_eq_rpow, div_mul_eq_mul_div, one_mul, div_le_iff₀ hden_pos]
  have hrhs_nn : 0 ≤ (p : ℝ) * (4 * Real.sqrt (2 * (r : ℝ))) := by positivity
  rw [Real.sqrt_le_left hrhs_nn]
  have hsq_den : ((p : ℝ) * (4 * Real.sqrt (2 * (r : ℝ)))) ^ 2 = 32 * (r : ℝ) * (p : ℝ) ^ 2 := by
    have hsq2r : (Real.sqrt (2 * (r : ℝ))) ^ 2 = 2 * (r : ℝ) := Real.sq_sqrt h2r_nn
    calc ((p : ℝ) * (4 * Real.sqrt (2 * (r : ℝ)))) ^ 2
        = 16 * (Real.sqrt (2 * (r : ℝ))) ^ 2 * (p : ℝ) ^ 2 := by ring
      _ = 16 * (2 * (r : ℝ)) * (p : ℝ) ^ 2 := by rw [hsq2r]
      _ = 32 * (r : ℝ) * (p : ℝ) ^ 2 := by ring
  linarith [hN_le_32_R, hsq_den]

/-! ## Section 3: Nagata Derivative-Denominator Window Ceiling -/

/-- **Nagata Derivative-Denominator Window Ceiling (`nagata_window_ceiling_ge_two_thirds`)**:
For every shift multiplicity `k ≥ 1`, any window exponent `θ ≤ 1 / (k + 2)` satisfies
`2 / 3 ≤ 1 - θ` and `1 / 2 < 1 - θ`. -/
theorem nagata_window_ceiling_ge_two_thirds (k : ℕ) (hk : 1 ≤ k) (θ : ℝ)
    (hθ : θ ≤ (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) :
    (2 : ℝ) / 3 ≤ 1 - θ ∧ (1 : ℝ) / 2 < 1 - θ := by
  have hk2 : (3 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 3 ≤ k + 2)
  have hdiv : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ (1 : ℝ) / 3 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 3) hk2
  have hθ3 : θ ≤ (1 : ℝ) / 3 := hθ.trans hdiv
  exact ⟨by linarith, by linarith⟩

/-- **Nagata Window Ceiling in the Non-Sparse `d = 2` Regime (`nagata_window_ceiling_d2_ge_four_fifths`)**:
In the general `d = 2` polynomial-factorial regime where `k ∈ {1, 2}` fail the Padé gap condition,
any `k ≥ 3` window satisfying `θ ≤ 1 / (k + 2)` yields `4 / 5 ≤ 1 - θ`. -/
theorem nagata_window_ceiling_d2_ge_four_fifths (k : ℕ) (hk : 3 ≤ k) (θ : ℝ)
    (hθ : θ ≤ (1 : ℝ) / ((k + 2 : ℕ) : ℝ)) :
    (4 : ℝ) / 5 ≤ 1 - θ := by
  have hk2 : (5 : ℝ) ≤ ((k + 2 : ℕ) : ℝ) := by
    exact_mod_cast (by omega : 5 ≤ k + 2)
  have hdiv : (1 : ℝ) / ((k + 2 : ℕ) : ℝ) ≤ (1 : ℝ) / 5 :=
    one_div_le_one_div_of_le (by norm_num : (0 : ℝ) < 5) hk2
  linarith [hθ.trans hdiv]

/-! ## Section 4: Concrete `r = 2` Kummer Power Collapse Theorems -/

/-- Exact formal power series square identity for `omegaSeries 2 B`:
`(∏_{j=1}^B (1 - j X)) * (ω_B(X))^2 = 1` in `PowerSeries ℚ`. -/
theorem r2_omegaSeries_sq_poly_relation (B : ℕ) :
    polyToPS (∏ j ∈ Finset.Ico 1 (B + 1), (1 - Polynomial.C (j : ℚ) * Polynomial.X)) *
      (omegaSeries 2 B) ^ 2 = 1 := by
  induction B with
  | zero =>
      simp [omegaSeries]
  | succ B ih =>
      rw [Finset.prod_Ico_succ_top (by omega : 1 ≤ B + 1), omegaSeries, map_mul, mul_pow]
      have hfac := denomFactor_mul_factorSeries_pow (by decide : 1 ≤ 2) (B + 1)
      calc (polyToPS (∏ j ∈ Finset.Ico 1 (B + 1), (1 - C (j : ℚ) * X)) *
              polyToPS (1 - C ((B + 1 : ℕ) : ℚ) * X)) *
            (omegaSeries 2 B ^ 2 * factorSeries 2 (B + 1) ^ 2)
          = (polyToPS (∏ j ∈ Finset.Ico 1 (B + 1), (1 - C (j : ℚ) * X)) *
              omegaSeries 2 B ^ 2) *
            (polyToPS (1 - C ((B + 1 : ℕ) : ℚ) * X) *
              factorSeries 2 (B + 1) ^ 2) := by ring
        _ = 1 * 1 := by rw [ih, hfac]
        _ = 1 := mul_one 1

/-- **`r = 2` Kummer Square Collapse in `B`-Indexing (`r2_kummer_square_poly_relation_B`)**:
For any `B : ℕ` (`B = β - 1`), `(∏_{j=1}^B (1 - j X)) * kummerSeries 2 ![B] ![2] = 1`. -/
theorem r2_kummer_square_poly_relation_B (B : ℕ) :
    polyToPS (∏ j ∈ Finset.Ico 1 (B + 1), (1 - Polynomial.C (j : ℚ) * Polynomial.X)) *
      kummerSeries 2 ![B] ![2] = 1 := by
  have hk : kummerSeries 2 ![B] ![2] = (omegaSeries 2 B) ^ 2 := by
    unfold kummerSeries
    simp
  rw [hk]
  exact r2_omegaSeries_sq_poly_relation B

/-- **`r = 2` Kummer Square Collapse in Shift `β`-Indexing (`r2_kummer_square_poly_relation`)**:
For any shift `β ≥ 2` (`B = β - 1 ≥ 1`, where `ω_β(X) = ∏_{j=1}^{β-1} (1 - j X)^{-1/2}` is
`omegaSeries 2 (β - 1)`),
`(∏_{j=1}^{β-1} (1 - j X)) * kummerSeries 2 ![β - 1] ![2] = 1` in `PowerSeries ℚ`. -/
theorem r2_kummer_square_poly_relation (β : ℕ) (hβ : 2 ≤ β) :
    polyToPS (∏ j ∈ Finset.Ico 1 β, (1 - Polynomial.C (j : ℚ) * Polynomial.X)) *
      kummerSeries 2 ![β - 1] ![2] = 1 := by
  have hsub : β - 1 + 1 = β := by omega
  simpa [hsub] using r2_kummer_square_poly_relation_B (β - 1)

/-- Explicit clearing polynomial collapsing `kummerSeries 2 B e` to its `mod 2` parity representative
`kummerSeries 2 B (fun i => e i % 2)`. -/
noncomputable def r2CollapsePoly {k : ℕ} (B : Fin k → ℕ) (e : Fin k → ℕ) : Polynomial ℚ :=
  ∏ i : Fin k,
    (∏ j ∈ Finset.Ico 1 (B i + 1), (1 - Polynomial.C (j : ℚ) * Polynomial.X)) ^ (e i / 2)

theorem r2CollapsePoly_eval_zero {k : ℕ} (B : Fin k → ℕ) (e : Fin k → ℕ) :
    (r2CollapsePoly B e).eval 0 = 1 := by
  unfold r2CollapsePoly
  rw [Polynomial.eval_prod]
  refine Finset.prod_eq_one fun i _ => ?_
  rw [Polynomial.eval_pow, Polynomial.eval_prod]
  have h1 : (∏ j ∈ Finset.Ico 1 (B i + 1), (1 - C (j : ℚ) * X).eval (0 : ℚ)) = 1 := by
    refine Finset.prod_eq_one fun j _ => ?_
    simp
  rw [h1, one_pow]

theorem r2CollapsePoly_ne_zero {k : ℕ} (B : Fin k → ℕ) (e : Fin k → ℕ) :
    r2CollapsePoly B e ≠ 0 := by
  intro h0
  have hev := r2CollapsePoly_eval_zero B e
  rw [h0, Polynomial.eval_zero] at hev
  exact zero_ne_one hev

/-- **Universal `r = 2` Multilinear Parity-Cube Collapse (`r2_kummerSeries_parity_collapse`)**:
Every multivariate `r = 2` Kummer monomial `Φ_e(X)` collapses over `ℚ[X]` to its `{0, 1}^k`
parity representative `Φ_{e mod 2}(X)`. -/
theorem r2_kummerSeries_parity_collapse {k : ℕ} (B : Fin k → ℕ) (e : Fin k → ℕ) :
    polyToPS (r2CollapsePoly B e) * kummerSeries 2 B e =
      kummerSeries 2 B (fun i => e i % 2) := by
  unfold r2CollapsePoly kummerSeries
  rw [map_prod, ← Finset.prod_mul_distrib]
  refine Finset.prod_congr rfl fun i _ => ?_
  have he : e i = 2 * (e i / 2) + e i % 2 := (Nat.div_add_mod (e i) 2).symm
  have hpow :
      (omegaSeries 2 (B i)) ^ (e i) =
        ((omegaSeries 2 (B i)) ^ 2) ^ (e i / 2) * (omegaSeries 2 (B i)) ^ (e i % 2) := by
    conv_lhs => rw [he]
    rw [pow_add, pow_mul]
  rw [hpow, map_pow, ← mul_assoc, ← mul_pow,
    r2_omegaSeries_sq_poly_relation (B i), one_pow, one_mul]

/-- **Universal `2^k` Dimension Ceiling at `r = 2` (`r2_kummer_lin_dep_of_card_gt_two_pow`)**:
For any `k : ℕ`, any shifts `B : Fin k → ℕ`, and **any** family `E : Fin q → (Fin k → ℕ)` of
`q > 2^k` exponent vectors (even if `B` and `E` are injective), the Kummer series
`{Φ_{E s}}_{s : Fin q}` are `ℚ[X]`-linearly dependent. -/
theorem r2_kummer_lin_dep_of_card_gt_two_pow {k q : ℕ} (hq : 2 ^ k < q)
    (B : Fin k → ℕ) (E : Fin q → (Fin k → ℕ)) :
    ∃ U : Fin q → Polynomial ℚ,
      (∃ s : Fin q, U s ≠ 0) ∧
      ∑ s : Fin q, polyToPS (U s) * kummerSeries 2 B (E s) = 0 := by
  classical
  let parityMap : Fin q → (Fin k → Fin 2) :=
    fun s i => ⟨E s i % 2, Nat.mod_lt _ (by decide)⟩
  have hnot_inj : ¬ Function.Injective parityMap := by
    intro hinj
    have hcard := Fintype.card_le_of_injective parityMap hinj
    simp only [Fintype.card_fin, Fintype.card_pi, Finset.prod_const, Finset.card_univ] at hcard
    omega
  simp only [Function.Injective, not_forall] at hnot_inj
  obtain ⟨s₁, s₂, hpar_eq, hs_ne⟩ := hnot_inj
  let U : Fin q → Polynomial ℚ := fun s =>
    if s = s₁ then r2CollapsePoly B (E s₁)
    else if s = s₂ then - r2CollapsePoly B (E s₂)
    else 0
  refine ⟨U, ⟨s₁, ?_⟩, ?_⟩
  · simp only [U, ↓reduceIte]
    exact r2CollapsePoly_ne_zero B (E s₁)
  · have hmod_eq : (fun i => E s₁ i % 2) = (fun i => E s₂ i % 2) := by
      funext i
      exact congr_arg Fin.val (congr_fun hpar_eq i)
    have hpair_sub : ({s₁, s₂} : Finset (Fin q)) ⊆ Finset.univ := Finset.subset_univ _
    rw [← Finset.sum_subset hpair_sub]
    · rw [Finset.sum_pair hs_ne]
      have hUs₁ : U s₁ = r2CollapsePoly B (E s₁) := by simp [U]
      have hUs₂ : U s₂ = - r2CollapsePoly B (E s₂) := by
        simp [U, Ne.symm hs_ne]
      rw [hUs₁, hUs₂, map_neg, neg_mul,
        r2_kummerSeries_parity_collapse B (E s₁),
        r2_kummerSeries_parity_collapse B (E s₂),
        hmod_eq, add_neg_cancel]
    · intro s _ hs_not
      simp only [Finset.mem_insert, Finset.mem_singleton, not_or] at hs_not
      have hUs : U s = 0 := by simp [U, hs_not.1, hs_not.2]
      rw [hUs, map_zero, zero_mul]

/-- **Single-Shift `r = 2` Kummer Power Linear Dependence (`r2_k1_three_monomials_lin_dep`)**:
For `k = 1, r = 2` and any `B ≥ 1` (`β = B + 1 ≥ 2`, e.g. `β = 2, B = 1` where
`(1 - X) ω_2(X)^2 - 1 = 0`), `{1, ω_B, ω_B^2}` is `ℚ[X]`-linearly dependent
(formal negation at `r = 2, L = 2` of `single_shift_kummer_power_lin_indep`). -/
theorem r2_k1_three_monomials_lin_dep (B : ℕ) (_hB : 1 ≤ B) :
    ∃ U : Fin 3 → Polynomial ℚ,
      (∃ m : Fin 3, U m ≠ 0) ∧
      ∑ m : Fin 3, polyToPS (U m) * (omegaSeries 2 B) ^ (m : ℕ) = 0 := by
  let U : Fin 3 → Polynomial ℚ
    | ⟨0, _⟩ => -1
    | ⟨1, _⟩ => 0
    | ⟨2, _⟩ => ∏ j ∈ Finset.Ico 1 (B + 1), (1 - Polynomial.C (j : ℚ) * Polynomial.X)
  refine ⟨U, ⟨0, by simp [U]⟩, ?_⟩
  rw [Fin.sum_univ_three]
  simp only [U, Fin.val_zero, Fin.val_one, Fin.val_two, pow_zero, map_neg, map_one,
    map_zero, zero_mul, add_zero]
  rw [r2_omegaSeries_sq_poly_relation B]
  ring

/-- **10-Monomial Quadratic Jet-Padé `ℚ[X]`-Linear Dependence at `r = 2`
(`r2_quadratic_jet_10_monomials_lin_dep`)**:
Exact formal negation at `r = 2` of `quadratic_jet_10_monomials_lin_indep_r_ge_3`: for **any**
shifts `B : Fin 3 → ℕ` with `∀ i, 1 ≤ B i`, there exists a nonzero polynomial tuple
`U : Fin 10 → Polynomial ℚ` such that
`∑_{s : Fin 10} U_s(X) Φ_{quadraticJet10Exponents s}(X) = 0` in `PowerSeries ℚ`. -/
theorem r2_quadratic_jet_10_monomials_lin_dep
    (B : Fin 3 → ℕ) (_hB_pos : ∀ i : Fin 3, 1 ≤ B i) :
    ∃ U : Fin 10 → Polynomial ℚ,
      (∃ s : Fin 10, U s ≠ 0) ∧
      ∑ s : Fin 10, polyToPS (U s) * kummerSeries 2 B (quadraticJet10Exponents s) = 0 :=
  r2_kummer_lin_dep_of_card_gt_two_pow (by decide : 2 ^ 3 < 10) B quadraticJet10Exponents

end PadeLean
