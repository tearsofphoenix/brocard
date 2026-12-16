import PadeLean.Theorem11Main
import PadeLean.JetKummerBreakthrough
import PadeLean.CubicJetRepulsion
import PadeLean.K1KummerRepulsion
import PadeLean.K2JetRepulsion
import PadeLean.QuadraticJetRepulsion
import PadeLean.K1D6Repulsion

namespace PadeLean

open Finset Polynomial Classical

/-!
# Module 15: End-to-End Multivariate Jet-Padé & Single-Shift Kummer Contradiction and Counting Pipeline

This module completes the end-to-end zero-`sorry` formalization bridging the Kummer linear
independence, Leibniz Jet-Nagata differential operators, and rational parameter closures of
`PadeLean.JetKummerBreakthrough` with the Tschirnhaus depression and Bertrand shifted-power
reductions of `PadeLean.Theorem11Main`:

1. **Exact Multivariate Degree-2 and Degree-3 Taylor Expansions & Liouville Contradictions**:
   - `quadratic_jet_exact_taylor_id` & `cubic_jet_exact_taylor_id`: exact 3-variable multivariate
     Taylor polynomial decompositions for the 10-monomial quadratic and 20-monomial cubic Jet-Padé
     forms around `ω` at `Y₀ = ω - δ`;
   - `jet_deg2_liouville_contradiction`, `jet_deg3_liouville_contradiction`, and
     `jet_degL_liouville_contradiction`: if `Z * x₀^L * F_val` is a nonzero integer while the
     lower jet tiers satisfy `|Z * x₀^L * tier_j| < 1 / 4` (or `< 1 / (L + 1)`), then the top tier
     satisfies `1 / 4 ≤ Z * x₀^L * |tier_L|`, contradicting any asymptotic factorial upper bound
     `Z * x₀^L * |tier_L| < 1 / 4`.
2. **Shift-Tuple & Pair Repulsion-to-Dyadic Counting Pipeline**:
   - `general_k_shift_repulsion_to_dyadic_bound`: universal combinatorial reduction from
     `A₀ N / ℳ^{k+1}` subinterval shift-tuple repulsion (`ℳ = ⌊N^θ⌋`, `θ ∈ (0, 1)`) to
     `# (S N) ≤ C · N^{1 - θ}` via `(k r + 1)`-tuple partitioning, wide-tuple disjointness,
     mod-`r` residue pigeonhole, and fiberwise `(subinterval × shift-tuple)` summation;
   - `k_shift_repulsion_to_dyadic_bound` (`k = 3`, specializing to `O(N^{401/500})` at
     `θ = 99/500` for `r ≥ 3` and **`O(N^{4/5})`** at `θ = 1/5` for `r ≥ 4`);
   - `k1_pair_repulsion_to_dyadic_bound` (`k = 1`, specializing to `O(N^{92/125})`,
     `O(N^{17/25})`, and `O(N^{2/3})` at `θ = 33/125, 8/25, 1/3` for `d = 6, 7, ≥ 8`);
   - `dyadic_to_cumulative_rpow`: general dyadic-to-cumulative `[1, N]` summation for any `γ > 0`.
3. **Direct Connection to `PadeLean.Theorem11Main` (`monic_tschirnhaus_depression` &
   `pure_shifted_power_no_large_solutions`)**:
   - `pure_shifted_power_no_large_solutions`: eliminates the degenerate `tschirnhausRemainder P = 0`
     case (`M_P P(x) = (r a_r x + a_{r-1})^r`) for all large `n` via
     `shifted_monomial_factorial_no_solution_of_gt` and `monomial_factorial_no_solution_of_gt`;
   - `monic_tschirnhaus_depression`: reduces `polyFactorialSolutions P s N` for any `P ∈ ℤ[X]`
     with `(tschirnhausRemainder P).natDegree ≤ P.natDegree - d` (`2 ≤ d ≤ P.natDegree`) directly
     to `depressedGapSolutions`, transferring all five post-`5/6` dyadic and cumulative bounds
     (`N^{401/500}`, `N^{4/5}`, `N^{92/125}`, `N^{17/25}`, `N^{2/3}`) to `s · n! = P(x)`.
-/

/-! ## Section 1: Exact Multivariate Taylor Expansions & Liouville Contradiction Lemmas -/

/-- Every nonzero integer has real absolute value at least `1`. -/
theorem nonzero_int_abs_ge_one {m : ℤ} (hm : m ≠ 0) : (1 : ℝ) ≤ |(m : ℝ)| := by
  rw [abs_int_cast_eq_natAbs m]
  exact_mod_cast (Int.natAbs_pos.mpr hm)

/-- Real multivariate Kummer polynomial evaluator `F(Y) = ∑_s c_s ∏_i Y_i^{E_{s,i}}`. -/
def jetPolyEval {k q : ℕ} (E : Fin q → (Fin k → ℕ)) (c : Fin q → ℝ) (Y : Fin k → ℝ) : ℝ :=
  ∑ s : Fin q, c s * ∏ i : Fin k, (Y i) ^ (E s i)

/-- First formal partial derivative `∂_{Y_i} F(Y)` matching `subUnit` in `JetKummerBreakthrough`. -/
def jetPolyPartial1 {k q : ℕ} (E : Fin q → (Fin k → ℕ)) (c : Fin q → ℝ)
    (i : Fin k) (Y : Fin k → ℝ) : ℝ :=
  ∑ s : Fin q,
    if 1 ≤ E s i then
      (E s i : ℝ) * c s * ∏ j : Fin k, (Y j) ^ (subUnit (E s) i j)
    else 0

/-- Second formal partial derivative `∂_{Y_{i₂}} (∂_{Y_{i₁}} F)(Y)`. -/
def jetPolyPartial2 {k q : ℕ} (E : Fin q → (Fin k → ℕ)) (c : Fin q → ℝ)
    (i₁ i₂ : Fin k) (Y : Fin k → ℝ) : ℝ :=
  ∑ s : Fin q,
    if 1 ≤ E s i₁ ∧ 1 ≤ subUnit (E s) i₁ i₂ then
      (E s i₁ : ℝ) * (subUnit (E s) i₁ i₂ : ℝ) * c s *
        ∏ j : Fin k, (Y j) ^ (subUnit (subUnit (E s) i₁) i₂ j)
    else 0

/-- Homogeneous top-degree `L` slice `∑_{|E_s| = L} c_s ∏_i δ_i^{E_{s,i}}`. -/
def jetPolyTopHomog {k q : ℕ} (L : ℕ) (E : Fin q → (Fin k → ℕ))
    (c : Fin q → ℝ) (δ : Fin k → ℝ) : ℝ :=
  ∑ s : Fin q,
    if (∑ i : Fin k, E s i) = L then
      c s * ∏ i : Fin k, (δ i) ^ (E s i)
    else 0

theorem fin10_sum_unroll (f : Fin 10 → ℝ) :
    (∑ s : Fin 10, f s) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 := by
  have hbij :
      (Finset.univ : Finset (Fin 10)) =
        {0, 1, 2, 3, 4, 5, 6, 7, 8, 9} := by
    decide
  rw [hbij]
  simp only [Finset.sum_insert (by decide : (0 : Fin 10) ∉ ({1, 2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (1 : Fin 10) ∉ ({2, 3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (2 : Fin 10) ∉ ({3, 4, 5, 6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (3 : Fin 10) ∉ ({4, 5, 6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (4 : Fin 10) ∉ ({5, 6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (5 : Fin 10) ∉ ({6, 7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (6 : Fin 10) ∉ ({7, 8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (7 : Fin 10) ∉ ({8, 9} : Finset (Fin 10))),
    Finset.sum_insert (by decide : (8 : Fin 10) ∉ ({9} : Finset (Fin 10))),
    Finset.sum_singleton]
  ring

theorem fin20_sum_unroll (f : Fin 20 → ℝ) :
    (∑ s : Fin 20, f s) =
      f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
      f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
  calc (∑ s : Fin 20, f s)
      = ∑ s : Fin 10, (f ⟨s.1, by omega⟩ + f ⟨s.1 + 10, by omega⟩) := by
          have hbij :
              (Finset.univ : Finset (Fin 20)) =
                (Finset.univ : Finset (Fin 10)).image (fun s : Fin 10 => (⟨s.1, by omega⟩ : Fin 20)) ∪
                (Finset.univ : Finset (Fin 10)).image (fun s : Fin 10 => (⟨s.1 + 10, by omega⟩ : Fin 20)) := by
            decide
          have hdisj :
              Disjoint
                ((Finset.univ : Finset (Fin 10)).image (fun s : Fin 10 => (⟨s.1, by omega⟩ : Fin 20)))
                ((Finset.univ : Finset (Fin 10)).image (fun s : Fin 10 => (⟨s.1 + 10, by omega⟩ : Fin 20))) := by
            decide
          rw [hbij, Finset.sum_union hdisj,
            Finset.sum_image (fun a _ b _ h => Fin.ext (by simpa using congr_arg Fin.val h)),
            Finset.sum_image (fun a _ b _ h => Fin.ext (by have := congr_arg Fin.val h; dsimp at this; omega)),
            ← Finset.sum_add_distrib]
    _ = f 0 + f 1 + f 2 + f 3 + f 4 + f 5 + f 6 + f 7 + f 8 + f 9 +
        f 10 + f 11 + f 12 + f 13 + f 14 + f 15 + f 16 + f 17 + f 18 + f 19 := by
          rw [fin10_sum_unroll]
          change (f 0 + f 10) + (f 1 + f 11) + (f 2 + f 12) + (f 3 + f 13) + (f 4 + f 14) +
            (f 5 + f 15) + (f 6 + f 16) + (f 7 + f 17) + (f 8 + f 18) + (f 9 + f 19) = _
          ring

/-- **Exact 10-Monomial Degree-2 Multivariate Taylor Identity (`quadratic_jet_exact_taylor_id`)**:
For every `c : Fin 10 → ℝ` and `ω, δ : Fin 3 → ℝ`, expanding `F(ω - δ)` around `ω` yields
`F(ω - δ) = F(ω) - ∑_{i=1}^3 ∂_{Y_i} F(ω) δ_i + F_top2(δ)`. -/
theorem quadratic_jet_exact_taylor_id (c : Fin 10 → ℝ) (ω δ : Fin 3 → ℝ) :
    jetPolyEval quadraticJet10Exponents c (fun i => ω i - δ i) =
      jetPolyEval quadraticJet10Exponents c ω -
        (∑ i : Fin 3, jetPolyPartial1 quadraticJet10Exponents c i ω * δ i) +
        jetPolyTopHomog 2 quadraticJet10Exponents c δ := by
  unfold jetPolyEval jetPolyPartial1 jetPolyTopHomog
  simp only [Fin.sum_univ_three, fin10_sum_unroll, Fin.prod_univ_three,
    quadraticJet10Exponents, subUnit]
  norm_num
  ring

/-- **Exact 20-Monomial Degree-3 Multivariate Taylor Identity (`cubic_jet_exact_taylor_id`)**:
For every `c : Fin 20 → ℝ` and `ω, δ : Fin 3 → ℝ`, expanding `F(ω - δ)` around `ω` yields
`F(ω - δ) = F(ω) - ∑_i ∂_{Y_i} F(ω) δ_i + (1/2) ∑_{i,j} ∂²_{Y_i Y_j} F(ω) δ_i δ_j - F_top3(δ)`. -/
theorem cubic_jet_exact_taylor_id (c : Fin 20 → ℝ) (ω δ : Fin 3 → ℝ) :
    jetPolyEval cubicJet20Exponents c (fun i => ω i - δ i) =
      jetPolyEval cubicJet20Exponents c ω -
        (∑ i : Fin 3, jetPolyPartial1 cubicJet20Exponents c i ω * δ i) +
        ((1 : ℝ) / 2) *
          (∑ i : Fin 3, ∑ j : Fin 3, jetPolyPartial2 cubicJet20Exponents c i j ω * δ i * δ j) -
        jetPolyTopHomog 3 cubicJet20Exponents c δ := by
  unfold jetPolyEval jetPolyPartial1 jetPolyPartial2 jetPolyTopHomog
  simp only [Fin.sum_univ_three, fin20_sum_unroll, Fin.prod_univ_three,
    cubicJet20Exponents, subUnit]
  norm_num
  ring

/-- **Degree-2 Jet-Padé Liouville Lower Bound & Contradiction (`jet_deg2_liouville_contradiction`)**:
If `Z * x₀² * F_val = (m : ℝ)` is a nonzero integer (`m ≠ 0`, `0 ≤ Z`, `0 ≤ x₀`),
`F_val = tier_0 + tier_1 + tier_2`, `|Z * x₀² * tier_0| < 1 / 4`, and
`|Z * x₀² * tier_1| < 1 / 4`, then `(1 : ℝ) / 4 ≤ Z * x₀² * |tier_2|` (in fact `1 / 2 ≤`),
and any asymptotic factorial upper bound `Z * x₀² * |tier_2| < 1 / 4` yields `False`. -/
theorem jet_deg2_liouville_contradiction
    {Z x0 F_val tier_0 tier_1 tier_2 : ℝ} {m : ℤ}
    (hZ : 0 ≤ Z) (_hx0 : 0 ≤ x0) (hm : m ≠ 0)
    (hint : (m : ℝ) = Z * x0 ^ 2 * F_val)
    (hF : F_val = tier_0 + tier_1 + tier_2)
    (ht0 : |Z * x0 ^ 2 * tier_0| < (1 : ℝ) / 4)
    (ht1 : |Z * x0 ^ 2 * tier_1| < (1 : ℝ) / 4) :
    (1 : ℝ) / 4 ≤ Z * x0 ^ 2 * |tier_2| ∧
    (Z * x0 ^ 2 * |tier_2| < (1 : ℝ) / 4 → False) := by
  have h1_le : (1 : ℝ) ≤ |(m : ℝ)| := nonzero_int_abs_ge_one hm
  have hZx_nn : 0 ≤ Z * x0 ^ 2 := mul_nonneg hZ (sq_nonneg x0)
  have hsplit : (m : ℝ) =
      (Z * x0 ^ 2 * tier_0 + Z * x0 ^ 2 * tier_1) + Z * x0 ^ 2 * tier_2 := by
    rw [hint, hF]
    ring
  have htri1 := abs_add_le (Z * x0 ^ 2 * tier_0 + Z * x0 ^ 2 * tier_1) (Z * x0 ^ 2 * tier_2)
  have htri0 := abs_add_le (Z * x0 ^ 2 * tier_0) (Z * x0 ^ 2 * tier_1)
  rw [← hsplit] at htri1
  have habs_top : |Z * x0 ^ 2 * tier_2| = Z * x0 ^ 2 * |tier_2| := by
    rw [abs_mul, abs_of_nonneg hZx_nn]
  rw [habs_top] at htri1
  have hlow : (1 : ℝ) / 4 ≤ Z * x0 ^ 2 * |tier_2| := by
    linarith only [h1_le, htri1, htri0, ht0, ht1]
  exact ⟨hlow, fun hup => by linarith only [hlow, hup]⟩

/-- **Degree-3 Cubic Jet-Padé Liouville Lower Bound & Contradiction (`jet_deg3_liouville_contradiction`)**:
If `Z * x₀³ * F_val = (m : ℝ)` is a nonzero integer (`m ≠ 0`, `0 ≤ Z`, `0 ≤ x₀`),
`F_val = tier_0 + tier_1 + tier_2 + tier_3`, and the lower three jet tiers satisfy
`|Z * x₀³ * tier_0| < 1 / 4`, `|Z * x₀³ * tier_1| < 1 / 4`, and `|Z * x₀³ * tier_2| < 1 / 4`,
then `(1 : ℝ) / 4 ≤ Z * x₀³ * |tier_3|`, contradicting `Z * x₀³ * |tier_3| < 1 / 4`. -/
theorem jet_deg3_liouville_contradiction
    {Z x0 F_val tier_0 tier_1 tier_2 tier_3 : ℝ} {m : ℤ}
    (hZ : 0 ≤ Z) (hx0 : 0 ≤ x0) (hm : m ≠ 0)
    (hint : (m : ℝ) = Z * x0 ^ 3 * F_val)
    (hF : F_val = tier_0 + tier_1 + tier_2 + tier_3)
    (ht0 : |Z * x0 ^ 3 * tier_0| < (1 : ℝ) / 4)
    (ht1 : |Z * x0 ^ 3 * tier_1| < (1 : ℝ) / 4)
    (ht2 : |Z * x0 ^ 3 * tier_2| < (1 : ℝ) / 4) :
    (1 : ℝ) / 4 ≤ Z * x0 ^ 3 * |tier_3| ∧
    (Z * x0 ^ 3 * |tier_3| < (1 : ℝ) / 4 → False) := by
  have h1_le : (1 : ℝ) ≤ |(m : ℝ)| := nonzero_int_abs_ge_one hm
  have hZx_nn : 0 ≤ Z * x0 ^ 3 := mul_nonneg hZ (pow_nonneg hx0 3)
  have hsplit : (m : ℝ) =
      ((Z * x0 ^ 3 * tier_0 + Z * x0 ^ 3 * tier_1) + Z * x0 ^ 3 * tier_2) +
        Z * x0 ^ 3 * tier_3 := by
    rw [hint, hF]
    ring
  have htri2 := abs_add_le
    ((Z * x0 ^ 3 * tier_0 + Z * x0 ^ 3 * tier_1) + Z * x0 ^ 3 * tier_2)
    (Z * x0 ^ 3 * tier_3)
  have htri1 := abs_add_le
    (Z * x0 ^ 3 * tier_0 + Z * x0 ^ 3 * tier_1)
    (Z * x0 ^ 3 * tier_2)
  have htri0 := abs_add_le (Z * x0 ^ 3 * tier_0) (Z * x0 ^ 3 * tier_1)
  rw [← hsplit] at htri2
  have habs_top : |Z * x0 ^ 3 * tier_3| = Z * x0 ^ 3 * |tier_3| := by
    rw [abs_mul, abs_of_nonneg hZx_nn]
  rw [habs_top] at htri2
  have hlow : (1 : ℝ) / 4 ≤ Z * x0 ^ 3 * |tier_3| := by
    linarith only [h1_le, htri2, htri1, htri0, ht0, ht1, ht2]
  exact ⟨hlow, fun hup => by linarith only [hlow, hup]⟩

/-- **General Degree-`L` Hybrid Jet-Padé Liouville Contradiction (`jet_degL_liouville_contradiction`)**:
Covers arbitrary degree `L ≥ 1` (including `L = 4, 5, 6` for Hybrid Single-Shift Kummer Jet-Padé):
if `Z * x₀^L * (∑_{j=0}^L tier j) = (m : ℝ)` is a nonzero integer (`m ≠ 0`, `0 ≤ Z`, `0 ≤ x₀`)
and every tier `j < L` satisfies `|Z * x₀^L * tier j| < 1 / (L + 1)`, then
`1 / (L + 1) ≤ Z * x₀^L * |tier L|`, contradicting `Z * x₀^L * |tier L| < 1 / (L + 1)`. -/
theorem jet_degL_liouville_contradiction
    {L : ℕ} {Z x0 : ℝ} {tier : ℕ → ℝ} {m : ℤ}
    (hZ : 0 ≤ Z) (hx0 : 0 ≤ x0) (hm : m ≠ 0)
    (hint : (m : ℝ) = Z * x0 ^ L * ∑ j ∈ Finset.range (L + 1), tier j)
    (hlow_tiers : ∀ j ∈ Finset.range L, |Z * x0 ^ L * tier j| < 1 / ((L + 1 : ℕ) : ℝ)) :
    1 / ((L + 1 : ℕ) : ℝ) ≤ Z * x0 ^ L * |tier L| ∧
    (Z * x0 ^ L * |tier L| < 1 / ((L + 1 : ℕ) : ℝ) → False) := by
  have h1_le : (1 : ℝ) ≤ |(m : ℝ)| := nonzero_int_abs_ge_one hm
  have hZx_nn : 0 ≤ Z * x0 ^ L := mul_nonneg hZ (pow_nonneg hx0 L)
  have hsplit :
      (m : ℝ) = (∑ j ∈ Finset.range L, Z * x0 ^ L * tier j) + Z * x0 ^ L * tier L := by
    rw [hint, Finset.sum_range_succ, mul_add, Finset.mul_sum]
  have htri_top := abs_add_le (∑ j ∈ Finset.range L, Z * x0 ^ L * tier j) (Z * x0 ^ L * tier L)
  rw [← hsplit, abs_mul, abs_of_nonneg hZx_nn] at htri_top
  have hsum_low :
      |∑ j ∈ Finset.range L, Z * x0 ^ L * tier j| ≤
        (L : ℝ) * (1 / ((L + 1 : ℕ) : ℝ)) := by
    calc |∑ j ∈ Finset.range L, Z * x0 ^ L * tier j|
        ≤ ∑ j ∈ Finset.range L, |Z * x0 ^ L * tier j| := Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ _j ∈ Finset.range L, (1 / ((L + 1 : ℕ) : ℝ)) :=
          Finset.sum_le_sum fun j hj => le_of_lt (hlow_tiers j hj)
      _ = (L : ℝ) * (1 / ((L + 1 : ℕ) : ℝ)) := by simp
  have hL1_pos : (0 : ℝ) < ((L + 1 : ℕ) : ℝ) := by positivity
  have hfrac_id : (1 : ℝ) - (L : ℝ) * (1 / ((L + 1 : ℕ) : ℝ)) = 1 / ((L + 1 : ℕ) : ℝ) := by
    push_cast
    field_simp [ne_of_gt hL1_pos]
    ring
  have hlow : 1 / ((L + 1 : ℕ) : ℝ) ≤ Z * x0 ^ L * |tier L| := by
    linarith only [h1_le, htri_top, hsum_low, hfrac_id]
  exact ⟨hlow, fun hup => by linarith only [hlow, hup]⟩

/-- Concrete degree-2 Quadratic Jet-Padé evaluation contradiction chaining
`quadratic_jet_exact_taylor_id` directly into `jet_deg2_liouville_contradiction`. -/
theorem quadratic_jet_eval_taylor_contradiction
    {Z x0 : ℝ} {c : Fin 10 → ℝ} {ω δ : Fin 3 → ℝ} {m : ℤ}
    (hZ : 0 ≤ Z) (hx0 : 0 ≤ x0) (hm : m ≠ 0)
    (hint : (m : ℝ) = Z * x0 ^ 2 * jetPolyEval quadraticJet10Exponents c (fun i => ω i - δ i))
    (ht0 : |Z * x0 ^ 2 * jetPolyEval quadraticJet10Exponents c ω| < (1 : ℝ) / 4)
    (ht1 : |Z * x0 ^ 2 * (∑ i : Fin 3, jetPolyPartial1 quadraticJet10Exponents c i ω * δ i)| <
      (1 : ℝ) / 4)
    (ht2 : Z * x0 ^ 2 * |jetPolyTopHomog 2 quadraticJet10Exponents c δ| < (1 : ℝ) / 4) :
    False := by
  have ht1' :
      |Z * x0 ^ 2 * (-(∑ i : Fin 3, jetPolyPartial1 quadraticJet10Exponents c i ω * δ i))| <
        (1 : ℝ) / 4 := by
    rwa [mul_neg, abs_neg]
  have hF :
      jetPolyEval quadraticJet10Exponents c (fun i => ω i - δ i) =
        jetPolyEval quadraticJet10Exponents c ω +
          (-(∑ i : Fin 3, jetPolyPartial1 quadraticJet10Exponents c i ω * δ i)) +
          jetPolyTopHomog 2 quadraticJet10Exponents c δ := by
    rw [quadratic_jet_exact_taylor_id]
    ring
  exact (jet_deg2_liouville_contradiction hZ hx0 hm hint hF ht0 ht1').2 ht2

/-- Concrete degree-3 Cubic Jet-Padé evaluation contradiction chaining `cubic_jet_exact_taylor_id`
directly into `jet_deg3_liouville_contradiction`. -/
theorem cubic_jet_eval_taylor_contradiction
    {Z x0 : ℝ} {c : Fin 20 → ℝ} {ω δ : Fin 3 → ℝ} {m : ℤ}
    (hZ : 0 ≤ Z) (hx0 : 0 ≤ x0) (hm : m ≠ 0)
    (hint : (m : ℝ) = Z * x0 ^ 3 * jetPolyEval cubicJet20Exponents c (fun i => ω i - δ i))
    (ht0 : |Z * x0 ^ 3 * jetPolyEval cubicJet20Exponents c ω| < (1 : ℝ) / 4)
    (ht1 : |Z * x0 ^ 3 * (∑ i : Fin 3, jetPolyPartial1 cubicJet20Exponents c i ω * δ i)| <
      (1 : ℝ) / 4)
    (ht2 : |Z * x0 ^ 3 * (((1 : ℝ) / 2) *
      (∑ i : Fin 3, ∑ j : Fin 3, jetPolyPartial2 cubicJet20Exponents c i j ω * δ i * δ j))| <
      (1 : ℝ) / 4)
    (ht3 : Z * x0 ^ 3 * |jetPolyTopHomog 3 cubicJet20Exponents c δ| < (1 : ℝ) / 4) :
    False := by
  have ht1' :
      |Z * x0 ^ 3 * (-(∑ i : Fin 3, jetPolyPartial1 cubicJet20Exponents c i ω * δ i))| <
        (1 : ℝ) / 4 := by
    rwa [mul_neg, abs_neg]
  have ht3' : Z * x0 ^ 3 * |-jetPolyTopHomog 3 cubicJet20Exponents c δ| < (1 : ℝ) / 4 := by
    rwa [abs_neg]
  have hF :
      jetPolyEval cubicJet20Exponents c (fun i => ω i - δ i) =
        jetPolyEval cubicJet20Exponents c ω +
          (-(∑ i : Fin 3, jetPolyPartial1 cubicJet20Exponents c i ω * δ i)) +
          (((1 : ℝ) / 2) *
            (∑ i : Fin 3, ∑ j : Fin 3,
              jetPolyPartial2 cubicJet20Exponents c i j ω * δ i * δ j)) +
          (-jetPolyTopHomog 3 cubicJet20Exponents c δ) := by
    rw [cubic_jet_exact_taylor_id]
    ring
  exact (jet_deg3_liouville_contradiction hZ hx0 hm hint hF ht0 ht1' ht2).2 ht3'

/-! ## Section 2: General `k`-Shift Repulsion-to-Dyadic & Cumulative Counting Pipeline -/

/-- **General `k`-Shift Repulsion-to-Dyadic Counting Theorem
(`general_k_shift_repulsion_to_dyadic_bound`)**:
For any `k ≥ 1`, `r ≥ 1`, `θ ∈ (0, 1)`, `K₀ ≥ 1`, `A₀ ≥ 1`, `N₀ ≥ 1`, and any family of dyadic
subsets `S N ⊆ [N, 2N)`, if for all `N ≥ N₀` (with `ℳ = ⌊N^θ⌋ ≥ 2r`), every subinterval
`[N_cal, N_cal + ⌈N / K₀⌉)` (`N_cal = N + b * ((N + K₀ - 1) / K₀)`, `b < K₀`) and every strictly
increasing `r`-divisible shift `k`-tuple `β : Fin k → ℕ` (`r ≤ β_0 < ... < β_{k-1} ≤ ℳ`) admits
at most `A₀ * N / ℳ^{k+1}` elements `n ∈ S N` with all `n - β_i ∈ S N`, then there exists an
explicit constant `C_bound > 0` such that `((S N).card : ℝ) ≤ C_bound * N^{1 - θ}` for all `N ≥ 1`. -/
theorem general_k_shift_repulsion_to_dyadic_bound
    (k r K₀ A₀ N₀ : ℕ) (_hk : 1 ≤ k) (hr : 1 ≤ r) (hK₀ : 1 ≤ K₀) (_hA₀ : 1 ≤ A₀)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (S : ℕ → Finset ℕ)
    (hS_sub : ∀ N : ℕ, S N ⊆ Finset.Ico N (2 * N))
    (hrep : ∀ (N : ℕ), N₀ ≤ N →
      let M : ℕ := Nat.floor ((N : ℝ) ^ θ)
      2 * r ≤ M →
      ∀ (b : Fin K₀) (β : Fin k → ℕ),
        StrictMono β →
        (∀ i : Fin k, r ∣ β i ∧ r ≤ β i ∧ β i ≤ M) →
        let H : ℕ := (N + K₀ - 1) / K₀
        let N_cal : ℕ := N + (b : ℕ) * H
        ∀ A_fib : Finset ℕ,
          (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧ n ∈ S N ∧ ∀ i : Fin k, n - β i ∈ S N) →
          (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ (k + 1))) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((S N).card : ℝ) ≤ C_bound * (N : ℝ) ^ (1 - θ) := by
  classical
  let N_thr : ℕ := max N₀ (Nat.ceil (Real.exp (Real.log (2 * (r : ℝ)) / θ)) + 1)
  let C_asymp : ℝ :=
    ((k * r : ℕ) : ℝ) +
      ((k * r + 1 : ℕ) : ℝ) * (1 + ((K₀ + 2 : ℕ) : ℝ) * (A₀ : ℝ)) * 2
  let C_bound : ℝ := max C_asymp ((N_thr : ℝ) + 1)
  have hC_asymp_pos : 0 < C_asymp := by dsimp [C_asymp]; positivity
  have hC_bound_pos : 0 < C_bound := lt_of_lt_of_le hC_asymp_pos (le_max_left _ _)
  refine ⟨C_bound, hC_bound_pos, fun N hN1 => ?_⟩
  have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
  have h1mθ_nn : 0 ≤ 1 - θ := by linarith only [hθ1]
  have h1_le_Nrpow : (1 : ℝ) ≤ (N : ℝ) ^ (1 - θ) := Real.one_le_rpow hN1_R h1mθ_nn
  by_cases hN_large : N_thr ≤ N
  · have hN_pos : (0 : ℝ) < (N : ℝ) := Nat.cast_pos.mpr hN1
    have hN₀ : N₀ ≤ N := le_trans (le_max_left _ _) hN_large
    have hN_exp : Nat.ceil (Real.exp (Real.log (2 * (r : ℝ)) / θ)) + 1 ≤ N :=
      le_trans (le_max_right _ _) hN_large
    have h2r_pos : (0 : ℝ) < 2 * (r : ℝ) := by positivity
    have h2r_le_rpow : ((2 * r : ℕ) : ℝ) ≤ (N : ℝ) ^ θ := by
      have hceil := Nat.le_ceil (Real.exp (Real.log (2 * (r : ℝ)) / θ))
      have hcast : (Nat.ceil (Real.exp (Real.log (2 * (r : ℝ)) / θ)) : ℝ) + 1 ≤ (N : ℝ) := by
        exact_mod_cast hN_exp
      have hexp_le : Real.exp (Real.log (2 * (r : ℝ)) / θ) ≤ (N : ℝ) := by
        linarith only [hceil, hcast]
      have hlog_le : Real.log (2 * (r : ℝ)) / θ ≤ Real.log (N : ℝ) := by
        have h := (Real.log_le_log_iff (Real.exp_pos _) hN_pos).mpr hexp_le
        rwa [Real.log_exp] at h
      have hmul_log : Real.log (2 * (r : ℝ)) ≤ Real.log (N : ℝ) * θ :=
        (div_le_iff₀ hθ0).mp hlog_le
      have hexp_rpow : Real.exp (Real.log (2 * (r : ℝ))) ≤ Real.exp (Real.log (N : ℝ) * θ) :=
        Real.exp_le_exp.mpr hmul_log
      rw [Real.exp_log h2r_pos, ← Real.rpow_def_of_pos hN_pos] at hexp_rpow
      push_cast
      exact hexp_rpow
    let M : ℕ := Nat.floor ((N : ℝ) ^ θ)
    have hM_low : 2 * r ≤ M := Nat.le_floor h2r_le_rpow
    have hM1 : 1 ≤ M := by omega
    have hrpow_lt_M1 : (N : ℝ) ^ θ < (M : ℝ) + 1 := Nat.lt_floor_add_one _
    have hM_half : ((1 : ℝ) / 2) * (N : ℝ) ^ θ ≤ (M : ℝ) := by
      have h2_le_2r : (2 : ℝ) ≤ ((2 * r : ℕ) : ℝ) := by exact_mod_cast (by omega : 2 ≤ 2 * r)
      have h2_le : (2 : ℝ) ≤ (N : ℝ) ^ θ := le_trans h2_le_2r h2r_le_rpow
      linarith only [h2_le, hrpow_lt_M1]
    let S_sol : Finset ℕ := S N
    set R_card : ℕ := S_sol.card
    let solEmb : Fin R_card ↪o ℕ := S_sol.orderEmbOfFin rfl
    let L_blk : ℕ := k * r + 1
    let q_tup : ℕ := R_card / L_blk
    let rem : ℕ := R_card % L_blk
    have hrem_le : rem ≤ k * r := by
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
    let tup : Fin q_tup → Fin (k * r + 1) → ℕ := fun u j =>
      solEmb ⟨L_blk * (u : ℕ) + (j : ℕ), hblk_idx u j⟩
    have htup_strict : ∀ u : Fin q_tup, StrictMono (tup u) := by
      intro u j1 j2 hj
      exact solEmb.strictMono
        (by change L_blk * (u : ℕ) + (j1 : ℕ) < L_blk * (u : ℕ) + (j2 : ℕ); omega)
    have htup_mem : ∀ (u : Fin q_tup) (j : Fin (k * r + 1)), tup u j ∈ S_sol :=
      fun u j => Finset.orderEmbOfFin_mem S_sol rfl _
    let j_bot : Fin (k * r + 1) := ⟨0, Nat.succ_pos _⟩
    let j_top : Fin (k * r + 1) := ⟨k * r, Nat.lt_succ_self _⟩
    let Wide : Finset (Fin q_tup) := Finset.univ.filter fun u => M < tup u j_top - tup u j_bot
    let Narrow : Finset (Fin q_tup) := Finset.univ.filter fun u => tup u j_top - tup u j_bot ≤ M
    have hq_split : q_tup = Wide.card + Narrow.card := by
      have hcomp :
          Narrow = Finset.univ.filter (fun u : Fin q_tup => ¬ (M < tup u j_top - tup u j_bot)) := by
        ext u
        simp only [Narrow, Finset.mem_filter, Finset.mem_univ, true_and, not_lt]
      rw [hcomp]
      have hcard := Finset.card_filter_add_card_filter_not
        (s := (Finset.univ : Finset (Fin q_tup)))
        (p := fun u : Fin q_tup => M < tup u j_top - tup u j_bot)
      simpa using hcard.symm
    have hR_part : R_card = rem + (k * r + 1) * (Wide.card + Narrow.card) := by
      rw [← hq_split]
      have hdiv := (Nat.div_add_mod R_card L_blk).symm
      dsimp [L_blk, q_tup, rem] at hdiv ⊢
      omega
    have hwide_bound : Wide.card * (M + 1) ≤ N := by
      let wEmb : Fin Wide.card ↪o Fin q_tup := Wide.orderEmbOfFin rfl
      refine prop21_wide_tuples_bound N M
        (fun idx_w => tup (wEmb idx_w) j_bot) (fun idx_w => tup (wEmb idx_w) j_top) ?_ ?_
      · intro idx_w
        have hk_mem := Finset.orderEmbOfFin_mem Wide rfl idx_w
        have hgap : M < tup (wEmb idx_w) j_top - tup (wEmb idx_w) j_bot :=
          (Finset.mem_filter.mp hk_mem).2
        have hbot_in := Finset.mem_Ico.mp (hS_sub N (htup_mem (wEmb idx_w) j_bot))
        have htop_in := Finset.mem_Ico.mp (hS_sub N (htup_mem (wEmb idx_w) j_top))
        exact ⟨hbot_in.1, htop_in.2, hgap⟩
      · intro k1 k2 hk_lt
        have hu_lt : (wEmb k1 : ℕ) < (wEmb k2 : ℕ) := wEmb.strictMono hk_lt
        have hidx_lt : L_blk * (wEmb k1 : ℕ) + k * r < L_blk * (wEmb k2 : ℕ) + 0 := by
          calc L_blk * (wEmb k1 : ℕ) + k * r
              < L_blk * (wEmb k1 : ℕ) + L_blk := Nat.add_lt_add_left (Nat.lt_succ_self (k * r)) _
            _ = L_blk * ((wEmb k1 : ℕ) + 1) := (Nat.mul_add_one L_blk (wEmb k1 : ℕ)).symm
            _ ≤ L_blk * (wEmb k2 : ℕ) := Nat.mul_le_mul_left L_blk hu_lt
            _ = L_blk * (wEmb k2 : ℕ) + 0 := rfl
        exact le_of_lt (solEmb.strictMono hidx_lt)
    have hnarrow_extract : ∀ u : Narrow,
        ∃ (n_u : ℕ) (j_u : Fin (k * r + 1)) (β_u : Fin k → ℕ),
          n_u = tup u.1 j_u ∧
          n_u ∈ S_sol ∧
          StrictMono β_u ∧
          (∀ i : Fin k, r ∣ β_u i ∧ r ≤ β_u i ∧ β_u i ≤ M) ∧
          (∀ i : Fin k, n_u - β_u i ∈ S_sol) := by
      intro u
      have hdiam : tup u.1 j_top - tup u.1 j_bot ≤ M := (Finset.mem_filter.mp u.2).2
      obtain ⟨idx, hidx_strict, hβ_p, hβ_strict⟩ :=
        prop21_mod_r_pigeonhole_tuple (m := k) (r := r) (M := M) hr
          (tup u.1) (htup_strict u.1) hdiam
      let j_u := idx ⟨k, Nat.lt_succ_self k⟩
      let n_u := tup u.1 j_u
      let β_u : Fin k → ℕ := fun i =>
        n_u - tup u.1 (idx ⟨k - 1 - (i : ℕ), by have := i.isLt; omega⟩)
      refine ⟨n_u, j_u, β_u, rfl, htup_mem u.1 j_u, hβ_strict, hβ_p, ?_⟩
      intro i
      set k_sub : Fin (k + 1) := ⟨k - 1 - (i : ℕ), by have := i.isLt; omega⟩
      have hlt_idx : k_sub < ⟨k, Nat.lt_succ_self k⟩ := by
        change k - 1 - (i : ℕ) < k
        have := i.isLt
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
    let H : ℕ := (N + K₀ - 1) / K₀
    have hH_pos : 1 ≤ H := by
      dsimp [H]
      exact (Nat.le_div_iff_mul_le hK₀).mpr (by omega)
    have hKH : N ≤ K₀ * H := by
      dsimp [H]
      have hdiv_mod := Nat.div_add_mod (N + K₀ - 1) K₀
      have hmod_lt := Nat.mod_lt (N + K₀ - 1) hK₀
      omega
    let subIdx : Narrow → Fin K₀ := fun u =>
      ⟨(n_nar u - N) / H, by
        have hmem_Ico := Finset.mem_Ico.mp (hS_sub N (hn_nar_mem u))
        have hdiff_lt : n_nar u - N < K₀ * H := by omega
        exact (Nat.div_lt_iff_lt_mul hH_pos).mpr hdiff_lt⟩
    let betaFin : Narrow → (Fin k → Fin M) := fun u i =>
      ⟨β_nar u i - 1, by
        have h1 := (hβ_nar_prop u i).2.1
        have h2 := (hβ_nar_prop u i).2.2
        omega⟩
    let bucketMap : Narrow → Fin K₀ × (Fin k → Fin M) := fun u => (subIdx u, betaFin u)
    have hbucket_bound :
        ∀ b : Fin K₀ × (Fin k → Fin M),
          ((Finset.univ.filter (fun u : Narrow => bucketMap u = b)).card : ℝ) ≤
            ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ (k + 1)) := by
      intro b
      let Fib : Finset Narrow := Finset.univ.filter (fun u : Narrow => bucketMap u = b)
      change (Fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ (k + 1))
      by_cases hFib : Fib.Nonempty
      · obtain ⟨u₀, hu₀⟩ := hFib
        have hb0 : bucketMap u₀ = b := (Finset.mem_filter.mp hu₀).2
        let k_b : Fin K₀ := b.1
        let N_cal_b : ℕ := N + (k_b : ℕ) * H
        let β_rep : Fin k → ℕ := β_nar u₀
        have hβ_eq_on_Fib : ∀ u ∈ Fib, β_nar u = β_rep := by
          intro u hu
          have hbu : bucketMap u = b := (Finset.mem_filter.mp hu).2
          have hbf : betaFin u = betaFin u₀ :=
            (congr_arg Prod.snd hbu).trans (congr_arg Prod.snd hb0).symm
          funext i
          have hval := congr_arg Fin.val (congr_fun hbf i)
          dsimp [betaFin] at hval
          have hu_pos := (hβ_nar_prop u i).2.1
          have hu0_pos := (hβ_nar_prop u₀ i).2.1
          dsimp [β_rep]
          omega
        let A_fib : Finset ℕ := Finset.image n_nar Fib
        have hAfib_card : A_fib.card = Fib.card :=
          Finset.card_image_of_injective Fib hn_nar_inj
        have hAfib_sub : ∀ n ∈ A_fib,
            N_cal_b ≤ n ∧ n < N_cal_b + H ∧ n ∈ S N ∧ ∀ i : Fin k, n - β_rep i ∈ S N := by
          intro n hn
          obtain ⟨u, hu, rfl⟩ := Finset.mem_image.mp hn
          have hbu : subIdx u = k_b := congr_arg Prod.fst (Finset.mem_filter.mp hu).2
          have hu_Ico := Finset.mem_Ico.mp (hS_sub N (hn_nar_mem u))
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
        exact hrep N hN₀ hM_low k_b β_rep (hβ_nar_strict u₀) (hβ_nar_prop u₀) A_fib hAfib_sub
      · rw [Finset.not_nonempty_iff_eq_empty.mp hFib]
        simp only [Finset.card_empty, Nat.cast_zero]
        positivity
    have hnarrow_card :
        (Narrow.card : ℝ) ≤
          (M : ℝ) ^ k * ((K₀ + 2 : ℕ) : ℝ) * (((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ (k + 1))) := by
      have hfib_sum :
          (∑ b : Fin K₀ × (Fin k → Fin M),
            (Finset.univ.filter (fun u : Narrow => bucketMap u = b)).card) = Narrow.card := by
        have h := Finset.card_eq_sum_card_fiberwise
          (f := bucketMap) (s := (Finset.univ : Finset Narrow))
          (t := (Finset.univ : Finset (Fin K₀ × (Fin k → Fin M))))
          (fun _ _ => Finset.mem_univ _)
        simpa [Finset.card_univ, Fintype.card_coe] using h.symm
      have hfib_R :
          (Narrow.card : ℝ) =
            ∑ b : Fin K₀ × (Fin k → Fin M),
              ((Finset.univ.filter (fun u : Narrow => bucketMap u = b)).card : ℝ) := by
        rw [← hfib_sum, Nat.cast_sum]
      rw [hfib_R]
      calc ∑ b : Fin K₀ × (Fin k → Fin M),
              ((Finset.univ.filter (fun u : Narrow => bucketMap u = b)).card : ℝ)
          ≤ ∑ _b : Fin K₀ × (Fin k → Fin M), ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ (k + 1)) :=
            Finset.sum_le_sum fun b _ => hbucket_bound b
        _ = (K₀ : ℝ) * (M : ℝ) ^ k * (((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ (k + 1))) := by
            simp [Fintype.card_prod, Fintype.card_pi, Fintype.card_fin]
        _ ≤ (M : ℝ) ^ k * ((K₀ + 2 : ℕ) : ℝ) *
              (((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ (k + 1))) := by
            push_cast
            have hterm_nn :
                (0 : ℝ) ≤ (M : ℝ) ^ k * (((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ (k + 1))) := by
              positivity
            nlinarith only [hterm_nn]
    have htot := prop21_total_solutions_bound (K₀ := K₀) (A₀ := A₀)
      hM1 hR_part hrem_le hwide_bound hnarrow_card
    have hN_div_M : (N : ℝ) / (M : ℝ) ≤ 2 * (N : ℝ) ^ (1 - θ) := by
      have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM1
      rw [div_le_iff₀ hM_pos]
      calc (N : ℝ)
          = (N : ℝ) ^ (1 - θ) * (N : ℝ) ^ θ := by
            conv_lhs => rw [← Real.rpow_one (N : ℝ)]
            rw [← Real.rpow_add hN_pos]
            congr 1
            ring
        _ = 2 * (N : ℝ) ^ (1 - θ) * (((1 : ℝ) / 2) * (N : ℝ) ^ θ) := by ring
        _ ≤ 2 * (N : ℝ) ^ (1 - θ) * (M : ℝ) :=
            mul_le_mul_of_nonneg_left hM_half (by positivity)
    have hR_le_asymp : (R_card : ℝ) ≤ C_asymp * (N : ℝ) ^ (1 - θ) := by
      dsimp [C_asymp]
      have h1 : (k * r : ℝ) ≤ ((k * r : ℕ) : ℝ) * (N : ℝ) ^ (1 - θ) := by
        push_cast
        exact le_mul_of_one_le_right (by positivity) h1_le_Nrpow
      have hcoeff_nn :
          (0 : ℝ) ≤ ((k * r + 1 : ℕ) : ℝ) * (1 + ((K₀ + 2 : ℕ) : ℝ) * (A₀ : ℝ)) := by
        positivity
      have h2 := mul_le_mul_of_nonneg_left hN_div_M hcoeff_nn
      calc (R_card : ℝ)
          ≤ (k * r : ℝ) +
              ((k * r + 1 : ℕ) : ℝ) * (1 + ((K₀ + 2 : ℕ) : ℝ) * (A₀ : ℝ)) *
                ((N : ℝ) / (M : ℝ)) := htot
        _ ≤ ((k * r : ℕ) : ℝ) * (N : ℝ) ^ (1 - θ) +
              ((k * r + 1 : ℕ) : ℝ) * (1 + ((K₀ + 2 : ℕ) : ℝ) * (A₀ : ℝ)) *
                (2 * (N : ℝ) ^ (1 - θ)) := add_le_add h1 h2
        _ = (((k * r : ℕ) : ℝ) +
              ((k * r + 1 : ℕ) : ℝ) * (1 + ((K₀ + 2 : ℕ) : ℝ) * (A₀ : ℝ)) * 2) *
              (N : ℝ) ^ (1 - θ) := by ring
    exact hR_le_asymp.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity))
  · have hlt : N < N_thr := not_le.mp hN_large
    have hcard_le_N : (S N).card ≤ N := by
      calc (S N).card
          ≤ (Finset.Ico N (2 * N)).card := Finset.card_le_card (hS_sub N)
        _ = N := by simp; omega
    have hN_le_C : (N : ℝ) ≤ C_bound := by
      have h1 : (N : ℝ) ≤ (N_thr : ℝ) + 1 := by
        have hcast : (N : ℝ) ≤ (N_thr : ℝ) := by exact_mod_cast (le_of_lt hlt)
        linarith only [hcast]
      exact h1.trans (le_max_right _ _)
    calc ((S N).card : ℝ)
        ≤ (N : ℝ) := by exact_mod_cast hcard_le_N
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ C_bound * (N : ℝ) ^ (1 - θ) :=
          mul_le_mul hN_le_C h1_le_Nrpow zero_le_one (le_of_lt hC_bound_pos)

/-- **`k = 3` Shift-Triple Combinatorial Counting Lemma (`k_shift_repulsion_to_dyadic_bound`)**:
If every `r`-divisible shift triple `(β_1, β_2, β_3) ∈ [r, ℳ]^3` (`ℳ = ⌊N^θ⌋`, `θ ∈ (0, 1)`)
admits at most `A₀ N / ℳ^4` admissible 4-tuples `(n - β_3, n - β_2, n - β_1, n)` in each of the
`K₀` subintervals of `[N, 2N)`, then `# (S N) ≤ C · N^{1 - θ}` for all `N ≥ 1`. -/
theorem k_shift_repulsion_to_dyadic_bound
    (r K₀ A₀ N₀ : ℕ) (hr : 1 ≤ r) (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (S : ℕ → Finset ℕ)
    (hS_sub : ∀ N : ℕ, S N ⊆ Finset.Ico N (2 * N))
    (hrep3 : ∀ (N : ℕ), N₀ ≤ N →
      let M : ℕ := Nat.floor ((N : ℝ) ^ θ)
      2 * r ≤ M →
      ∀ (b : Fin K₀) (β : Fin 3 → ℕ),
        StrictMono β →
        (∀ i : Fin 3, r ∣ β i ∧ r ≤ β i ∧ β i ≤ M) →
        let H : ℕ := (N + K₀ - 1) / K₀
        let N_cal : ℕ := N + (b : ℕ) * H
        ∀ A_fib : Finset ℕ,
          (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧ n ∈ S N ∧ ∀ i : Fin 3, n - β i ∈ S N) →
          (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4)) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((S N).card : ℝ) ≤ C_bound * (N : ℝ) ^ (1 - θ) :=
  general_k_shift_repulsion_to_dyadic_bound 3 r K₀ A₀ N₀ (by omega) hr hK₀ hA₀ hθ0 hθ1 S hS_sub
    hrep3

/-- **`k = 1` Single-Shift Pair Combinatorial Counting Lemma (`k1_pair_repulsion_to_dyadic_bound`)**:
If every `r`-divisible shift `β_1 ∈ [r, ℳ]` (`ℳ = ⌊N^θ⌋`, `θ ∈ (0, 1)`) admits at most
`A₀ N / ℳ^2` admissible pairs `(n - β_1, n)` in each of the `K₀` subintervals of `[N, 2N)`, then
`# (S N) ≤ C · N^{1 - θ}` for all `N ≥ 1`. -/
theorem k1_pair_repulsion_to_dyadic_bound
    (r K₀ A₀ N₀ : ℕ) (hr : 1 ≤ r) (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (S : ℕ → Finset ℕ)
    (hS_sub : ∀ N : ℕ, S N ⊆ Finset.Ico N (2 * N))
    (hrep1 : ∀ (N : ℕ), N₀ ≤ N →
      let M : ℕ := Nat.floor ((N : ℝ) ^ θ)
      2 * r ≤ M →
      ∀ (b : Fin K₀) (β₁ : ℕ),
        r ∣ β₁ → r ≤ β₁ → β₁ ≤ M →
        let H : ℕ := (N + K₀ - 1) / K₀
        let N_cal : ℕ := N + (b : ℕ) * H
        ∀ A_fib : Finset ℕ,
          (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧ n ∈ S N ∧ n - β₁ ∈ S N) →
          (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2)) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((S N).card : ℝ) ≤ C_bound * (N : ℝ) ^ (1 - θ) := by
  refine general_k_shift_repulsion_to_dyadic_bound 1 r K₀ A₀ N₀ (le_refl 1) hr hK₀ hA₀ hθ0 hθ1
    S hS_sub ?_
  intro N hN₀ M hM_low b β _hβ_strict hβ_prop H N_cal A_fib hAfib
  have h0 := hβ_prop 0
  exact hrep1 N hN₀ hM_low b (β 0) h0.1 h0.2.1 h0.2.2 A_fib
    (fun n hn => ⟨(hAfib n hn).1, (hAfib n hn).2.1, (hAfib n hn).2.2.1, (hAfib n hn).2.2.2 0⟩)

/-- **General Dyadic-to-Cumulative `[1, N]` Summation for Arbitrary Exponent `γ > 0`
(`dyadic_to_cumulative_rpow`)**:
Generalizes `dyadic_to_cumulative_five_sixths` in `Theorem11Main.lean` to any `γ > 0`. -/
theorem dyadic_to_cumulative_rpow
    (p : ℕ → Prop) [DecidablePred p]
    {γ C : ℝ} (hγ : 0 < γ) (hC : 0 < C)
    (hdyadic : ∀ M : ℕ, 1 ≤ M →
      (((Finset.Ico M (2 * M)).filter p).card : ℝ) ≤ C * (M : ℝ) ^ γ) :
    let q : ℝ := (2 : ℝ) ^ γ
    0 < C * (q / (q - 1)) ∧
      ∀ N : ℕ, 1 ≤ N →
        (((Finset.Icc 1 N).filter p).card : ℝ) ≤
          (C * (q / (q - 1))) * (N : ℝ) ^ γ := by
  intro q
  have hq_gt1 : 1 < q := Real.one_lt_rpow (by norm_num : (1 : ℝ) < 2) hγ
  have hqm1_pos : 0 < q - 1 := sub_pos.mpr hq_gt1
  refine ⟨by positivity, fun N hN1 => ?_⟩
  set K : ℕ := Nat.log 2 N
  have h2K_le_N : 2 ^ K ≤ N := Nat.pow_log_le_self 2 (by omega : N ≠ 0)
  have hsub :
      (Finset.Icc 1 N).filter p ⊆
        (Finset.range (K + 1)).biUnion (fun m => (Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter p) := by
    intro n hn
    simp only [Finset.mem_filter, Finset.mem_Icc] at hn
    rcases hn with ⟨⟨hn1, hnN⟩, hpn⟩
    simp only [Finset.mem_biUnion, Finset.mem_range, Finset.mem_filter, Finset.mem_Ico]
    refine ⟨Nat.log 2 n, ?_, ⟨?_, ?_⟩, hpn⟩
    · by_contra hge
      have hK_le : K + 1 ≤ Nat.log 2 n := not_lt.mp hge
      have h1 : 2 ^ (K + 1) ≤ 2 ^ Nat.log 2 n :=
        Nat.pow_le_pow_right (by omega : 0 < 2) hK_le
      have h2 : 2 ^ Nat.log 2 n ≤ n := Nat.pow_log_le_self 2 (by omega : n ≠ 0)
      have h3 : N < 2 ^ (K + 1) := Nat.lt_pow_succ_log_self (by omega : 1 < 2) N
      omega
    · exact Nat.pow_log_le_self 2 (by omega : n ≠ 0)
    · have hlt := Nat.lt_pow_succ_log_self (by omega : 1 < 2) n
      simpa [Nat.succ_eq_add_one, pow_succ'] using hlt
  have hcard_nat :
      ((Finset.Icc 1 N).filter p).card ≤
        ∑ m ∈ Finset.range (K + 1), ((Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter p).card :=
    (Finset.card_le_card hsub).trans Finset.card_biUnion_le
  have h2k_rpow : ∀ m : ℕ, (((2 ^ m : ℕ) : ℝ) ^ γ) = q ^ m := by
    intro m
    dsimp [q]
    push_cast
    rw [← Real.rpow_natCast (2 : ℝ) m, ← Real.rpow_natCast ((2 : ℝ) ^ γ) m,
      ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2), ← Real.rpow_mul (by norm_num : (0 : ℝ) ≤ 2),
      mul_comm]
  have hgeom :
      ∑ m ∈ Finset.range (K + 1), q ^ m ≤ (q / (q - 1)) * (N : ℝ) ^ γ := by
    have hmul := geom_sum_mul q (K + 1)
    have hq_nn : 0 ≤ q := le_of_lt (lt_trans zero_lt_one hq_gt1)
    have hsum_le : (∑ m ∈ Finset.range (K + 1), q ^ m) * (q - 1) ≤ q * q ^ K := by
      rw [hmul, pow_succ']
      have hq_pow_nn : 0 ≤ q ^ K := pow_nonneg hq_nn K
      nlinarith only [hq_nn, hq_pow_nn]
    have hqK_le : q ^ K ≤ (N : ℝ) ^ γ := by
      rw [← h2k_rpow K]
      exact Real.rpow_le_rpow (Nat.cast_nonneg _) (by exact_mod_cast h2K_le_N) (le_of_lt hγ)
    have hdiv : ∑ m ∈ Finset.range (K + 1), q ^ m ≤ (q * q ^ K) / (q - 1) :=
      (le_div_iff₀ hqm1_pos).mpr hsum_le
    calc ∑ m ∈ Finset.range (K + 1), q ^ m
        ≤ (q * q ^ K) / (q - 1) := hdiv
      _ = (q / (q - 1)) * q ^ K := by ring
      _ ≤ (q / (q - 1)) * (N : ℝ) ^ γ :=
          mul_le_mul_of_nonneg_left hqK_le (by positivity)
  calc (((Finset.Icc 1 N).filter p).card : ℝ)
      ≤ ∑ m ∈ Finset.range (K + 1), (((Finset.Ico (2 ^ m) (2 * 2 ^ m)).filter p).card : ℝ) := by
        exact_mod_cast hcard_nat
    _ ≤ ∑ m ∈ Finset.range (K + 1), C * ((2 ^ m : ℕ) : ℝ) ^ γ :=
        Finset.sum_le_sum fun m _ => hdyadic (2 ^ m) (Nat.one_le_pow m 2 (by omega))
    _ = C * ∑ m ∈ Finset.range (K + 1), q ^ m := by
        rw [← Finset.mul_sum]
        congr 1
        exact Finset.sum_congr rfl fun m _ => h2k_rpow m
    _ ≤ C * ((q / (q - 1)) * (N : ℝ) ^ γ) :=
        mul_le_mul_of_nonneg_left hgeom (le_of_lt hC)
    _ = (C * (q / (q - 1))) * (N : ℝ) ^ γ := by ring

/-! ## Section 3: Explicit Exponent Specializations (`N^{401/500}`, `N^{4/5}`, `N^{92/125}`, `N^{17/25}`, `N^{2/3}`) -/

/-- Specialization of `k_shift_repulsion_to_dyadic_bound` at `θ = 99 / 500` (`r ≥ 3`, Quadratic
Jet-Padé) giving `O(N^{401/500})`. -/
theorem quadratic_jet_dyadic_401_500_of_repulsion
    (r K₀ A₀ N₀ : ℕ) (hr : 3 ≤ r) (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀)
    (S : ℕ → Finset ℕ) (hS_sub : ∀ N : ℕ, S N ⊆ Finset.Ico N (2 * N))
    (hrep3 : ∀ (N : ℕ), N₀ ≤ N →
      let M : ℕ := Nat.floor ((N : ℝ) ^ ((99 : ℝ) / 500))
      2 * r ≤ M →
      ∀ (b : Fin K₀) (β : Fin 3 → ℕ),
        StrictMono β →
        (∀ i : Fin 3, r ∣ β i ∧ r ≤ β i ∧ β i ≤ M) →
        let H : ℕ := (N + K₀ - 1) / K₀
        let N_cal : ℕ := N + (b : ℕ) * H
        ∀ A_fib : Finset ℕ,
          (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧ n ∈ S N ∧ ∀ i : Fin 3, n - β i ∈ S N) →
          (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4)) :
    (∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((S N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((401 : ℝ) / 500)) ∧
    ((401 : ℝ) / 500 < (5 : ℝ) / 6) := by
  obtain ⟨C_bound, hC_pos, hC⟩ :=
    k_shift_repulsion_to_dyadic_bound r K₀ A₀ N₀ (by omega) hK₀ hA₀
      (θ := (99 : ℝ) / 500) (by norm_num) (by norm_num) S hS_sub hrep3
  have hexp : (1 : ℝ) - (99 : ℝ) / 500 = (401 : ℝ) / 500 := by norm_num
  rw [hexp] at hC
  exact ⟨⟨C_bound, hC_pos, hC⟩, by norm_num⟩

/-- Specialization of `k_shift_repulsion_to_dyadic_bound` at `θ = 1 / 5` (`r ≥ 4`, Cubic
Multivariate Jet-Padé) giving **`O(N^{4/5})`**. -/
theorem cubic_jet_dyadic_4_5_of_repulsion
    (r K₀ A₀ N₀ : ℕ) (hr : 4 ≤ r) (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀)
    (S : ℕ → Finset ℕ) (hS_sub : ∀ N : ℕ, S N ⊆ Finset.Ico N (2 * N))
    (hrep3 : ∀ (N : ℕ), N₀ ≤ N →
      let M : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 5))
      2 * r ≤ M →
      ∀ (b : Fin K₀) (β : Fin 3 → ℕ),
        StrictMono β →
        (∀ i : Fin 3, r ∣ β i ∧ r ≤ β i ∧ β i ≤ M) →
        let H : ℕ := (N + K₀ - 1) / K₀
        let N_cal : ℕ := N + (b : ℕ) * H
        ∀ A_fib : Finset ℕ,
          (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧ n ∈ S N ∧ ∀ i : Fin 3, n - β i ∈ S N) →
          (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4)) :
    (∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((S N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((4 : ℝ) / 5)) ∧
    ((4 : ℝ) / 5 < (401 : ℝ) / 500) := by
  obtain ⟨C_bound, hC_pos, hC⟩ :=
    k_shift_repulsion_to_dyadic_bound r K₀ A₀ N₀ (by omega) hK₀ hA₀
      (θ := (1 : ℝ) / 5) (by norm_num) (by norm_num) S hS_sub hrep3
  have hexp : (1 : ℝ) - (1 : ℝ) / 5 = (4 : ℝ) / 5 := by norm_num
  rw [hexp] at hC
  exact ⟨⟨C_bound, hC_pos, hC⟩, by norm_num⟩

/-- Specialization of `k1_pair_repulsion_to_dyadic_bound` at `θ = 33 / 125` (`d = 6`, Hybrid
Single-Shift Kummer Jet-Padé) giving `O(N^{92/125})` (`< N^{3/4}`). -/
theorem hybrid_kummer_d6_dyadic_92_125_of_repulsion
    (r K₀ A₀ N₀ : ℕ) (hr : 6 ≤ r) (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀)
    (S : ℕ → Finset ℕ) (hS_sub : ∀ N : ℕ, S N ⊆ Finset.Ico N (2 * N))
    (hrep1 : ∀ (N : ℕ), N₀ ≤ N →
      let M : ℕ := Nat.floor ((N : ℝ) ^ ((33 : ℝ) / 125))
      2 * r ≤ M →
      ∀ (b : Fin K₀) (β₁ : ℕ),
        r ∣ β₁ → r ≤ β₁ → β₁ ≤ M →
        let H : ℕ := (N + K₀ - 1) / K₀
        let N_cal : ℕ := N + (b : ℕ) * H
        ∀ A_fib : Finset ℕ,
          (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧ n ∈ S N ∧ n - β₁ ∈ S N) →
          (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2)) :
    (∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((S N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((92 : ℝ) / 125)) ∧
    ((92 : ℝ) / 125 < (3 : ℝ) / 4) := by
  obtain ⟨C_bound, hC_pos, hC⟩ :=
    k1_pair_repulsion_to_dyadic_bound r K₀ A₀ N₀ (by omega) hK₀ hA₀
      (θ := (33 : ℝ) / 125) (by norm_num) (by norm_num) S hS_sub hrep1
  have hexp : (1 : ℝ) - (33 : ℝ) / 125 = (92 : ℝ) / 125 := by norm_num
  rw [hexp] at hC
  exact ⟨⟨C_bound, hC_pos, hC⟩, by norm_num⟩

/-- Specialization of `k1_pair_repulsion_to_dyadic_bound` at `θ = 8 / 25` (`d = 7`, Hybrid
Single-Shift Kummer Jet-Padé) giving `O(N^{17/25})` (`< N^{7/10}`). -/
theorem hybrid_kummer_d7_dyadic_17_25_of_repulsion
    (r K₀ A₀ N₀ : ℕ) (hr : 7 ≤ r) (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀)
    (S : ℕ → Finset ℕ) (hS_sub : ∀ N : ℕ, S N ⊆ Finset.Ico N (2 * N))
    (hrep1 : ∀ (N : ℕ), N₀ ≤ N →
      let M : ℕ := Nat.floor ((N : ℝ) ^ ((8 : ℝ) / 25))
      2 * r ≤ M →
      ∀ (b : Fin K₀) (β₁ : ℕ),
        r ∣ β₁ → r ≤ β₁ → β₁ ≤ M →
        let H : ℕ := (N + K₀ - 1) / K₀
        let N_cal : ℕ := N + (b : ℕ) * H
        ∀ A_fib : Finset ℕ,
          (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧ n ∈ S N ∧ n - β₁ ∈ S N) →
          (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2)) :
    (∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((S N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((17 : ℝ) / 25)) ∧
    ((17 : ℝ) / 25 < (7 : ℝ) / 10) := by
  obtain ⟨C_bound, hC_pos, hC⟩ :=
    k1_pair_repulsion_to_dyadic_bound r K₀ A₀ N₀ (by omega) hK₀ hA₀
      (θ := (8 : ℝ) / 25) (by norm_num) (by norm_num) S hS_sub hrep1
  have hexp : (1 : ℝ) - (8 : ℝ) / 25 = (17 : ℝ) / 25 := by norm_num
  rw [hexp] at hC
  exact ⟨⟨C_bound, hC_pos, hC⟩, by norm_num⟩

/-- Specialization of `k1_pair_repulsion_to_dyadic_bound` at `θ = 1 / 3` (`d ≥ 8`, Hybrid
Single-Shift Kummer Jet-Padé) giving **`O(N^{2/3})`**. -/
theorem hybrid_kummer_d_ge_8_dyadic_2_3_of_repulsion
    (r K₀ A₀ N₀ : ℕ) (hr : 8 ≤ r) (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀)
    (S : ℕ → Finset ℕ) (hS_sub : ∀ N : ℕ, S N ⊆ Finset.Ico N (2 * N))
    (hrep1 : ∀ (N : ℕ), N₀ ≤ N →
      let M : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 3))
      2 * r ≤ M →
      ∀ (b : Fin K₀) (β₁ : ℕ),
        r ∣ β₁ → r ≤ β₁ → β₁ ≤ M →
        let H : ℕ := (N + K₀ - 1) / K₀
        let N_cal : ℕ := N + (b : ℕ) * H
        ∀ A_fib : Finset ℕ,
          (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧ n ∈ S N ∧ n - β₁ ∈ S N) →
          (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2)) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((S N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨C_bound, hC_pos, hC⟩ :=
    k1_pair_repulsion_to_dyadic_bound r K₀ A₀ N₀ (by omega) hK₀ hA₀
      (θ := (1 : ℝ) / 3) (by norm_num) (by norm_num) S hS_sub hrep1
  have hexp : (1 : ℝ) - (1 : ℝ) / 3 = (2 : ℝ) / 3 := by norm_num
  rw [hexp] at hC
  exact ⟨C_bound, hC_pos, hC⟩

/-! ## Section 4: Direct Connection to `PadeLean.Theorem11Main` (`pure_shifted_power_no_large_solutions` & `monic_tschirnhaus_depression`) -/

/-- **Pure Shifted-Power Degenerate Finiteness (`pure_shifted_power_no_large_solutions`)**:
Directly connects `tschirnhaus_depression_eval_id`, `monomial_factorial_no_solution_of_gt`,
and `shifted_monomial_factorial_no_solution_of_gt` from `PadeLean.Theorem11Main`:
1. For any `s, a ≠ 0`, `b, c ∈ ℤ`, and `r ≥ 2`, `s * n! = a * (b * x + c)^r` has no solution `x`
   for `n ≥ 2 * (a^{r - 1} * s).natAbs + 2`;
2. Whenever `P ∈ ℤ[X]` (`deg P ≥ 2`) satisfies `tschirnhausRemainder P = 0` (`s ≠ 0`),
   `polyFactorialSolutions P s N = ∅` for all `N ≥ 2 * (tschirnhausMultiplier P * s).natAbs + 2`. -/
theorem pure_shifted_power_no_large_solutions :
    (∀ (s a b c : ℤ), s ≠ 0 → a ≠ 0 → ∀ (r : ℕ), 2 ≤ r →
      ∀ (n : ℕ), 2 * (a ^ (r - 1) * s).natAbs + 2 ≤ n →
        ¬ ∃ x : ℤ, s * (n.factorial : ℤ) = a * (b * x + c) ^ r) ∧
    (∀ (P : Polynomial ℤ), 2 ≤ P.natDegree → P.leadingCoeff ≠ 0 →
      tschirnhausRemainder P = 0 →
      ∀ (s : ℤ), s ≠ 0 →
      ∀ (N : ℕ), 2 * (tschirnhausMultiplier P * s).natAbs + 2 ≤ N →
        polyFactorialSolutions P s N = ∅) := by
  refine ⟨fun s a b c hs ha r hr n hn =>
    shifted_monomial_factorial_no_solution_of_gt s a b c hs ha r hr n hn, ?_⟩
  intro P hdeg hlead hrem0 s hs N hN
  rw [Finset.eq_empty_iff_forall_notMem]
  intro n hn
  simp only [polyFactorialSolutions, Finset.mem_filter, Finset.mem_Ico] at hn
  rcases hn with ⟨⟨hn_low, _⟩, ⟨x, hx⟩⟩
  have hM_ne : tschirnhausMultiplier P ≠ 0 := by
    unfold tschirnhausMultiplier
    have hr_ne : (P.natDegree : ℤ) ≠ 0 := by exact_mod_cast (by omega : P.natDegree ≠ 0)
    exact mul_ne_zero (pow_ne_zero _ hr_ne) (pow_ne_zero _ hlead)
  have hA_ne : tschirnhausMultiplier P * s ≠ 0 := mul_ne_zero hM_ne hs
  have hid := tschirnhaus_depression_eval_id P hdeg x
  dsimp only at hid
  rw [hrem0, Polynomial.eval_zero, add_zero] at hid
  set y : ℤ := (P.natDegree : ℤ) * P.leadingCoeff * x + P.coeff (P.natDegree - 1)
  have hy_eq : (tschirnhausMultiplier P * s) * (n.factorial : ℤ) = y ^ P.natDegree := by
    calc (tschirnhausMultiplier P * s) * (n.factorial : ℤ)
        = tschirnhausMultiplier P * (s * (n.factorial : ℤ)) := by ring
      _ = tschirnhausMultiplier P * P.eval x := by rw [hx]
      _ = y ^ P.natDegree := hid
  exact monomial_factorial_no_solution_of_gt (tschirnhausMultiplier P * s) hA_ne
    P.natDegree hdeg n (le_trans hN hn_low) ⟨y, hy_eq⟩

/-- Remainder polynomial magnitude bound for general depressed gap `2 ≤ d ≤ P.natDegree`:
whenever `(tschirnhausRemainder P).natDegree ≤ P.natDegree - d` and `y ≠ 0`,
`|((tschirnhausRemainder P).eval y : ℝ)| ≤ tschirnhausBoundConst P * (y.natAbs : ℝ) ^ (P.natDegree - d)`. -/
theorem tschirnhausRemainder_eval_abs_le_gap
    (P : Polynomial ℤ) {d : ℕ} (hd2 : 2 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    {y : ℤ} (hy : y ≠ 0) :
    |(((tschirnhausRemainder P).eval y : ℤ) : ℝ)| ≤
      tschirnhausBoundConst P * (y.natAbs : ℝ) ^ (P.natDegree - d) := by
  have hy_abs : |(y : ℝ)| = (y.natAbs : ℝ) := abs_int_cast_eq_natAbs y
  have hy1 : (1 : ℝ) ≤ (y.natAbs : ℝ) := by exact_mod_cast (Int.natAbs_pos.mpr hy)
  have hdeg_lt : (tschirnhausRemainder P).natDegree < P.natDegree - d + 1 := by omega
  rw [Polynomial.eval_eq_sum_range' hdeg_lt y]
  push_cast
  calc |∑ k ∈ Finset.range (P.natDegree - d + 1),
          ((tschirnhausRemainder P).coeff k : ℝ) * (y : ℝ) ^ k|
      ≤ ∑ k ∈ Finset.range (P.natDegree - d + 1),
          |((tschirnhausRemainder P).coeff k : ℝ) * (y : ℝ) ^ k| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ k ∈ Finset.range (P.natDegree - d + 1),
          |((tschirnhausRemainder P).coeff k : ℝ)| * (y.natAbs : ℝ) ^ (P.natDegree - d) := by
        refine Finset.sum_le_sum fun k hk => ?_
        have hk_lt : k < P.natDegree - d + 1 := Finset.mem_range.mp hk
        rw [abs_mul, abs_pow, hy_abs]
        refine mul_le_mul_of_nonneg_left ?_ (abs_nonneg _)
        exact pow_le_pow_right₀ hy1 (by omega : k ≤ P.natDegree - d)
    _ = (∑ k ∈ Finset.range (P.natDegree - d + 1),
          |((tschirnhausRemainder P).coeff k : ℝ)|) * (y.natAbs : ℝ) ^ (P.natDegree - d) :=
        (Finset.sum_mul _ _ _).symm
    _ ≤ tschirnhausBoundConst P * (y.natAbs : ℝ) ^ (P.natDegree - d) := by
        refine mul_le_mul_of_nonneg_right ?_ (by positivity)
        dsimp [tschirnhausBoundConst]
        have hsub_range : Finset.range (P.natDegree - d + 1) ⊆ Finset.range (P.natDegree - 1) :=
          Finset.range_mono (by omega)
        have hsum_le :
            ∑ k ∈ Finset.range (P.natDegree - d + 1), |((tschirnhausRemainder P).coeff k : ℝ)| ≤
              ∑ k ∈ Finset.range (P.natDegree - 1), |((tschirnhausRemainder P).coeff k : ℝ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg hsub_range (fun _ _ _ => abs_nonneg _)
        linarith only [hsum_le]

/-- **Universal Monic Tschirnhaus Depression Transfer Theorem (`monic_tschirnhaus_depression`)**:
Directly connects `tschirnhaus_depression_eval_id` from `PadeLean.Theorem11Main` to arbitrary
exponent `γ ≥ 0` and arbitrary depressed gap `2 ≤ d ≤ deg P`:
for any `P ∈ ℤ[X]` (`r = P.natDegree`, `2 ≤ d ≤ r`) whose depressed remainder satisfies
`(tschirnhausRemainder P).natDegree ≤ r - d` (automatic at `d = 2` for **every** `P` by
`tschirnhausRemainder_natDegree_le`), and any `s ∈ ℤ \ {0}`, any `O(N^γ)` dyadic bound on
`depressedGapSolutions r s_eff 1 d C_eff N` transfers immediately to
`((polyFactorialSolutions P s N).card : ℝ) ≤ C_bound * N^γ` for all `N ≥ 1`. -/
theorem monic_tschirnhaus_depression
    (P : Polynomial ℤ) {d : ℕ} (hd2 : 2 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    (s : ℤ) (hs : s ≠ 0) {γ : ℝ} (hγ : 0 ≤ γ)
    (hdep_bound : ∀ (s_eff : ℕ), 1 ≤ s_eff → ∀ (C_eff : ℝ), 0 < C_eff →
      ∃ C_dep : ℝ, 0 < C_dep ∧ ∀ N : ℕ, 1 ≤ N →
        ((depressedGapSolutions P.natDegree s_eff 1 d C_eff N).card : ℝ) ≤
          C_dep * (N : ℝ) ^ γ) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_bound * (N : ℝ) ^ γ := by
  have hdeg : 2 ≤ P.natDegree := le_trans hd2 hdr
  have hP_ne : P ≠ 0 := by
    intro h0
    rw [h0, Polynomial.natDegree_zero] at hdeg
    omega
  have hlead_ne : P.leadingCoeff ≠ 0 := Polynomial.leadingCoeff_ne_zero.mpr hP_ne
  set r := P.natDegree
  set M_P := tschirnhausMultiplier P
  have hM_ne : M_P ≠ 0 := by
    dsimp [M_P, tschirnhausMultiplier]
    have hr_ne : (r : ℤ) ≠ 0 := by exact_mod_cast (by omega : r ≠ 0)
    exact mul_ne_zero (pow_ne_zero r hr_ne) (pow_ne_zero (r - 1) hlead_ne)
  set s' : ℤ := M_P * s
  have hs'_ne : s' ≠ 0 := mul_ne_zero hM_ne hs
  set s_nat : ℕ := s'.natAbs
  have hs_nat1 : 1 ≤ s_nat := Int.natAbs_pos.mpr hs'_ne
  set C_Q : ℝ := tschirnhausBoundConst P
  have hCQ1 : 1 ≤ C_Q := one_le_tschirnhausBoundConst P
  have hCQ_pos : 0 < C_Q := lt_of_lt_of_le zero_lt_one hCQ1
  obtain ⟨C_dep, hC_dep_pos, hC_dep⟩ := hdep_bound s_nat hs_nat1 C_Q hCQ_pos
  refine ⟨max C_dep (C_Q ^ (r - 1)), lt_of_lt_of_le hC_dep_pos (le_max_left _ _), fun N hN1 => ?_⟩
  by_cases hN_large : C_Q ^ (r - 1) < (N : ℝ)
  · have hsub : polyFactorialSolutions P s N ⊆ depressedGapSolutions r s_nat 1 d C_Q N := by
      intro n hn
      simp only [polyFactorialSolutions, Finset.mem_filter, Finset.mem_Ico] at hn
      rcases hn with ⟨⟨hn_low, hn_high⟩, ⟨x, hx⟩⟩
      simp only [depressedGapSolutions, Finset.mem_filter, Finset.mem_Ico]
      refine ⟨⟨hn_low, hn_high⟩, ?_⟩
      set y : ℤ := (r : ℤ) * P.leadingCoeff * x + P.coeff (r - 1)
      have hdep_id : s' * (n.factorial : ℤ) = y ^ r + (tschirnhausRemainder P).eval y := by
        calc s' * (n.factorial : ℤ)
            = M_P * (s * (n.factorial : ℤ)) := by dsimp [s']; ring
          _ = M_P * P.eval x := by rw [hx]
          _ = y ^ r + (tschirnhausRemainder P).eval y := tschirnhaus_depression_eval_id P hdeg x
      have hn_gt_CQ : C_Q ^ (r - 1) < (n : ℝ) :=
        lt_of_lt_of_le hN_large (by exact_mod_cast hn_low)
      have hn_le_sn : (n : ℝ) ≤ (s_nat : ℝ) * (n.factorial : ℝ) := by
        have h1 : (n : ℝ) ≤ (n.factorial : ℝ) := by exact_mod_cast self_le_factorial n
        have h2 : (1 : ℝ) ≤ (s_nat : ℝ) := by exact_mod_cast hs_nat1
        have hfac_nn : (0 : ℝ) ≤ (n.factorial : ℝ) := Nat.cast_nonneg _
        nlinarith only [h1, h2, hfac_nn]
      have hy_ne : y ≠ 0 := by
        intro hy0
        rw [hy0, zero_pow (by omega : r ≠ 0), zero_add] at hdep_id
        have hR : (s' : ℝ) * (n.factorial : ℝ) = (((tschirnhausRemainder P).eval 0 : ℤ) : ℝ) := by
          exact_mod_cast hdep_id
        have habs_s : |(s' : ℝ) * (n.factorial : ℝ)| = (s_nat : ℝ) * (n.factorial : ℝ) := by
          rw [abs_mul, abs_int_cast_eq_natAbs s', abs_of_nonneg (Nat.cast_nonneg _)]
        have hQ0 := tschirnhausRemainder_eval_zero_abs_le P hdeg
        have hCQ_pow : C_Q ≤ C_Q ^ (r - 1) := by
          calc C_Q = C_Q ^ 1 := (pow_one C_Q).symm
            _ ≤ C_Q ^ (r - 1) := pow_le_pow_right₀ hCQ1 (by omega : 1 ≤ r - 1)
        have hle1 : (s_nat : ℝ) * (n.factorial : ℝ) ≤ C_Q := by
          rw [← habs_s, hR]
          exact hQ0
        linarith only [hn_gt_CQ, hn_le_sn, hle1, hCQ_pow]
      set z : ℕ := y.natAbs
      have hz1 : 1 ≤ z := Int.natAbs_pos.mpr hy_ne
      have hz1R : (1 : ℝ) ≤ (z : ℝ) := by exact_mod_cast hz1
      have hQy := tschirnhausRemainder_eval_abs_le_gap P hd2 hdr hgap hy_ne
      have hR_id : (s' : ℝ) * (n.factorial : ℝ) - (y : ℝ) ^ r =
          (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
        have hcast : (s' : ℝ) * (n.factorial : ℝ) =
            (y : ℝ) ^ r + (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
          exact_mod_cast hdep_id
        linarith only [hcast]
      have hs'_sign : (s' : ℝ) = (s_nat : ℝ) ∨ (s' : ℝ) = -(s_nat : ℝ) :=
        int_cast_eq_natAbs_or_neg s'
      have hy_pow_sign : (y : ℝ) ^ r = (z : ℝ) ^ r ∨ (y : ℝ) ^ r = -(z : ℝ) ^ r := by
        have habs_yr : |(y : ℝ) ^ r| = (z : ℝ) ^ r := by
          rw [abs_pow, abs_int_cast_eq_natAbs y]
        rcases le_or_gt 0 ((y : ℝ) ^ r) with hnn | hneg
        · left; rw [← habs_yr, abs_of_nonneg hnn]
        · right; rw [← habs_yr, abs_of_neg hneg]; ring
      have hopp_impossible :
          ¬ ((s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r ≤ C_Q * (z : ℝ) ^ (r - d)) := by
        intro hopp_d
        have hz_pow_le : (z : ℝ) ^ (r - d) ≤ (z : ℝ) ^ (r - 2) :=
          pow_le_pow_right₀ hz1R (by omega : r - d ≤ r - 2)
        have hopp : (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r ≤ C_Q * (z : ℝ) ^ (r - 2) :=
          hopp_d.trans (mul_le_mul_of_nonneg_left hz_pow_le (le_of_lt hCQ_pos))
        have hsn_nn : (0 : ℝ) ≤ (s_nat : ℝ) * (n.factorial : ℝ) := by positivity
        have hzr_nn : (0 : ℝ) ≤ (z : ℝ) ^ r := by positivity
        have hzr_le : (z : ℝ) ^ r ≤ C_Q * (z : ℝ) ^ (r - 2) := by linarith only [hopp, hsn_nn]
        have hr_split : r = (r - 2) + 2 := by omega
        have hzr_eq : (z : ℝ) ^ r = (z : ℝ) ^ 2 * (z : ℝ) ^ (r - 2) := by
          conv_lhs => rw [hr_split, pow_add]
          ring
        rw [hzr_eq] at hzr_le
        have hzr2_pos : (0 : ℝ) < (z : ℝ) ^ (r - 2) :=
          pow_pos (Nat.cast_pos.mpr hz1) (r - 2)
        have hz2_le : (z : ℝ) ^ 2 ≤ C_Q := le_of_mul_le_mul_right hzr_le hzr2_pos
        have hz_le_CQ : (z : ℝ) ≤ C_Q := by nlinarith only [hz1R, hz2_le]
        have hpow_le : (z : ℝ) ^ (r - 2) ≤ C_Q ^ (r - 2) :=
          pow_le_pow_left₀ (by positivity) hz_le_CQ (r - 2)
        have hmul_CQ : C_Q * (z : ℝ) ^ (r - 2) ≤ C_Q ^ (r - 1) := by
          have hr1_split : r - 1 = (r - 2) + 1 := by omega
          calc C_Q * (z : ℝ) ^ (r - 2)
              ≤ C_Q * C_Q ^ (r - 2) := mul_le_mul_of_nonneg_left hpow_le (le_of_lt hCQ_pos)
            _ = C_Q ^ ((r - 2) + 1) := (pow_succ' C_Q (r - 2)).symm
            _ = C_Q ^ (r - 1) := by rw [← hr1_split]
        linarith only [hn_gt_CQ, hn_le_sn, hopp, hzr_nn, hmul_CQ]
      refine ⟨z, hz1, ?_⟩
      rw [Nat.cast_one, one_mul]
      rcases hs'_sign with hs_pos | hs_neg <;> rcases hy_pow_sign with hy_pos | hy_neg
      · have heq : (s_nat : ℝ) * (n.factorial : ℝ) - (z : ℝ) ^ r =
            (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
          rw [← hs_pos, ← hy_pos]; exact hR_id
        rw [heq]; exact hQy
      · exfalso
        have heq : (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r =
            (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
          have h1 := hR_id; rw [hs_pos, hy_neg] at h1; linarith only [h1]
        have hnn : (0 : ℝ) ≤ (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r := by positivity
        have hle : (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r ≤ C_Q * (z : ℝ) ^ (r - d) := by
          calc (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r
              = |(s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r| := (abs_of_nonneg hnn).symm
            _ = |(((tschirnhausRemainder P).eval y : ℤ) : ℝ)| := by rw [heq]
            _ ≤ C_Q * (z : ℝ) ^ (r - d) := hQy
        exact hopp_impossible hle
      · exfalso
        have heq : -((s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r) =
            (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
          have h1 := hR_id; rw [hs_neg, hy_pos] at h1; linarith only [h1]
        have hnn : (0 : ℝ) ≤ (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r := by positivity
        have hle : (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r ≤ C_Q * (z : ℝ) ^ (r - d) := by
          calc (s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r
              = |-((s_nat : ℝ) * (n.factorial : ℝ) + (z : ℝ) ^ r)| := by
                rw [abs_neg, abs_of_nonneg hnn]
            _ = |(((tschirnhausRemainder P).eval y : ℤ) : ℝ)| := by rw [heq]
            _ ≤ C_Q * (z : ℝ) ^ (r - d) := hQy
        exact hopp_impossible hle
      · have heq : -((s_nat : ℝ) * (n.factorial : ℝ) - (z : ℝ) ^ r) =
            (((tschirnhausRemainder P).eval y : ℤ) : ℝ) := by
          have h1 := hR_id; rw [hs_neg, hy_neg] at h1; linarith only [h1]
        have habs : |(s_nat : ℝ) * (n.factorial : ℝ) - (z : ℝ) ^ r| =
            |(((tschirnhausRemainder P).eval y : ℤ) : ℝ)| := by
          rw [← heq, abs_neg]
        rw [habs]; exact hQy
    have hcard : ((polyFactorialSolutions P s N).card : ℝ) ≤
        ((depressedGapSolutions r s_nat 1 d C_Q N).card : ℝ) := by
      exact_mod_cast Finset.card_le_card hsub
    exact hcard.trans ((hC_dep N hN1).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (by positivity)))
  · have hN_le : (N : ℝ) ≤ C_Q ^ (r - 1) := not_lt.mp hN_large
    have hcard_le_N : (polyFactorialSolutions P s N).card ≤ N := by
      calc (polyFactorialSolutions P s N).card
          ≤ (Finset.Ico N (2 * N)).card := Finset.card_filter_le _ _
        _ = N := by simp; omega
    have hN1_R : (1 : ℝ) ≤ (N : ℝ) := by exact_mod_cast hN1
    have h1_le_Nγ : (1 : ℝ) ≤ (N : ℝ) ^ γ := Real.one_le_rpow hN1_R hγ
    calc ((polyFactorialSolutions P s N).card : ℝ)
        ≤ (N : ℝ) := by exact_mod_cast hcard_le_N
      _ = (N : ℝ) * 1 := (mul_one _).symm
      _ ≤ (max C_dep (C_Q ^ (r - 1))) * (N : ℝ) ^ γ :=
          mul_le_mul (hN_le.trans (le_max_right _ _)) h1_le_Nγ zero_le_one
            (le_of_lt (lt_of_lt_of_le hC_dep_pos (le_max_left _ _)))

/-- **End-to-End Cubic Multivariate Jet-Padé `O(N^{4/5})` Polynomial-Factorial Pipeline
(`poly_factorial_r_ge_4_bound_4_5_end_to_end`)**:
Chains `monic_tschirnhaus_depression` (at `d = 2`, automatic for every `P ∈ ℤ[X]` with
`deg P ≥ 4`), `k_shift_repulsion_to_dyadic_bound` (at `θ = 1 / 5`), and
`dyadic_to_cumulative_rpow` (at `γ = 4 / 5`) to deduce both the dyadic `[N, 2N)` and cumulative
`[1, N]` **`O(N^{4/5})`** counting bounds for `s * n! = P(x)`. -/
theorem poly_factorial_r_ge_4_bound_4_5_end_to_end
    (P : Polynomial ℤ) (hdeg4 : 4 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0)
    (hrep_cubic : ∀ (s_eff : ℕ), 1 ≤ s_eff → ∀ (C_eff : ℝ), 0 < C_eff →
      ∃ (K₀ A₀ N₀ : ℕ), 1 ≤ K₀ ∧ 1 ≤ A₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let M : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 5))
          2 * P.natDegree ≤ M →
          ∀ (b : Fin K₀) (β : Fin 3 → ℕ),
            StrictMono β →
            (∀ i : Fin 3, P.natDegree ∣ β i ∧ P.natDegree ≤ β i ∧ β i ≤ M) →
            let H : ℕ := (N + K₀ - 1) / K₀
            let N_cal : ℕ := N + (b : ℕ) * H
            ∀ A_fib : Finset ℕ,
              (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧
                n ∈ depressedSolutions P.natDegree s_eff 1 C_eff N ∧
                ∀ i : Fin 3, n - β i ∈ depressedSolutions P.natDegree s_eff 1 C_eff N) →
              (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4)) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((4 : ℝ) / 5)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((4 : ℝ) / 5)) := by
  have hdeg2 : 2 ≤ P.natDegree := by omega
  have hgap2 : (tschirnhausRemainder P).natDegree ≤ P.natDegree - 2 :=
    tschirnhausRemainder_natDegree_le P hdeg2
  have hdyad :
      ∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
        ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((4 : ℝ) / 5) := by
    refine monic_tschirnhaus_depression P (le_refl 2) hdeg2 hgap2 s hs
      (by norm_num : (0 : ℝ) ≤ (4 : ℝ) / 5) ?_
    intro s_eff hs_eff C_eff hC_eff
    obtain ⟨K₀, A₀, N₀, hK₀, hA₀, hrep⟩ := hrep_cubic s_eff hs_eff C_eff hC_eff
    exact (cubic_jet_dyadic_4_5_of_repulsion P.natDegree K₀ A₀ N₀ hdeg4 hK₀ hA₀
      (fun N => depressedGapSolutions P.natDegree s_eff 1 2 C_eff N)
      (fun N => depressedGapSolutions_subset_Ico _ _ _ _ _ N) hrep).1
  obtain ⟨C_dyad, hC_pos, hC_dyad⟩ := hdyad
  have hcum := dyadic_to_cumulative_rpow
    (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)
    (by norm_num : (0 : ℝ) < (4 : ℝ) / 5) hC_pos
    (fun M hM => by simpa [polyFactorialSolutions] using hC_dyad M hM)
  exact ⟨⟨C_dyad, hC_pos, hC_dyad⟩, ⟨_, hcum.1, hcum.2⟩⟩

/-- **Unconditional Log-Free `O(N^{4/5})` Polynomial-Factorial Bound for `deg P ≥ 4`
(`thm:general-r3`(ii), `paper_jet_kummer.tex` lines 581–644)**:
Wires `cubic_jet_repulsion_r_ge_4` directly into `poly_factorial_r_ge_4_bound_4_5_end_to_end`
with zero extra hypotheses. -/
theorem poly_factorial_r_ge_4_bound_4_5
    (P : Polynomial ℤ) (hdeg4 : 4 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C * (N : ℝ) ^ ((4 : ℝ) / 5) :=
  (poly_factorial_r_ge_4_bound_4_5_end_to_end P hdeg4 s hs
    (cubic_jet_repulsion_r_ge_4 P.natDegree hdeg4)).1

/-- **End-to-End Hybrid Single-Shift Kummer Jet-Padé Sparse Depressed Pipeline (`d ≥ 6`)**:
Chains `monic_tschirnhaus_depression` (for arbitrary sparse depressed gap `d ≥ 6`) with
`k1_pair_repulsion_to_dyadic_bound` and `dyadic_to_cumulative_rpow` for any `θ ∈ (0, 1)`
(instantiating `θ = 33/125 → N^{92/125}` at `d = 6`, `θ = 8/25 → N^{17/25}` at `d = 7`,
and `θ = 1/3 → N^{2/3}` for `d ≥ 8`). -/
theorem sparse_poly_factorial_k1_end_to_end
    (P : Polynomial ℤ) {d : ℕ} (hd6 : 6 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    (s : ℤ) (hs : s ≠ 0) {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (hrep_k1 : ∀ (s_eff : ℕ), 1 ≤ s_eff → ∀ (C_eff : ℝ), 0 < C_eff →
      ∃ (K₀ A₀ N₀ : ℕ), 1 ≤ K₀ ∧ 1 ≤ A₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let M : ℕ := Nat.floor ((N : ℝ) ^ θ)
          2 * P.natDegree ≤ M →
          ∀ (b : Fin K₀) (β₁ : ℕ),
            P.natDegree ∣ β₁ → P.natDegree ≤ β₁ → β₁ ≤ M →
            let H : ℕ := (N + K₀ - 1) / K₀
            let N_cal : ℕ := N + (b : ℕ) * H
            ∀ A_fib : Finset ℕ,
              (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧
                n ∈ depressedGapSolutions P.natDegree s_eff 1 d C_eff N ∧
                n - β₁ ∈ depressedGapSolutions P.natDegree s_eff 1 d C_eff N) →
              (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 2)) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ (1 - θ)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ (1 - θ)) := by
  have hd2 : 2 ≤ d := by omega
  have h1mθ_pos : 0 < 1 - θ := sub_pos.mpr hθ1
  have hdyad :
      ∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
        ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ (1 - θ) := by
    refine monic_tschirnhaus_depression P hd2 hdr hgap s hs (le_of_lt h1mθ_pos) ?_
    intro s_eff hs_eff C_eff hC_eff
    obtain ⟨K₀, A₀, N₀, hK₀, hA₀, hrep⟩ := hrep_k1 s_eff hs_eff C_eff hC_eff
    exact k1_pair_repulsion_to_dyadic_bound P.natDegree K₀ A₀ N₀ (by omega) hK₀ hA₀ hθ0 hθ1
      (fun N => depressedGapSolutions P.natDegree s_eff 1 d C_eff N)
      (fun N => depressedGapSolutions_subset_Ico _ _ _ _ _ N) hrep
  obtain ⟨C_dyad, hC_pos, hC_dyad⟩ := hdyad
  have hcum := dyadic_to_cumulative_rpow
    (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)
    h1mθ_pos hC_pos
    (fun M hM => by simpa [polyFactorialSolutions] using hC_dyad M hM)
  exact ⟨⟨C_dyad, hC_pos, hC_dyad⟩, ⟨_, hcum.1, hcum.2⟩⟩

/-- **Unconditional Log-Free Dyadic `O(N^{2/3})` Bound on `depressedGapSolutions` for `7 ≤ d ≤ r`**:
Eliminates the repulsion hypothesis for `d ≥ 7` via `k1_kummer_repulsion_d_ge_7` and
`k1_pair_repulsion_to_dyadic_bound` at `θ = 1 / 3`. -/
theorem hybrid_kummer_d_ge_7_dyadic_2_3
    (r d s_eff : ℕ) (hd7 : 7 ≤ d) (hdr : d ≤ r) (hs_eff : 1 ≤ s_eff)
    (C_eff : ℝ) (hC_eff : 0 < C_eff) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((depressedGapSolutions r s_eff 1 d C_eff N).card : ℝ) ≤
        C_bound * (N : ℝ) ^ ((2 : ℝ) / 3) := by
  obtain ⟨K₀, A₀, N₀, hK₀, hA₀, hrep⟩ :=
    k1_kummer_repulsion_d_ge_7 r d hd7 hdr s_eff hs_eff C_eff hC_eff
  obtain ⟨C_bound, hC_pos, hC⟩ :=
    k1_pair_repulsion_to_dyadic_bound r K₀ A₀ N₀ (by omega) hK₀ hA₀
      (θ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
      (fun N => depressedGapSolutions r s_eff 1 d C_eff N)
      (fun N => depressedGapSolutions_subset_Ico _ _ _ _ _ N) hrep
  have hexp : (1 : ℝ) - (1 : ℝ) / 3 = (2 : ℝ) / 3 := by norm_num
  rw [hexp] at hC
  exact ⟨C_bound, hC_pos, hC⟩

/-- **Unconditional Log-Free Dyadic `O(N^{2/3})` Bound on `depressedGapSolutions` for `8 ≤ d ≤ r`**:
Immediate specialization of `hybrid_kummer_d_ge_7_dyadic_2_3`. -/
theorem hybrid_kummer_d_ge_8_dyadic_2_3
    (r d s_eff : ℕ) (hd8 : 8 ≤ d) (hdr : d ≤ r) (hs_eff : 1 ≤ s_eff)
    (C_eff : ℝ) (hC_eff : 0 < C_eff) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((depressedGapSolutions r s_eff 1 d C_eff N).card : ℝ) ≤
        C_bound * (N : ℝ) ^ ((2 : ℝ) / 3) :=
  hybrid_kummer_d_ge_7_dyadic_2_3 r d s_eff (by omega) hdr hs_eff C_eff hC_eff

/-- **Unconditional Log-Free `O(N^{2/3})` Sparse Polynomial-Factorial Bound for `7 ≤ d ≤ deg P`**:
Establishes both the dyadic `[N, 2N)` and cumulative `[1, N]` `O(N^{2/3})` counting bounds for
`s * n! = P(x)` whenever `(tschirnhausRemainder P).natDegree ≤ P.natDegree - d` (`7 ≤ d ≤ P.natDegree`),
instantiating `sparse_poly_factorial_k1_end_to_end` with `θ = 1 / 3` and `k1_kummer_repulsion_d_ge_7`. -/
theorem sparse_poly_factorial_d_ge_7_bound_2_3
    (P : Polynomial ℤ) {d : ℕ} (hd7 : 7 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    (s : ℤ) (hs : s ≠ 0) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((2 : ℝ) / 3)) := by
  have h := sparse_poly_factorial_k1_end_to_end P (by omega : 6 ≤ d) hdr hgap s hs
    (θ := (1 : ℝ) / 3) (by norm_num) (by norm_num)
    (k1_kummer_repulsion_d_ge_7 P.natDegree d hd7 hdr)
  have hexp : (1 : ℝ) - (1 : ℝ) / 3 = (2 : ℝ) / 3 := by norm_num
  rwa [hexp] at h

/-- **Unconditional Log-Free `O(N^{2/3})` Sparse Polynomial-Factorial Bound for `8 ≤ d ≤ deg P`**:
Immediate specialization of `sparse_poly_factorial_d_ge_7_bound_2_3`. -/
theorem sparse_poly_factorial_d_ge_8_bound_2_3
    (P : Polynomial ℤ) {d : ℕ} (hd8 : 8 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    (s : ℤ) (hs : s ≠ 0) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((2 : ℝ) / 3)) :=
  sparse_poly_factorial_d_ge_7_bound_2_3 P (by omega) hdr hgap s hs

/-- **`k = 2` Double-Shift Triple Combinatorial Counting Lemma
(`k2_triple_repulsion_to_dyadic_bound`)**:
If every `r`-divisible shift pair `(β_1, β_2) ∈ [r, ℳ]^2` (`ℳ = ⌊N^θ⌋`, `θ ∈ (0, 1)`) admits at
most `A₀ N / ℳ^3` admissible triples `(n - β_2, n - β_1, n)` in each of the `K₀` subintervals of
`[N, 2N)`, then `# (S N) ≤ C · N^{1 - θ}` for all `N ≥ 1`. -/
theorem k2_triple_repulsion_to_dyadic_bound
    (r K₀ A₀ N₀ : ℕ) (hr : 1 ≤ r) (hK₀ : 1 ≤ K₀) (hA₀ : 1 ≤ A₀)
    {θ : ℝ} (hθ0 : 0 < θ) (hθ1 : θ < 1)
    (S : ℕ → Finset ℕ)
    (hS_sub : ∀ N : ℕ, S N ⊆ Finset.Ico N (2 * N))
    (hrep2 : ∀ (N : ℕ), N₀ ≤ N →
      let M : ℕ := Nat.floor ((N : ℝ) ^ θ)
      2 * r ≤ M →
      ∀ (b : Fin K₀) (β : Fin 2 → ℕ),
        StrictMono β →
        (∀ i : Fin 2, r ∣ β i ∧ r ≤ β i ∧ β i ≤ M) →
        let H : ℕ := (N + K₀ - 1) / K₀
        let N_cal : ℕ := N + (b : ℕ) * H
        ∀ A_fib : Finset ℕ,
          (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧ n ∈ S N ∧ ∀ i : Fin 2, n - β i ∈ S N) →
          (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 3)) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((S N).card : ℝ) ≤ C_bound * (N : ℝ) ^ (1 - θ) :=
  general_k_shift_repulsion_to_dyadic_bound 2 r K₀ A₀ N₀ (by omega) hr hK₀ hA₀ hθ0 hθ1 S hS_sub
    hrep2

/-- **End-to-End Double-Shift (`k = 2, L = μ₀ = 2`) Sparse Depressed `d ≥ 3 → O(N^{3/4})`
Pipeline (`sparse_poly_factorial_d_ge_3_bound_3_4_end_to_end`, Theorem 1.2(i))**:
Chains `monic_tschirnhaus_depression` (for EVERY polynomial `P ∈ ℤ[X]` of depressed gap `d ≥ 3`
and degree `r ≥ d`), `k2_triple_repulsion_to_dyadic_bound` (at `θ = 1 / 4`), and
`dyadic_to_cumulative_rpow` (at `γ = 3 / 4`) to prove both the dyadic `[N, 2N)` and cumulative
`[1, N]` **`O(N^{3/4})`** counting bounds (`< N^{4/5}`). -/
theorem sparse_poly_factorial_d_ge_3_bound_3_4_end_to_end
    (P : Polynomial ℤ) {d : ℕ} (hd3 : 3 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    (s : ℤ) (hs : s ≠ 0)
    (hrep_k2 : ∀ (s_eff : ℕ), 1 ≤ s_eff → ∀ (C_eff : ℝ), 0 < C_eff →
      ∃ (K₀ A₀ N₀ : ℕ), 1 ≤ K₀ ∧ 1 ≤ A₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let M : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 4))
          2 * P.natDegree ≤ M →
          ∀ (b : Fin K₀) (β : Fin 2 → ℕ),
            StrictMono β →
            (∀ i : Fin 2, P.natDegree ∣ β i ∧ P.natDegree ≤ β i ∧ β i ≤ M) →
            let H : ℕ := (N + K₀ - 1) / K₀
            let N_cal : ℕ := N + (b : ℕ) * H
            ∀ A_fib : Finset ℕ,
              (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧
                n ∈ depressedGapSolutions P.natDegree s_eff 1 d C_eff N ∧
                ∀ i : Fin 2, n - β i ∈ depressedGapSolutions P.natDegree s_eff 1 d C_eff N) →
              (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 3)) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((3 : ℝ) / 4)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((3 : ℝ) / 4)) := by
  have hd2 : 2 ≤ d := by omega
  have hdyad :
      ∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
        ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((3 : ℝ) / 4) := by
    refine monic_tschirnhaus_depression P hd2 hdr hgap s hs
      (by norm_num : (0 : ℝ) ≤ (3 : ℝ) / 4) ?_
    intro s_eff hs_eff C_eff hC_eff
    obtain ⟨K₀, A₀, N₀, hK₀, hA₀, hrep⟩ := hrep_k2 s_eff hs_eff C_eff hC_eff
    obtain ⟨C_b, hCb_pos, hCb⟩ :=
      k2_triple_repulsion_to_dyadic_bound P.natDegree K₀ A₀ N₀ (by omega) hK₀ hA₀
        (θ := (1 : ℝ) / 4) (by norm_num) (by norm_num)
        (fun N => depressedGapSolutions P.natDegree s_eff 1 d C_eff N)
        (fun N => depressedGapSolutions_subset_Ico _ _ _ _ _ N) hrep
    have hexp : (1 : ℝ) - (1 : ℝ) / 4 = (3 : ℝ) / 4 := by norm_num
    rw [hexp] at hCb
    exact ⟨C_b, hCb_pos, hCb⟩
  obtain ⟨C_dyad, hC_pos, hC_dyad⟩ := hdyad
  have hcum := dyadic_to_cumulative_rpow
    (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)
    (by norm_num : (0 : ℝ) < (3 : ℝ) / 4) hC_pos
    (fun M hM => by simpa [polyFactorialSolutions] using hC_dyad M hM)
  exact ⟨⟨C_dyad, hC_pos, hC_dyad⟩, ⟨_, hcum.1, hcum.2⟩⟩

/-- **Unconditional Log-Free Dyadic `O(N^{3/4})` Bound on `depressedGapSolutions` for `3 ≤ d ≤ r`**:
Eliminates the double-shift repulsion hypothesis for `d ≥ 3` via `k2_jet_repulsion_d_ge_3` and
`k2_triple_repulsion_to_dyadic_bound` at `θ = 1 / 4`. -/
theorem hybrid_k2_d_ge_3_dyadic_3_4
    (r d s_eff : ℕ) (hd3 : 3 ≤ d) (hdr : d ≤ r) (hs_eff : 1 ≤ s_eff)
    (C_eff : ℝ) (hC_eff : 0 < C_eff) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((depressedGapSolutions r s_eff 1 d C_eff N).card : ℝ) ≤
        C_bound * (N : ℝ) ^ ((3 : ℝ) / 4) := by
  obtain ⟨K₀, A₀, N₀, hK₀, hA₀, hrep⟩ :=
    k2_jet_repulsion_d_ge_3 r d hd3 hdr s_eff hs_eff C_eff hC_eff
  obtain ⟨C_bound, hC_pos, hC⟩ :=
    k2_triple_repulsion_to_dyadic_bound r K₀ A₀ N₀ (by omega) hK₀ hA₀
      (θ := (1 : ℝ) / 4) (by norm_num) (by norm_num)
      (fun N => depressedGapSolutions r s_eff 1 d C_eff N)
      (fun N => depressedGapSolutions_subset_Ico _ _ _ _ _ N) hrep
  have hexp : (1 : ℝ) - (1 : ℝ) / 4 = (3 : ℝ) / 4 := by norm_num
  rw [hexp] at hC
  exact ⟨C_bound, hC_pos, hC⟩

/-- **Unconditional Log-Free `O(N^{3/4})` Sparse Polynomial-Factorial Bound for `3 ≤ d ≤ deg P`
(`thm:kummer-sparse`(i), `paper_jet_kummer.tex`)**:
Wires `k2_jet_repulsion_d_ge_3` directly into `sparse_poly_factorial_d_ge_3_bound_3_4_end_to_end`
with zero extra hypotheses, establishing both the dyadic `[N, 2N)` and cumulative `[1, N]`
`O(N^{3/4})` counting bounds for `s * n! = P(x)` whenever
`(tschirnhausRemainder P).natDegree ≤ P.natDegree - d` (`3 ≤ d ≤ P.natDegree`). -/
theorem sparse_poly_factorial_d_ge_3_bound_3_4
    (P : Polynomial ℤ) {d : ℕ} (hd3 : 3 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    (s : ℤ) (hs : s ≠ 0) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((3 : ℝ) / 4)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((3 : ℝ) / 4)) :=
  sparse_poly_factorial_d_ge_3_bound_3_4_end_to_end P hd3 hdr hgap s hs
    (k2_jet_repulsion_d_ge_3 P.natDegree d hd3 hdr)

/-- **Unconditional Log-Free Dyadic `O(N^{401/500})` Bound on `depressedSolutions` for `r ≥ 3`**:
Eliminates the `hrep3` triple-shift repulsion hypothesis for `r ≥ 3` via
`quadratic_jet_repulsion_r_ge_3` and `quadratic_jet_dyadic_401_500_of_repulsion` at
`θ = 99 / 500`. -/
theorem quadratic_jet_dyadic_401_500
    (r s_eff : ℕ) (hr : 3 ≤ r) (hs_eff : 1 ≤ s_eff)
    (C_eff : ℝ) (hC_eff : 0 < C_eff) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((depressedSolutions r s_eff 1 C_eff N).card : ℝ) ≤
        C_bound * (N : ℝ) ^ ((401 : ℝ) / 500) := by
  obtain ⟨K₀, A₀, N₀, hK₀, hA₀, hrep⟩ :=
    quadratic_jet_repulsion_r_ge_3 r hr s_eff hs_eff C_eff hC_eff
  exact (quadratic_jet_dyadic_401_500_of_repulsion r K₀ A₀ N₀ hr hK₀ hA₀
    (fun N => depressedGapSolutions r s_eff 1 2 C_eff N)
    (fun N => depressedGapSolutions_subset_Ico _ _ _ _ _ N) hrep).1

/-- **End-to-End Quadratic Multivariate Jet-Padé `O(N^{401/500})` Polynomial-Factorial Pipeline
(`poly_factorial_r_ge_3_bound_401_500_end_to_end`)**:
Chains `monic_tschirnhaus_depression` (at `d = 2`, automatic for every `P ∈ ℤ[X]` with
`deg P ≥ 3`), `quadratic_jet_dyadic_401_500_of_repulsion` (at `θ = 99 / 500`), and
`dyadic_to_cumulative_rpow` (at `γ = 401 / 500`) to deduce both the dyadic `[N, 2N)` and
cumulative `[1, N]` **`O(N^{401/500})`** counting bounds for `s * n! = P(x)`. -/
theorem poly_factorial_r_ge_3_bound_401_500_end_to_end
    (P : Polynomial ℤ) (hdeg3 : 3 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0)
    (hrep_quad : ∀ (s_eff : ℕ), 1 ≤ s_eff → ∀ (C_eff : ℝ), 0 < C_eff →
      ∃ (K₀ A₀ N₀ : ℕ), 1 ≤ K₀ ∧ 1 ≤ A₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let M : ℕ := Nat.floor ((N : ℝ) ^ ((99 : ℝ) / 500))
          2 * P.natDegree ≤ M →
          ∀ (b : Fin K₀) (β : Fin 3 → ℕ),
            StrictMono β →
            (∀ i : Fin 3, P.natDegree ∣ β i ∧ P.natDegree ≤ β i ∧ β i ≤ M) →
            let H : ℕ := (N + K₀ - 1) / K₀
            let N_cal : ℕ := N + (b : ℕ) * H
            ∀ A_fib : Finset ℕ,
              (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧
                n ∈ depressedSolutions P.natDegree s_eff 1 C_eff N ∧
                ∀ i : Fin 3, n - β i ∈ depressedSolutions P.natDegree s_eff 1 C_eff N) →
              (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4)) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((401 : ℝ) / 500)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((401 : ℝ) / 500)) := by
  have hdeg2 : 2 ≤ P.natDegree := by omega
  have hgap2 : (tschirnhausRemainder P).natDegree ≤ P.natDegree - 2 :=
    tschirnhausRemainder_natDegree_le P hdeg2
  have hdyad :
      ∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
        ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((401 : ℝ) / 500) := by
    refine monic_tschirnhaus_depression P (le_refl 2) hdeg2 hgap2 s hs
      (by norm_num : (0 : ℝ) ≤ (401 : ℝ) / 500) ?_
    intro s_eff hs_eff C_eff hC_eff
    obtain ⟨K₀, A₀, N₀, hK₀, hA₀, hrep⟩ := hrep_quad s_eff hs_eff C_eff hC_eff
    exact (quadratic_jet_dyadic_401_500_of_repulsion P.natDegree K₀ A₀ N₀ hdeg3 hK₀ hA₀
      (fun N => depressedGapSolutions P.natDegree s_eff 1 2 C_eff N)
      (fun N => depressedGapSolutions_subset_Ico _ _ _ _ _ N) hrep).1
  obtain ⟨C_dyad, hC_pos, hC_dyad⟩ := hdyad
  have hcum := dyadic_to_cumulative_rpow
    (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)
    (by norm_num : (0 : ℝ) < (401 : ℝ) / 500) hC_pos
    (fun M hM => by simpa [polyFactorialSolutions] using hC_dyad M hM)
  exact ⟨⟨C_dyad, hC_pos, hC_dyad⟩, ⟨_, hcum.1, hcum.2⟩⟩

/-- **Unconditional Log-Free `O(N^{401/500})` Polynomial-Factorial Bound for `deg P ≥ 3`
(`thm:general-r3`(i), `paper_jet_kummer.tex`)**:
Wires `quadratic_jet_repulsion_r_ge_3` directly into
`poly_factorial_r_ge_3_bound_401_500_end_to_end` with zero extra hypotheses (eliminating `hrep3`),
establishing both the dyadic `[N, 2N)` and cumulative `[1, N]` **`O(N^{401/500})`** counting bounds
for `s * n! = P(x)` for every `P ∈ ℤ[X]` with `3 ≤ P.natDegree` and `s ≠ 0`. -/
theorem poly_factorial_r_ge_3_bound_401_500
    (P : Polynomial ℤ) (hdeg3 : 3 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((401 : ℝ) / 500)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((401 : ℝ) / 500)) :=
  poly_factorial_r_ge_3_bound_401_500_end_to_end P hdeg3 s hs
    (quadratic_jet_repulsion_r_ge_3 P.natDegree hdeg3)

/-- **Unconditional Log-Free Dyadic `O(N^{92/125})` Bound on `depressedGapSolutions` for `6 ≤ d ≤ r`**:
Eliminates the single-shift repulsion hypothesis for `d ≥ 6` via `k1_kummer_repulsion_d_ge_6` and
`hybrid_kummer_d6_dyadic_92_125_of_repulsion` at `θ = 33 / 125` (`92 / 125 < 3 / 4`). -/
theorem hybrid_kummer_d6_dyadic_92_125
    (r d s_eff : ℕ) (hd6 : 6 ≤ d) (hdr : d ≤ r) (hs_eff : 1 ≤ s_eff)
    (C_eff : ℝ) (hC_eff : 0 < C_eff) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((depressedGapSolutions r s_eff 1 d C_eff N).card : ℝ) ≤
        C_bound * (N : ℝ) ^ ((92 : ℝ) / 125) := by
  obtain ⟨K₀, A₀, N₀, hK₀, hA₀, hrep⟩ :=
    k1_kummer_repulsion_d_ge_6 r d hd6 hdr s_eff hs_eff C_eff hC_eff
  exact (hybrid_kummer_d6_dyadic_92_125_of_repulsion r K₀ A₀ N₀ (by omega) hK₀ hA₀
    (fun N => depressedGapSolutions r s_eff 1 d C_eff N)
    (fun N => depressedGapSolutions_subset_Ico _ _ _ _ _ N) hrep).1

/-- **Unconditional Log-Free `O(N^{92/125})` Sparse Polynomial-Factorial Bound for `6 ≤ d ≤ deg P`
(`thm:kummer-sparse`(ii), `paper_jet_kummer.tex`)**:
Establishes both the dyadic `[N, 2N)` and cumulative `[1, N]` `O(N^{92/125})` counting bounds
(`< N^{3/4}`) for `s * n! = P(x)` whenever `(tschirnhausRemainder P).natDegree ≤ P.natDegree - d`
(`6 ≤ d ≤ P.natDegree`), instantiating `sparse_poly_factorial_k1_end_to_end` with
`θ = 33 / 125` and `k1_kummer_repulsion_d_ge_6`. -/
theorem sparse_poly_factorial_d_ge_6_bound_92_125
    (P : Polynomial ℤ) {d : ℕ} (hd6 : 6 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    (s : ℤ) (hs : s ≠ 0) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((92 : ℝ) / 125)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((92 : ℝ) / 125)) := by
  have h := sparse_poly_factorial_k1_end_to_end P hd6 hdr hgap s hs
    (θ := (33 : ℝ) / 125) (by norm_num) (by norm_num)
    (k1_kummer_repulsion_d_ge_6 P.natDegree d hd6 hdr)
  have hexp : (1 : ℝ) - (33 : ℝ) / 125 = (92 : ℝ) / 125 := by norm_num
  rwa [hexp] at h


end PadeLean
