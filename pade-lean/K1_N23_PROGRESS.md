# Unconditional `k = 1` `O(N^{2/3})` Kummer Repulsion (`d ≥ 7`, hence `d ≥ 8`) — Formalization Progress

- **Branch**: `gemini/k1-repulsion-n23` (rebased onto `main @ bcfe623`)
- **Current Stage**: **COMPLETE — All 25/25 Planned Declarations Proved End-to-End (`0` `sorry`, 3-Axiom Audit & `pp.numericTypes` Verified)**
  - `pade-lean/K1_N23_MATH.md`: complete Phase 0 mathematical audit of the 4-stage Partial-Tier Elimination construction (`k = 1, L = 6, q = 7`, `r ≥ 7`, `e_W = 0` / `α = 0` identically for all `D ≥ 1`, `X₀ = 1680 (D + 1)^4 2^{6 M} r^{2 D}`, `B₀ = 4096^M (8 r^4)^D` for `D ≥ 18`), gap-`d` simultaneous approximation (`2 ≤ d ≤ r`), `1 ≤ ω_0 ≤ 2^M` top-tier polynomial bound `21 * 4^M * B_mat` (`t ∈ {4, 5, 6}`), and exact finite-`N` `o(1)`-free 7-tier Taylor bounds (`K₀ = 500`, `A₀ = 4000`, `D = (73 * N_cal) / (4 * r)`, `L_req`, `N₀`).
  - `verify_k1_n23.py`: pure-stdlib (`fractions.Fraction`, `math`) verification passing with **exit code `0`**.
  - `lake build`: **exit code `0`** (`6736` jobs), zero warnings on new modules, zero forbidden tokens (`sorry`, `axiom`, `opaque`, `implemented_by`, `native_decide`, `unsafe`).
  - **Axiom & `pp.numericTypes` Audit**: `#print axioms` on `PadeLean.k1_kummer_repulsion_d_ge_7`, `PadeLean.k1_kummer_repulsion_d_ge_8`, `PadeLean.sparse_poly_factorial_d_ge_7_bound_2_3`, and `PadeLean.sparse_poly_factorial_d_ge_8_bound_2_3` reports only `[propext, Classical.choice, Quot.sound]`, and `set_option pp.numericTypes true` confirms all fractional exponents `(1 / 3 : ℝ)` and `(2 / 3 : ℝ)` have type `ℝ`.

## Complete Proof Inventory (25/25 `[x]` Proved, 0 Remaining `sorry`s)

| # | Done | Module (`pade-lean/PadeLean/…`) | Declaration Name | Role / Description | Status |
|---:|:---:|---|---|---|---|
| 1 | `[x]` | `KummerNagata.lean` | `kummer_leibniz_divided_eval_bound_nonneg` | Lemma 2.5(b) evaluation remainder bound generalized to `0 ≤ w` | **PROVED** |
| 2 | `[x]` | `KummerNagata.lean` | `kummer_leibniz_divided_eval_bound` | Original `1 ≤ w` signature preserved as 1-line corollary | **PROVED** |
| 3 | `[x]` | `Prop21EndToEnd.lean` | `depressedGapSolutions` | Moved upstream from `JetEndToEnd.lean` | **PROVED** |
| 4 | `[x]` | `Prop21EndToEnd.lean` | `depressedGapSolutions_two_eq` | Definitional equality `d = 2` (`rfl`) | **PROVED** |
| 5 | `[x]` | `Prop21EndToEnd.lean` | `depressedGapSolutions_subset_Ico` | Dyadic `[N, 2N)` subset inclusion | **PROVED** |
| 6 | `[x]` | `Prop21EndToEnd.lean` | `depressedGapSolutions_subset_depressedSolutions` | Monotonicity `2 ≤ d → depressedGapSolutions ⊆ depressedSolutions` | **PROVED** |
| 7 | `[x]` | `Prop21EndToEnd.lean` | `lemma23_simultaneous_approx_gap_d` | Gap-`d` simultaneous rational approximation (`2 ≤ d ≤ r`) | **PROVED** |
| 8 | `[x]` | `K1PartialTierSiegel.lean` | `k1Deg6Exponents` & basic lemmas | `Fin 7 → (Fin 1 → ℕ)` injectivity, sum `≤ 6`, `< r`, `multiBinom` | **PROVED** |
| 9 | `[x]` | `K1PartialTierSiegel.lean` | `k1_stage_binom_sums` | Combinatorial sums `(34, 31, 15)` | **PROVED** |
| 10 | `[x]` | `K1PartialTierSiegel.lean` | `k1_vanishing_order_bounds` | `O₃ < D ∧ O₂ < D ∧ D ≤ O₁ ∧ D ≤ O₀` (`D ≥ 1`) | **PROVED** |
| 11 | `[x]` | `K1PartialTierSiegel.lean` | `k1_codimension_bounds` | `K ≤ V - K ∧ 24 D + 30 ≤ 10 (V - K)` (`D ≥ 1`) | **PROVED** |
| 12 | `[x]` | `K1PartialTierSiegel.lean` | `K1Dom` & `k1DomDeg` | Free-variable domain (`V = 5 D + 3 - O₃ - O₂`) & degree map | **PROVED** |
| 13 | `[x]` | `K1PartialTierSiegel.lean` | `k1_poly_factor_le_eight_pow` | `940800 * (D + 1)^8 ≤ 8^D` for `D ≥ 18` | **PROVED** |
| 14 | `[x]` | `K1PartialTierSiegel.lean` | `k1_partial_tier_weighted_box_card_lt` | Exact `α = 0` (`S_img ≤ S_box`) weighted-box cardinality `<` | **PROVED** |
| 15 | `[x]` | `K1PartialTierSiegel.lean` | `k1_partial_tier_init_construction` | 4-stage `r^{2D}` elimination & `B₀ = 4096^M (8 r^4)^D` | **PROVED** |
| 16 | `[x]` | `K1KummerRepulsion.lean` | `omegaReal_one_div_le_two_pow` | `1 ≤ omegaReal r B (1 / n₀) ≤ 2^M` (`2 * M ≤ n₀`) | **PROVED** |
| 17 | `[x]` | `K1KummerRepulsion.lean` | `k1_deg6_divided_taylor_expansion` | Exact 7-term univariate divided-power Taylor expansion | **PROVED** |
| 18 | `[x]` | `K1KummerRepulsion.lean` | `k1_top_tiers_divided_partial_bound` | `|𝒟^{(t)} F(ω)| ≤ 21 * 4^M * B_mat` for `t ∈ {4, 5, 6}` | **PROVED** |
| 19 | `[x]` | `K1KummerRepulsion.lean` | `k1_support_nonvanishing_and_liouville` | `A₀ = 4000` multiplicity pigeonhole + `Z * x₀^6` integrality | **PROVED** |
| 20 | `[x]` | `K1KummerRepulsion.lean` | `k1_kummer_asymptotic_tier_bounds` | Finite-`N` `o(1)`-free `< 1/7` decay across all 7 tiers | **PROVED** |
| 21 | `[x]` | `K1KummerRepulsion.lean` | `k1_taylor_abs_sum_bound` | 7-tier absolute-value Taylor triangle assembly | **PROVED** |
| 22 | `[x]` | `K1KummerRepulsion.lean` | `k1_kummer_repulsion_d_ge_7` | Unconditional `k = 1` pair repulsion for `7 ≤ d ≤ r` (`θ = 1/3`) | **PROVED** |
| 23 | `[x]` | `K1KummerRepulsion.lean` | `k1_kummer_repulsion_d_ge_8` | Unconditional `k = 1` pair repulsion for `8 ≤ d ≤ r` (`θ = 1/3`) | **PROVED** |
| 24 | `[x]` | `JetEndToEnd.lean` | `hybrid_kummer_d_ge_7_dyadic_2_3` & `hybrid_kummer_d_ge_8_dyadic_2_3` | Unconditional dyadic `O(N^{2/3})` on `depressedGapSolutions` | **PROVED** |
| 25 | `[x]` | `JetEndToEnd.lean` | `sparse_poly_factorial_d_ge_7_bound_2_3` & `sparse_poly_factorial_d_ge_8_bound_2_3` | Unconditional dyadic `[N, 2N)` & cumulative `[1, N]` `O(N^{2/3})` for `P ∈ ℤ[X]` | **PROVED** |
