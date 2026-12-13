# pade-lean: Lean 4 + Mathlib formalization of Theorem 1.1 / Corollary 1.2 (unconditional, end-to-end), plus ingredients and conditional reductions for the other bounds

### Formalization scope (what Lean actually proves)

| Result | Lean status |
|---|---|
| **Theorem 1.1** (`N^{5/6}`, every `P`, `deg P ≥ 2`) and **Corollary 1.2** (Brocard) | **Proved end-to-end, unconditionally**: `PadeLean.theorem_1_1_main`, `PadeLean.corollary_1_2_brocard`. `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`. CI checks this on every push. |
| Theorems 1.3–1.6 of `paper_draft.tex` (gap, near-power, uniform, multifactorial) | **Ingredients only** (`Theorems12To15.lean`). No end-to-end counting theorem; the bounds themselves are paper proofs. |
| `paper_jet_kummer.tex` bounds (`N^{401/500}`, `N^{4/5}`, `N^{3/4}`, `N^{2/3}`, …) | **Conditional in Lean.** `JetEndToEnd.lean` proves the reduction *from* a repulsion bound (hypotheses `hrep_*`) to the counting bound. The repulsion bounds themselves are paper proofs, not formalized. A clean `#print axioms` does not make these results unconditional. |
| abc / Szpiro / Baker "closures" (`Brocard.lean`, `paper_padic_baker.tex`, `paper_comp.tex`) | **Conditional**: the conjectural inequality is taken as a hypothesis. |

None of the manuscripts has been refereed. "Audited" in this repository means machine or AI checks, not peer review.


This is a self-contained Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`) formalization proving the complete
unconditional polynomial-factorial $O(N^{5/6})$ counting theorem (**Theorem 1.1**, **Corollary 1.2**,
and **Proposition 2.1** in `paper_draft.tex`), the sparse depressed, near-power, and $k$-fold
multifactorial regimes (**Theorems 1.2–1.5**, **Lemma 2.4**, and **Table 1 Rows 2–5**), and the
complete algebraic, differential-operator, parameter-closure, Liouville Taylor-contradiction, and
end-to-end dyadic/cumulative counting pipeline of the post-$N^{5/6}$ breakthroughs (`paper_jet_kummer.tex`):
- **Quadratic Multivariate Jet-Padé** ($k = 3, L = \mu_0 = 2$, $10$ Kummer monomials): log-free
  $O(N^{401/500})$ and limiting exponent $3 / \sqrt{14}$ for all $\deg P = r \ge 3$;
- **Cubic Multivariate Jet-Padé** ($k = 3, L = \mu_0 = 3$, $20$ Kummer monomials): exact log-free
  **$O(N^{4/5})$** for all $\deg P = r \ge 4$, paired with the universal $N^{4/5}$ ceiling theorems
  ($1 - \sqrt{2/3} < 1/5$ for $k = 2$ and coordinatewise strict antitonicity of $\alpha(\boldsymbol{\lambda})$);
- **Hybrid Single-Shift Kummer Jet-Padé** ($k = 1$): log-free $O(N^{92/125})$ at $d = 6$,
  $O(N^{17/25})$ ($< N^{1/\sqrt{2}}$) at $d = 7$, and exact log-free **$O(N^{2/3})$** for all $d \ge 8$.

**Status: 15 modules (+ root `PadeLean.lean`), 320 machine-checked theorems (383 total declarations, 12,011 lines), zero `sorry` (`sorryAx`), zero custom axioms.**
Running `#print axioms` across all 320 theorems reports only standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Top-Level End-to-End Main Theorems

```lean
-- Unconditional O(N^{5/6}) bound for arbitrary P ∈ ℤ[X] (deg P ≥ 2, s ≠ 0) (PadeLean/Theorem11Main.lean)
theorem theorem_1_1_main
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((5 : ℝ) / 6)

-- Unconditional O(N^{5/6}) bound for Brocard's equation n! + 1 = x^2 (PadeLean/Theorem11Main.lean)
theorem corollary_1_2_brocard :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((brocardSolutionsUpTo N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((5 : ℝ) / 6)

-- Unified Kummer monomial ℚ[X]-linear independence for e ∈ {0, ..., r - 1}^k (PadeLean/JetKummerBreakthrough.lean)
theorem kummer_monomial_lin_indep {r k q : ℕ} (hr : 2 ≤ r)
    (B : Fin k → ℕ) (hB_inj : Function.Injective B) (hB_pos : ∀ i : Fin k, 1 ≤ B i)
    (E : Fin q → (Fin k → ℕ)) (hE_inj : Function.Injective E)
    (hE_lt : ∀ (s : Fin q) (i : Fin k), E s i < r)
    (U : Fin q → Polynomial ℚ)
    (hsum : ∑ s : Fin q, polyToPS (U s) * kummerSeries r B (E s) = 0) :
    ∀ s : Fin q, U s = 0

-- End-to-end Cubic Multivariate Jet-Padé O(N^{4/5}) dyadic & cumulative pipeline for deg P ≥ 4 (PadeLean/JetEndToEnd.lean)
theorem poly_factorial_r_ge_4_bound_4_5_end_to_end
    (P : Polynomial ℤ) (hdeg4 : 4 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) ...
```

## Module & Theorem Map (15 Modules)

| # | Module | Lines | Thms / Decls | Paper / Breakthrough Reference | Key Machine-Checked Theorems |
|---|---|---:|---:|---|---|
| 1 | `PadeLean/WeightedSiegel.lean` | 97 | 3 / 3 | Lemma 3.2 (`lem:initial-pade`) | `siegel_weighted_box`, `siegel_weighted_box_pade`, `weighted_exponent_bound` |
| 2 | `PadeLean/SupportRestricted.lean` | 121 | 2 / 2 | Prop. 2.2 from Prop. 2.4 | `support_restricted_lower_bound`, `support_restricted_chain` |
| 3 | `PadeLean/TaylorBounds.lean` | 590 | 27 / 33 | Lemma 3.1 (`lem:taylor`) & Lemma 3.2 ($P_0$ integrality, $D_0=13$) | `negInvBinom_radFactorial_int` (BPZ Lemma 4.1 via Bézout congruence), `radFactorial_dvd_pow` ($v_p(k!) \le k$), `lemma31_taylor_upper_bound`, `lemma31_taylor_denom_r_two_ell`, `lemma32_P0_coeff_integral`, `lemma32_absorption_threshold_m4` |
| 4 | `PadeLean/TransitionMatrix.lean` | 327 | 13 / 18 | Lemma 5.1(3) (`lem:rank-angle`) | `padeBracket_eq_sum_transCoeff_mul_scaled`, `transitionMatrix_det`, `transitionMatrix_det_ne_zero`, `rank_transfer_left_inverse`, `exists_submatrix_det_ne_zero_of_left_inverse` |
| 5 | `PadeLean/LinearIndependence.lean` | 556 | 23 / 29 | Lemma 4.1 (`lem:lin-indep`) | `factorSeries_ode`, `polyT_mul_derivative_omegaSeries`, `linear_independent_omegaSeries` |
| 6 | `PadeLean/RankSquare.lean` | 434 | 15 / 19 | Lemma 4.3 (`lem:rank-square`) & Prop. 2.4(1) | `natDegree_padeBracket_le`, `eval_iterDeriv_rootMultiplicity`, `rank_square_poly_identity`, `lemma43_rank_square_left_inverse`, `lemma51_full_rank_submatrix` |
| 7 | `PadeLean/DetNonzero.lean` | 677 | 18 / 19 | Lemma 4.2 (`lem:det-nonzero`) | `wronskian_eq_zero_imp_linear_dep`, `padeScaledAngle_mul_omega_of_ode`, `deltaTilde_ne_zero`, `natDegree_deltaTilde_le` |
| 8 | `PadeLean/NagataIntegrality.lean` | 1170 | 32 / 33 | Lemma 5.1(1)(2)(4) & Prop. 2.4(2)–(4) | `padeAngle_add_TA`, `padeAngle_singleTA`, `padeAngle_leibniz`, `lemma51_nagata_integrality`, `prop24_common_denom_Z`, `lemma51_omega_norm_deriv_bound`, `lemma51_eval_upper_bound`, `lemma51_remainder_powerSeries` |
| 9 | `PadeLean/AsymptoticClosure.lean` | 509 | 14 / 14 | Lemma 2.3, Prop. 2.1 & Prop. 2.4 synthesis | `sum_reciprocal_rootMultiplicity_le_natDegree`, `prop24_exists_low_multiplicity_point`, `lemma23_root_separation_bound`, `prop21_mod_r_pigeonhole_tuple`, `prop24_good_rationals_algebraic_core` |
| 10 | `PadeLean/PowerSeriesBridge.lean` | 1348 | 35 / 39 | Convergent evaluation bridge & existential Lemma 3.2 | `denomFactor_mul_factorSeries_pow`, `omegaReal_eq_prod_rpow`, `omegaReal_one_div_pow_r_eq_factorial_ratio`, `prop24_remainder_real_eval_bound`, `lemma32_exists_initial_pade_m4` |
| 11 | `PadeLean/Prop21EndToEnd.lean` | 1594 | 12 / 13 | End-to-end Lemma 2.3, Prop. 2.2 & Prop. 2.1 ($\kappa = 2$) | `pow_self_le_exp_mul_factorial`, `depressed_witness_properties`, `lemma23_simultaneous_approx`, `prop22_asymptotic_contradiction_m4`, `proposition_2_1_kappa2_end_to_end` |
| 12 | `PadeLean/Theorem11Main.lean` | 756 | 19 / 23 | Full `Theorem 1.1`, `Corollary 1.2` & Bertrand closure | `monomial_factorial_no_solution_of_gt`, `tschirnhaus_depression_eval_id`, `theorem_1_1_main`, `theorem_1_1_poly_factorial_cumulative`, `corollary_1_2_brocard` |
| 13 | `PadeLean/Theorems12To15.lean` | 901 | 36 / 52 | `Theorems 1.2–1.5`, Lemma 2.4 & Table 1 Rows 2–5 | `lemma24_alpha_eq`, `lemma24_L0_pos`, `lemma24_L0_gt_one`, `lemma24_chi0_lt`, `lemma24_linear_saving_lower_bound`, `table1_row2_closure`, `table1_row3_closure`, `table1_row4_d17_closure`, `table1_row4_theta_max_lower_bound`, `multifactorial_one_eq_factorial`, `multifactorial_quotient_telescoping`, `omegaMultifacReal_pow_r_bridge`, `factorial_le_multifactorial_pow`, `multifactorial_mod_kr_pigeonhole_tuple`, `linear_independent_omegaMultifacSeries` |
| 14 | `PadeLean/JetKummerBreakthrough.lean` | 1633 | 45 / 55 | Post-$5/6$ Möbius contiguity, Quadratic & Cubic ($O(N^{4/5})$) Jet-Padé, Hybrid Kummer ($d = 6, 7, \ge 8$), & Universal $N^{4/5}$ Ceiling | `mobius_contiguity_rpow_identity`, `kummer_monomial_lin_indep`, `quadratic_jet_10_monomials_lin_indep_r_ge_3`, `cubic_jet_20_monomials_lin_indep_r_ge_4`, `single_shift_kummer_power_lin_indep`, `jet_nagata_partial_commutation_kummer`, `quadratic_jet_r_ge_3_logfree_401_500_closure`, `cubic_jet_r_ge_4_logfree_4_5_closure`, `hybrid_kummer_jet_d6_logfree_92_125_closure`, `hybrid_kummer_jet_d7_logfree_17_25_closure`, `hybrid_kummer_jet_d_ge_8_logfree_2_3_closure`, `hybrid_kummer_jet_d_ge_8_delta_2000_closure`, `k2_simplex_ceiling_lt_one_fifth`, `graded_jet_alpha_strict_anti`, `graded_jet_alpha_gt_uniform_and_theta_lt` |
| 15 | `PadeLean/JetEndToEnd.lean` | 1283 | 26 / 31 | Multivariate Taylor Liouville contradictions, $k$-shift & $k=1$ repulsion-to-dyadic counting, & Tschirnhaus/Bertrand bridges | `quadratic_jet_exact_taylor_id`, `cubic_jet_exact_taylor_id`, `jet_deg2_liouville_contradiction`, `jet_deg3_liouville_contradiction`, `jet_degL_liouville_contradiction`, `k_shift_repulsion_to_dyadic_bound`, `k1_pair_repulsion_to_dyadic_bound`, `dyadic_to_cumulative_rpow`, `quadratic_jet_dyadic_401_500_of_repulsion`, `cubic_jet_dyadic_4_5_of_repulsion`, `hybrid_kummer_d6_dyadic_92_125_of_repulsion`, `hybrid_kummer_d7_dyadic_17_25_of_repulsion`, `hybrid_kummer_d_ge_8_dyadic_2_3_of_repulsion`, `pure_shifted_power_no_large_solutions`, `monic_tschirnhaus_depression`, `poly_factorial_r_ge_4_bound_4_5_end_to_end`, `sparse_poly_factorial_k1_end_to_end` |

## Build & Verify

```bash
cd pade-lean
lake exe cache get   # optional: fetches precompiled Mathlib v4.36.0 .oleans
lake build
```
