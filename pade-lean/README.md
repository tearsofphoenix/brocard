# pade-lean: complete end-to-end Lean 4 formalization of Proposition 2.1 ($\kappa = 2, N^{5/6}$)

This is a self-contained Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`) formalization proving the complete
non-degenerate depressed factorial-polynomial $O(N^{5/6})$ counting theorem
(**Proposition 2.1**, `prop:depressed` for $\kappa = 2, m = 4, \theta = 1/6$ in `paper_draft.tex`)
from first principles, including every combinatorial, differential-algebraic, power-series, and
Stirling-asymptotic step.

**Status: 11 modules, 194 machine-checked theorems (222 total declarations, 7,423 lines), zero `sorry` (`sorryAx`), zero custom axioms.**
Running `#print axioms` across all 222 declarations reports only standard Lean kernel axioms (`propext`, `Classical.choice`, `Quot.sound`).

## Top-Level End-to-End Main Theorem (`PadeLean/Prop21EndToEnd.lean`)

```lean
theorem proposition_2_1_kappa2_end_to_end
    (r s a : ℕ) (hr : 2 ≤ r) (hs : 1 ≤ s) (ha : 1 ≤ a)
    (C₀ : ℝ) (hC₀ : 0 < C₀) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((depressedSolutions r s a C₀ N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((5 : ℝ) / 6)
```

where `depressedSolutions r s a C₀ N` is the finite set of all integers $n \in [N, 2N)$ admitting
an integer $x \ge 1$ such that $|s \cdot n! - a x^r| \le C_0 x^{r - 2}$.

## Module & Theorem Map

| Module | Paper Reference | Key Machine-Checked Theorems |
|---|---|---|
| `PadeLean/WeightedSiegel.lean` | Lemma 3.2 (`lem:initial-pade`) | `siegel_weighted_box`, `siegel_weighted_box_pade`, `weighted_exponent_bound` |
| `PadeLean/SupportRestricted.lean` | Prop. 2.2 from Prop. 2.4 | `support_restricted_lower_bound`, `support_restricted_chain` |
| `PadeLean/TaylorBounds.lean` | Lemma 3.1 (`lem:taylor`) & Lemma 3.2 ($P_0$ integrality, $D_0=13$) | `negInvBinom_radFactorial_int` (BPZ Lemma 4.1 via Bézout congruence), `radFactorial_dvd_pow` ($v_p(k!) \le k$), `lemma31_taylor_upper_bound`, `lemma31_taylor_denom_r_two_ell`, `lemma32_P0_coeff_integral`, `lemma32_absorption_threshold_m4` |
| `PadeLean/TransitionMatrix.lean` | Lemma 5.1(3) (`lem:rank-angle`) | `padeBracket_eq_sum_transCoeff_mul_scaled`, `transitionMatrix_det`, `transitionMatrix_det_ne_zero`, `rank_transfer_left_inverse`, `exists_submatrix_det_ne_zero_of_left_inverse` |
| `PadeLean/RankSquare.lean` | Lemma 4.3 (`lem:rank-square`) & Prop. 2.4(1) | `natDegree_padeBracket_le`, `eval_iterDeriv_rootMultiplicity`, `rank_square_poly_identity`, `lemma43_rank_square_left_inverse`, `lemma51_full_rank_submatrix` |
| `PadeLean/LinearIndependence.lean` | Lemma 4.1 (`lem:lin-indep`) | `factorSeries_ode`, `polyT_mul_derivative_omegaSeries`, `linear_independent_omegaSeries` (pure differential-elimination proof over `Polynomial ℚ` and `PowerSeries ℚ` at $\alpha = 1/B_{\max}$) |
| `PadeLean/DetNonzero.lean` | Lemma 4.2 (`lem:det-nonzero`) | `wronskian_eq_zero_imp_linear_dep` (lower-bidiagonal Euler–Wronskian order reduction over `PowerSeries ℚ`), `padeScaledAngle_mul_omegaSeries`, `deltaTilde_ne_zero`, `natDegree_deltaTilde_le` |
| `PadeLean/NagataIntegrality.lean` | Lemma 5.1(1)(2)(4) & Prop. 2.4(2)–(4) | `padeAngle_add_TA`, `padeAngle_singleTA`, `padeAngle_leibniz`, `lemma51_nagata_radFactorial_integrality`, `lemma51_nagata_integrality` ($r^k P_i^{\langle k\rangle} \in \mathbb{Z}[X]$), `lemma51_eval_denom`, `prop24_common_denom_Z`, `lemma51_omega_norm_deriv_bound` (BPZ Lemma 6.4), `lemma51_eval_upper_bound`, `lemma51_remainder_powerSeries`, `prop24_remainder_partial_sum_bound` |
| `PadeLean/AsymptoticClosure.lean` | Lemma 2.3, Prop. 2.1 & Prop. 2.4 synthesis | `sum_reciprocal_rootMultiplicity_le_natDegree`, `polyT_eval_one_div_ne_zero`, `deltaTilde_natDegree_le_six_D_m4`, `prop24_exists_low_multiplicity_point` ($100 a\mathcal{M} \le D$), `lemma23_root_separation_bound`, `prop21_mod_r_pigeonhole_tuple`, `prop21_wide_tuples_bound`, `prop21_total_solutions_bound`, `prop24_good_rationals_algebraic_core` |
| `PadeLean/PowerSeriesBridge.lean` | Convergent evaluation bridge & existential Lemma 3.2 | `denomFactor_mul_factorSeries_pow`, `omegaReal_eq_prod_rpow`, `omegaReal_one_div_pow_r_eq_factorial_ratio`, `prop24_remainder_real_eval_bound`, `lemma32_exists_initial_pade_m4` |
| `PadeLean/Prop21EndToEnd.lean` | End-to-end Lemma 2.3, Prop. 2.2 & Prop. 2.1 ($\kappa = 2$) | `pow_self_le_exp_mul_factorial`, `depressed_witness_properties`, `depressed_witness_mono`, `lemma23_simultaneous_approx`, `prop22_asymptotic_contradiction_m4`, `prop22_repulsion_card_bound_m4`, `proposition_2_1_kappa2_end_to_end` |

## Build & Verify

```bash
cd pade-lean
lake exe cache get   # optional: fetches precompiled Mathlib v4.36.0 .oleans
lake build
```
