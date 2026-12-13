# Cubic Multivariate Jet-Padé Formalization Progress (`r ≥ 4`, Log-Free `O(N^{4/5})`)

- **Repository Clone**: `/working_dir/c_fd8b58f01e58fc8b/brocard_cubic_repulsion`
- **Branch**: `gemini/cubic-repulsion` (branched from `origin/main` at commit `8dd315c`, post-PR #5 `86f2932` & PR #6 `8dd315c`)
- **Current Stage**: **COMPLETE — All 20 Planned Lemmas + End-to-End Target Proved (`0` `sorry`s, `N_OK = 5` CI Axiom Audit Passing)**
  - `pade-lean/CUBIC_MATH.md`: complete derivations of explicit $C_1 = 128$, $C_2(r) = 4 r^{10}$, $D_0 = 22$ (and $D_0 = 1$ pure-`ℕ` bound), weighted-box pigeonhole factors, finite-$N$ $o(1)$-free Tier 0–3 bounds with $K_0 = 500$, $A_0 = 10500$, $D = \lfloor 8 N_{\mathrm{cal}} / (3 r) \rfloor$, $L_{\mathrm{req}}$, $N_0$, $D$-independence of $n_0$, and $Z x_0^3$ denominator clearing.
  - `verify_cubic_jet.py`: pure-stdlib (`fractions.Fraction`, `math`) verification passing with exit code `0`.
  - `/home/spark/.elan/bin/lake build`: **exit code `0`**, zero warnings, zero `declaration uses 'sorry'`, zero forbidden tokens (`sorry`, `sorryAx`, `axiom `, `opaque `, `native_decide`, `implemented_by`, `unsafe`, `macro `, `elab `, `skipKernelTC`).
  - **Axiom Audit**: `#print axioms` on `PadeLean.cubic_jet_repulsion_r_ge_4` and `PadeLean.poly_factorial_r_ge_4_bound_4_5` (alongside `theorem_1_1_main`, `corollary_1_2_brocard`, `proposition_2_1_kappa2_end_to_end`) depends solely on `[propext, Classical.choice, Quot.sound]` (`N_OK = 5`).

---

## Complete Proof Inventory Across the 5 Modules (20/20 `[x]` Proved, 0 Remaining `sorry`s)

| # | Done | Module (`pade-lean/PadeLean/…`) | Lemma / Theorem Name | Decl Line | `paper_jet_kummer.tex` Reference & Exact Lines | Status |
|---:|:---:|---|---|---:|---|---|
| 1 | `[x]` | `KummerTaylor.lean` | `omegaSeries_coeff_r_sq_int_and_bound` | 219 | Proof of Lemma 2.3 (`lem:kummer-taylor`), single-shift Cauchy factor bound, lines 306–310 | **PROVED (0 `sorry`)** |
| 2 | `[x]` | `KummerTaylor.lean` | `kummer_taylor_coeff_int_and_bound` | 230 | Lemma 2.3 (`lem:kummer-taylor`), Eq. (`eq:kummer-taylor-bound`), lines 298–311 | **PROVED (0 `sorry`)** |
| 3 | `[x]` | `KummerTaylor.lean` | `psSummable_kummerSeries_and_eval_eq` | 264 | Analytic convergence & product evaluation of $\Phi_{\mathbf{e}}(x)$ ($1 < \omega_i \le 2^{\mathcal{M}/r}$), lines 295, 387, 416 | **PROVED (0 `sorry`)** |
| 4 | `[x]` | `KummerDetNonzero.lean` | `natDegree_kummerPolyTA_le` | 23 | Proof of Lemma 2.4 (`lem:kummer-wronskian`), $\deg(T A_{\mathbf{e}}) \le \mathcal{M} - 1$, lines 349, 364 | **PROVED (0 `sorry`)** |
| 5 | `[x]` | `KummerDetNonzero.lean` | `padeScaledAngle_mul_kummerSeries` | 40 | Lemma 2.4 / Lemma 2.5 operator identity (`eq:eigen-op`), lines 368, 400–402 | **PROVED (0 `sorry`)** |
| 6 | `[x]` | `KummerDetNonzero.lean` | `kummer_deltaTilde_ne_zero` | 56 | Lemma 2.4(a) (`lem:kummer-wronskian`(a)) Wronskian nonvanishing + Prop. 2.1 (`prop:kummer-indep`), lines 356–358, 368–372 | **PROVED (0 `sorry`)** |
| 7 | `[x]` | `KummerDetNonzero.lean` | `kummer_natDegree_deltaTilde_le` | 135 | Lemma 2.4(a) (`lem:kummer-wronskian`(a)) Wronskian degree bound, lines 358, 364, 601 | **PROVED (0 `sorry`)** |
| 8 | `[x]` | `KummerDetNonzero.lean` | `kummer_wronskian_full_rank_submatrix` | 149 | Lemma 2.4(b) (`lem:kummer-wronskian`(b)) full column rank at $\alpha = 1/n_0$, lines 359, 374–378 | **PROVED (0 `sorry`)** |
| 9 | `[x]` | `KummerNagata.lean` | `kummer_padeAngle_one_integrality_and_eval_bound` | 350 | Proof of Lemma 2.5(a) (`lem:jet-nagata`(a)), $G_{\mathbf{e},\ell}(z)$ integrality & bound, lines 405–407 | **PROVED (0 `sorry`)** |
| 10 | `[x]` | `KummerNagata.lean` | `kummer_nagata_integrality_and_denom` | 451 | Lemma 2.5(a) (`lem:jet-nagata`(a)) $r^u P_{\mathbf{e}}^{\langle u \rangle} \in \mathbb{Z}[z]$ & common denominator $Z$, lines 383, 405–407, 605 | **PROVED (0 `sorry`)** |
| 11 | `[x]` | `KummerNagata.lean` | `kummer_nagata_eval_abs_bound` | 535 | Lemma 2.5(a) (`lem:jet-nagata`(a)), Eq. (`eq:kummer-nagata-bound`), lines 384–386, 407 | **PROVED (0 `sorry`)** |
| 12 | `[x]` | `KummerNagata.lean` | `kummer_leibniz_divided_commutation` | 733 | Lemma 2.5(b) (`lem:jet-nagata`(b)), Eq. (`eq:leibniz-commutation`), lines 387–390, 409–415 | **PROVED (0 `sorry`)** |
| 13 | `[x]` | `KummerNagata.lean` | `kummer_leibniz_divided_eval_bound` | 834 | Lemma 2.5(b) (`lem:jet-nagata`(b)), Eq. (`eq:leibniz-eval-bound`), lines 391–394, 416 | **PROVED (0 `sorry`)** |
| 14 | `[x]` | `CubicJetSiegel.lean` | `siegel_weighted_box_int` | 20 | Proof of Lemma 3.3 (`lem:cubic-jet-init`), signed weighted-box pigeonhole $[-C_v, C_v] \cap \mathbb{Z}$, lines 548–566 | **PROVED (0 `sorry`)** |
| 15 | `[x]` | `CubicJetSiegel.lean` | `cubic_jet_weighted_box_card_lt` | 130 | Proof of Lemma 3.3 (`lem:cubic-jet-init`), $S_{\mathrm{img}}$ & $X_0$ cardinality dominance, lines 552–566 | **PROVED (0 `sorry`)** |
| 16 | `[x]` | `CubicJetSiegel.lean` | `cubic_jet_init_construction` | 629 | Lemma 3.3 (`lem:cubic-jet-init`)(a)–(c), Eqs. (`eq:cubic-weights`)–(`eq:cubic-eps-alpha`), lines 506–567 | **PROVED (0 `sorry`)** |
| 17 | `[x]` | `CubicJetRepulsion.lean` | `cubic_jet_divided_taylor_expansion` | 123 | Proof of Theorem 1.1(ii) (`thm:general-r3`(ii)), exact degree-3 Taylor expansion around $\boldsymbol{\omega}$, lines 610–617 | **PROVED (0 `sorry`)** |
| 18 | `[x]` | `CubicJetRepulsion.lean` | `cubic_jet_support_nonvanishing_and_liouville` | 251 | Proof of Theorem 1.1(ii), multiplicity pigeonhole & Eq. (`eq:cubic-liouville`), lines 601–608 *(note: internal helper quantifier refined so `∀ x₀ ≥ 1, ∀ p ≥ 1` sits inside `∃ n₀ ∈ A_fib, ∃ a_mult`, allowing depressed-solution witnesses `x₀ = x(n₀)` and `p_i = x(n₀ - β_i)` to depend on the pigeonholed `n₀`)* | **PROVED (0 `sorry`)** |
| 19 | `[x]` | `CubicJetRepulsion.lean` | `cubic_jet_asymptotic_tier_bounds` | 676 | Proof of Theorem 1.1(ii), Tiers 0, 1, 2, 3 asymptotic decay $< 1/4$, lines 587–599, 618–644 | **PROVED (0 `sorry`)** |
| 20 | `[x]` | `CubicJetRepulsion.lean` | `cubic_jet_repulsion_r_ge_4` | 1504 | Theorem 1.1(ii) (`thm:general-r3`(ii)) $4$-tuple repulsion bound $A_0 N / \mathcal{M}^4$, lines 581–644 | **PROVED (0 `sorry`)** |

---

## Zero-`sorry` End-to-End Target Wiring

| Done | Module | Theorem Name | Decl Line | `paper_jet_kummer.tex` Reference | Status |
|:---:|---|---|---:|---|---|
| `[x]` | `JetEndToEnd.lean` | `poly_factorial_r_ge_4_bound_4_5` | 1242 | Theorem 1.1(ii) (`thm:general-r3`(ii)), lines 581–586, 643 | **PROVED (0 `sorry`; unconditional `O(N^{4/5})` via `poly_factorial_r_ge_4_bound_4_5_end_to_end` + `cubic_jet_repulsion_r_ge_4`)** |

---

## Module Line & Declaration Summary

| Module | Total Lines | Public `theorem`s | Private `theorem`s / `lemma`s | Total Theorems/Lemmas | Remaining `sorry`s |
|---|---:|---:|---:|---:|---:|
| `pade-lean/PadeLean/KummerTaylor.lean` | 292 | 3 | 18 | 21 | 0 |
| `pade-lean/PadeLean/KummerDetNonzero.lean` | 171 | 5 | 1 | 6 | 0 |
| `pade-lean/PadeLean/KummerNagata.lean` | 1205 | 5 | 21 | 26 | 0 |
| `pade-lean/PadeLean/CubicJetSiegel.lean` | 1715 | 3 | 30 | 33 | 0 |
| `pade-lean/PadeLean/CubicJetRepulsion.lean` | 1843 | 4 | 23 | 27 | 0 |
| **New 5-Module Subtotal** | **5226** | **20** | **93** | **113** | **0** |
| `pade-lean/PadeLean/JetEndToEnd.lean` | 1374 | 29 | 0 | 29 | 0 |
