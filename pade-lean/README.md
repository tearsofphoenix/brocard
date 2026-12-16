# pade-lean: Lean 4 (`v4.36.0`) + Mathlib (`v4.36.0`) Formalization for Polynomial-Factorial Counting Bounds, Structural/Barrier Lemmas, and Overholt's Conditional `abc` Theorem

> **Governance & Peer-Review Note**: None of the accompanying manuscripts has been peer-reviewed. Finiteness (`O(1)`) of Brocard's equation $n! + 1 = x^2$ is **open** unconditionally. Every declaration in `pade-lean/` is strictly categorized below into **`Lean 端到端` (`Lean 4 End-to-End Counting Theorems`)**, **`結構／障礙引理` (`Structural & Barrier Lemmas — Lean 4`, not counting upper bounds)**, **`Lean 有條件` (`Lean 4 Conditional`, explicit hypothesis listed)**, or **`僅紙面` (`Paper Only`)**.

## 1. Formalization Scope & Tier Separation Table

| Equation / Regime | Bound / Conclusion | Governance Tier & Status | Exact Lean Identifier (`PadeLean.*`) |
| :--- | :--- | :--- | :--- |
| General $s \cdot n! = P(x)$, $\deg P \ge 2$ | $O_{P,s}(N^{5/6})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.theorem_1_1_main`, `PadeLean.proposition_2_1_kappa2_end_to_end` |
| Brocard $n! + 1 = x^2$ | $O(N^{5/6})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.corollary_1_2_brocard` |
| General $\deg P \ge 3$ (incl. $x^3 + c = n!$, zero sparsity) | $O_{P,s}(N^{401/500})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.poly_factorial_r_ge_3_bound_401_500`, `PadeLean.quadratic_jet_dyadic_401_500`, `PadeLean.quadratic_jet_repulsion_r_ge_3` |
| General $\deg P \ge 4$ (incl. $x^r + c = n!$, $r \ge 4$) | $O_{P,s}(N^{4/5})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.poly_factorial_r_ge_4_bound_4_5`, `PadeLean.cubic_jet_repulsion_r_ge_4` |
| Sparse depressed / pure-power $x^d + c = n!$, $d \ge 3$ ($\deg P \ge d$) | $O_{P,s}(N^{3/4})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.sparse_poly_factorial_d_ge_3_bound_3_4`, `PadeLean.hybrid_k2_d_ge_3_dyadic_3_4`, `PadeLean.k2_jet_repulsion_d_ge_3` |
| Sparse depressed / pure-power $x^d + c = n!$, $d \ge 6$ ($\deg P \ge d$) | $O_{P,s}(N^{92/125})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.sparse_poly_factorial_d_ge_6_bound_92_125`, `PadeLean.hybrid_kummer_d6_dyadic_92_125`, `PadeLean.k1_kummer_repulsion_d_ge_6` |
| Sparse depressed / pure-power $x^d + c = n!$, $d \ge 7$ (and $d \ge 8$, $\deg P \ge d$) | $O_{P,s}(N^{2/3})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.sparse_poly_factorial_d_ge_7_bound_2_3`, `PadeLean.sparse_poly_factorial_d_ge_8_bound_2_3`, `PadeLean.k1_kummer_repulsion_d_ge_7`, `PadeLean.k1_kummer_repulsion_d_ge_8` |
| Shift-window wide/narrow repulsion lower barriers & $r = 2$ Kummer power collapse | $\ge N^{1/2}$ (Erdős–Turán Sidon), $\ge N^{2/3}$ (Nagata coupling), $r = 2$ linear dependence | **Structural / Barrier Lemma (`結構／障礙引理`, Lean 4)** | `PadeLean.wide_narrow_sum_ge_sqrt`, `PadeLean.shift_repulsion_sqrt_lower_barrier`, `PadeLean.nagata_coupled_wide_narrow_ge_two_thirds`, `PadeLean.r2_quadratic_jet_10_monomials_lin_dep` |
| Generalized Pell identities, Wilson-QR decoupling, rare $\beta \ge n/2$ prime-$\Pi-1$ exclusion & $s$-cube Max-Cut $> 1/4$ | Algebraic, local & combinatorial obstruction lemmas (no new counting bound) | **Structural / Barrier Lemma (`結構／障礙引理`, Lean 4)** | `PadeLean.brocard_pair_pell_eq`, `PadeLean.principal_orbit_iff_delta_min_eq_one_of_even`, `PadeLean.wide_gap_brocard_pair_prime_pim1_impossible`, `PadeLean.brocard_triple_eight_way_splitting`, `PadeLean.equatorial_six_cycle_third_bound`, `PadeLean.hypercube_max_cut_gt_quarter`, `PadeLean.exists_hypercube_ordered_cut_le_minimax`, `PadeLean.signHypercube_hyperplane_nonzero_card_ge`, `PadeLean.brocard_s_tuple_cut_log_and_prime_minimax`, `PadeLean.brocard_window_prime_wilson_qr_decoupling`, `PadeLean.brocard_beta6_internal_five_point_qr` |
| Brocard $n! + 1 = x^2$ finiteness under weak $abc$ (Overholt 1993) | `Set.Finite {n \| ∃ x, n! + 1 = x^2}` | **Lean 4 Conditional (`Lean 有條件：顯式命題假設 PadeLean.ABC`)** | `PadeLean.overholt_abc_brocard_finite` |

All 30 declarations audited in CI (`AxiomAudit.lean`, `N_OK = 30`: 15 counting/repulsion theorems + 14 structural/barrier lemmas + 1 conditional Overholt theorem) depend solely on the standard Lean kernel axioms `[propext, Classical.choice, Quot.sound]`, with zero `sorry`, `axiom`, `opaque`, `implemented_by`, `native_decide`, or `unsafe` anywhere in `pade-lean/`. There are **zero** remaining unproved repulsion hypotheses in `pade-lean/` (the intermediate reduction lemmas `quadratic_jet_dyadic_401_500_of_repulsion` and `hybrid_kummer_d6_dyadic_92_125_of_repulsion` are retained verbatim and instantiated unconditionally by `quadratic_jet_repulsion_r_ge_3` and `k1_kummer_repulsion_d_ge_6`).

## 2. Theorem & Lemma Signatures by Tier

### A. Unconditional End-to-End Counting Theorems (`Lean 端到端`)

```lean
-- Unconditional O(N^{5/6}) for arbitrary P ∈ ℤ[X] with deg P ≥ 2 (PadeLean/Theorem11Main.lean)
theorem theorem_1_1_main
    (P : Polynomial ℤ) (hdeg : 2 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((5 : ℝ) / 6)

-- Unconditional O(N^{5/6}) for Brocard's equation n! + 1 = x^2 (PadeLean/Theorem11Main.lean)
theorem corollary_1_2_brocard :
    ∃ C_bound : ℝ, 0 < C_bound ∧ ∀ N : ℕ, 1 ≤ N →
      ((brocardSolutionsUpTo N).card : ℝ) ≤ C_bound * (N : ℝ) ^ ((5 : ℝ) / 6)

-- Unconditional dyadic & cumulative O(N^{401/500}) for arbitrary P ∈ ℤ[X] with deg P ≥ 3 (PadeLean/JetEndToEnd.lean)
theorem poly_factorial_r_ge_3_bound_401_500
    (P : Polynomial ℤ) (hdeg3 : 3 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((401 : ℝ) / 500)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((401 : ℝ) / 500))

-- Unconditional O(N^{4/5}) for arbitrary P ∈ ℤ[X] with deg P ≥ 4 (PadeLean/JetEndToEnd.lean)
theorem poly_factorial_r_ge_4_bound_4_5
    (P : Polynomial ℤ) (hdeg4 : 4 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C * (N : ℝ) ^ ((4 : ℝ) / 5)

-- Unconditional dyadic & cumulative O(N^{3/4}) for sparse depressed 3 ≤ d ≤ deg P (PadeLean/JetEndToEnd.lean)
theorem sparse_poly_factorial_d_ge_3_bound_3_4
    (P : Polynomial ℤ) {d : ℕ} (hd3 : 3 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    (s : ℤ) (hs : s ≠ 0) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((3 : ℝ) / 4)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((3 : ℝ) / 4))

-- Unconditional dyadic & cumulative O(N^{92/125}) for sparse depressed 6 ≤ d ≤ deg P (PadeLean/JetEndToEnd.lean)
theorem sparse_poly_factorial_d_ge_6_bound_92_125
    (P : Polynomial ℤ) {d : ℕ} (hd6 : 6 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    (s : ℤ) (hs : s ≠ 0) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((92 : ℝ) / 125)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((92 : ℝ) / 125))

-- Unconditional dyadic & cumulative O(N^{2/3}) for sparse depressed 7 ≤ d ≤ deg P (PadeLean/JetEndToEnd.lean)
theorem sparse_poly_factorial_d_ge_7_bound_2_3
    (P : Polynomial ℤ) {d : ℕ} (hd7 : 7 ≤ d) (hdr : d ≤ P.natDegree)
    (hgap : (tschirnhausRemainder P).natDegree ≤ P.natDegree - d)
    (s : ℤ) (hs : s ≠ 0) :
    (∃ C_dyad : ℝ, 0 < C_dyad ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C_dyad * (N : ℝ) ^ ((2 : ℝ) / 3)) ∧
    (∃ C_cum : ℝ, 0 < C_cum ∧ ∀ N : ℕ, 1 ≤ N →
      (((Finset.Icc 1 N).filter (fun n => ∃ x : ℤ, s * (n.factorial : ℤ) = P.eval x)).card : ℝ) ≤
        C_cum * (N : ℝ) ^ ((2 : ℝ) / 3))
```

### B. Structural & Barrier Lemmas (`結構／障礙引理`, Not Counting Upper Bounds)

- **Shift-window & $r = 2$ Kummer barriers (`PadeLean/RepulsionBarriers.lean`)**:
  - `PadeLean.wide_narrow_sum_ge_sqrt`: `(N : ℝ) ^ ((1 : ℝ) / 2) ≤ (N : ℝ) / M + M ^ k * R_max` for $k \ge 1, N \ge 1, M > 0, R_{\max} \ge 1$.
  - `PadeLean.nagata_coupled_wide_narrow_ge_two_thirds`: `(N : ℝ) ^ ((2 : ℝ) / 3) ≤ (N : ℝ) / M + M ^ k * R_max` for $k \ge 1, N \ge 1, 0 < M \le R_{\max}$.
  - `PadeLean.shift_repulsion_sqrt_lower_barrier`: Erdős–Turán (1941) modular-parabola Sidon witness set $S \subseteq [N, 2N)$ in a single residue class $\bmod r$ with $|S| \ge \frac{1}{4\sqrt{2r}} N^{1/2}$ and global per-shift fiber size $\le 1$.
  - `PadeLean.r2_quadratic_jet_10_monomials_lin_dep`: explicit $\mathbb{Q}[X]$-linear dependence among the 10 quadratic Jet-Padé monomials at $r = 2$.
- **Generalized Pell, Wilson-QR decoupling & hypercube combinatorial barriers (`PadeLean/PellBetaBarriers.lean`)**:
  - `PadeLean.brocard_pair_pell_eq`, `PadeLean.principal_orbit_iff_delta_min_eq_one_of_even`, `PadeLean.wide_gap_brocard_pair_prime_pim1_impossible` (requires $\beta \ge n/2$ and $\Pi_\beta(n) - 1$ prime), `PadeLean.brocard_triple_eight_way_splitting`, `PadeLean.equatorial_six_cycle_third_bound`, `PadeLean.hypercube_max_cut_gt_quarter`, `PadeLean.exists_hypercube_ordered_cut_le_minimax`, `PadeLean.signHypercube_hyperplane_nonzero_card_ge`, `PadeLean.brocard_s_tuple_cut_log_and_prime_minimax`, `PadeLean.brocard_window_prime_wilson_qr_decoupling`, `PadeLean.brocard_beta6_internal_five_point_qr`, `PadeLean.brocard_pair_beta1_not_square`.

### C. Conditional Theorems (`Lean 有條件`, Explicit Hypothesis Required)

- `PadeLean.overholt_abc_brocard_finite` (`PadeLean/OverholtAbc.lean`): `PadeLean.ABC → {n : ℕ | ∃ x : ℕ, n ! + 1 = x ^ 2}.Finite`, formalizing **Overholt (1993)** with `def ABC : Prop` as an explicit proposition argument (never an `axiom`).

## 3. Module Map (31 Modules + Root `PadeLean.lean`)

| Module | Role & Tier Classification |
| :--- | :--- |
| `PadeLean/WeightedSiegel.lean` | Unsigned weighted-box pigeonhole lemma (`Lean 端到端` ingredient for Theorem 1.1) |
| `PadeLean/SupportRestricted.lean` | Adjugate support-restricted lower bound (`Lean 端到端` ingredient) |
| `PadeLean/TaylorBounds.lean` | $(1 - jz)^{-1/r}$ Taylor coefficient integrality (`radFactorial`, BPZ Lemma 4.1) & Cauchy bounds |
| `PadeLean/TransitionMatrix.lean` | Stirling-like transition matrix between iterated derivatives and Nagata operators |
| `PadeLean/LinearIndependence.lean` | Formal power-series $\mathbb{Q}[X]$-linear independence of $\{1, \omega_{\beta_1}, \dots, \omega_{\beta_m}\}$ |
| `PadeLean/RankSquare.lean` | Multiplicity rank-transfer left inverse at $z_0 = 1/n_0$ |
| `PadeLean/DetNonzero.lean` | Support-restricted formal Wronskian nonvanishing & degree bound |
| `PadeLean/NagataIntegrality.lean` | Nagata operator Leibniz rules, common denominator $Z$, and remainder series bounds |
| `PadeLean/AsymptoticClosure.lean` | Multiplicity pigeonhole, root separation, and mod-$r$ tuple extraction |
| `PadeLean/PowerSeriesBridge.lean` | Analytic convergence bridge (`omegaReal`) and initial 5-tuple Padé construction ($m = 4$) |
| `PadeLean/Prop21EndToEnd.lean` | Unconditional `proposition_2_1_kappa2_end_to_end` ($m = 4 \implies O(N^{5/6})$) + gap-$d$ simultaneous approximation `lemma23_simultaneous_approx_gap_d` |
| `PadeLean/Theorem11Main.lean` | **Unconditional End-to-End Counting**: `theorem_1_1_main` ($\deg P \ge 2 \implies O(N^{5/6})$) & `corollary_1_2_brocard` |
| `PadeLean/Theorems12To15.lean` | **Algebraic / Parameter Ingredients Only**: parameter identities and multifactorial power-series lemmas for `paper_draft.tex` Thms 1.3–1.6 |
| `PadeLean/JetKummerBreakthrough.lean` | Kummer monomial $\mathbb{Q}[X]$-linear independence (`kummer_monomial_lin_indep`), Möbius contiguity, and parameter arithmetic certificates |
| `PadeLean/KummerTaylor.lean` | Multivariate Kummer series $r^{2\ell}$-cleared Taylor integrality and real evaluation convergence |
| `PadeLean/KummerDetNonzero.lean` | Multivariate Kummer Wronskian nonvanishing, degree bound, and full-rank submatrix extraction |
| `PadeLean/KummerNagata.lean` | $r^u$-cleared Kummer–Nagata integrality and exact Leibniz divided-power evaluation bounds (`w ≥ 0`) |
| `PadeLean/QuadraticJetSiegel.lean` | Signed weighted-box initial Quadratic Multivariate Jet-Padé construction ($k = 3, L = \mu_0 = 2, q = 10, \alpha = 53253/96250$) for $r \ge 3$ |
| `PadeLean/QuadraticJetRepulsion.lean` | **Unconditional End-to-End Repulsion**: `quadratic_jet_repulsion_r_ge_3` ($r \ge 3, \theta = 99/500$) |
| `PadeLean/CubicJetSiegel.lean` | Signed weighted-box initial Cubic Multivariate Jet-Padé construction ($k = 3, L = 3, q = 20$) |
| `PadeLean/CubicJetRepulsion.lean` | **Unconditional End-to-End Repulsion**: `cubic_jet_repulsion_r_ge_4` ($r \ge 4, \theta = 1/5$) |
| `PadeLean/K1D6Siegel.lean` | 3-stage Partial-Tier Elimination ($k = 1, L = 5, q = 6, w_2 = 3/5 < 1, \alpha = 0$) initial construction for $r \ge 6$ |
| `PadeLean/K1D6Repulsion.lean` | **Unconditional End-to-End Repulsion**: `k1_kummer_repulsion_d_ge_6` ($6 \le d \le r, \theta = 33/125$) |
| `PadeLean/K1PartialTierSiegel.lean` | 4-stage Partial-Tier Elimination ($k = 1, L = 6, q = 7, \alpha = 0$) initial construction for $r \ge 7$ |
| `PadeLean/K1KummerRepulsion.lean` | **Unconditional End-to-End Repulsion**: `k1_kummer_repulsion_d_ge_7` and `k1_kummer_repulsion_d_ge_8` ($\theta = 1/3$) |
| `PadeLean/K2JetSiegel.lean` | Signed weighted-box initial Double-Shift Jet-Padé construction ($k = 2, L = \mu_0 = 2, q = 6, \alpha = 101/1600$) for $r \ge 3$ |
| `PadeLean/K2JetRepulsion.lean` | **Unconditional End-to-End Repulsion**: `k2_jet_repulsion_d_ge_3` ($3 \le d \le r, \theta = 1/4$) |
| `PadeLean/JetEndToEnd.lean` | **Unconditional End-to-End Counting** (`poly_factorial_r_ge_3_bound_401_500`, `quadratic_jet_dyadic_401_500`, `poly_factorial_r_ge_4_bound_4_5`, `sparse_poly_factorial_d_ge_3_bound_3_4`, `hybrid_k2_d_ge_3_dyadic_3_4`, `sparse_poly_factorial_d_ge_6_bound_92_125`, `hybrid_kummer_d6_dyadic_92_125`, `sparse_poly_factorial_d_ge_7_bound_2_3`, `sparse_poly_factorial_d_ge_8_bound_2_3`) + preserved intermediate reductions |
| `PadeLean/RepulsionBarriers.lean` | **Structural / Barrier Lemmas (`結構／障礙引理`)**: wide/narrow $\ge N^{1/2}$ & $\ge N^{2/3}$ lower bounds, Erdős–Turán Sidon witness sets, and $r = 2$ Kummer power collapse (`BARRIERS.md`) |
| `PadeLean/PellBetaBarriers.lean` | **Structural / Barrier Lemmas (`結構／障礙引理`)**: generalized Pell algebraic identity, principal-orbit GCD criterion, Wilson-QR decoupling, rare $\beta \ge n/2$ prime-$\Pi-1$ exclusion, and $s$-cube Max-Cut $> 1/4$ combinatorics |
| `PadeLean/OverholtAbc.lean` | **Conditional Formalization (`Lean 有條件`)**: Overholt (1993) `overholt_abc_brocard_finite` (`ABC → Set.Finite`) |

## 4. Build & Axiom Audit

```bash
cd pade-lean
lake exe cache get   # optional: fetches precompiled Mathlib v4.36.0 .oleans
lake build
```
