# Brocard's Problem & Polynomial-Factorial Diophantine Equations

[![End-to-End Verification](https://github.com/tearsofphoenix/brocard/actions/workflows/verify.yml/badge.svg)](https://github.com/tearsofphoenix/brocard/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25089816.svg)](https://doi.org/10.5281/zenodo.25089816)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Research manuscripts, Lean 4 (`v4.36.0`) formalizations (`pade-lean/` with Mathlib `v4.36.0`, plus zero-dependency `Brocard.lean`), deterministic Python standard-library audit scripts, C modular/Meet-in-the-Middle sieves, and technical barrier notes on polynomial-factorial Diophantine equations $s \cdot n! = P(x)$, multifactorials $s \cdot n!_{(k)} = P(x)$, and Brocard's equation $n! + 1 = x^2$.

> **Governance & Peer-Review Note**: None of the manuscripts in this repository has been peer-reviewed. "Verified" or "audited" refers strictly to Lean 4 kernel type-checking or deterministic Python/C script execution, not refereeing. Finiteness of Brocard's equation $n! + 1 = x^2$ is proved in Lean in `abc-bridge/` (`BrocardABC.brocard_finite`, no hypotheses) by applying Overholt's implication to OpenAI's December 2026 Lean proof of the $abc$ conjecture; the OpenAI manuscripts behind that proof are not peer-reviewed. Determining the solution set (only $n \in \{4, 5, 7\}$ up to $10^{15}$) remains open. Every result in this repository is strictly separated into:
> 1. **`Lean 端到端` (`Lean 4 End-to-End Counting Theorems`)** — unconditional Diophantine solution-counting upper bounds proved end-to-end in `pade-lean/`;
> 2. **`結構／障礙引理` (`Structural & Barrier Lemmas — Lean 4`)** — machine-checked algebraic identities, shift-window lower barriers, rare special-case exclusions, and combinatorial hypercube lemmas explaining methodological limits (not counting upper bounds);
> 3. **`Lean 有條件` (`Lean 4 Conditional`, explicit hypothesis listed)**; and
> 4. **`僅紙面` (`Paper Only`)** — unformalized proofs and exploratory negative-result technical notes; and
> 5. **`Lean 外部 abc` (`Lean 4 via External abc Proof`)** — hypothesis-free Lean theorems in `abc-bridge/` that import OpenAI's formalization of $abc$ (`openai/math` at a pinned commit, Lean `v4.34.1`).

## 1. Unconditional Lean 4 End-to-End Counting Theorems (`Lean 端到端`)

Every Diophantine counting theorem below is proved end-to-end in `pade-lean/` (`Lean 4.36.0` + `Mathlib v4.36.0`) with **zero** unproved repulsion hypotheses, **zero** `sorry` / custom axioms, all fractional exponents verified as `(p / q : ℝ)` under `set_option pp.numericTypes true`, and `#print axioms` reporting solely `[propext, Classical.choice, Quot.sound]` (enforced in CI by `.github/workflows/verify.yml`):

- **General Polynomial-Factorial $O_{P,s}(N^{5/6})$ ($\deg P \ge 2$) & Brocard $O(N^{5/6})$ (`paper_draft.tex` Thm 1.1 & Cor 1.2)**:
  - `PadeLean.theorem_1_1_main` (`pade-lean/PadeLean/Theorem11Main.lean`): for every $P \in \mathbb{Z}[X]$ with $\deg P \ge 2$ and every $s \in \mathbb{Z} \setminus \{0\}$, $\#\{N \le n < 2N : \exists x \in \mathbb{Z},\; s \cdot n! = P(x)\} \le C \cdot N^{5/6}$ (closed via 5-tuple linear Padé repulsion `PadeLean.proposition_2_1_kappa2_end_to_end`).
  - `PadeLean.corollary_1_2_brocard` (`pade-lean/PadeLean/Theorem11Main.lean`): unconditional cumulative $O(N^{5/6})$ upper bound for Brocard's equation $n! + 1 = x^2$.
- **General Degree-$r \ge 3$ Polynomial-Factorial $O_{P,s}(N^{401/500})$ (incl. $x^3 + c = n!$, Zero Sparsity, `paper_jet_kummer.tex` Thm 1.1(i))**:
  - `PadeLean.poly_factorial_r_ge_3_bound_401_500` & `PadeLean.quadratic_jet_dyadic_401_500` (`pade-lean/PadeLean/JetEndToEnd.lean`): for every $P \in \mathbb{Z}[X]$ with $\deg P \ge 3$ (zero sparsity assumption) and every $s \in \mathbb{Z} \setminus \{0\}$, both dyadic $[N, 2N)$ and cumulative $[1, N]$ solution counts are $\le C \cdot N^{401/500}$ ($\frac{401}{500} = 0.802 < \frac{5}{6}$), proved unconditionally via 10-monomial triple-shift ($k = 3, L = \mu_0 = 2$) quadratic multivariate Jet-Padé repulsion `PadeLean.quadratic_jet_repulsion_r_ge_3` (`pade-lean/PadeLean/QuadraticJetSiegel.lean`, `pade-lean/PadeLean/QuadraticJetRepulsion.lean`).
- **General Degree-$r \ge 4$ Polynomial-Factorial $O_{P,s}(N^{4/5})$ (`paper_jet_kummer.tex` Thm 1.1(ii))**:
  - `PadeLean.poly_factorial_r_ge_4_bound_4_5` (`pade-lean/PadeLean/JetEndToEnd.lean`): for every $P \in \mathbb{Z}[X]$ with $\deg P \ge 4$ (zero sparsity assumption, including $x^r + c = n!$, $r \ge 4$) and every $s \in \mathbb{Z} \setminus \{0\}$, $\#\{N \le n < 2N : \exists x \in \mathbb{Z},\; s \cdot n! = P(x)\} \le C \cdot N^{4/5}$, proved unconditionally via 20-monomial cubic multivariate Jet-Padé repulsion `PadeLean.cubic_jet_repulsion_r_ge_4` (`pade-lean/PadeLean/CubicJetRepulsion.lean`).
- **Sparse Depressed / Pure-Power $O_{P,s}(N^{3/4})$ for $d \ge 3$ ($\deg P \ge d$, `paper_jet_kummer.tex` Thm 1.2(i))**:
  - `PadeLean.sparse_poly_factorial_d_ge_3_bound_3_4` & `PadeLean.hybrid_k2_d_ge_3_dyadic_3_4` (`pade-lean/PadeLean/JetEndToEnd.lean`): for every $P \in \mathbb{Z}[X]$ whose Tschirnhaus depressed remainder has degree $\le \deg P - d$ with $3 \le d \le \deg P$ (including $P(x) = x^d + c$, $d \ge 3$) and every $s \in \mathbb{Z} \setminus \{0\}$, both dyadic $[N, 2N)$ and cumulative $[1, N]$ solution counts are $\le C \cdot N^{3/4}$, proved unconditionally via double-shift ($k = 2, L = \mu_0 = 2$, 6 Kummer monomials) weighted-box Jet-Padé repulsion `PadeLean.k2_jet_repulsion_d_ge_3` (`pade-lean/PadeLean/K2JetSiegel.lean`, `pade-lean/PadeLean/K2JetRepulsion.lean`).
- **Sparse Depressed / Pure-Power $O_{P,s}(N^{92/125})$ for $d \ge 6$ ($\deg P \ge d$, `paper_jet_kummer.tex` Thm 1.2(ii))**:
  - `PadeLean.sparse_poly_factorial_d_ge_6_bound_92_125` & `PadeLean.hybrid_kummer_d6_dyadic_92_125` (`pade-lean/PadeLean/JetEndToEnd.lean`): for every $P \in \mathbb{Z}[X]$ whose Tschirnhaus depressed remainder has degree $\le \deg P - d$ with $6 \le d \le \deg P$ (including $P(x) = x^6 + c$) and every $s \in \mathbb{Z} \setminus \{0\}$, both dyadic $[N, 2N)$ and cumulative $[1, N]$ solution counts are $\le C \cdot N^{92/125}$ ($\frac{92}{125} = 0.736 < \frac{3}{4}$), proved unconditionally via single-shift ($k = 1, L = 5, q = 6$) 3-stage zero-loss ($\alpha = 0$, $w_2 = 3/5 < 1$) Partial-Tier Elimination Kummer repulsion `PadeLean.k1_kummer_repulsion_d_ge_6` (`pade-lean/PadeLean/K1D6Siegel.lean`, `pade-lean/PadeLean/K1D6Repulsion.lean`).
- **Sparse Depressed / Pure-Power $O_{P,s}(N^{2/3})$ for $d \ge 7$ (and $d \ge 8$, $\deg P \ge d$, `paper_jet_kummer.tex` Thm 1.2(iii))**:
  - `PadeLean.sparse_poly_factorial_d_ge_7_bound_2_3` & `PadeLean.sparse_poly_factorial_d_ge_8_bound_2_3` (`pade-lean/PadeLean/JetEndToEnd.lean`): for every $P \in \mathbb{Z}[X]$ whose Tschirnhaus depressed remainder has degree $\le \deg P - d$ with $7 \le d \le \deg P$ (respectively $8 \le d \le \deg P$, including $P(x) = x^d + c$) and every $s \in \mathbb{Z} \setminus \{0\}$, both dyadic $[N, 2N)$ and cumulative $[1, N]$ solution counts are $\le C \cdot N^{2/3}$, proved unconditionally via single-shift ($k = 1, L = 6$) Partial-Tier Elimination Kummer repulsion `PadeLean.k1_kummer_repulsion_d_ge_7` and `PadeLean.k1_kummer_repulsion_d_ge_8` (`pade-lean/PadeLean/K1PartialTierSiegel.lean`, `pade-lean/PadeLean/K1KummerRepulsion.lean`).

## 1a. Brocard Finiteness via OpenAI's Lean $abc$ Proof (`Lean 外部 abc`, `abc-bridge/`)

`abc-bridge/` is a separate Lake project (Lean `v4.34.1`, Mathlib `d13f23b`, the revisions pinned by OpenAI) that compiles `pade-lean/PadeLean/OverholtAbc.lean` together with the 586-file import closure of OpenAI's proofs in [`openai/math@25d68c0`](https://github.com/openai/math/tree/25d68c071b4859f800ddbe07a3d51f37830104d2/lean), fetched by `abc-bridge/scripts/fetch-oai.sh`. It proves (`abc-bridge/BrocardABC/Unconditional.lean`):

- `BrocardABC.brocard_finite : Set.Finite {n | ∃ x, n ! + 1 = x ^ 2}` and the integer form `BrocardABC.brocard_finite_int`, from `OAI.NumberTheory.ABC.abc.variants.lt_constant_mul` through `PadeLean.overholt_abc_brocard_finite`.
- `BrocardABC.brocard_le_explicit : n ! + 1 = x ^ 2 → n ≤ 4 * 2 ^ 2 ^ (2 ^ 9600000 * 3) + 4610`, from OpenAI's effective `OAI.NumberTheory.ABC.Effective.explicit_abc_bound` with $\delta = 1$. This explicit bound is far beyond the $10^{15}$ search range, so it does not determine the solutions.

`#print axioms` reports only `[propext, Classical.choice, Quot.sound]` for these theorems and for OpenAI's three $abc$ theorems they use (enforced in CI). OpenAI's `radical` agrees with `PadeLean.rad` by `rfl`. What is trusted beyond the Lean kernel is listed in `abc-bridge/README.md`: in particular, the OpenAI manuscripts have not been peer-reviewed. The $N^{\theta}$ counting theorems of Section 1 do not use $abc$.

## 2. Structural & Barrier Lemmas in Lean 4 (`結構／障礙引理`)

To keep Diophantine counting theorems clearly separated from methodological obstruction lemmas, the following zero-`sorry` Lean 4 modules in `pade-lean/` (audited alongside the counting theorems under the 30-declaration CI axiom audit `[propext, Classical.choice, Quot.sound]`, `N_OK = 30`) are placed in a dedicated **`結構／障礙引理`** tier. They formalize algebraic identities, local Wilson-QR decoupling filters, combinatorial bounds, and structural barriers explaining why certain natural routes fail to break $O(N^{5/6})$ for Brocard's equation $n! + 1 = x^2$; **they do not establish new unconditional Diophantine counting upper bounds**:

- **Shift-Window Wide/Narrow Lower Barriers & $r = 2$ Kummer Power Collapse (`pade-lean/PadeLean/RepulsionBarriers.lean`, `BARRIERS.md`)**:
  - `PadeLean.wide_narrow_sum_ge_sqrt` & `PadeLean.nagata_coupled_wide_narrow_ge_two_thirds`: for any $k \ge 1, N \ge 1, M > 0$, $\frac{N}{M} + M^k R_{\max} \ge N^{1/2}$ whenever $R_{\max} \ge 1$, and $\ge N^{2/3}$ whenever Nagata $T(z)^a$ denominator inflation enforces $R_{\max} \ge M$.
  - `PadeLean.shift_repulsion_sqrt_lower_barrier`: explicit Erdős–Turán (1941) modular-parabola Sidon subset $S \subseteq [N, 2N)$ inside a single residue class $\bmod r$ with $|S| \ge \frac{1}{4\sqrt{2r}} N^{1/2}$ and per-shift fiber size $\le 1$ across all shift tuples.
  - `PadeLean.r2_quadratic_jet_10_monomials_lin_dep`: at $r = 2$, the 10 triple-shift quadratic Kummer monomials ($k = 3, L = 2$) are $\mathbb{Q}[X]$-linearly dependent for every positive shift triple ($\omega_i(z)^2 \in \mathbb{Q}(z)$).
- **Generalized Pell Identities, Wilson-QR Decoupling, Rare Wide-Gap Prime Exclusions & Hypercube Max-Cut Combinatorics (`pade-lean/PadeLean/PellBetaBarriers.lean`, `post56_research/pell_beta_growth/REPORT_pell_beta_growth.md`)**:
  - *Elementary algebraic, GCD-splitting & local Wilson-QR decoupling lemmas*: `PadeLean.brocard_pair_pell_eq` ($x^2 - \Pi_\beta(n) y^2 = 1 - \Pi_\beta(n)$), `PadeLean.principal_orbit_iff_delta_min_eq_one_of_even`, `PadeLean.brocard_triple_eight_way_splitting`, `PadeLean.brocard_s_tuple_hypercube_splitting`, `PadeLean.brocard_window_prime_wilson_qr_decoupling` (primes in $(n-\beta, n]$ constrain only $y$ and decouple from $x$), `PadeLean.brocard_beta6_internal_five_point_qr`, and `PadeLean.brocard_pair_beta1_not_square`.
  - *Rare wide-gap prime exclusion*: `PadeLean.wide_gap_brocard_pair_prime_pim1_impossible` rules out $(n - \beta, n)$ only when **both** $\beta \ge n/2$ ($4 \le n - \beta$) **and** $\Pi_\beta(n) - 1$ is prime—a sparse simultaneous condition with negligible impact on asymptotic solution counting.
  - *Pure hypercube combinatorial lemmas*: `PadeLean.equatorial_six_cycle_third_bound`, `PadeLean.hypercube_max_cut_gt_quarter` ($\frac{\lfloor s/2 \rfloor\lceil s/2 \rceil}{s(s-1)} > \frac{1}{4}$), `PadeLean.exists_hypercube_ordered_cut_le_minimax`, `PadeLean.signHypercube_hyperplane_nonzero_card_ge`, and `PadeLean.brocard_s_tuple_cut_log_and_prime_minimax`, formalizing the combinatorial Max-Cut $> 1/4$ barrier that prevents multi-solution $S$-unit clusters from compressing logarithmic-form dimension unboundedly.

## 3. Complete Formalization Scope Table

| Equation / Regime | Bound / Conclusion | Governance Tier & Status | Exact Lean Identifier / Reference |
| :--- | :--- | :--- | :--- |
| General $s \cdot n! = P(x)$, $\deg P \ge 2$ | $O_{P,s}(N^{5/6})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.theorem_1_1_main`, `PadeLean.proposition_2_1_kappa2_end_to_end` (`paper_draft.tex` Thm 1.1) |
| Brocard $n! + 1 = x^2$ | $O(N^{5/6})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.corollary_1_2_brocard` (`paper_draft.tex` Cor 1.2) |
| General $\deg P \ge 3$ (incl. $x^3 + c = n!$, zero sparsity) | $O_{P,s}(N^{401/500})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.poly_factorial_r_ge_3_bound_401_500`, `PadeLean.quadratic_jet_repulsion_r_ge_3` (`paper_jet_kummer.tex` Thm 1.1(i)) |
| General $\deg P \ge 4$ (incl. $x^r + c = n!$, $r \ge 4$) | $O_{P,s}(N^{4/5})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.poly_factorial_r_ge_4_bound_4_5`, `PadeLean.cubic_jet_repulsion_r_ge_4` (`paper_jet_kummer.tex` Thm 1.1(ii)) |
| Sparse depressed / pure-power $x^d + c = n!$, $d \ge 3$ ($\deg P \ge d$) | $O_{P,s}(N^{3/4})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.sparse_poly_factorial_d_ge_3_bound_3_4`, `PadeLean.k2_jet_repulsion_d_ge_3` (`paper_jet_kummer.tex` Thm 1.2(i)) |
| Sparse depressed / pure-power $x^d + c = n!$, $d \ge 6$ ($\deg P \ge d$) | $O_{P,s}(N^{92/125})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.sparse_poly_factorial_d_ge_6_bound_92_125`, `PadeLean.k1_kummer_repulsion_d_ge_6` (`paper_jet_kummer.tex` Thm 1.2(ii)) |
| Sparse depressed / pure-power $x^d + c = n!$, $d \ge 7$ ($\deg P \ge d$) | $O_{P,s}(N^{2/3})$ | **Lean 4 End-to-End (`Lean 端到端`)** | `PadeLean.sparse_poly_factorial_d_ge_7_bound_2_3`, `PadeLean.sparse_poly_factorial_d_ge_8_bound_2_3`, `PadeLean.k1_kummer_repulsion_d_ge_7` (`paper_jet_kummer.tex` Thm 1.2(iii)) |
| Shift-window wide/narrow lower barriers & $r = 2$ Kummer collapse | $\ge N^{1/2}$ (Sidon), $\ge N^{2/3}$ (Nagata), $r=2$ rank $\le 2^k$ | **Structural / Barrier Lemma (`結構／障礙引理`, Lean 4)** | `PadeLean.wide_narrow_sum_ge_sqrt`, `PadeLean.shift_repulsion_sqrt_lower_barrier`, `PadeLean.nagata_coupled_wide_narrow_ge_two_thirds`, `PadeLean.r2_quadratic_jet_10_monomials_lin_dep` (`RepulsionBarriers.lean`, `paper_jet_kummer.tex` Rem 1.3) |
| Generalized Pell identities, Wilson-QR decoupling, rare $\beta \ge n/2$ prime-$\Pi-1$ exclusion & $s$-cube Max-Cut $> 1/4$ | Algebraic, local & combinatorial obstruction lemmas (no new counting bound) | **Structural / Barrier Lemma (`結構／障礙引理`, Lean 4)** | `PadeLean.brocard_pair_pell_eq`, `PadeLean.brocard_window_prime_wilson_qr_decoupling`, `PadeLean.brocard_beta6_internal_five_point_qr`, `PadeLean.wide_gap_brocard_pair_prime_pim1_impossible`, `PadeLean.hypercube_max_cut_gt_quarter`, `PadeLean.brocard_s_tuple_cut_log_and_prime_minimax` (`PellBetaBarriers.lean`) |
| Brocard $n! + 1 = x^2$ finiteness under weak $abc$ (Overholt 1993) | `Set.Finite {n \| ∃ x, n! + 1 = x^2}` | **Lean 4 Conditional (`Lean 有條件：顯式命題假設 PadeLean.ABC`)** | `PadeLean.overholt_abc_brocard_finite` (`pade-lean/PadeLean/OverholtAbc.lean`) |
| Brocard $n! + 1 = x^2$ finiteness, hypothesis-free | `Set.Finite {n \| ∃ x, n! + 1 = x^2}`; explicit `n ≤ 4 * 2 ^ 2 ^ (2 ^ 9600000 * 3) + 4610` | **Lean 4 via External abc Proof (`Lean 外部 abc`: OpenAI `openai/math@25d68c0`, manuscripts not peer-reviewed)** | `BrocardABC.brocard_finite`, `BrocardABC.brocard_finite_int`, `BrocardABC.brocard_le_explicit` (`abc-bridge/BrocardABC/Unconditional.lean`) |
| Baker (2004) explicit $abc$ threshold on $n! + 1 = x^2$ (and $k = 1..6$) | **`n ≤ 47` (optimal factored Frey primitive triple `(x-1)/2 + 1 = (x+1)/2`, pure-`ℕ` Lean cert `N_0 = 48`)** (cf. `n ≤ 663`, `N_0 = 800` direct unfactored bound) | **Lean 4 Conditional / Algebraic Certificates (`Lean 有條件：顯式 Baker 2004 abc 假設 + 純 ℕ 憑證 N_0 = 48`)** | `Brocard.frey_baker_closure_certs_k1_to_6` (`Brocard.lean`), combined with Epstein–Glickman (2020) $n \le 10^{15}$ verification |
| Frey–Murty ($n \le 34$) & Lang–Waldschmidt ($n \le 19$ / $25$) thresholds | Conditional thresholds on $n! + 1 = x^2$ | **Lean 4 Conditional / Algebraic Certificates (`Lean 有條件：顯式模次數 / 線性形式猜想假設 + 純 ℕ 憑證`)** | `Brocard.frey_murty_mod_degree_closure_cert_35`, `Brocard.waldschmidt_conj14_25_closure_cert_26` (`paper_padic_baker.tex` Thms 1.7, 1.9) |
| Multifactorials & near-power factorials in Paper 1; $p$-adic Haar, Frey modular geometry & gap-2/gap-4 exclusions in Papers 3–4 | Analytic & local density bounds | **Paper Only (`僅紙面`)** (with finite algebraic identities in `Brocard.lean` / `Theorems12To15.lean`) | `paper_draft.tex` Thms 1.3–1.6, `paper_padic_baker.tex` Thms 1.1–1.5 & 1.8, `paper_comp.tex` Thms 1.1–1.4 |
| Exploratory post-$5/6$ notes ($p$-adic binomial divisor $\Delta\theta = 0$, growing-gap Pell barriers, repeated-factor sieve probes) | Negative results & unformalized exploratory probes | **Paper Only (`僅紙面`, Exploratory Notes — Not Manuscripts)** | `NAGATA_CONSTRAINT_ANATOMY.md`, `post56_research/pell_beta_growth/REPORT_pell_beta_growth.md`, `post56_research/` |

## 4. Algebraic, Combinatorial & Numerical Certificates and Exploratory Research Notes

Separate from the end-to-end asymptotic counting theorems in `pade-lean/`, the repository maintains standalone algebraic/numerical verification certificates and candid negative-result technical notes:

- **Standalone Zero-Dependency Algebraic & Threshold Certificates (`Brocard.lean`)**:
  - 131 pure Lean `4.36.0` theorems (zero external dependencies, zero `sorry`, zero custom axioms) verifying finite algebraic identities, $2$-adic and odd-prime Teichmüller–Fermat lifting congruences, weighted-box pigeonhole arithmetic, Richaud–Degert / Pell identities, and pure-`ℕ` Baker (2004) explicit $abc$ threshold inequalities leading with **`n ≤ 47` (optimal factored Frey primitive triple `(x-1)/2 + 1 = (x+1)/2`, pure-`ℕ` Lean cert `N_0 = 48`)** (compared with `n ≤ 663`, `N_0 = 800`, the weaker direct unfactored `ω`-split bound on `1 + n! = x^2`). These certificates verify arithmetic steps and conditional cutoffs; they do not constitute unconditional finiteness proofs.
- **Deterministic Python Standard-Library & C Verification Suites**:
  - `verify_pade_m4.py` — symbolic and exact rational audit for 5-tuple linear Padé ($m = 4$, $O(N^{5/6})$).
  - `verify_jet_kummer.py` & `verify_cubic_jet.py` — parameter, Wronskian, and finite-$N$ tier-decay audits for multivariate and hybrid Kummer Jet-Padé.
  - `verify_r3_n401_500.py` — exact `fractions.Fraction` audit of triple-shift ($k = 3, L = \mu_0 = 2$, 10 Kummer monomials, $\alpha = 53253/96250$) 2-stage weighted-box Jet-Padé and 3-tier finite-$N$ Taylor bounds for $\deg P \ge 3 \implies O(N^{401/500})$.
  - `verify_k2_n34.py` — exact `fractions.Fraction` audit of double-shift ($k = 2, L = \mu_0 = 2$, 6 Kummer monomials, $\alpha = 101/1600$) weighted-box Jet-Padé parameters, formal Wronskian nonvanishing, and 3-tier finite-$N$ Taylor decay for $d \ge 3 \implies O(N^{3/4})$.
  - `verify_d6_n92_125.py` — exact `fractions.Fraction` audit of 3-stage zero-loss ($\alpha = 0$, $w_2 = 3/5 < 1$) Partial-Tier Elimination ($k = 1, L = 5, q = 6$) and 6-tier finite-$N$ Taylor bounds for $d \ge 6 \implies O(N^{92/125})$.
  - `verify_k1_n23.py` — exact `fractions.Fraction` audit of 4-stage Partial-Tier Elimination ($k = 1, L = 6, \alpha = 0$) and 7-tier finite-$N$ Taylor bounds for $d \ge 7 \implies O(N^{2/3})$.
  - `verify_padic_baker.py` — 10-stage pure-stdlib audit of $p$-adic Haar measures, Frey–Baker vs. direct Baker thresholds, AGM periods, and modular-degree bounds.
  - `verify_brocard_partition.py` & `partition_mitm.c` — 80-digit `Decimal` and 128-bit fixed-point Horowitz–Sahni Meet-in-the-Middle verification for coprime prime-power partitions of $n!$.
  - `df_brocard_sieve_v2.c`, `mf_atlas_sieve.c`, `brocard_v2.c` — C modular sieves for double-factorial and multifactorial equations.
- **Exploratory & Negative-Result Technical Notes (Not Manuscripts)**:
  - `BARRIERS.md` (paired with `pade-lean/PadeLean/RepulsionBarriers.lean`): proves that any shift-window $M = \lfloor N^\theta \rfloor$ wide/narrow tuple repulsion method is bounded below by $\Omega(N^{1/2})$ (Erdős–Turán Sidon sets) and $\Omega(N^{2/3})$ under Nagata denominator coupling, and exhibits explicit $r = 2$ Kummer power collapse counterexamples.
  - `NAGATA_CONSTRAINT_ANATOMY.md` (`僅紙面` + exact rational checks): dissects the 4-inequality chain enforcing $\theta \le \frac{1}{m+2} = \frac{1}{6}$ at $r = 2$, proves that Chudnovsky / Rhin–Viola / Hata $p$-adic binomial cancellation extracts $\Phi_1(\mathcal{M})^u = (\mathcal{M}!/\operatorname{lcm}(1,\dots,\mathcal{M}))^u$ ($\approx \theta\mathcal{M}\log N$) while leaving $(1-\theta)\mathcal{M}\log N$ completely uncancellable at prime $n_0$ (**$\Delta\theta = 0$**, constant $A_0 : 600 \to 500$ only), and shows that pole pre-absorption, Bombieri–Vaaler codimension amplification, cross-point divided differences, and Riemann–Hurwitz reparametrization all close back to $\theta \le 1/6$ (any well-roundedness speculation in the note is explicitly marked unverified).
  - `post56_research/pell_beta_growth/REPORT_pell_beta_growth.md` (paired with `pade-lean/PadeLean/PellBetaBarriers.lean` structural/barrier lemmas): documents three fundamental obstructions preventing growing-gap ($\beta \le N^\theta$) generalized Pell / $S$-unit methods from improving $O(N^{5/6})$ on Brocard—fundamental unit overflow ($\log\varepsilon_\Pi > 2\log y$ for $\beta \ge 5$, collapsing unit action to $k = 0$), decoupling of $(n - \beta, n]$ Wilson prime conditions from $x$, and the hypercube Max-Cut $> 1/4$ floor on multi-solution clusters (paper-only logarithmic-form constant estimates in the report are unreviewed exploratory notes and excluded from manuscripts).
  - `BROCARD_PARTITION_STUDY.md` (paired with `verify_brocard_partition.py` and `partition_mitm.c`): formulates $(x - 1)(x + 1) = n!$ as a $\pi(n)$-dimensional coprime prime-power partition problem and reports a candid **`"無進展"` (no progress)** conclusion on unconditional algebraic dimension reduction of $\pi(n)$.

## 5. Attribution of Prior Work

External results used or referenced in this repository are due to their respective authors:

- **$n \le 10^{15}$ computational verification of $n! + 1 = x^2$**: **Epstein–Glickman (2020)** (confirming only Brown's solutions $n \in \{4, 5, 7\}$ up to $10^{15}$).
- **$O(N^{33/34})$ unconditional polynomial-factorial upper bound**: **Bui–Pratt–Zaharescu (2023)**.
- **Conditional $abc \implies$ finiteness of $n! + 1 = x^2$**: **Overholt (1993)** (generalized to arbitrary $P(x) = n!$ under $abc$ by **Luca (2002)**).
- **Explicit $abc$ conjecture formulation**: **Baker (2004)**.
- **Lean proofs of the $abc$ conjecture and of an effective $abc$ inequality** used by `abc-bridge/`: **OpenAI (2026)**, *The abc conjecture* (preprint, 11 December 2026, not peer-reviewed; covers both the classical and the effective statements), Lean code in `openai/math` (Apache 2.0).
- **$n < 10^5$ computational verification of $n!! + 1 = m^2$**: **Terzić (2026)**.
- **Classical modular-parabola Sidon lower-barrier construction**: **Erdős–Turán (1941)**.

## 6. Manuscripts & Reproducible Verification

### Manuscripts (Not Peer-Reviewed)

- `paper_draft.tex` / `paper_draft.pdf` (22 pp.) — *Improved Power Savings for Polynomial-Factorial Equations and Multifactorials* (frozen pending external feedback).
- `paper_jet_kummer.tex` / `paper_jet_kummer.pdf` (20 pp.) — *Multivariate Jet-Padé and Kummer Power Approximants for Polynomial-Factorial Equations* (**100% Lean 4 End-to-End backed**: $\deg P \ge 3 \implies O_{P,s}(N^{401/500})$, $\deg P \ge 4 \implies O_{P,s}(N^{4/5})$, sparse $d \ge 3 \implies O_{P,s}(N^{3/4})$, sparse $d \ge 6 \implies O_{P,s}(N^{92/125})$, sparse $d \ge 7 \implies O_{P,s}(N^{2/3})$).
- `paper_padic_baker.tex` / `paper_padic_baker.pdf` (26 pp.) — *Unified $p$-adic Haar Obstruction Theory, Minimal Semistable Frey Modular Geometry, Three-Framework Finiteness Closures, and Unconditional Gap-$2$/Gap-$4$ Exclusions for Brocard Equations*.
- `paper_comp.tex` / `paper_comp.pdf` (9 pp.) — *Brocard's Problem for Double and Multifactorials: Verification to $10^{11}$, Exact $2$-adic Obstructions, Effective-$abc$ Closure, and Formalization in Lean 4*.

### End-to-End Verification Commands

Run the full Python, C, `Brocard.lean`, `pade-lean`, and LaTeX verification script:

```bash
chmod +x verify_all.sh
./verify_all.sh
```

Build and axiom-audit the Mathlib-backed `pade-lean/` formalization:

```bash
cd pade-lean
lake exe cache get   # optional: fetch precompiled Mathlib v4.36.0 .oleans
lake build
```

Build and axiom-audit the `abc-bridge/` composition with OpenAI's Lean $abc$ proof (Lean `v4.34.1`):

```bash
cd abc-bridge
./scripts/fetch-oai.sh
lake exe cache get
lake build
lake env lean BrocardABC/Axioms.lean
```
