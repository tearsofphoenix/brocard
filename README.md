# Brocard's Problem & Polynomial-Factorial Diophantine Equations

[![End-to-End Verification](https://github.com/tearsofphoenix/brocard/actions/workflows/verify.yml/badge.svg)](https://github.com/tearsofphoenix/brocard/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25089816.svg)](https://doi.org/10.5281/zenodo.25089816)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Four AMS-LaTeX research manuscripts (not yet peer-reviewed; **83 pages total**, 0 warnings, 0 overfull hboxes), exact Python standard-library verification suites, dual-track zero-`sorry` **Lean 4.36.0** formalization (**460 machine-verified public theorems**: **131** in standalone zero-dependency `Brocard.lean` + **329** across 15 modules in Mathlib-backed `pade-lean/`), and high-performance ARM64 modular sieves for polynomial-factorial equations $s \cdot n! = P(x)$, $k$-fold multifactorials $s \cdot n!_{(k)} = P(x)$, and generalized Brocard–Ramanujan equations ($n! + 1 = m^2$, $n!_{(k)} + 1 = m^2$, $n!! + 1 = m^\ell$, and $n!! + a = m^2$).

## Summary of Main Results

| Problem / Regime | Prior Best | This Work | Reference |
| :--- | :--- | :--- | :--- |
| General $s \cdot n! = P(x)$ ($r \ge 2, d=2$) | $N^{33/34}$ (BPZ 2023) | **$O_{P,s}(N^{5/6})$ (log-free, pure differential-algebraic)** | `paper_draft.tex` Thm 1.1 (`pade-lean` Mod 13) |
| **General $r \ge 3$ ($d=2$, zero sparsity)** | $N^{5/6}$ | **$O_{P,s}(N^{401/500})$ ($\ll N^{3/\sqrt{14}+\varepsilon} \approx N^{0.8018}$)** | `paper_jet_kummer.tex` Thm 1.1(i) (`pade-lean` Mod 14–15) |
| **General $r \ge 4$ ($d=2$, zero sparsity)** | $N^{5/6}$ | **Exact log-free $O_{P,s}(N^{4/5}) = O_{P,s}(N^{0.8000})$** | `paper_jet_kummer.tex` Thm 1.1(ii) (`pade-lean` Mod 14–15) |
| **Non-sparse $d=2$ repeated-factor & non-monic Type $(2,1,1)$** | Open (BH 2006) / $N^{4/5}$ | **$c L_1^3 L_2 \to O(N^{663/1000})$, $r=5 \to O(N^{153/200})$, $r=6 \to O(N^{651/1000})$; $\mathcal{C}_{\mathbb{Z}_p}(Q_2)>0 \implies O_{P,s}(1)$** | `paper_jet_kummer.tex` Thm 1.5 & Prop 7.1(d) |
| **Sparse depressed ($d \ge 3, \forall r \ge 3$)** | $N^{4/5}$ | **Exact log-free $O_{P,s}(N^{3/4}) = O_{P,s}(N^{0.7500})$** | `paper_jet_kummer.tex` Thm 1.2(i) (`pade-lean` Mod 14–15) |
| **Sparse depressed ($d=5, 6, 7, \ge 8$)** | $N^{3/4}$ ($d \le 16$) | **$d=5, r \ge 17: O(N^{749/1000})$, $d=6: O(N^{92/125})$, $d=7: O(N^{17/25})$ ($N^{2/3}$ at $r \ge 10$), $\forall d \ge 8: O(N^{2/3})$** | `paper_jet_kummer.tex` Thm 1.2(ii)–(v) (`pade-lean` Mod 14–15) |
| **Near-power factorials ($\forall r \ge 2, \delta \to 0^+$)** | $N^{1-(\sqrt{2}-1)\delta}$ | **$N^{1-(1-o(1))\delta}$ (multilinear squarefree Jet-Padé)** | `paper_jet_kummer.tex` Thm 1.3 |
| **Universal $N^{4/5}$ ceiling, 2D $(z,\widetilde{W})$ & $X_0(24)$ $4$-torsion** | none | **$\sup \theta_{\mathrm{Mink}}(2,L)=1-\sqrt{2/3}<1/5$; 2D Siegel $G$-function & Lauricella duality; $X_0(24)$ $4$-torsion vs $\Theta(D^2)$ height** | `paper_jet_kummer.tex` Thm 1.4(d)–(f) & Rem 7.2 |
| **Semistable Frey curve $E_n$ ($N(E_n)=n\#$) & closures** | $n \le 663$ (direct Baker) | **$\deg\phi_{n,\mathrm{opt}} \gg \frac{(n\#)\sqrt{n!}}{\vartheta(n)\log(64n!)}$; closes at $n \le 47$ (Frey–Baker), $n \le 34$ (Frey–Murty), $n \le 19$ (Lang–Waldschmidt)** | `paper_padic_baker.tex` Thms 1.7, 1.9 (`Brocard.lean` Parts 11–12) |
| **Unconditional gap-2 & gap-4 Brocard exclusions** | none | **Rules out all $(p-1,p+1)$, proves $(5,7)$ unique $(2p-1,2p+1)$ pair, log-free $O(N^{3/4})$ pairs** | `paper_padic_baker.tex` Thm 1.8 (`Brocard.lean` Parts 11–12) |
| **$n!! + 1 = m^2$ & Unified $p$-adic Haar / Baker Atlas** | $n < 10^5$ | **$10^{11}$ verification ($10^6\times$ record), exact $2$-adic & odd-prime Teichmüller–Fermat lifting, $k=1..6$ closure** | `paper_comp.tex` Thms 1.1–1.4, `paper_padic_baker.tex` Thms 1.1–1.6 |

## Formalization scope (what Lean actually proves)

| Result | Lean status |
|---|---|
| **Theorem 1.1** (`N^{5/6}`, every `P`, `deg P ≥ 2`) and **Corollary 1.2** (Brocard) | **Proved end-to-end, unconditionally**: `PadeLean.theorem_1_1_main`, `PadeLean.corollary_1_2_brocard`. `#print axioms` reports only `propext`, `Classical.choice`, `Quot.sound`. CI checks this on every push. |
| Theorems 1.3–1.6 of `paper_draft.tex` (gap, near-power, uniform, multifactorial) | **Ingredients only** (`Theorems12To15.lean`). No end-to-end counting theorem; the bounds themselves are paper proofs. |
| `paper_jet_kummer.tex` bounds (`N^{401/500}`, `N^{4/5}`, `N^{3/4}`, `N^{2/3}`, …) | **Conditional in Lean.** `JetEndToEnd.lean` proves the reduction *from* a repulsion bound (hypotheses `hrep_*`) to the counting bound. The repulsion bounds themselves are paper proofs, not formalized. A clean `#print axioms` does not make these results unconditional. |
| abc / Szpiro / Baker "closures" (`Brocard.lean`, `paper_padic_baker.tex`, `paper_comp.tex`) | **Conditional**: the conjectural inequality is taken as a hypothesis. |

None of the manuscripts has been refereed. "Audited" in this repository means machine or AI checks, not peer review.

## One-Click End-to-End Verification

Run the complete 8-stage verification pipeline (pure Python standard-library audits `verify_pade_m4.py`, `verify_jet_kummer.py` [5/5 stages incl. 5(d)], & `verify_padic_baker.py` [10/10 stages] + pure Lean 4.36.0 build & `#print axioms` across all 131 theorems in `Brocard.lean` + `df_brocard_sieve_v2` & `mf_atlas_sieve` self-tests + 3-pass `pdflatex` zero-warning builds of all 4 papers):

```bash
chmod +x verify_all.sh
./verify_all.sh
```

To build the companion 15-module Mathlib `v4.36.0` package `pade-lean/` (**329 public theorems**, 0 `sorry`):

```bash
cd pade-lean && lake build
```

## Four-Paper Manuscript Matrix & Dual-Track Lean 4 Formalization

- `paper_draft.tex` / `paper_draft.pdf` (**21 pp.**) — *Improved Power Savings for Polynomial-Factorial Equations and Multifactorials* (pure formal power-series differential-algebraic proof of Theorem 1.1 $O_{P,s}(N^{5/6})$ and Theorems 1.2–1.5, 0 warnings, 0 overfull hboxes).
- `paper_jet_kummer.tex` / `paper_jet_kummer.pdf` (**27 pp.**) — *Multivariate Jet-Padé and Kummer Power Approximants for Polynomial-Factorial Equations* ($O_{P,s}(N^{401/500})$ for $r \ge 3$, exact log-free $O_{P,s}(N^{4/5})$ for $r \ge 4$, Theorem 1.5 Féjer–Vaaler dual large-sieve $O_{P,s}(N^{663/1000})$ on $s\cdot n! = c L_1(x)^3 L_2(x)$, Proposition 7.1(d) Integral $\mathbb{Z}_p$-Pollack–Shapiro $O_{P,s}(1)$ criterion & 11-type quartic classification, Remark 7.2 bivariate $(z, \widetilde{W})$ Siegel $G$-function / Lauricella $F_D^{(m)}$ / Rédei–Rademacher dualities, hybrid double/single-shift Kummer Jet-Padé $d \ge 3 \to N^{3/4}$, $d = 5, r \ge 17 \to N^{749/1000}$, $d = 6 \to N^{92/125}$, $d = 7 \to N^{17/25}$ / $N^{2/3}$ ($r \ge 10$), $d \ge 8 \to N^{2/3}$, universal $N^{4/5}$ ceiling, and $X_0(24)$ $4$-torsion vs. Néron–Tate height dichotomy).
- `paper_padic_baker.tex` / `paper_padic_baker.pdf` (**26 pp.**) — *Unified $p$-adic Haar Obstruction Theory and Complete Baker Explicit $abc$ Closure for Multifactorial, Higher-Power, and Shifted Brocard Equations* (minimal semistable Frey curve $E_n$, unit-discriminant AGM periods & $\frac{1}{4}\log(n!)$ Faltings height, $4/6/8$ $2$-power isogeny graph, super-exponential modular-degree lower bound, Frey–Murty $n \le 34$ / Frey–Baker $n \le 47$ / Lang–Waldschmidt $n \le 19$ closures, and unconditional gap-2 / gap-4 large-prime-divisor exclusions).
- `paper_comp.tex` / `paper_comp.pdf` (**9 pp.**) — *Brocard's Problem for Double and Multifactorials: Verification to $10^{11}$, Exact $2$-adic Obstructions, Effective-$abc$ Closure, and Formalization in Lean 4*.
- `Brocard.lean` (**131 public theorems**, 8,334 lines, **zero external dependencies**, 0 `sorry`, 0 custom axioms) — Parts 1–12 covering $2$-adic & odd-prime lifting, weighted-box Siegel core, primitive Frey-triple Baker certificates ($k=1..6$), Richaud–Degert fundamental units, modular Pell linearized powers, $X_0(24)$ $4$-torsion Pell identity, Frey–Murty / Waldschmidt closure certificates, below-$4/5$ hybrid Kummer & Féjer–Vaaler certificates, non-monic $\mathbb{Z}_p$-root obstruction, completed-square quartic subalgebra, and $[p/q]$-Padé effective gap conservation.
- `pade-lean/` (**15 modules, 329 public theorems**, Lean & Mathlib `v4.36.0`, 0 `sorry`, 0 custom axioms) — unconditional end-to-end formalization of **Theorem 1.1 and Corollary 1.2** (`Theorem11Main.lean`). Ingredients of Theorems 1.2–1.5 (`Theorems12To15.lean`). For `paper_jet_kummer.tex`, a formalization of the reduction from the (unformalized) repulsion bounds to the counting bounds (`JetKummerBreakthrough.lean`, `JetEndToEnd.lean`). See *Formalization scope* below.
- `ARXIV_METADATA.md` & `SUBMISSION_GUIDE.md` — Ready-to-paste arXiv submission metadata, MSC 2020 classes, archive filenames, and SHA-256 checksums for all 4 standalone `.tar.gz` bundles.
- `post56_research/` — Reproducible frontier research suites (`frontier1_stewart_yu/`, `frontier2_frey_modular/`, `below_4_5/`, `track1_fuchsian/`, `track2_mobius_pade/`, `track3_frey_padic/`).
