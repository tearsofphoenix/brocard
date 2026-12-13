# Submission & Archival Guide (arXiv & Peer-Reviewed Journals)

This document consolidates the four manuscripts (not yet peer-reviewed) (**83 pages total**), their verified arXiv source bundles, recommended submission targets, dual-track **460-theorem** zero-`sorry` Lean 4.36.0 formalization, and the exact boundary between unconditional and conditional results. For ready-to-paste arXiv web-form metadata (Title, Authors, MathJax Abstract, Categories, MSC 2020 Classes, Comments, and SHA-256 digests), see [`ARXIV_METADATA.md`](ARXIV_METADATA.md).

## 1. Four-Manuscript Portfolio Overview

| # | Manuscript | Pages | arXiv Bundle | Primary arXiv / MSC 2020 | Nature of Results |
| :-: | :--- | :-: | :--- | :--- | :--- |
| **1** | `paper_draft.tex` / `paper_draft.pdf` | 21 pp. | `arxiv_theory.tar.gz` | `math.NT` / `11D61, 11J82` | **100% Unconditional** pure formal power-series differential-algebraic $O_{P,s}(N^{5/6})$ ($d=2$), $N^{4/5}$ ($d=3$), $N^{3/4}$ ($d \ge 4$); BPZ Q2 & Q5; $k$-fold multifactorials; end-to-end Lean 4 formalization of **Thm 1.1 / Cor 1.2 only** (Thms 1.3–1.6: ingredients only) |
| **2** | `paper_jet_kummer.tex` / `paper_jet_kummer.pdf` | 27 pp. | `arxiv_jet_kummer.tar.gz` | `math.NT` / `11D61, 11J82, 11G30, 11N36, 34M35` | Claimed unconditional on paper; **in Lean, conditional on the repulsion hypotheses `hrep_*`**; post-$5/6$ Multivariate Jet-Padé, Kummer Power, & Féjer–Vaaler Dual Large-Sieve breakthroughs: $O_{P,s}(N^{401/500})$ ($r \ge 3$), exact log-free $O_{P,s}(N^{4/5})$ ($r \ge 4$, zero sparsity), non-sparse repeated-factor $d=2$ bounds ($c L_1^3 L_2 \to O(N^{663/1000})$), Integral $\mathbb{Z}_p$-Pollack–Shapiro $O_{P,s}(1)$ criterion ($\mathcal{C}_{\mathbb{Z}_p}(Q_2)>0$ resolving non-monic $\mathcal{C}_{\mathbb{Q}_p} \le 0$ Type $(2,1,1)$ families, 11-type quartic classification), 2D $(z, \widetilde{W})$ Siegel $G$-function & Lauricella $F_D^{(m)}$ duality, hybrid $k \in \{1,2\}$ bounds ($d \ge 3 \to N^{3/4}$, $d=5, r \ge 17 \to N^{749/1000}$, $d=6 \to N^{92/125}$, $d=7 \to N^{17/25}$ / $N^{2/3}$ at $r \ge 10$, $\forall d \ge 8 \to N^{2/3}$), near-power $(1-o(1))\delta$, universal $N^{4/5}$ ceiling, and $X_0(24)$ $4$-torsion vs. Néron–Tate dichotomy (`pade-lean` Modules 14–15) |
| **3** | `paper_padic_baker.tex` / `paper_padic_baker.pdf` | 26 pp. | `arxiv_padic_baker.tar.gz` | `math.NT` (cross: `cs.LO`) / `11D61, 11A07, 11G05, 11F11, 11J86, 11S80, 11Y50, 68V20` | **Unconditional** unified $p$-adic Haar theory, minimal semistable Frey curve $E_n$ ($N(E_n)=n\#$, unit-discriminant AGM periods, $\frac{1}{4}\log(n!)$ Faltings height, $4/6/8$ $2$-power $\mathbb{Q}$-isogeny graph, super-exponential modular-degree lower bound), Yu+Matveev $P^+(x^2-1)$ bound, and Richaud–Degert / large-prime-divisor gap-2 & gap-4 exclusions ($O(N^{3/4})$); **conditional** Frey–Baker ($n \le 47$, $k=1..6$), Frey–Murty ($n \le 34$), Watkins ($n \le 49$), & Lang–Waldschmidt ($n \le 19$) closures (`Brocard.lean` Parts 10–12, 131 theorems) |
| **4** | `paper_comp.tex` / `paper_comp.pdf` | 9 pp. | `arxiv_comp.tar.gz` | `math.NT` (cross: `cs.LO`) / `11D61, 11Y50, 11A07, 68V20` | **Unconditional** $10^{11}$ double-factorial verification ($10^6\times$ record), exact $43/48$ $2$-adic Gauss–Wilson obstruction, multifactorial/power/shifted $10^9$ atlas; **conditional** effective-$abc$/Baker/Szpiro closure |

## 2. Recommended Target Journals & Submission Strategy

- **Paper 1 (`paper_draft.pdf`, 21 pp.)**: *Advances in Mathematics*, *IMRN*, or *Transactions of the AMS*.
- **Paper 2 (`paper_jet_kummer.pdf`, 27 pp.)**: *Advances in Mathematics*, *Mathematische Annalen*, *Compositio Mathematica*, or *Forum of Mathematics, Sigma*.
- **Paper 3 (`paper_padic_baker.pdf`, 26 pp.)**: *Journal of Number Theory*, *Acta Arithmetica*, or *Research in Number Theory*.
- **Paper 4 (`paper_comp.pdf`, 9 pp.)**: *Mathematics of Computation* or *Experimental Mathematics*.
- **Formalization Companion (`pade-lean/` 329 theorems + `Brocard.lean` 131 theorems = 460 zero-`sorry` theorems)**: *ACM SIGPLAN CPP*, *ITP*, or *Journal of Automated Reasoning*.

## 3. Pre-Submission Audit Checklist (All Verified)

- [x] **Zero LaTeX defects across all 4 manuscripts**: 3-pass `pdflatex` builds produce **0 errors, 0 warnings, 0 overfull hboxes** (`21 + 27 + 26 + 9 = 83` pages).
- [x] **Standalone arXiv bundles verified**: `arxiv_theory.tar.gz`, `arxiv_jet_kummer.tar.gz`, `arxiv_padic_baker.tar.gz`, `arxiv_comp.tar.gz` (see `ARXIV_METADATA.md` for SHA-256 digests and ready-to-paste fields).
- [x] **100% Python stdlib verification suites**: `verify_pade_m4.py`, `verify_jet_kummer.py` (5/5 stages incl. 5(d)), `verify_padic_baker.py` (10/10 stages), and `post56_research/below_4_5/verify_below_4_5_stdlib.py` all pass with exit code `0` on stock Python 3 without external packages.
- [x] **Dual-track Lean 4.36.0 zero-`sorry` formalization**: `131` public theorems in zero-dependency `Brocard.lean` + `329` public theorems across `15` modules in `pade-lean/` (`460` total, `0 sorryAx`, `0` custom axioms). End-to-end unconditional: Thm 1.1 / Cor 1.2 only; see the scope table in `README.md`.
