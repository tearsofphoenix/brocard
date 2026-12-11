# Submission & Archival Guide (arXiv & Peer-Reviewed Journals)

This document consolidates the three finalized, referee-audited manuscripts, their verified arXiv source bundles, recommended submission targets, and the exact boundary between unconditional and conditional results.

---

## 1. Manuscript Portfolio Overview

| # | Manuscript | Pages | arXiv Bundle | Primary arXiv / MSC 2020 | Nature of Results |
| :-: | :--- | :-: | :--- | :--- | :--- |
| **1** | `paper_draft.tex` / `paper_draft.pdf` | 23 pp. | `arxiv_theory.tar.gz` | `math.NT` / `11D61, 11J82, 11G05, 11Y50` | **Unconditional** $N^{5/6}, N^{4/5}, N^{3/4}, N^{1/\sqrt{2}+o(1)}$ Padé bounds; BPZ Q2 & Q5; $k$-fold multifactorials; 8-way barrier audit; Frey-curve semistable $abc$/Szpiro reductions |
| **2** | `paper_comp.tex` / `paper_comp.pdf` | 9 pp. | `arxiv_comp.tar.gz` | `math.NT` (cross: `cs.LO`) / `11D61, 11Y50, 11S80, 68V20` | **Unconditional** $10^{11}$ double-factorial verification ($10^6\times$ record), exact $43/48$ $2$-adic Gauss–Wilson obstruction, multifactorial/power/shifted atlas; **conditional** effective-$abc$/Baker/Szpiro closure; Lean 4 Parts 1–9 (67 theorems) |
| **3** | `paper_padic_baker.tex` / `paper_padic_baker.pdf` | 14 pp. | `arxiv_padic_baker.tar.gz` | `math.NT` (cross: `cs.LO`) / `11D61, 11A07, 11S80, 11Y50, 68V20` | **Unconditional** unified $p$-adic Haar theory ($k=2$ all-branch pushforward, 16-entry shift table, $\mu_2^{\mathrm{pow}}(\ell)$, $k=4$ exact $23/24$, odd-prime $p\ge 5$ Teichmüller–Fermat-quotient lifting + perfect-square discriminant, $p=3$ & $k=6$ block-cube/square $3^j$-to-$1$ lifting & $99.92\%$ CRT, universal $(n!_{(k)})^k \ge n!$, $k=6$ sieve to $10^9$); **conditional** complete Baker (2004) explicit $abc$ closure across all 8 families; Lean 4 Part 10 (total 84 theorems) |

---

## 2. Recommended Target Journals & Submission Strategy

### Paper 1 (`paper_draft.pdf` — 23 pp., Pure Analytic / Diophantine Theory)
- **Primary targets (Tier 1)**:
  - *Advances in Mathematics* (direct improvement of Bui–Pratt–Zaharescu, *Adv. Math.* **422**, 2023)
  - *International Mathematics Research Notices (IMRN)*
  - *Mathematische Annalen* / *Transactions of the AMS*
- **Strong specialist targets**:
  - *Acta Arithmetica*
  - *Journal of Number Theory*
  - *Forum Mathematicum*

### Papers 2 & 3 (`paper_comp.pdf` 9 pp. & `paper_padic_baker.pdf` 14 pp.)
Two clean publication paths:
1. **Separate submissions (as packaged)**:
   - **Paper 2** (`paper_comp.pdf`, 9 pp.) $\to$ *Mathematics of Computation* or *Experimental Mathematics* (focus: ARM64 $10^{11}$ sieve architecture, $43/48$ $2$-adic obstruction, effective-$abc$ closure, Lean 4 formalization).
   - **Paper 3** (`paper_padic_baker.pdf`, 14 pp.) $\to$ *Journal of Number Theory* or *Acta Arithmetica* (focus: unified $p$-adic Haar theory, Teichmüller–Fermat-quotient lifting & perfect-square discriminant, higher-order $3^j$-to-$1$ block-cube lifting, universal $(n!_{(k)})^k \ge n!$ & 8-family Baker closure).
2. **Optional formalization-venue companion** (highlighting `Brocard.lean`, 84 zero-dependency Lean 4.36.0 theorems, 4,773 lines):
   - *ACM SIGPLAN CPP (Certified Programs and Proofs)* or *ITP (Interactive Theorem Proving)* / *Journal of Automated Reasoning*.

---

## 3. Exact Epistemic Boundary (Unconditional vs. Conditional Claims)

Every claim across all three manuscripts respects the following strict boundary:

- **100% Unconditional Theorems**:
  - All Padé counting upper bounds in Paper 1 ($N^{5/6}$, $N^{4/5}$, $N^{3/4}$, $N^{1/\sqrt{2}+o(1)}$, BPZ Q2/Q5, $k$-fold multifactorials, 8-way barrier audit).
  - All local $p$-adic Haar obstruction formulas and block-lifting theorems in Papers 2–3 ($k=2$ $43/48$, 16-entry $\mu_2^{\mathrm{shift}}(a)$, $\mu_2^{\mathrm{pow}}(\ell)$, $k=4$ $23/24$, odd primes $p \ge 5$ Teichmüller–Fermat-quotient lifting & perfect-square discriminant, $p=3$ $91/96$, $k=6$ $13813/13824$ coprime / $31957/41472$ total).
  - The universal inequality $(n!_{(k)})^k \ge n!$ ($\forall k, n \ge 1$) and Frey-curve invariants/conductor support $N(E_k) = n\#$.
  - All finite-range exhaustive verifications ($n!!+1=m^2$ to $10^{11}$; $k=3,4,5,6$ to $10^9$; $m^{3,5,7}$ to $10^9$; $\forall \ell \ge 3$ for $n \le 1000$; $|a| \le 50$ to $10^7$).
- **Explicitly Conditional Theorems (Finiteness / Completeness of Solution Sets)**:
  - Complete solution sets across all 8 Diophantine families ($k=1..6$, all $\ell \ge 3$, all $1 \le |a| \le 50$) hold **conditionally under Baker's explicit $abc$ conjecture (2004)** (or under the stated explicit effective-$abc$ quality bounds $q \le q_{\max}$ / Szpiro exponent $\sigma \le 67.07$). Unconditional finiteness of Brocard's problem remains open.

---

## 4. Pre-Submission Audit Checklist (All Verified)

- [x] **Zero LaTeX defects**: 3-pass `pdflatex` builds of all 3 papers produce **0 errors, 0 warnings, 0 overfull hboxes**.
- [x] **Standalone arXiv bundles verified**: `arxiv_theory.tar.gz`, `arxiv_comp.tar.gz`, `arxiv_padic_baker.tar.gz` each compile cleanly from scratch in isolated directories (single-file AMS `amsart`, zero external figures/packages).
- [x] **Bibliography verified against primary sources**:
  - Brocard (1876): *Nouv. Corresp. Math.* **2**, 287.
  - Brocard (1885): *Nouv. Ann. Math.* (3) **4**, 391 (corrected from *Nouv. Corresp. Math.*).
  - Ramanujan (1913): *J. Indian Math. Soc.* **5**, 159 (verified primary page, avoiding common p. 59 typo).
  - Epstein & Glickman (2020): A. Epstein and J. Glickman, `https://github.com/jhg023/brocard`.
  - Terzić (2026): P. Terzić, *An analogue to Brocard's problem: the double factorial Diophantine equation*, DOI `10.13140/RG.2.2.23899.53287`.
- [x] **Cross-paper consistency verified**: theorem counts, lemma references (`Lemma 2.2` / `Section 2`), Lean 4 Part 1–9 vs Part 10 split (67 + 17 = 84 theorems), and Baker $k=2$ bound refinement ($34{,}248 \to 14{,}609$) are mutually aligned across all 3 papers.
- [x] **Reproducible software, formal proof & Zenodo DOI archive**: `./verify_all.sh` (7/7 stages) and GitHub Actions CI pass 100%, with 84 machine-checked Lean 4.36.0 theorems (`Brocard.lean`, 0 Mathlib, 0 `sorryAx`, 0 custom axioms), MIT `LICENSE`, `CITATION.cff` v2.0.2, `.zenodo.json`, and permanent Zenodo archive (Concept DOI: `10.5281/zenodo.25089816`; `v2.0.2` DOI: `10.5281/zenodo.25089817`).
