# Brocard's Problem & Polynomial-Factorial Diophantine Equations

[![End-to-End Verification](https://github.com/tearsofphoenix/brocard/actions/workflows/verify.yml/badge.svg)](https://github.com/tearsofphoenix/brocard/actions/workflows/verify.yml)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Research manuscripts, exact symbolic verification suite, zero-dependency Lean 4 formalization (**67 theorems, 0 `sorry`** — including the complete arbitrary-$r$ proof of the $43/48$ $2$-adic Gauss–Wilson obstruction), and high-performance ARM64 modular sieves for polynomial-factorial equations $s \cdot n! = P(x)$, $k$-fold multifactorials $s \cdot n!_{(k)} = P(x)$, and Brocard's problem ($n! + 1 = x^2$, $n!! + 1 = m^2$, $n!_{(k)} + 1 = m^2$, $n!! + 1 = m^r$, and $n!! + a = m^2$).

## Summary of Main Results

| Problem / Regime | Prior Best | This Work | Reference |
| :--- | :--- | :--- | :--- |
| General $s \cdot n! = P(x)$ ($d=2$) | $N^{33/34}$ (BPZ 2023) | **$N^{5/6}$ (log-free)** | `paper_draft.tex` Thm 1.1 ($m=4, \mathcal{O}=3D$) |
| Sparse depressed ($d=3$) | $N^{33/34}$ | **$N^{4/5}$ (log-free)** | `paper_draft.tex` Thm 1.2(i) ($m=3$) |
| Sparse depressed ($4 \le d \le 16$) | $N^{33/34}$ | **$N^{3/4}$ (log-free)** | `paper_draft.tex` Thm 1.2(ii) ($m=2$) |
| Ultra-high gap ($d \ge 17$) | $N^{33/34}$ | **$N^{1-\theta}$ ($\to N^{1/\sqrt{2}} \approx N^{0.7071}$)** | `paper_draft.tex` Thm 1.2(iii) ($m=1, \theta > 1/4$) |
| Near-power (BPZ Q5, $\delta \in (0,1]$) | none explicit | **$N^{1 - 1/(m(\delta)+2)}$ (linear in $\delta$)** | `paper_draft.tex` Thm 1.3 |
| Coefficient uniformity (BPZ Q2) | ineffective in $H(P)$ | **$C_r\big(N^{5/6} + \frac{\log(2\|s\|H)}{\log\log(3\|s\|H)}\big)$** | `paper_draft.tex` Thm 1.4 |
| $k$-Fold multifactorials $n!_{(k)}$ | none | **Same ($N^{5/6}, N^{4/5}, N^{3/4}, \dots$)** | `paper_draft.tex` Thm 1.5 (mod $kr$) |
| **$n!! + 1 = m^2$ exhaustive search** | $n < 10^5$ (Terzić 2026) | **$1 \le n \le 10^{11}$ ($10^6\times$ record)** | `paper_comp.tex` Thm 1.1 (`df_brocard_1e11.log`) |
| **Exact $2$-adic obstruction ($n!!+1=m^2$)** | none | **$g(r) = 2^{r-5} + \frac{2^{r-4}+9+(-1)^{r+1}}{3}$, $43/48 = 89.58\%$** | `paper_comp.tex` Thm 1.2 & `Brocard.lean` Part 9 |
| **Effective-$abc$ & Baker closure ($n!!+1=m^2$)** | open past $q=1.4487$ | **Closes all $q \le 1.7176$ & Baker (2004) ($n \le 34{,}248$)** | `paper_comp.tex` Thm 1.3 (`Brocard.lean`) |
| **Multifactorial / Power / Shifted Atlas** | none | **$k=3,4,5$ ($10^9$), $m^{3,5,7}$ ($10^9$), $\|a\|\le 50$ ($10^7$)** | `paper_comp.tex` Thm 1.4 (`mf_atlas_results.log`) |
| Brocard Frey curve & $abc$/Szpiro closure | $q_{\mathrm{Overholt}} \to 2$ | **$N(E_k) = n\#$, $s < 16.7689$, Szpiro $\sigma \le 67.07$** | `paper_draft.tex` Thm 1.6, `paper_comp.tex` Thm 1.3 |
| Structural barrier audit for $N^{5/6}$ | open | **8-way quantitative barrier proof** | `paper_draft.tex` Sec 8 |

## One-Click End-to-End Verification

Run the complete 6-stage verification pipeline (exact rational Python audits + pure Lean 4.36.0 build & `#print axioms` across all 67 theorems + `df_brocard_sieve_v2` & `mf_atlas_sieve` self-tests + 3-pass `pdflatex` zero-warning builds of both papers):

```bash
chmod +x verify_all.sh
./verify_all.sh
```

The identical pipeline is configured in `.github/workflows/verify.yml` for GitHub Actions CI.

## Repository Contents

- `paper_draft.tex` / `paper_draft.pdf` — Theory manuscript (*Improved Power Savings for Polynomial-Factorial Equations, Multifactorials, and Explicit Semistable $abc$-Reductions for Brocard's Problem*, AMS `amsart`, MSC 2020 `11D61, 11J82, 11G05, 11Y50`, 0 warnings, 0 overfull hboxes).
- `paper_comp.tex` / `paper_comp.pdf` — Companion computational & formalization manuscript (*Brocard's Problem for Double and Multifactorials: Verification to $10^{11}$, Exact $2$-adic Obstructions, Effective-$abc$ Closure, and Formalization in Lean 4*, AMS `amsart`, 0 warnings, 0 overfull hboxes).
- `Brocard.lean`, `lakefile.toml`, `lean-toolchain` — Pure **Lean 4.36.0** formalization (**67 machine-verified theorems**, zero external dependencies / zero Mathlib cache required, 0 `sorry`, 0 custom axioms), including Part 9's complete arbitrary-$r$ proof of Theorem 1.2 (`wilsonOdd_half_period_congr`, `df_odd_periodic_two_pow`, `df_mod3_bijective_two_pow`, `df_mod5_bijective_half_two_pow`, `hensel_odd_sq_mod_two_pow`, `squaresMod_two_pow_closed_form`, `df_2adic_exact_closed_form`, `df_2adic_haar_asymptotic_bounds`).
- `verify_pade_m4.py` — 9-test exact symbolic & rational verification suite (`fractions.Fraction` throughout).
- `df_brocard_sieve_v2.c` & `df_brocard_1e11.log` — Heterogeneous ARM64 sieve (mod-16384 $2$-adic pre-filter + 8-way pipelined low-Hamming-weight Euler criteria on $2^{37}+9, 2^{37}+41$ + 256-chunk dynamic work-stealing + exact 42-prime checkpointing) verifying $n!! + 1 = m^2$ for all $1 \le n \le 10^{11}$ in 1128.53 s (88.61 M $n$/s), confirming exact solutions $\{(3,2), (4,3), (5,4), (6,7)\}$.
- `mf_atlas_sieve.c` & `mf_atlas_results.log` — Exhaustive variant atlas for $n!_{(k)} + 1 = m^2$ ($k \in \{3,4,5\}$, $10^9$), $n!! + 1 = m^r$ ($r \in \{3,5,7\}$, $10^9$), and all 100 shifted equations $n!! + a = m^2$ ($1 \le |a| \le 50$, $10^7$).
- `df_brocard_sieve.c` & `df_brocard_1e10.log` — v1 double-factorial sieve verifying $1 \le n \le 10^{10}$ in 123.77 s.
- `brocard_v2.c`, `brocard_sieve.c`, `mitm_delta.c`, `analyze_brocard.py` — Companion tools for classical Brocard $n! + 1 = x^2$.
- `.github/workflows/verify.yml` & `verify_all.sh` — Reproducible CI and local one-click verification.
- `LICENSE`, `CITATION.cff`, `REPORT.md` — MIT license, CFF 1.2.0 citation metadata, and detailed technical research report.
