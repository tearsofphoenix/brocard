# Brocard's Problem & Polynomial-Factorial Diophantine Equations

[![End-to-End Verification](https://github.com/tearsofphoenix/brocard/actions/workflows/verify.yml/badge.svg)](https://github.com/tearsofphoenix/brocard/actions/workflows/verify.yml)
[![DOI](https://zenodo.org/badge/DOI/10.5281/zenodo.25089816.svg)](https://doi.org/10.5281/zenodo.25089816)
[![License: MIT](https://img.shields.io/badge/License-MIT-blue.svg)](LICENSE)

Research manuscripts, exact symbolic verification suites, zero-dependency Lean 4 formalization (**84 theorems, 0 `sorry`** — including arbitrary-$r$ $2$-adic closed forms for $k=2,4$, the universal odd-prime Teichmüller–Fermat-quotient lifting theorem, and complete pure-$\mathbb{N}$ Baker (2004) explicit $abc$ closure across all 8 Diophantine families), and high-performance ARM64 modular sieves for polynomial-factorial equations $s \cdot n! = P(x)$, $k$-fold multifactorials $s \cdot n!_{(k)} = P(x)$, and generalized Brocard–Ramanujan equations ($n! + 1 = m^2$, $n!_{(k)} + 1 = m^2$, $n!! + 1 = m^\ell$, and $n!! + a = m^2$).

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
| **Exact $2$-adic pushforward ($k=2$)** | none | **$g(r) = 2^{r-5}+\frac{2^{r-4}+9+(-1)^{r+1}}{3}$ ($43/48$), 16-entry $\mu_2^{\mathrm{shift}}(a)$ (mean $1/6$), $\mu_2^{\mathrm{pow}}(\ell)$ (max $2/31$ at $\ell=5$)** | `paper_comp.tex` Thm 1.2, `paper_padic_baker.tex` Thm 1.1 |
| **Exact $2$-adic closed form ($k=4$)** | mod-16 ($43.75\%$) | **$3g_4(r) = 2^{r-3} + \{4,5\}$ ($\forall r \ge 4$), $23/24 = 95.83\%$ odd obstructed** | `paper_padic_baker.tex` Thm 1.2 (`Brocard.lean` Part 10B) |
| **Universal odd-prime lifting ($p \ge 5$)** | none | **$2aB_r(a) + a^{p^{r-1}}p^r \equiv 2a\cdot a^{p^{r-1}} \pmod{p^{r+1}}$, perfect-square $\Delta=(q_{p,a}-\frac{d}{2a})^2$, $\mu_p(a)=\frac{U(p,a)}{d}+\frac{1}{d(p+1)}$ ($p=5:5/6$, $p=7:49/96$, $p=11:269/400$)** | `paper_padic_baker.tex` Thm 1.3 (`Brocard.lean` Part 10C) |
| **Exact $p=3$ & $k=6$ CRT obstruction** | mod-3 ($50\%$) | **$p=3$: $91/96 = 94.79\%$ coprime; $k=6$ CRT: $13813/13824 = 99.92\%$ coprime / $31957/41472 = 77.06\%$ all** | `paper_padic_baker.tex` Thm 1.4 |
| **Complete Baker (2004) $abc$ closure** | $k=1,2$ only | **Closes ALL 8 families simultaneously: $k=1..6$ (sieve $k=6$ to $10^9$: $\{3,14\}$), $\forall \ell \ge 3$ ($n\le 896$: unique $(5,2,4)$), all $\|a\|\le 50$ ($n\le 14627$: 61 sols)** | `paper_padic_baker.tex` Thms 1.5–1.6 (`Brocard.lean` Part 10D) |
| **Effective-$abc$ & Frey–Szpiro closure** | $q_{\mathrm{Overholt}} \to 2$ | **$k=1$: $q\le 1.887, \sigma\le 67.07$; $k=2$: $q\le 1.717$; $k=3..6$: $q\le 1.52,1.41,1.31,1.23$; $\ell=3,4,5,7$: $q\le 2.29,2.83,3.29,4.06$** | `paper_comp.tex` Thm 1.3, `paper_padic_baker.tex` Thm 1.6(d) |
| **Multifactorial / Power / Shifted Atlas** | none | **$k=3,4,5,6$ ($10^9$), $m^{3,5,7}$ ($10^9$), $\forall \ell\ge 3$ ($n\le 1000$ exact), $\|a\|\le 50$ ($10^7$)** | `paper_comp.tex` Thm 1.4, `paper_padic_baker.tex` Sec 6.3 (`mf_atlas_results.log`) |
| Structural barrier audit for $N^{5/6}$ | open | **8-way quantitative barrier proof** | `paper_draft.tex` Sec 8 |

## One-Click End-to-End Verification

Run the complete 7-stage verification pipeline (exact rational Python audits `verify_pade_m4.py` & `verify_padic_baker.py` + pure Lean 4.36.0 build & `#print axioms` across all 84 theorems + `df_brocard_sieve_v2` & `mf_atlas_sieve` ($k=3..6$, powers, shifts) self-tests + 3-pass `pdflatex` zero-warning builds of all 3 papers):

```bash
chmod +x verify_all.sh
./verify_all.sh
```

The identical pipeline is configured in `.github/workflows/verify.yml` for GitHub Actions CI.

## Repository Contents

- `paper_draft.tex` / `paper_draft.pdf` — Theory manuscript (*Improved Power Savings for Polynomial-Factorial Equations, Multifactorials, and Explicit Semistable $abc$-Reductions for Brocard's Problem*, AMS `amsart`, MSC 2020 `11D61, 11J82, 11G05, 11Y50`, 0 warnings, 0 overfull hboxes).
- `paper_comp.tex` / `paper_comp.pdf` — Companion computational & formalization manuscript (*Brocard's Problem for Double and Multifactorials: Verification to $10^{11}$, Exact $2$-adic Obstructions, Effective-$abc$ Closure, and Formalization in Lean 4*, AMS `amsart`, 0 warnings, 0 overfull hboxes).
- `paper_padic_baker.tex` / `paper_padic_baker.pdf` — Third manuscript (*Unified $p$-adic Haar Obstruction Theory and Complete Baker Explicit $abc$ Closure for Multifactorial, Higher-Power, and Shifted Brocard Equations*, AMS `amsart`, 14 pp., 0 warnings, 0 overfull hboxes).
- `Brocard.lean`, `lakefile.toml`, `lean-toolchain` — Pure **Lean 4.36.0** formalization (**84 machine-verified theorems**, 4,773 lines, zero external dependencies / zero Mathlib cache required, 0 `sorry`, 0 custom axioms): Parts 1–9 (67 theorems) plus Parts 10A–10D (17 new theorems covering $(n!_{(k)})^k \ge n!$, $k=2$ all-branch pushforward, $k=4$ arbitrary-$r$ exact $2$-adic closed form, universal odd-prime Teichmüller–Fermat-quotient lifting & slope, and universal pure-$\mathbb{N}$ effective-$abc$ & Baker closure certificates).
- `verify_pade_m4.py` — 9-test exact symbolic & rational verification suite (`fractions.Fraction` throughout) for `paper_draft.tex` and `paper_comp.tex`.
- `verify_padic_baker.py` — 6-stage exact rational & numerical audit suite verifying every theorem, closed form, resonance, and Baker/effective-$abc$ bound in `paper_padic_baker.tex`.
- `df_brocard_sieve_v2.c` & `df_brocard_1e11.log` — Heterogeneous ARM64 sieve verifying $n!! + 1 = m^2$ for all $1 \le n \le 10^{11}$ in 1128.53 s (88.61 M $n$/s), confirming exact solutions $\{(3,2), (4,3), (5,4), (6,7)\}$.
- `mf_atlas_sieve.c` & `mf_atlas_results.log` — Exhaustive variant atlas for $n!_{(k)} + 1 = m^2$ ($k \in \{3,4,5,6\}$, $10^9$), $n!! + 1 = m^r$ ($r \in \{3,5,7\}$, $10^9$, plus exact $\forall \ell \ge 3$ on $1 \le n \le 1000$), and all 100 shifted equations $n!! + a = m^2$ ($1 \le |a| \le 50$, $10^7$).
- `df_brocard_sieve.c` & `df_brocard_1e10.log` — v1 double-factorial sieve verifying $1 \le n \le 10^{10}$ in 123.77 s.
- `brocard_v2.c`, `brocard_sieve.c`, `mitm_delta.c`, `analyze_brocard.py` — Companion tools for classical Brocard $n! + 1 = x^2$.
- `.github/workflows/verify.yml` & `verify_all.sh` — Reproducible CI and local one-click verification.
- `SUBMISSION_GUIDE.md`, `REPORT.md`, `LICENSE`, `CITATION.cff`, `.zenodo.json` — Referee-audited arXiv/journal submission guide (epistemic boundary, target venues, bibliography audit), detailed technical research report, MIT license, CFF 1.2.0 citation metadata, and Zenodo archive metadata (Concept DOI: `10.5281/zenodo.25089816`).
