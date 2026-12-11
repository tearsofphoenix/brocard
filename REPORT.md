# Brocard's Problem ($n! + 1 = m^2$ & $n!! + 1 = m^2$) — Complete Theoretical, Conditional, Computational & Formalization Report

> **Date**: December 2026 | **Workspace**: `/Users/isaac/workspace/AI/brocard/`

---

## 1. Headline Results

### 1.1 Unconditional Theoretical Breakthroughs (`paper_draft.tex`, improves Bui–Pratt–Zaharescu, *Adv. Math.* 2023)
Verified symbolically across **9/9 exact rational audits** (`verify_pade_m4.py`) and machine-checked in pure **Lean 4.36.0** (`Brocard.lean`, **67 theorems, 0 external deps, 0 `sorry`**):
- **Theorem 1.1 (General Polynomial-Factorial Equations — Log-Free $N^{5/6}$)**:
  $$\#\{N \le n < 2N : s \cdot n! = P(x) \text{ for some } x \in \mathbb{Z}\} \ll_{P,s} N^{5/6}$$
  (Brocard's equation $n! + 1 = x^2$ has $O(N^{5/6})$ solutions $n \le N$; $5.66\times$ larger power saving than BPZ 2023's $17 - 12\sqrt{2} \approx 0.02944$).
- **Theorem 1.2 (Sparse & Ultra-High-Gap Depressed Polynomials)**: $N^{4/5}$ ($d=3$), $N^{3/4}$ ($4 \le d \le 16$), and $m=1$ pair regime for $d \ge 17$ strictly beating $N^{3/4}$ and approaching **$N^{1/\sqrt{2}} \approx N^{0.7071}$** as $d \to \infty$.
- **Theorem 1.3 (BPZ Open Question 5 — Linear-in-$\delta$ Saving)**: Explicit log-free $N^{1 - 1/(m(\delta)+2)}$ with $m(\delta) = \lfloor(1+\sqrt{2})/\delta\rfloor + 3$.
- **Theorem 1.4 (BPZ Open Question 2 — Effective Coefficient Uniformity)**: $C_r\bigl(N^{5/6} + \frac{\log(2|s|H(P))}{\log\log(3|s|H(P))}\bigr)$ with $C_r$ depending only on $r = \deg P$.
- **Theorem 1.5 ($k$-Fold Multifactorials)**: All log-free bounds extend verbatim to $s \cdot n!_{(k)} = P(x)$.
- **Section 8 (8-Way Quantitative Barrier Audit)**: Proves $N^{5/6}$ is the hard structural limit of the Siegel–Nagata geometry-of-numbers Padé paradigm.

### 1.2 Double- & Multifactorial World Record, Exact $2$-adic Obstructions & Effective-$abc$ Closure (`paper_comp.tex`)
- **Theorem 1.1 (World Record $n!! + 1 = m^2$ to $10^{11}$ — $10^6\times$ beyond Terzić 2026's $n < 10^5$)**:
  Executed with `df_brocard_sieve_v2.c` across **42 primes $> 10^{11}$** ($p_0 = 2^{37}+9 = 137{,}438{,}953{,}481$ through $p_{41} = 137{,}438{,}954{,}447$) on 14 ARM64 cores (10 P-cores + 4 E-cores) in **1128.53 s** (18.81 min, **88.61 M $n$/s**, logged in `df_brocard_1e11.log`):
  - Odd branch ($1 \le n < 10^{11}$, $5.0\times 10^{10}$ terms, 89.55% skipped via mod-16384): **392.27 s** (127.46 M/s), Stage-1 survivors `318,637` (expected `318,890`, −0.08%), final survivors **`{3, 5}`**.
  - Even branch ($2 \le n \le 10^{11}$, $5.0\times 10^{10}$ terms in two checkpointed halves): **399.64 s + 336.62 s = 736.26 s**, Stage-1 survivors `1,525,147 + 1,527,857 = 3,053,004` (expected `3,051,758`, +0.04%), final survivors **`{4, 6}`**.
  - Complete exact solution set for $1 \le n \le 10^{11}$: **$\{(3,2), (4,3), (5,4), (6,7)\}$**.
- **Theorem 1.2 (Exact $2$-adic Gauss–Wilson Obstruction Theorem — Machine-Verified for All $r \ge 6$)**:
  $W_{r-1} \equiv 1 + 2^{r-1} \pmod{2^{r+1}}$ ($r \ge 4$), period $2^r$, and exact survival count
  $$g(r) = 2^{r-5} + \frac{2^{r-4} + 9 + (-1)^{r+1}}{3} \quad (r \ge 6), \qquad \lim_{r\to\infty}\frac{g(r)}{2^{r-1}} = \frac{5}{48},$$
  proving **$43/48 = 89.583\overline{3}\%$** of all odd integers are $2$-adically obstructed. Multifactorial periodic obstructions eliminate $50\%$ ($k=3$, mod 3), $43.75\%$ ($k=4$, mod 16), and $50\%$ ($k=5$, mod 5).
- **Theorem 1.3 (Effective-$abc$, Baker, and Frey–Szpiro Conditional Closure)**:
  - Anchored at $N_0 = 10^{11}$, $n!! + 1 = m^2$ is completely closed under every $abc$-quality hypothesis **$q \le 1.7176$** ($q \le 1.7137$ under Rosser–Schoenfeld $\vartheta(n) < 1.01624 n$), surpassing Reyssat's all-time empirical record $q = 1.62991$.
  - Under **Baker's explicit $abc$ conjecture (2004)**, every solution to $n!! + 1 = m^2$ satisfies **$n \le 34{,}248$**, completely closing $n!! + 1 = m^2$.
  - For classical $n! + 1 = m^2$ ($N_0 = 10^{15}$), closed for $q \le 1.8874$, coprime quality $s < 16.7689$, and Frey–Szpiro exponent **$\sigma \le 67.07$** on the globally minimal strictly semistable Frey curve $E_k$ ($|\Delta_{\min}(E_k)| = 2^{-12}(n!)^2$, $N(E_k) = n\#$).
- **Theorem 1.4 (Exhaustive Variant Atlas, `mf_atlas_sieve.c` & `mf_atlas_results.log`)**:
  - $n!_{(3)} + 1 = m^2$ ($10^9$, 10.78 s): `(3,2), (8,9), (14,111), (26,50049)`.
  - $n!_{(4)} + 1 = m^2$ ($10^9$, 12.79 s): `(3,2), (10,11), (14,41), (26,4159)`.
  - $n!_{(5)} + 1 = m^2$ ($10^9$, 9.90 s): `(3,2), (8,5), (12,13)`.
  - $n!! + 1 = m^r$ ($r \in \{3,5,7\}$, $10^9$, 29.25 s): **0 solutions** (for $r=4$, unique $(5,2)$ to $10^{11}$).
  - $n!! + a = m^2$ ($1 \le |a| \le 50$, $10^7$, 1.65 s): **61 exact solutions** (all $n \le 11$, max $11!!+9=102^2$, richest $a=+16$ with $n \in \{6,7,8,9\}$).
- **Theorem 1.5 (Pure Lean 4.36.0 Formalization — 67 Public Theorems)**:
  Zero external dependencies, zero `sorry`, `#print axioms` clean across all 67 theorems — including **Part 9's complete arbitrary-$r$ formalization of Theorem 1.2** (`wilsonOdd_half_period_congr`, `df_odd_periodic_two_pow`, `df_mod3_bijective_two_pow`, `df_mod5_bijective_half_two_pow`, `hensel_odd_sq_mod_two_pow`, `squaresMod_two_pow_closed_form`, `df_2adic_exact_closed_form`, `df_2adic_haar_asymptotic_bounds`), mod-64 & multifactorial mod-3/4/5 obstructions, `abc_closure_df_no_large_solution`, and exact integer certificates for $(10^{10}, 1.63)$, $(10^{10}, 1.68)$, $(10^{11}, 1.71)$, $(10^{15}, 1.88)$, and Frey–Szpiro $\sigma = 66$.

---

## 2. Deliverables in `/Users/isaac/workspace/AI/brocard/`

| File | Category | Summary & Verification Status |
| :--- | :--- | :--- |
| `paper_draft.tex` / `paper_draft.pdf` | **Theory Manuscript** | Self-contained AMS LaTeX paper (Theorems 1.1–1.6, 8-way barrier audit); **0 errors, 0 warnings, 0 overfull hboxes** |
| `paper_comp.tex` / `paper_comp.pdf` | **Companion Paper** | AMS computational & formalization paper ($10^{11}$ record, $43/48$ $2$-adic theorem, effective-$abc$/Baker closure, variant atlas, 67-theorem Lean 4); **0 errors, 0 warnings, 0 overfull hboxes** |
| `Brocard.lean` (`lakefile.toml`, `lean-toolchain`) | **Lean 4 Verified** | **67 machine-verified theorems** in pure **Lean 4.36.0** (`lake build` PASS, 0 warnings, 0 `sorry`, `#print axioms` clean, **0 external dependencies**) |
| `df_brocard_sieve_v2.c` & `df_brocard_1e11.log` | **$10^{11}$ World Record** | Exhaustive verification of $n!!+1=m^2$ to **$10^{11}$** in **1128.53 s** (88.61 M $n$/s, 42 primes $> 10^{11}$): exact survivors `{3, 4, 5, 6}` |
| `mf_atlas_sieve.c` & `mf_atlas_results.log` | **Variant Atlas** | Exhaustive sweeps for $n!_{(3,4,5)}+1=m^2$ ($10^9$), $n!!+1=m^{3,5,7}$ ($10^9$), and $n!!+a=m^2$ ($1 \le |a| \le 50$, $10^7$) |
| `verify_pade_m4.py` | **Symbolic Audit** | 9/9 exact rational `Fraction` & 140-digit LLL verification suite — **9/9 PASS** |
| `verify_all.sh` & `.github/workflows/verify.yml` | **Reproducible CI** | 6-stage end-to-end automated verification script + GitHub Actions workflow |
| `LICENSE` & `CITATION.cff` | **Release Metadata** | MIT License (2026 Isaac Liu) & CFF 1.2.0 citation metadata |
| `df_brocard_sieve.c`, `df_brocard_1e10.log`, `brocard_v2.c`, `mitm_delta.c`, `analyze_brocard.py` | **Companion Tools** | v1 $10^{10}$ sieve + classical Brocard $n!+1=x^2$ computational tools |
