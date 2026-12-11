# Brocard's Problem ($n! + 1 = m^2$ & $n!! + 1 = m^2$) — Complete Theoretical, Conditional, Computational & Formalization Report

> **Date**: December 2026 | **Workspace**: `/Users/isaac/workspace/AI/brocard/`

---

## 1. Headline Results

### 1.1 Unconditional Theoretical Breakthroughs (`paper_draft.tex`, improves Bui–Pratt–Zaharescu, *Adv. Math.* 2023)
Verified symbolically across **9/9 exact rational audits** (`verify_pade_m4.py`) and machine-checked in pure **Lean 4.36.0** (`Brocard.lean`, **84 theorems, 0 external deps, 0 `sorry`**):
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
- **Theorem 1.5 (Pure Lean 4.36.0 Formalization — 84 Public Theorems, Parts 1–10)**:
  Zero external dependencies, zero `sorry`, `#print axioms` clean across all **84 theorems** (4,773 lines) — including Parts 1–9 (67 theorems) plus **Parts 10A–10D (17 new theorems)** formalizing $(n!_{(k)})^k \ge n!$, all 4 odd branches of $n!! \bmod 2^r$, the arbitrary-$r$ exact $2$-adic closed form $3g_4(r) = 2^{r-3} + \{4,5\}$ for $k=4$, the universal odd-prime Teichmüller–Fermat-quotient block lifting theorem & ratio slope, and universal pure-$\mathbb{N}$ effective-$abc$ & Baker (2004) closure certificates across all 8 Diophantine families.

### 1.3 Unified $p$-adic Haar Obstruction Theory & Complete Baker (2004) Closure (`paper_padic_baker.tex`)
Audited across **6/6 exact rational & numerical stages** (`verify_padic_baker.py`) and machine-checked in `Brocard.lean` (Parts 10A–10D):
- **Theorem 1.1 (Complete $2$-adic Pushforward of $n!!$, Shifted $16$-Entry Measure, and Higher-Power Measure)**:
  - Branches $n \equiv 3, 7 \pmod 8$ map bijectively onto $3 + 8\mathbb{Z}_2$ and $1 + 8\mathbb{Z}_2$; branches $n \equiv 1, 5 \pmod 8$ map exact $2$-to-$1$ onto $1 + 16\mathbb{Z}_2$ and $15 + 16\mathbb{Z}_2$ (mod-16 weights $w(1)=3/8, w(3)=w(9)=w(11)=1/8, w(15)=1/4$).
  - Exact $16$-entry shifted measure $\mu_2^{\mathrm{shift}}(a)$ for $n!! + a = m^2$: ranges from $0$ ($100\%$ obstructed, $a \equiv 4, 12 \pmod{16}$) and $1/48$ ($47/48 = 97.92\%$ obstructed, $a \equiv 7, 13 \pmod{16}$) up to $1/2$ ($a \equiv 0, 8 \pmod{16}$), with exact Fubini mean $1/6 = \mu_2(\mathbb{Z}_2^2)$.
  - Exact higher-power measure $\mu_2^{\mathrm{pow}}(\ell) = \delta(\ell)\,2^{\ell - c_\ell - 3}/(2^\ell - 1)$ ($\forall \ell \ge 3$), attaining its unique global maximum $2/31 \approx 6.452\%$ at $\ell = 5$.
- **Theorem 1.2 (Arbitrary-$r$ Exact $2$-adic Closed Form for $k = 4$)**:
  $P_4(a, 2^{r-2}) \equiv 1 + 2^{r-1} \pmod{2^r}$ ($\forall$ odd $a$, $r \ge 4$), branch $n \equiv 3 \pmod 4$ is bijective onto $(\mathbb{Z}/2^r\mathbb{Z})^\times$, and $3g_4(r) = 2^{r-3} + \{4,5\}$ ($\forall r \ge 4$), eliminating **$23/24 = 95.833\%$** of all odd integers ($23/48 = 47.917\%$ of all integers).
- **Theorem 1.3 (Universal Odd-Prime Teichmüller–Fermat-Quotient Lifting Theorem, $p \ge 5$)**:
  For every $p \ge 5$ with $\gcd(p,6)=1$, $\gcd(a,p)=1$, and $r \ge 2$:
  $$2a\,B_r(a) + a^{p^{r-1}}p^r \;\equiv\; 2a\cdot a^{p^{r-1}} \pmod{p^{r+1}}, \qquad c_{p,a}(m) \;\equiv\; q_{p,a} + \frac{d}{a}\Bigl(m + \frac{1}{2}\Bigr) \pmod p.$$
  At level $p^2$, the zero locus quadratic $Q(t)$ has **perfect-square discriminant** $\Delta(Q) \equiv (q_{p,a} - \frac{d}{2a})^2 \pmod p$ with opposite lifting slopes $\pm(q_{p,a} - \frac{d}{2a})$ at $m_1 \equiv -1, m_2 \equiv -\frac{2a}{d}q_{p,a} \pmod p$, giving $\mu_p(a) = \frac{U(p,a)}{d} + \frac{1}{d(p+1)}$ whenever $q_{p,a} \not\equiv \frac{d}{2a} \pmod p$ ($p=5$: $5/6$ coprime / $2/3$ total; $p=7$: $49/96$ / $7/16$; $p=11$: $269/400$ / $269/440$; first resonances at $(13,2),(13,11),(23,10),(23,21)$).
- **Theorem 1.4 (Exact $p = 3$ $3$-to-$1$ Lifting & Complete $k = 6$ CRT Classification)**:
  - $p = 3$: $8g_{3,2}^{\min}(r) = 5\cdot 3^{r-2} + \{35,49\}$ ($r \ge 4$, $7$ zeros), eliminating **$91/96 = 94.79\%$** of coprime-to-$3$ integers ($91/144 = 63.19\%$ total).
  - $k = 6$: exact 6-branch $2$-adic & $3$-adic classification ($n\equiv 5\pmod 6$ has $\mu_2 = 1/48$, $\mu_3 = 11/144$, CRT $= 11/6912$), eliminating **$13813/13824 = 99.9204\%$** of coprime-to-$6$ integers and **$31957/41472 = 77.0568\%$** of all integers.
- **Theorems 1.5–1.6 (Universal $(n!_{(k)})^k \ge n!$ & Complete Baker (2004) Explicit $abc$ Closure Across All 8 Families)**:
  - Universal elementary inequality $(n!_{(k)})^k \ge n!$ ($\forall k,n \ge 1$) + sharp $\omega$-split Baker (2004) closure closes **all 8 Diophantine families simultaneously**:
    - $n!_{(k)} + 1 = m^2$ for $k = 1,2,3,4,5,6$: $N_{\mathrm{Baker}} = 663;\ 14{,}609;\ 230{,}593;\ 3.085\times 10^6;\ 3.729\times 10^7;\ 4.205\times 10^8 < 10^9$ (anchored by our new exhaustive $k = 6$ sieve to $10^9$ in 26.09 s, finding exact survivors `{3, 14}`).
    - $n!! + 1 = m^\ell$ for **all exponents $\ell \ge 3$ simultaneously**: $N_{\mathrm{Baker}} \le 896 < 1000$, confirming **$(5,2,4)$ is the unique solution** for all $\ell \ge 3$.
    - $n!! + a = m^2$ for **all 100 shifts $1 \le |a| \le 50$ simultaneously**: $N_{\mathrm{Baker}} = 14{,}627 \ll 10^7$, confirming all 61 catalogued solutions are complete.
  - Effective-$abc$ quality closure at $N_0 = 10^9$: $k=3,4,5,6$ ($q \le 1.52, 1.41, 1.31, 1.23$) and $\ell=3,4,5,7$ ($q \le 2.29, 2.83, 3.29, 4.06$).

---

## 2. Deliverables in `/Users/isaac/workspace/AI/brocard/`

| File | Category | Summary & Verification Status |
| :--- | :--- | :--- |
| `paper_draft.tex` / `paper_draft.pdf` | **Theory Manuscript** | Self-contained AMS LaTeX paper (Theorems 1.1–1.6, 8-way barrier audit); **0 errors, 0 warnings, 0 overfull hboxes** |
| `paper_comp.tex` / `paper_comp.pdf` | **Companion Paper** | AMS computational & formalization paper ($10^{11}$ record, $43/48$ $2$-adic theorem, effective-$abc$/Baker closure, variant atlas); **0 errors, 0 warnings, 0 overfull hboxes** |
| `paper_padic_baker.tex` / `paper_padic_baker.pdf` | **Paper 3 (v2.0.0)** | AMS unified $p$-adic Haar obstruction theory & complete Baker (2004) explicit $abc$ closure (14 pp.); **0 errors, 0 warnings, 0 overfull hboxes** |
| `Brocard.lean` (`lakefile.toml`, `lean-toolchain`) | **Lean 4 Verified** | **84 machine-verified theorems** (4,773 lines) in pure **Lean 4.36.0** (`lake build` PASS, 0 warnings, 0 `sorry`, `#print axioms` clean, **0 external dependencies**) |
| `df_brocard_sieve_v2.c` & `df_brocard_1e11.log` | **$10^{11}$ World Record** | Exhaustive verification of $n!!+1=m^2$ to **$10^{11}$** in **1128.53 s** (88.61 M $n$/s, 42 primes $> 10^{11}$): exact survivors `{3, 4, 5, 6}` |
| `mf_atlas_sieve.c` & `mf_atlas_results.log` | **Variant Atlas** | Exhaustive sweeps for $n!_{(3,4,5,6)}+1=m^2$ ($10^9$), $n!!+1=m^{3,5,7}$ ($10^9$), exact $\forall \ell \ge 3$ ($n \le 1000$), and $n!!+a=m^2$ ($1 \le |a| \le 50$, $10^7$) |
| `verify_pade_m4.py` & `verify_padic_baker.py` | **Symbolic Audits** | 9/9 Padé & rational audit suite + 6/6 unified $p$-adic Haar & Baker closure audit suite — **100% PASS** |
| `verify_all.sh` & `.github/workflows/verify.yml` | **Reproducible CI** | 7-stage end-to-end automated verification script + GitHub Actions workflow |
| `SUBMISSION_GUIDE.md` | **Submission Guide** | Consolidated arXiv/journal submission plan, exact unconditional vs. conditional boundary, and primary-source bibliography audit |
| `LICENSE` & `CITATION.cff` | **Release Metadata** | MIT License (2026 Isaac Liu) & CFF 1.2.0 citation metadata (v2.0.1) |
| `df_brocard_sieve.c`, `df_brocard_1e10.log`, `brocard_v2.c`, `mitm_delta.c`, `analyze_brocard.py` | **Companion Tools** | v1 $10^{10}$ sieve + classical Brocard $n!+1=x^2$ computational tools |
