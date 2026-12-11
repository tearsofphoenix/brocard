# Brocard's Problem & Polynomial-Factorial Diophantine Equations

Research manuscript, exact symbolic verification suite, zero-dependency Lean 4 formalization, and high-performance ARM64 modular sieve for polynomial-factorial equations $s \cdot n! = P(x)$, $k$-fold multifactorials $s \cdot n!_{(k)} = P(x)$, and Brocard's problem ($n! + 1 = x^2$ and $n!! + 1 = m^2$).

## Summary of Main Results

| Problem / Regime | Prior Best | This Work | Reference |
| :--- | :--- | :--- | :--- |
| General $s \cdot n! = P(x)$ ($d=2$) | $N^{33/34}$ (BPZ 2023) | **$N^{5/6}$ (log-free)** | Theorem 1.1 ($m=4, \mathcal{O}=3D$) |
| Sparse depressed ($d=3$) | $N^{33/34}$ | **$N^{4/5}$ (log-free)** | Theorem 1.2(i) ($m=3$) |
| Sparse depressed ($4 \le d \le 16$) | $N^{33/34}$ | **$N^{3/4}$ (log-free)** | Theorem 1.2(ii) ($m=2$) |
| Ultra-high gap ($d \ge 17$) | $N^{33/34}$ | **$N^{1-\theta}$ ($\to N^{1/\sqrt{2}} \approx N^{0.7071}$)** | Theorem 1.2(iii) ($m=1, \theta > 1/4$) |
| Near-power (BPZ Q5, $\delta \in (0,1]$) | none explicit | **$N^{1 - 1/(m(\delta)+2)}$ (linear in $\delta$)** | Theorem 1.3 ($m(\delta)=\lfloor\frac{1+\sqrt{2}}{\delta}\rfloor+3$) |
| Coefficient uniformity (BPZ Q2) | ineffective in $H(P)$ | **$C_r\big(N^{5/6} + \frac{\log(2\|s\|H)}{\log\log(3\|s\|H)}\big)$** | Theorem 1.4 (Erdős–Selfridge) |
| $k$-Fold multifactorials $n!_{(k)}$ | none | **Same ($N^{5/6}, N^{4/5}, N^{3/4}, \dots$)** | Theorem 1.5 (mod $kr$) |
| $n!! + 1 = m^2$ exhaustive search | $n < 10^5$ (Terzić 2026) | **$1 \le n \le 10^{10}$ (100,000×)** | Section 6 (`df_brocard_1e10.log`) |
| Brocard Frey curve & $abc$-closure | $q_{\mathrm{Overholt}} \to 2$ | **$N(E_k) = n\#$, closes for $s < 16.7689$** | Theorem 1.6, Corollary 7.1 |
| Structural barrier audit for $N^{5/6}$ | open | **8-way quantitative barrier proof** | Section 8 (Table 3) |

## One-Click End-to-End Verification

Run the complete verification pipeline (exact rational Python audits + pure Lean 4.36.0 build & `#print axioms` + C sieve checks + 3-pass `pdflatex` zero-warning build):

```bash
chmod +x verify_all.sh
./verify_all.sh
```

## Repository Contents

- `paper_draft.tex` / `paper_draft.pdf` — Complete 23-page research manuscript (AMS `amsart`, MSC 2020 `11D61, 11J82, 11G05, 11Y50`, 0 warnings, 0 overfull hboxes).
- `verify_pade_m4.py` — 9-test exact symbolic & rational verification suite (`fractions.Fraction` throughout): initial Padé weighted-box bounds, exact $\mathbb{Z}$-kernel, vanishing through $\mathcal{O}$, degenerate-support nonvanishing stress tests ($q < m+1$ and $0 \notin S$), $m=1$ pair regime ($d \ge 17$), double-factorial $\omega_i^{(2)}$, BPZ Q5 $\chi_0$ identity, and Frey curve $E_k$ invariants.
- `Brocard.lean`, `lakefile.toml`, `lean-toolchain` — Pure **Lean 4.36.0** formalization (**28 machine-verified theorems**, zero external dependencies / zero Mathlib cache required, 0 `sorry`, 0 custom axioms).
- `df_brocard_sieve.c` & `df_brocard_1e10.log` — High-performance ARM64 two-stage modular quadratic-residue sieve (64-bit Montgomery + branchless `CSEL` binary Jacobi + mod-8 odd obstruction) verifying $n!! + 1 = m^2$ for all $1 \le n \le 10^{10}$ in 123.77 s (80.79 M $n$/s) across 42 primes $> 10^{10}$, confirming the only solutions are $(3,2), (4,3), (5,4), (6,7)$.
- `brocard_v2.c`, `brocard_sieve.c`, `mitm_delta.c`, `analyze_brocard.py` — Companion computational tools for classical Brocard $n! + 1 = x^2$ and Frey-curve $abc$ analysis.
- `REPORT.md` — Detailed technical research report.
- `arxiv_submission.tar.gz` — Standalone arXiv source bundle (verified to compile cleanly in an isolated directory).
