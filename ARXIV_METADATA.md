# Ready-to-Paste arXiv Submission Metadata Checklist (All 4 Manuscripts)

All four standalone source bundles (`arxiv_theory.tar.gz`, `arxiv_jet_kummer.tar.gz`, `arxiv_padic_baker.tar.gz`, and `arxiv_comp.tar.gz`) have been built with `COPYFILE_DISABLE=1 tar --no-mac-metadata` (zero external `.bib`, `\input`, or figure dependencies) and verified in isolated clean directories via 3-pass `pdflatex` with **0 errors, 0 warnings, and 0 `Overfull \hbox`**. Every abstract below is formatted in pure arXiv MathJax (`$...$`, with all custom macros expanded to standard `\mathbb{Z}`, `\mathbb{Q}`, `\mathbb{N}`, `\mathbb{R}`, `\mathbb{C}` and ≤ 1,920 characters for direct arXiv web-form pasting).

## Summary of Verified Archive Bundles & Checksums

| Paper | Source File | Archive Bundle | Archive Size | Archive SHA-256 | Compiled PDF (`0` warn / `0` overfull) |
| :-: | :--- | :--- | :-: | :--- | :--- |
| **1** | `paper_draft.tex` | `arxiv_theory.tar.gz` | `26,384` B | `0930c137608544096f4c861eb1c95f2383445b99394e1416a25f70ec04f3b6c0` | `paper_draft.pdf` (`21` pp., `514,485` B, `c8361d3ce07b7760adc261eed2810d1acaffb48c96a808d494c3261e46e815cb`) |
| **2** | `paper_jet_kummer.tex` | `arxiv_jet_kummer.tar.gz` | `25,307` B | `dc3666b1cf7bccdd5d4e03042faf3c1f5d628846c666fb51ad865ced77024504` | `paper_jet_kummer.pdf` (`16` pp., `542,206` B, `f64bc6fab7225599af4905942f43ef60aeae1bf6eb6934a2e8e2ef8a8f0d8490`) |
| **3** | `paper_padic_baker.tex` | `arxiv_padic_baker.tar.gz` | `43,256` B | `9e9693a4b84e397b7491260f248a4d24b143d32a55dfff0e80453154df5e2ff1` | `paper_padic_baker.pdf` (`26` pp., `663,395` B, `b9e384ea0ae406f3b403d8f20c09697e28d9fb87ef1585d6d7742cc14243f8b8`) |
| **4** | `paper_comp.tex` | `arxiv_comp.tar.gz` | `14,183` B | `7364c00c68e6e659f8777cd4cb7e02f779f800018647a062285dc48186148bf9` | `paper_comp.pdf` (`9` pp., `396,702` B, `7c81e5c80f66eee90f79c5760ae73cf07bd186e9980aed54c2c9c405e64e82d1`) |

## Paper 1 — `arxiv_theory.tar.gz` (`paper_draft.tex`, 21 pages)

- **Upload Archive**: `arxiv_theory.tar.gz` (`26,384` bytes, SHA-256: `0930c137608544096f4c861eb1c95f2383445b99394e1416a25f70ec04f3b6c0`)
- **Title**:
  ```text
  Improved Power Savings for Polynomial-Factorial Equations and Multifactorials
  ```
- **Authors**:
  ```text
  Isaac Liu
  ```
- **Primary Category**: `math.NT` (Number Theory)
- **Cross-List Categories**: *(none, or optional `cs.LO` for Lean 4 formalization)*
- **MSC 2020 Classes**:
  ```text
  11D61 (Primary), 11J82 (Secondary)
  ```
- **Comments**:
  ```text
  21 pages, 2 tables. Pure formal power-series differential-algebraic proof; Theorem 1.1 and Corollary 1.2 are formalized end-to-end in Lean 4.36.0 + Mathlib (zero sorry, standard axioms only); Theorems 1.3-1.6 are not formalized end-to-end. Python audit available at https://github.com/tearsofphoenix/brocard
  ```
- **Abstract (arXiv MathJax plain text)**:
  ```text
  Let $P \in \mathbb{Z}[x]$ be a polynomial of degree $r \ge 2$ and let $s \in \mathbb{Z} \setminus \{0\}$ be fixed. Bui, Pratt, and Zaharescu (Adv. Math. 422, 2023) proved the first unconditional power-saving upper bound for the number of integer solutions to $s \cdot n! = P(x)$ with $N \le n < 2N$, establishing $\ll_{P,s} N^{33/34}$ (limiting exponent $12\sqrt{2}-16+\varepsilon \approx 0.97056+\varepsilon$). We sharpen this bound unconditionally to $\#\{N \le n < 2N : s \cdot n! = P(x) \text{ for some } x \in \mathbb{Z}\} \ll_{P,s} N^{5/6}$ without $\varepsilon$ or logarithmic factors; in particular, Brocard-Ramanujan's equation $n! + 1 = x^2$ has $O(N^{5/6})$ solutions with $n \le N$. For polynomials whose depressed form $Q$ satisfies $[x^{r-1}]Q = \dots = [x^{r-d+1}]Q = 0$, we obtain $\ll_{P,s} N^{4/5}$ ($d = 3$), $\ll_{P,s} N^{3/4}$ ($d \ge 4$), and---via a pair ($m = 1$) Pade regime for $d \ge 17$---exponents strictly below $3/4$ approaching $1/\sqrt{2} \approx 0.70711$ as $d \to \infty$.

  We also resolve Questions 2 and 5 of Bui-Pratt-Zaharescu: for near-power factorials $|s \cdot n! - a x^r| \le C_0 x^{r-1-\delta}$ ($\delta \in (0,1]$), we obtain the explicit linear-in-$\delta$ saving $N^{1 - 1/(m(\delta)+2)}$ with $m(\delta) = \lfloor(1+\sqrt{2})/\delta\rfloor + 3$; for general $P \in \mathbb{Z}[x]$ of degree $r$ and height $H(P)$, we establish the effective coefficient-uniform bound $\le C_r(N^{5/6} + \log(2|s|H(P))/\log\log(3|s|H(P)))$ with $C_r$ depending only on $r$; and we extend all bounds verbatim to $k$-fold multifactorials $s \cdot n!_{(k)} = P(x)$. The proof combines $(m+1)$-tuple simultaneous Pade approximation ($m = 4$ for general $P$), an asymmetric weighted-box pigeonhole construction, and a support-restricted Siegel-Nagata nonvanishing argument.
  ```

## Paper 2 — `arxiv_jet_kummer.tar.gz` (`paper_jet_kummer.tex`, 16 pages)

- **Upload Archive**: `arxiv_jet_kummer.tar.gz` (`25,307` bytes, SHA-256: `dc3666b1cf7bccdd5d4e03042faf3c1f5d628846c666fb51ad865ced77024504`)
- **Title**:
  ```text
  Multivariate Jet-Pade and Kummer Power Approximants for Polynomial-Factorial Equations
  ```
- **Authors**:
  ```text
  Isaac Liu
  ```
- **Primary Category**: `math.NT` (Number Theory)
- **Cross-List Categories**: `cs.LO` (Logic in Computer Science)
- **MSC 2020 Classes**:
  ```text
  11D61, 11J82 (Primary), 11D45 (Secondary)
  ```
- **Comments**:
  ```text
  16 pages, 3 tables. All main counting theorems (deg P >= 4 O(N^{4/5}), sparse d >= 3 O(N^{3/4}), and sparse d >= 7 O(N^{2/3})) are formalized end-to-end in Lean 4.36.0 + Mathlib (zero sorry, standard axioms only), with pure-stdlib Python audits at https://github.com/tearsofphoenix/brocard
  ```
- **Abstract (arXiv MathJax plain text)**:
  ```text
  Let $P \in \mathbb{Z}[x]$ be a polynomial of degree $r \ge 2$ and let $s \in \mathbb{Z} \setminus \{0\}$ be fixed. Five-tuple linear simultaneous Pade approximation yields the unconditional counting bound $\#\{N \le n < 2N : s \cdot n! = P(x) \text{ for some } x \in \mathbb{Z}\} \ll_{P,s} N^{5/6}$, where $5/6$ arises as the intersection of the weighted-box Pade threshold $\theta_{\mathrm{Mink}}(m) = (\sqrt{m}-1)^2/(m+1)$ and the derivative-denominator ceiling $\theta \le 1/(m+2)$ at $m = 4$.

  In this paper we establish three unconditional log-free power-saving improvements by passing from linear Pade forms to multivariate Jet-Pade polynomials $F(z, Y_1, \dots, Y_k)$ over Kummer power monomials $\Phi_{\mathbf{e}}(z) = \prod_{i=1}^k \omega_i(z)^{e_i}$, combined with an exact Leibniz Jet-Nagata commutation identity. First, for every polynomial $P \in \mathbb{Z}[x]$ of degree $r \ge 4$---with zero sparsity assumption beyond Tschirnhaus depression---triple-shift cubic multivariate Jet-Pade ($k = 3$, $L = \mu_0 = 3$, $20$ Kummer monomials) breaks the $N^{5/6}$ barrier and attains the exact $4$-tuple ceiling $\#\{N \le n < 2N : s \cdot n! = P(x) \text{ for some } x \in \mathbb{Z}\} \le C(P,s) N^{4/5}$. Second, for sparse depressed polynomials whose depressed translate vanishes on the next $d - 1$ sub-leading terms ($3 \le d \le r$), double-shift quadratic Jet-Pade ($k = 2$, $L = \mu_0 = 2$, $6$ Kummer monomials) advances all $d \ge 3$ from $O_{P,s}(N^{4/5})$ to exact log-free $O_{P,s}(N^{3/4})$. Third, for all $d \ge 7$ ($r \ge d$), single-shift Kummer Jet-Pade ($k = 1$, $L = 6$, $\mu_0 = 4$) with partial-tier elimination and sub-unit jet weights ($w_2 = 17/20$, $w_3 = 3/10 < 1$, achieving zero height loss $\alpha = 0$) attains the exact log-free pair ceiling $O_{P,s}(N^{2/3})$. All main counting theorems in this paper have been formally verified end-to-end in the Lean 4 theorem prover using only Lean's standard foundational axioms.
  ```

## Paper 3 — `arxiv_padic_baker.tar.gz` (`paper_padic_baker.tex`, 26 pages)

- **Upload Archive**: `arxiv_padic_baker.tar.gz` (`43,256` bytes, SHA-256: `9e9693a4b84e397b7491260f248a4d24b143d32a55dfff0e80453154df5e2ff1`)
- **Title**:
  ```text
  Unified p-adic Haar Obstruction Theory, Minimal Semistable Frey Modular Geometry, Three-Framework Finiteness Closures, and Unconditional Gap-2/Gap-4 Exclusions for Brocard Equations
  ```
- **Authors**:
  ```text
  Isaac Liu
  ```
- **Primary Category**: `math.NT` (Number Theory)
- **Cross-List Categories**: `cs.LO` (Logic in Computer Science)
- **MSC 2020 Classes**:
  ```text
  11D61, 11G05 (Primary), 11A07, 11F11, 11J86, 11S80, 11Y50, 68V20 (Secondary)
  ```
- **Comments**:
  ```text
  26 pages, 8 tables. Zero-dependency Lean 4.36.0 formalization (Brocard.lean, zero sorry) and 10-stage pure-stdlib Python audit (verify_padic_baker.py) at https://github.com/tearsofphoenix/brocard
  ```
- **Abstract (arXiv MathJax plain text)**:
  ```text
  We establish unified local, arithmetic-geometric, linear-forms, and multiplicative frameworks for generalized Brocard-Ramanujan equations $n!_{(k)} + a = m^\ell$ and classical Brocard's equation $n! + 1 = x^2$. First, we develop a unified $p$-adic Haar obstruction theory modulo $p^r$: exact $2$-adic pushforwards across all four odd branches mod $8$ yielding shifted measures $\mu_2^{\mathrm{shift}}(a)$, higher-power measures $\mu_2^{\mathrm{pow}}(\ell)$ ($\ell \ge 3$), and quadruple-factorial closed form $3 g_4(r) = 2^{r-3} + \{4,5\}$ ($23/24$ odd obstruction); a Universal Teichmuller-Fermat-Quotient Lifting Theorem for odd primes $p \ge 5$ with mod-$p^2$ discriminant $\Delta \equiv (q_{p,a} - \frac{d}{2a})^2 \pmod p$; and $p = 3$ $3$-to-$1$ lifting ($91/96$ coprime obstruction) eliminating $13813/13824 = 99.920\%$ of integers coprime to $6$ at $k = 6$.

  Second, we prove $(n!_{(k)})^k \ge n!$ ($\forall k,n \ge 1$) and achieve Baker (2004) explicit $abc$ closure across eight families ($1 \le k \le 6$, all $\ell \ge 3$, and $1 \le |a| \le 50$), sharpened by $14.1\times$--$48.5\times$ via Frey-Hellegouarch primitive triples ($n \le 47$ for $k = 1$). Third, for $n! + 1 = x^2$ ($n \ge 8$), we establish the modular geometry of the minimal semistable Frey curve $E_n$ ($N(E_n) = n\#$): AGM periods, Faltings height $\frac{1}{4}\log(n!) - \frac{1}{2}\log\log(64 n!) + O(1)$, an exact $4/6/8$ $2$-power $\mathbb{Q}$-isogeny trichotomy with $c(E_{n,\mathrm{opt}}) = 1$, and an unconditional modular-degree lower bound $\deg(\phi_{n,\mathrm{opt}}) > 1.302 \times 10^{-5} \frac{(n\#)\sqrt{n!}}{\vartheta(n)\log(64 n!)}$, yielding Frey-Murty ($n \le 34$) and Watkins ($n \le 49$) closures. Fourth, a Kunrui Yu $p$-adic + Matveev half-set dichotomy doubles Matveev's constant for $P^+(x^2-1)$ and closes $n \le 19$ under Waldschmidt (2004, Conj. 2.5). Finally, we prove unconditional large-prime-divisor exclusions for gap-$2$ and gap-$4$ pairs ($(5,7)$ unique $(2p-1,2p+1)$ pair; log-free $O(N^{3/4})$ sparsity).
  ```

## Paper 4 — `arxiv_comp.tar.gz` (`paper_comp.tex`, 9 pages)

- **Upload Archive**: `arxiv_comp.tar.gz` (`14,183` bytes, SHA-256: `7364c00c68e6e659f8777cd4cb7e02f779f800018647a062285dc48186148bf9`)
- **Title**:
  ```text
  Brocard's Problem for Double and Multifactorials: Verification to 10^11, Exact 2-adic Obstructions, Effective-abc Closure, and Formalization in Lean 4
  ```
- **Authors**:
  ```text
  Isaac Liu
  ```
- **Primary Category**: `math.NT` (Number Theory)
- **Cross-List Categories**: `cs.LO` (Logic in Computer Science)
- **MSC 2020 Classes**:
  ```text
  11D61, 11Y50 (Primary), 11A07, 68V20 (Secondary)
  ```
- **Comments**:
  ```text
  9 pages, 3 tables. Zero-dependency Lean 4.36.0 formalization and ARM64 modular sieve source code available at https://github.com/tearsofphoenix/brocard
  ```
- **Abstract (arXiv MathJax plain text)**:
  ```text
  We investigate the double-factorial Brocard equation $n!! + 1 = m^2$ together with its $k$-fold multifactorial ($n!_{(k)} + 1 = m^2$), higher-power ($n!! + 1 = m^r$), and shifted ($n!! + a = m^2$) analogues from structural, conditional, computational, and formal-verification perspectives. First, using Gauss's generalization of Wilson's theorem modulo $2^r$, we prove an exact $2$-adic obstruction theorem showing that the survival count of odd residue classes modulo $2^r$ for $n!! + 1 \in \mathbb{Z}_2^2$ satisfies the closed formula $g(r) = 2^{r-5} + (2^{r-4} + 9 + (-1)^{r+1})/3$ for all $r \ge 6$; consequently, exactly $43/48 = 89.583\overline{3}\%$ of all odd positive integers are $2$-adically obstructed from solving $n!! + 1 = m^2$. Analogous periodic local obstructions eliminate $50\%$ of all integers for $n!_{(3)} + 1 = m^2$ (mod $3$), $43.75\%$ for $n!_{(4)} + 1 = m^2$ (mod $16$), and $50\%$ for $n!_{(5)} + 1 = m^2$ (mod $5$).

  Second, combining $(n!!)^2 e^n \ge n^n$ with Rosser-Schoenfeld's explicit prime-counting bounds, we prove explicit conditional closure theorems showing that exhaustive verification up to $N_0 = 10^{11}$ completely closes $n!! + 1 = m^2$ under every $abc$-quality hypothesis $q(a,b,c) \le 1.7176$ (exceeding Reyssat's empirical record $1.62991$) as well as under Baker's explicit $abc$ conjecture (2004), which implies $n \le 34{,}248$. Third, deploying a heterogeneous ARM64 quadratic-residue sieve across $42$ primes exceeding $10^{11}$, we establish that the only solutions to $n!! + 1 = m^2$ in $1 \le n \le 10^{11}$ are $(3,2),(4,3),(5,4),(6,7)$---a $10^6$-fold advance over Terzic (2026). Complete atlases for $k \in \{3,4,5\}$ and $r \in \{3,5,7\}$ to $10^9$ and $1 \le |a| \le 50$ to $10^7$ are also reported, alongside zero-dependency Lean 4.36.0 machine verification with zero sorry.
  ```
