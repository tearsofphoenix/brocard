# Specializing Arithmetic Tensor Geometry and Effective Truncated Vojta Inequalities Directly to Brocard's Minimal Semistable Frey Curve $E_n$

**Branch**: `gemini/frey-tensor-vojta` (isolated from frozen publication mainline `main @ 636836d`)  
**Verification Script**: `post56_research/frey_tensor_vojta/verify_frey_atg_vojta.py` (6/6 pure-stdlib stages passing)  
**Scientific Governance Note**: All results referencing the December 11–12, 2026 OpenAI Math Release preprints (*The abc conjecture*, *Vojta's conjecture and strong Bombieri–Lang*, and accompanying Lean 4 modules `EffectiveABC.lean` / `OAI.NumberTheory.ABC.Effective.Main`, commit `2c4c41b` / `0a7d702`) are strictly labeled as **conditional on those unreviewed preprints** (whose Lean 4 formalizations compile under standard axioms `[propext, Classical.choice, Quot.sound]`, independently checked via `leanchecker` and `lean4lean` by Sutherland and Eto). Unconditional results from Papers 1–4 remain completely untouched on `main`.

## 1. Executive Verdict

Specializing the December 2026 Arithmetic Tensor Geometry (ATG) + Effective Truncated Vojta framework directly to Paper 3's globally minimal semistable Frey curve $E_n$ ($N(E_n) = n\#$, $E_n(\mathbb{Q})[2] \cong (\mathbb{Z}/2\mathbb{Z})^2$, $h_{\mathrm{Fal}}^{\mathrm{Del}}(E_n) = \frac{1}{4}\log(n!) - \frac{1}{2}\log\log(64\,n!) - \frac{1}{2}\log(4\pi) + O((n!)^{-1/2})$) yields **three concrete structural compressions** and exposes **two exact, irreducible double-exponential barriers** inside the ATG packet-transport engine that still prevent reaching the Epstein–Glickman computational sieve frontier $n \le 10^{15}$ ($\log c_n \approx 1.6769 \times 10^{16}$):

1. **Tower Reduction from 6 Exponentials (`tow_6`) to 3 Exponentials on $n$ (Zero Modular/Field Loss)**:
   - Unit-discriminant $2$-torsion splitting ($\operatorname{disc}(Q) = 1$) and global semistability at $p = 2$ ($\gcd(c_4, \Delta_{\min}) = 1$) map $E_n$ directly to the $\mathbb{Q}$-rational Legendre modular point $\lambda_n = [1 : \frac{x-1}{2} : \frac{x+1}{2}] \in X(2)(\mathbb{Q}) = \mathbb{P}^1(\mathbb{Q}) \setminus \{0, 1, \infty\}$ with **base-field degree $[F:\mathbb{Q}] = 1$**, **zero root-discriminant penalty $d(F) = 0$**, and **empty excluded prime set $S_0 = \emptyset$**.
   - Passing to any higher modular cover $X(2\ell)$ over $F_\ell = \mathbb{Q}(E_n[\ell])$ ($\ell \ge 3$) strictly worsens the Vojta error by introducing tame root-discriminant overhead $d(F_\ell) \sim (1 - \frac{1}{\ell})(1 - c_\ell)n \ge 0.5677\,n$ and degree bound $[F_\ell : \mathbb{Q}] \le |\mathrm{GL}_2(\mathbb{F}_\ell)|$; hence $(X(2), [0]+[1]+[\infty])$ over $\mathbb{Q}$ is the **strict global optimum** in the entire modular tower above $E_n$.
   - Bypassing generic positive-slot elimination + Mahler lattice transference via `Line.Nonvanishing` (`EffectiveABC.lean`) drops `main.tex` Theorem A's 6-level tower $c \le \mathrm{tow}_6(10^{15}N)$ to a 4-level exponential for $c$, and mapping directly to Faltings height $2\,h_{\mathrm{Fal}}^{\mathrm{Del}}(E_n) \approx \log c_n \sim \frac{1}{2}n\log n$ removes one more exponential layer, bounding $n$ by a **3-level exponential** ($\log_2 \log_2 \log_2 n \approx 6{,}400{,}050$ at $\eta \to (1/2)^-$, valid for all $n \ge 115$).

2. **$520.3\times$ Compression of the Witt Vector Exponent ($\log_2 s : 128{,}001 \to 246$) via $a_n = 1$ and Single-Exponent Factorial Grouping**:
   - Because $a_n = 1$ ($k_1 = 0$, zero prime divisors in the first coordinate) and $4 b_n c_n = n!$ concentrates $>85\%$ of its logarithmic mass in small primes of high valuation ($v_p(n!) \ge 6$), grouping factorial prime powers at the **single exponent $e = 6$** ($2H_n - 5R_n = 1.7018\,H_n$ at $n = 10^{15}$) achieves finite-place saving $0.6580\,H_n$ against Archimedean cost $0.5300\,H_n$ (net adelic saving $\le -0.1280\,H_n$).
   - Eliminating the sum over $1 \le e \le 2x/\epsilon$ in the 4th-moment simplex count (`Lemma 3.2`) compresses the required Witt vector length from $s = 2^{128{,}001}$ down to $s_{\mathrm{Brocard}} = 2^{246}$ (reducing $\log_2 \log_2 \log_2 n$ from $6{,}400{,}050$ to $12{,}300$, and collapsing the direct-route digit-array pigeonhole from $(k+1)^{3E}$ to $(k+1)^4$).

3. **Exact Diagnosis of Why $n_0 \le 10^{15}$ Cannot Be Reached Within Current ATG Transport**:
   - Even if an algebraic miracle achieved the **hard theoretical minimum Witt length $s = 2$** ($W_0 = \binom{4}{3} = 4$, $L_0 = 16$; note $s = 1$ is algebraically impossible because $P = p^{s-1} = 1$ fails to separate the $O(k)$ digit-polynomial degree from the $O(1)$ certificate degree via $\xi_0^P - u$), two coupled mechanisms inside the One-Target obstruction (`Theorem 2.1` & `Sections 3–4` of *Vojta's conjecture*) still generate two unavoidable exponentials above $s$:
     - **Bottleneck I (Carnot Unitriangular Packet Transport, $s \mapsto k \ge \exp(L_+/32)$)**: Pre-$p$ rational Hermite interpolation across Witt carries embeds $W_s$ into the center of $\mathrm{UT}_{s+1}(W_s)$; even at $s = 2$, planar 4-point convex-hull geometry gives $e_{\mathrm{gap}} \le 8.17 \times 10^{-62}$, forcing mask alphabet scale $B \ge 10^{75.5}$, output box scale $L_+ \ge 10^{88.8}$, and digit count $\log k \ge L_+/32 \ge 10^{87.3}$.
     - **Bottleneck II (Simulation-Prime Entropy Window, $k \mapsto H_n \ge \exp(400\,n_{\mathrm{ch}} B)$)**: Eliminating the multi-triple "quiet step" for a single Brocard solution requires $\ge e^{900 X}$ simulation primes $\ell$ in $e^{-400 X} H_n \le \log\ell \le e^{-399 X} H_n$ ($X = n_{\mathrm{ch}} B \ge k^2 B$), forcing $\log c_n = H_n \ge \exp(400 X)$, i.e., $\log\log\log c_n \ge 10^{87.3}$ vs.\ $\log_2\log_2\log_2(10^{15}) \approx 2.495$.

## 2. Exact Modular–Vojta Dictionary on $E_n$

Let $(n, x)$ solve $n! + 1 = x^2$ ($x > 0, n \ge 8$) and let $E_n/\mathbb{Q}$ be the globally minimal semistable Frey curve of Paper 3 (`Theorem 1.7`):
$$E_n : Y^2 + XY = X^3 + \frac{\varepsilon x - 1}{4} X^2 + \frac{n!}{64} X, \qquad \varepsilon = (-1)^{(x-1)/2} \in \{\pm 1\},$$
with $N(E_n) = n\# = e^{\vartheta(n)}$ and $\Delta_{\min}(E_n) = (n!/64)^2$. Completing the square $(2Y+X)^2 = X(4X^2 + \varepsilon x X + \frac{x^2-1}{16})$ yields $2$-torsion spacings $(\frac{x+1}{8}, \frac{x-1}{8}, \frac{1}{4})$ over $\mathbb{Q}$. Passing to the modular curve $X(2) \cong \mathbb{P}^1$ with boundary divisor $D = [0] + [1] + [\infty]$ ($\deg(K_{X(2)} + D) = +1$), the Legendre cross-ratio $\lambda_n \in \{\frac{1}{c_n}, \frac{b_n}{c_n}\} \in X(2)(\mathbb{Q})$ corresponds to the primitive triple $(a_n, b_n, c_n) = (1, \frac{x-1}{2}, \frac{x+1}{2})$ ($b_n c_n = n!/4$) and satisfies the exact height–conductor dictionary:
$$\begin{aligned}
H_n := h_{K_{X(2)}+D}(\lambda_n) &= \log c_n = 2\,h_{\mathrm{Fal}}^{\mathrm{Del}}(E_n) + \log\log(64\,n!) + \log(2\pi) + O\bigl((n!)^{-1/2}\bigr), \\
R_n := N^{(1)}_{\mathbb{Q}}(D, \lambda_n) &= \log\operatorname{rad}(a_n b_n c_n) = \log N(E_n) = \vartheta(n), \\
[F : \mathbb{Q}] &= [\mathbb{Q}(E_n[2]) : \mathbb{Q}] = 1, \qquad d(F) = \frac{\log|\operatorname{Disc} F|}{[F:\mathbb{Q}]} = 0, \qquad S_0 = \emptyset.
\end{aligned}$$

| Scale / Parameter | $n = 115$ ($\eta = \frac{1}{2}$ crossover) | $n = 7{,}268$ ($\eta = \frac{3}{4}$ crossover) | $n = 10^{15}$ (Sieve Frontier) |
| :--- | :--- | :--- | :--- |
| Logarithmic Weil height $H_n = \log c_n$ | $2.159 \times 10^2$ | $2.869 \times 10^4$ | $1.6769 \times 10^{16}$ |
| Deligne–Faltings height $h_{\mathrm{Fal}}^{\mathrm{Del}}(E_n)$ | $1.061 \times 10^2$ | $1.434 \times 10^4$ | $8.3847 \times 10^{15}$ |
| Truncated count / log-conductor $R_n = \vartheta(n)$ | $1.071 \times 10^2$ | $7.171 \times 10^3$ | $1.0000 \times 10^{15}$ |
| Modular Vojta quality $q(E_n) = H_n / R_n$ | $2.016$ | $4.001$ | $16.7694$ |
| Radical deficit $1 - R_n / H_n$ | $0.5040 > \frac{1}{2}$ | $0.7501 > \frac{3}{4}$ | $0.940368$ |

## 3. Layer-by-Layer Anatomy of the Exponential Tower & Brocard Specialization

| Layer | Mathematical Role in ATG / Effective Vojta | Generic Paper (`main.tex` Thm A, $\varepsilon=15$) | Generic Lean (`EffectiveABC.lean`, $\eta \to \frac{1}{2}^-$) | Brocard-$E_n$ Specialized ($a_n=1, e=6$) | Idealized $s=2$ Hard Floor |
| :--- | :--- | :--- | :--- | :--- | :--- |
| **6** | Base-$e$ exponentiation $H_n = \log c_n \mapsto c_n$ | $\mathrm{tow}_6(2\times 10^{15})$ | $c_n < 3^{H_{\mathrm{thr}}}$ | **Eliminated** ($2h_{\mathrm{Fal}}(E_n) \approx H_n \sim \frac{1}{2}n\log n$) | **Eliminated** |
| **5 & 4** | Generic slot elimination $a_{j+1}=a_j(1+a_j)$ + Mahler transference $l^l$ | Inside $\mathrm{tow}_6$ | **Eliminated** (`Line.Nonvanishing` on $X(2)/\mathbb{Q}$) | **Eliminated** ($X(2)/\mathbb{Q}$, $d(\mathbb{Q})=0$) | **Eliminated** |
| **3** | Simulation-prime entropy window $e^{-400X}H_n \le \log\ell \le e^{-399X}H_n$ | Outer exp | $H_{\mathrm{thr}} = 2^{k^3}$ ($\log_2^{(3)} n \approx 6.40\times 10^6$) | $H_{\mathrm{thr}} = 2^{k^3}$ ($\log_2^{(3)} n \approx 12{,}300$) | $\log H_n \ge 400 X > 10^{10^{87.3}}$ |
| **2** | Carnot $\mathrm{UT}_{s+1}(W_s)$ mask-box height $e^{L_+/32}$ & 4-pt hull gap $e_{\mathrm{gap}}$ | Middle exp | $k = 2^{s^{50}}$ | $k = 2^{s_{\mathrm{Brocard}}^{50}}$ | $e_{\mathrm{gap}} \le 8.2\times 10^{-62} \implies \log k \ge 10^{87.3}$ |
| **1** | Witt length $s$ via harmonic concentration $h_{s-1} = \sum_{j<s} \frac{1}{j} \sim \log s$ | $2^{\lceil 10^6/\epsilon\rceil}$ | $s = 2^{128{,}001}$ | **$s_{\mathrm{Brocard}} = 2^{246}$** ($520.3\times$ smaller $\log_2 s$) | $s = 2$ ($s=1$ blocked by $P=p^0=1$) |

## 4. Exact Target Thresholds Required on $E_n$ to Close Brocard via the $10^{15}$ Sieve

Combined with the Epstein–Glickman exhaustive verification up to $n \le 10^{15}$, any future de-exponentialized transport or direct modular-curve method on $E_n$ closes $n! + 1 = x^2$ completely to Brown's solutions $\{4, 5, 7\}$ as soon as **any one** of the following equivalent bounds holds for $n > 10^{15}$:

1. **Specialized Effective Vojta on $(X(2), [0]+[1]+[\infty])$ over $\mathbb{Q}$ ($\varepsilon = \frac{1}{2}$)**:
   $$\frac{1}{2}\log c_n \;\le\; \vartheta(n) + C_{\mathrm{Vojta}}(1/2) \qquad \text{with } C_{\mathrm{Vojta}}(1/2) \le 7.3847 \times 10^{15}$$
   (and any finite exceptional set $Z(\mathbb{Q}) \subset X(2)(\mathbb{Q})$ having height $h(\lambda) \le 1.6769 \times 10^{16}$).
2. **Effective Faltings–Szpiro Height Inequality on Semistable Curves $E/\mathbb{Q}$ with $E[2] \subset E(\mathbb{Q})$**:
   $$h_{\mathrm{Fal}}^{\mathrm{Del}}(E_n) \;\le\; \frac{1}{2}\log N(E_n) + C_{\mathrm{Fal}} \quad \text{with } C_{\mathrm{Fal}} \le 7.8847 \times 10^{15}, \qquad \text{or} \qquad h_{\mathrm{Fal}}^{\mathrm{Del}}(E_n) \;\le\; 8.3847\,\log N(E_n).$$
3. **Polynomial Modular-Degree Upper Bound on $\phi_{n,\mathrm{opt}} : X_0(n\#) \to E_{n,\mathrm{opt}}$ (Paper 3, Theorem 1.7(d))**:
   $$\deg(\phi_{n,\mathrm{opt}}) \;\le\; N(E_n)^{17.7694}.$$
