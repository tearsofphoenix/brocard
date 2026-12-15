# Quantitative Audit of the Arakelov Self-Intersection and Arithmetic Kodaira–Spencer Route on $X_0(n\#) \to E_{n,\mathrm{opt}}$

**Branch**: `gemini/frey-tensor-vojta` (isolated from frozen `main @ 636836d`)  
**Verification Script**: `post56_research/frey_tensor_vojta/verify_arakelov_kodaira_spencer.py` (3/3 pure-stdlib stages passing)

## 1. Executive Summary

By Paper 3 (`Theorem 1.7(d)`), any polynomial upper bound $\deg(\phi_{n,\mathrm{opt}}) \le N(E_n)^{17.7694}$ on the optimal modular parametrization $\phi_{n,\mathrm{opt}} : X_0(n\#) \to E_{n,\mathrm{opt}}$ ($N(E_n) = n\#$ squarefree, $c(E_{n,\mathrm{opt}}) = 1$) would close Brocard's equation $n! + 1 = x^2$ unconditionally to $\{4, 5, 7\}$ via the $10^{15}$ sieve. Why do Arakelov intersection theory on the regular Deligne–Rapoport / Katz–Mazur model $\mathcal{X}_0(n\#)/\mathbb{Z}$ and the arithmetic Kodaira–Spencer morphism fail to yield $\deg(\phi_{n,\mathrm{opt}}) \le N^{17.77}$?

Our quantitative audit isolates **three exact obstructions**:

1. **Direction Reversal in 1D Arithmetic Kodaira–Spencer ($d\phi : \phi^*\bar{\omega}_E \hookrightarrow \bar{\omega}_{X_0(N)}(\log \text{cusps})$)**:
   - Arakelov positivity of the arithmetic ramification sheaf $\mathcal{R}_\phi = \operatorname{coker}(d\phi)$ bounds $h_{\mathrm{Fal}}^{\mathrm{Del}}(E_n)$ **from above** in terms of $\frac{1}{2}\log\deg(\phi_{n,\mathrm{opt}}) + O(\log N)$ (Frey's theorem: polynomial modular degree $\implies$ effective Szpiro/$abc$).
   - Reversing this arrow to bound $\log\deg(\phi_{n,\mathrm{opt}})$ **from above** requires an upper bound on $\widehat{\deg}(\mathcal{R}_\phi)$ across all $2g(X_0(n\#)) - 2 \asymp \frac{1}{6}\psi(n\#) \asymp e^n\log n$ horizontal zeros of $f_n(\tau)\,d\tau$ plus vertical supersingular crossings at every prime $p \le n$.
2. **Exponential Genus, $2^{\pi(n)}$ Cusps, and Parabolic Collar Degeneration on $\mathcal{X}_0(n\#)$**:
   - For squarefree $N = n\#$, $X_0(n\#)$ has $2^{\pi(n)}$ cusps and genus $g(X_0(n\#)) = 1 + \frac{\psi(n\#)}{12} - \frac{\nu_2}{4} - \frac{\nu_3}{3} - 2^{\pi(n)-1}$ ($g(X_0(210)) = 41$ at $n = 7$, exploding to $9.725 \times 10^{35}$ at $n = 100$).
   - By Abbes–Ullmo (1997) and Michel–Ullmo (1998), the Arakelov self-intersection of the dualizing sheaf satisfies $(\bar{\omega}_{\mathcal{X}_0(N)}, \bar{\omega}_{\mathcal{X}_0(N)})_{\mathrm{Ar}} \sim 3\,g(X_0(N))\log N \asymp n e^n\log n$. Meanwhile, at the cusp $\infty$ where $a_1(f_n) = 1$, the hyperbolic metric norm $|f_n(\tau)\,d\tau|_{\mathrm{hyp}} = y |f_n(\tau)|$ decays as $y e^{-2\pi y}$; at $E_n$'s own fundamental period aspect ratio $\operatorname{Im}(\tau_{\mathcal{F}}) \sim \frac{\log(64\,n!)}{2\pi} \approx 5.3379 \times 10^{15}$ ($n = 10^{15}$), the collar factor $y e^{-2\pi y} \approx 10^{-1.4566 \times 10^{16}}$ collapses super-exponentially.
3. **Catastrophic Cancelation Between $h_{\mathrm{Fal}}(J_0^{\mathbf{w}}(n\#))$ and $h_{\mathrm{Fal}}(A_{f_n}^\vee)$**:
   - Even after restricting $J_0(n\#)$ to $f_n$'s single Atkin–Lehner abelian subvariety $J_0^{\mathbf{w}}(n\#)$ of dimension $d_{\mathbf{w}}(n\#) \sim \frac{\phi(n\#)}{12 \cdot 2^{\pi(n)}}$, Poincaré reducibility gives an exact sequence $0 \to \Delta_n \to E_{n,\mathrm{opt}} \times A_{f_n}^\vee \to J_0^{\mathbf{w}}(n\#) \to 0$ with $\frac{1}{2}\log\#\Delta_n = \log\deg(\phi_{n,\mathrm{opt}})$.
   - By Faltings' isogeny height formula, $\log\deg(\phi_{n,\mathrm{opt}}) = h_{\mathrm{Fal}}(E_{n,\mathrm{opt}}) + h_{\mathrm{Fal}}(A_{f_n}^\vee) - h_{\mathrm{Fal}}(J_0^{\mathbf{w}}(n\#)) + \delta_{\mathrm{per}}$. Both $h_{\mathrm{Fal}}(J_0^{\mathbf{w}}(n\#))$ and $h_{\mathrm{Fal}}(A_{f_n}^\vee)$ have macroscopic scale $\asymp \frac{1}{2} d_{\mathbf{w}}(n\#)\log(n\#) \asymp n \exp(n - \frac{\log 2}{\log n}n)$. Isolating $17.77\,\log(n\#)$ requires $25.29$ decimal digits of exact cancelation already at $n = 100$, and **$4.256 \times 10^{14}$ decimal digits of exact cancelation at $n = 10^{15}$**.

## 2. Quantitative Benchmark Table (`verify_arakelov_kodaira_spencer.py`)

| Brocard $n$ | Cusps $2^{\pi(n)}$ | Genus $g(X_0(n\#))$ | Arakelov $(\bar{\omega}_{\mathcal{X}_0})^2 \sim 3g\log N$ | AL Jacobian Height Scale $\frac{1}{2}d_{\mathbf{w}}\log N$ | Target $17.77\log N$ | Required Cancelation Digits |
| :--- | :--- | :--- | :--- | :--- | :--- | :--- |
| $7$ | $16$ | $41$ | $6.58 \times 10^2$ | $5.35 \times 10^0$ | $95.01$ | — (below crossover) |
| $13$ | $64$ | $8{,}033$ | $2.49 \times 10^5$ | $2.97 \times 10^1$ | $183.20$ | — (below crossover) |
| $19$ | $256$ | $2{,}902{,}913$ | $1.40 \times 10^8$ | $4.34 \times 10^3$ | $285.87$ | $1.18$ digits |
| $29$ | $1{,}024$ | $2{,}090{,}188{,}289$ | $1.42 \times 10^{11}$ | $9.39 \times 10^5$ | $401.42$ | $3.37$ digits |
| $50$ | $32{,}768$ | $2.26 \times 10^{17}$ | $2.77 \times 10^{19}$ | $4.44 \times 10^{12}$ | $727.84$ | $9.79$ digits |
| $100$ | $3.36 \times 10^7$ | $9.73 \times 10^{35}$ | $2.44 \times 10^{38}$ | $2.88 \times 10^{28}$ | $1{,}487.80$ | $25.29$ digits |
| $10^{15}$ | $10^{8.98 \times 10^{12}}$ | $\exp(10^{15}(1+o(1)))$ | $\asymp 10^{15}\exp(10^{15})$ | $\asymp 10^{15}\exp(0.980\times 10^{15})$ | $1.777 \times 10^{16}$ | **$4.256 \times 10^{14}$ digits** |
