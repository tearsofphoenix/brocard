# Ultimate Frontier Direction 2: Minimal Semistable Primorial-Conductor Frey Curve $E_n$ ($N(E_n) = n\#$) — Exact AGM Periods, Complete $2$-Power $\mathbb{Q}$-Isogeny Graph, Unconditional Super-Exponential Modular-Degree Bounds, and Explicit Modular-Degree Closure for $n! + 1 = x^2$

**Date:** 2026-12-12  
**Verification Suite:** `verify_frontier2.py` (6/6 stages passed, `exit code 0`, 45-digit working precision / 450-digit factorial tail precision)  
**Machine-Audited Output:** `frontier2_results.json`

## 1. Setup and Exact Starting Object

Let $(n, x)$ be any integer solution to the classical Brocard–Ramanujan equation
$$n! + 1 = x^2 \qquad (x > 0,\; n \ge 8).$$
Since $n \ge 8$, we have $v_2(n!) \ge v_2(8!) = 7$ and $x$ is odd. Set $\varepsilon := (-1)^{(x-1)/2} \in \{\pm 1\}$, so that $\varepsilon x \equiv 1 \pmod 4$, $v_2(\varepsilon x + 1) = 1$, and $v_2(\varepsilon x - 1) = v_2(n!) - 1 \ge 6$ (hence $64 \mid (\varepsilon x - 1)$ and $64 \mid n!$). By Theorem 1.5(a), Eq. (7) of `paper_padic_baker.tex`, the integral Weierstrass elliptic curve over $\mathbb{Q}$
$$E_n : Y^2 + XY = X^3 + \frac{\varepsilon x - 1}{4} X^2 + \frac{n!}{64} X$$
is globally minimal and semistable at every prime $p$ (including $p = 2$, where $E_n$ reduces to $Y^2 + XY \equiv X^3 \pmod 2$ with split tangent cone $Y(Y + X) = 0$, Kodaira type $\mathrm{I}_{2v_2(n!) - 12}$), with invariants:
$$c_4(E_n) = \frac{n!}{4} + 1, \qquad c_6(E_n) = \frac{\varepsilon x(n! - 8)}{8}, \qquad \Delta_{\min}(E_n) = \left(\frac{n!}{64}\right)^2 > 0,$$
$$\gcd\bigl(c_4(E_n),\, \Delta_{\min}(E_n)\bigr) = 1, \qquad N(E_n) = n\# := \prod_{p \le n} p,$$
$$j(E_n) = \frac{(n!/4 + 1)^3}{(n!/64)^2} = 64\,n! + 768 + \frac{3072}{n!} + \frac{4096}{(n!)^2},$$
and mod-$\ell$ Galois representation $\bar{\rho}_{E_n, \ell} : \operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q}) \to \mathrm{GL}_2(\mathbb{F}_\ell)$ absolutely irreducible for **every odd prime $\ell \ge 3$**.

## 2. Theorem F2.1: Unit-Discriminant $2$-Torsion Splitting, Exact Closed-Form AGM Periods, Fundamental Covolume, and Exact Stable Faltings Height

### Statement of Theorem F2.1

Let $(n, x)$ satisfy $n! + 1 = x^2$ ($x > 0, n \ge 8$) and let $\omega_{\min} = \frac{dX}{2Y + X}$ be the global minimal Néron differential on $E_n$.

1. **(Exact Unit-Discriminant $2$-Torsion Splitting.)** Completing the square on $E_n$ yields the exact polynomial identity
   $$(2Y + X)^2 = 4X^3 + \varepsilon x X^2 + \frac{n!}{16} X = X\left(4X^2 + \varepsilon x X + \frac{x^2 - 1}{16}\right).$$
   The quadratic factor $Q(X) = 4X^2 + \varepsilon x X + \frac{x^2 - 1}{16}$ has exact unit discriminant
   $$\operatorname{disc}(Q) = (\varepsilon x)^2 - 4\cdot 4\cdot\frac{x^2 - 1}{16} = x^2 - (x^2 - 1) = 1,$$
   yielding three $\mathbb{Q}$-rational $2$-torsion $X$-coordinates
   $$e_1^{(0)} = 0, \qquad e_2^{(0)} = \frac{-\varepsilon x - 1}{8} \in \frac{1}{4} + \frac{1}{2}\mathbb{Z}, \qquad e_3^{(0)} = \frac{-\varepsilon x + 1}{8} \in 8\mathbb{Z},$$
   with root spacings $|e_2^{(0)} - e_3^{(0)}| = \frac{1}{4}$ and $|e_1^{(0)} - e_{2,3}^{(0)}| = \frac{x \pm 1}{8}$. Ordered strictly decreasingly $\alpha_1 > \alpha_2 > \alpha_3$:
   - If $\varepsilon = +1$ ($x \equiv 1 \pmod 4$): $(\alpha_1, \alpha_2, \alpha_3) = \bigl(0,\, -\frac{x-1}{8},\, -\frac{x+1}{8}\bigr)$, with $(\alpha_1 - \alpha_3,\, \alpha_1 - \alpha_2,\, \alpha_2 - \alpha_3) = \bigl(\frac{x+1}{8},\, \frac{x-1}{8},\, \frac{1}{4}\bigr)$.
   - If $\varepsilon = -1$ ($x \equiv 3 \pmod 4$): $(\alpha_1, \alpha_2, \alpha_3) = \bigl(\frac{x+1}{8},\, \frac{x-1}{8},\, 0\bigr)$, with $(\alpha_1 - \alpha_3,\, \alpha_1 - \alpha_2,\, \alpha_2 - \alpha_3) = \bigl(\frac{x+1}{8},\, \frac{1}{4},\, \frac{x-1}{8}\bigr)$.

2. **(Exact Closed-Form AGM Periods, $\varepsilon$-Branch Swap, and Non-Asymptotic Bounds.)** Because $\Delta_{\min}(E_n) > 0$, $E_n(\mathbb{R})$ has $2$ connected components and rectangular period lattice $\Lambda(E_n) = \mathbb{Z}\omega_1(E_n) \oplus \mathbb{Z}\omega_2(E_n)$ ($\omega_1(E_n) > 0$, $\omega_2(E_n) \in i\mathbb{R}_{>0}$). Define the two positive branch periods
   $$\Pi_{\mathrm{short}}(x) := \frac{\pi}{\operatorname{AGM}\!\left(\sqrt{\frac{x+1}{8}},\, \sqrt{\frac{x-1}{8}}\right)} = \frac{2\sqrt{2}\,\pi}{\operatorname{AGM}\bigl(\sqrt{x+1},\, \sqrt{x-1}\bigr)},$$
   $$\Pi_{\mathrm{long}}(x) := \frac{\pi}{\operatorname{AGM}\!\left(\sqrt{\frac{x+1}{8}},\, \frac{1}{2}\right)} = \frac{2\sqrt{2}\,\pi}{\operatorname{AGM}\bigl(\sqrt{x+1},\, \sqrt{2}\bigr)}.$$
   Then $(\omega_1(E_n), |\omega_2(E_n)|)$ swap branches according to $\varepsilon = (-1)^{(x-1)/2}$:
   $$\bigl(\omega_1(E_n),\, |\omega_2(E_n)|\bigr) = \begin{cases} \bigl(\Pi_{\mathrm{short}}(x),\, \Pi_{\mathrm{long}}(x)\bigr), & \varepsilon = +1 \;\;(x \equiv 1 \pmod 4), \\[6pt] \bigl(\Pi_{\mathrm{long}}(x),\, \Pi_{\mathrm{short}}(x)\bigr), & \varepsilon = -1 \;\;(x \equiv 3 \pmod 4), \end{cases}$$
   with real BSD volume $\Omega_{\mathrm{BSD}}(E_n) = \int_{E_n(\mathbb{R})} |\omega_{\min}| = 2\omega_1(E_n)$. For all $n \ge 8$, $\Pi_{\mathrm{short}}(x)$ and $\Pi_{\mathrm{long}}(x)$ satisfy the strict non-asymptotic bounds
   $$\frac{2\sqrt{2}\,\pi}{(n! + 1)^{1/4}} \;<\; \Pi_{\mathrm{short}}(x) \;<\; \frac{2\sqrt{2}\,\pi}{(n!)^{1/4}},$$
   $$\frac{2\sqrt{2}\,\log\bigl(8(x + 1)\bigr)}{\sqrt{x + 1}} \;<\; \Pi_{\mathrm{long}}(x) \;<\; \left(1 + \frac{1}{2(x + 1)}\right)\frac{2\sqrt{2}\,\log\bigl(8(x + 1)\bigr)}{\sqrt{x + 1}},$$
   giving the exact asymptotics $\Pi_{\mathrm{short}}(x) = \frac{2\sqrt{2}\,\pi}{\sqrt{x}}\bigl(1 + O(x^{-2})\bigr) \asymp (n!)^{-1/4}$ and $\Pi_{\mathrm{long}}(x) = \frac{2\sqrt{2}\,\log(8x)}{\sqrt{x+1}}\bigl(1 + O(x^{-1})\bigr) \asymp \frac{n\log n}{(n!)^{1/4}}$.
   In **both** cases $\varepsilon \in \{\pm 1\}$, the fundamental lattice covolume $\operatorname{Area}\bigl(\mathbb{C}/\Lambda(E_n)\bigr) = \frac{i}{2}\int_{E_n(\mathbb{C})}\omega_{\min}\wedge\overline{\omega_{\min}} = \omega_1(E_n)|\omega_2(E_n)|$ is completely independent of $\varepsilon$ and satisfies
   $$\frac{8\pi\,\log\bigl(8(x + 1)\bigr)}{(n! + 1)^{1/4}\sqrt{x + 1}} \;<\; \operatorname{Area}\bigl(\mathbb{C}/\Lambda(E_n)\bigr) \;<\; \left(1 + \frac{1}{2(x + 1)}\right)\frac{8\pi\,\log\bigl(8(x + 1)\bigr)}{(n!)^{1/4}\sqrt{x + 1}},$$
   $$\operatorname{Area}\bigl(\mathbb{C}/\Lambda(E_n)\bigr) = \frac{4\pi\,\log(64\,n!)}{\sqrt{n!}}\Bigl(1 + O\bigl((n!)^{-1/2}\bigr)\Bigr) \asymp \frac{n\log n}{\sqrt{n!}}, \qquad \iint_{E_n(\mathbb{C})} \bigl|i\,\omega_{\min}\wedge\overline{\omega_{\min}}\bigr| = 2\operatorname{Area}\bigl(\mathbb{C}/\Lambda(E_n)\bigr).$$

3. **(Exact Asymptotic Stable Faltings Height and Leading Coefficient $\frac{1}{4}$.)** Since $E_n$ is semistable over $\mathbb{Q}$, its stable Faltings height agrees with its Faltings height over $\mathbb{Q}$. Let $\tau_{\mathcal{F}} = i\,\frac{\Pi_{\mathrm{long}}(x)}{\Pi_{\mathrm{short}}(x)} \in \mathfrak{H}$ be the fundamental-domain period ratio ($\tau_{\mathcal{F}} = \omega_2/\omega_1$ for $\varepsilon = +1$, and $\tau_{\mathcal{F}} = -1/(\omega_2/\omega_1)$ for $\varepsilon = -1$) and $\Delta(\tau) = q\prod_{m=1}^\infty (1 - q^m)^{24}$ ($q = e^{2\pi i\tau}$).
   - Under the **Deligne–Faltings–LMFDB normalization**:
     $$h_{\mathrm{Fal}}^{\mathrm{Del}}(E_n) := -\frac{1}{2}\log\operatorname{Area}\bigl(\mathbb{C}/\Lambda(E_n)\bigr) = \frac{1}{12}\Bigl(\log|\Delta_{\min}(E_n)| - \log\bigl|\Delta(\tau_{\mathcal{F}})\operatorname{Im}(\tau_{\mathcal{F}})^6\bigr|\Bigr) - \log(2\pi)$$
     $$= \frac{1}{4}\log(n!) - \frac{1}{2}\log\log(64\,n!) - \frac{1}{2}\log(4\pi) + O\bigl((n!)^{-1/2}\bigr).$$
   - Under the **Silverman–Bost–Mestre normalization** $h_{\mathrm{Fal}}^{\mathrm{Silv}}(E) := h_{\mathrm{Fal}}^{\mathrm{Del}}(E) + \frac{1}{2}\log(2\pi) = \frac{1}{12}\bigl(\log|\Delta_{\min}(E)| - \log|\Delta(\tau_{\mathcal{F}})\operatorname{Im}(\tau_{\mathcal{F}})^6|\bigr) - \frac{1}{2}\log(2\pi)$:
     $$h_{\mathrm{Fal}}^{\mathrm{Silv}}(E_n) = \frac{1}{4}\log(n!) - \frac{1}{2}\log\log(64\,n!) - \frac{1}{2}\log 2 + O\bigl((n!)^{-1/2}\bigr).$$
   In **every** standard normalization, the exact leading coefficient of $\log(n!)$ in $h_{\mathrm{Fal}}(E_n)$ is **$\frac{1}{4}$** (neither $\frac{1}{12}$ nor $\frac{1}{6}$).

### Proof of Theorem F2.1

**Part (1).** Multiplying $Y^2 + XY = X^3 + \frac{\varepsilon x - 1}{4}X^2 + \frac{n!}{64}X$ by $4$ and adding $X^2$ gives $(2Y + X)^2 = 4X^3 + \varepsilon x X^2 + \frac{n!}{16}X$. Substituting $n! = x^2 - 1$ yields $X\bigl(4X^2 + \varepsilon x X + \frac{x^2-1}{16}\bigr)$, whose quadratic factor has discriminant $(\varepsilon x)^2 - 16\cdot\frac{x^2-1}{16} = x^2 - (x^2 - 1) = 1$. Thus the roots are $0$ and $\frac{-\varepsilon x \pm 1}{8}$. Since $\varepsilon x \equiv 1 \pmod 4$ and $64 \mid (\varepsilon x - 1)$, $e_3^{(0)} = \frac{1 - \varepsilon x}{8} \in 8\mathbb{Z}$ whereas $e_2^{(0)} = \frac{-1 - \varepsilon x}{8} \in \frac{1}{4} + \frac{1}{2}\mathbb{Z}$. When $\varepsilon = +1$, $-\frac{x+1}{8} < -\frac{x-1}{8} < 0$; when $\varepsilon = -1$, $0 < \frac{x-1}{8} < \frac{x+1}{8}$, reversing the placement of the $\frac{1}{4}$-gap relative to the $\frac{x-1}{8}$-gap.

**Part (2).** Writing $(2Y + X)^2 = 4(X - \alpha_1)(X - \alpha_2)(X - \alpha_3)$ with $\alpha_1 > \alpha_2 > \alpha_3$, the real locus $E_n(\mathbb{R})$ consists of the bounded oval $X \in [\alpha_3, \alpha_2]$ and the unbounded component $X \in [\alpha_1, \infty)$, while the purely imaginary half-period traverses $X \in [\alpha_2, \alpha_1]$. By Gauss's theorem on complete elliptic integrals of the first kind,
$$\omega_1(E_n) = 2\int_{\alpha_3}^{\alpha_2} \frac{dX}{\sqrt{4(\alpha_1 - X)(\alpha_2 - X)(X - \alpha_3)}} = \frac{\pi}{\operatorname{AGM}\bigl(\sqrt{\alpha_1 - \alpha_3},\, \sqrt{\alpha_1 - \alpha_2}\bigr)},$$
$$|\omega_2(E_n)| = 2\int_{\alpha_2}^{\alpha_1} \frac{dX}{\sqrt{4(\alpha_1 - X)(X - \alpha_2)(X - \alpha_3)}} = \frac{\pi}{\operatorname{AGM}\bigl(\sqrt{\alpha_1 - \alpha_3},\, \sqrt{\alpha_2 - \alpha_3}\bigr)}.$$
Substituting $(\alpha_1 - \alpha_3, \alpha_1 - \alpha_2, \alpha_2 - \alpha_3)$ from Part (1) and factoring $\frac{1}{\sqrt{8}} = \frac{1}{2\sqrt{2}}$ out of $\operatorname{AGM}$ yields the exact formulas for $\Pi_{\mathrm{short}}(x)$ and $\Pi_{\mathrm{long}}(x)$ and the $\varepsilon$-branch swap (note the exact factor **$2\sqrt{2}$** and argument **$8(x+1)$** inside the logarithm: $2\pi\operatorname{Im}(\tau_{\mathcal{F}}) = 2\pi\frac{\Pi_{\mathrm{long}}(x)}{\Pi_{\mathrm{short}}(x)} = 2\log(8x) + O(x^{-1}) = \log(64\,n!) + O((n!)^{-1})$, matching $j(\tau_{\mathcal{F}}) = q^{-1} + 744 + O(q) = 64\,n! + 768 + O((n!)^{-1}) = j(E_n)$).

For the strict non-asymptotic bounds on $\Pi_{\mathrm{short}}(x)$: by strict concavity of $u \mapsto \sqrt{u}$ and AM–GM,
$$(n!)^{1/4} = \bigl((x+1)(x-1)\bigr)^{1/4} = \operatorname{GM}\bigl(\sqrt{x+1},\sqrt{x-1}\bigr) \;<\; \operatorname{AGM}\bigl(\sqrt{x+1},\sqrt{x-1}\bigr) \;<\; \frac{\sqrt{x+1}+\sqrt{x-1}}{2} \;<\; \sqrt{x} = (n! + 1)^{1/4}.$$
Taking reciprocals gives $\frac{2\sqrt{2}\pi}{(n!+1)^{1/4}} < \Pi_{\mathrm{short}}(x) < \frac{2\sqrt{2}\pi}{(n!)^{1/4}}$ for all $n \ge 1$.

For $\Pi_{\mathrm{long}}(x)$: set $k := \sqrt{\frac{2}{x+1}}$. For all $n \ge 8$, $x = \sqrt{n! + 1} \ge \sqrt{40321} > 200.79$, so $k \in (0, 0.1)$ and $\log(4/k) = \frac{1}{2}\log(8(x+1)) > 3.69 > 1$. In Legendre's expansion of the complementary complete elliptic integral $K(\sqrt{1 - k^2}) = \frac{\pi}{2\operatorname{AGM}(1, k)}$,
$$K(\sqrt{1 - k^2}) = \sum_{m=0}^\infty \left(\frac{(2m)!}{2^{2m}(m!)^2}\right)^2 k^{2m}\Bigl(\log(4/k) - h_m\Bigr), \qquad h_0 = 0,\quad h_m = \sum_{j=1}^m \frac{2}{2j(2j-1)}\;\;(m \ge 1).$$
Since $h_m < \sum_{j=1}^\infty \frac{1}{j(2j-1)} = 2\log 2 < 1.39 < \log(4/k)$ for all $m \ge 1$, every term of the series is strictly positive, so $K(\sqrt{1 - k^2}) > \log(4/k)$. In the upper direction, $h_1 = 1$ and $h_m > 1$ for $m \ge 2$, while $\sum_{m=2}^\infty \binom{2m}{m}^2 16^{-m} k^{2m} \log(4/k) < \frac{9}{64} k^4 \frac{\log(4/k)}{1 - k^2} < \frac{1}{4} k^2$ for $k \in (0, 0.1)$, whence $K(\sqrt{1 - k^2}) < \bigl(1 + \frac{k^2}{4}\bigr)\log(4/k) = \bigl(1 + \frac{1}{2(x+1)}\bigr)\frac{1}{2}\log(8(x+1))$. Multiplying by $\frac{4\sqrt{2}}{\sqrt{x+1}}$ proves the stated two-sided inequality for $\Pi_{\mathrm{long}}(x)$.

**Part (3).** On $\mathbb{C}/\Lambda(E_n)$ with $z = u + iv$, $\omega_{\min} = dz$ satisfies $\frac{i}{2}\,dz\wedge d\bar{z} = du\wedge dv$, so $\frac{i}{2}\int_{E_n(\mathbb{C})}\omega_{\min}\wedge\overline{\omega_{\min}} = \operatorname{Area}(\mathbb{C}/\Lambda(E_n))$ and $\iint_{E_n(\mathbb{C})}|i\,\omega_{\min}\wedge\overline{\omega_{\min}}| = 2\operatorname{Area}(\mathbb{C}/\Lambda(E_n))$. From the modular discriminant identity $\Delta_{\min}(E_n) = (2\pi/\omega_{\mathrm{base}})^{12}\Delta(\tau_{\mathcal{F}})$ (where $\omega_{\mathrm{base}} = \Pi_{\mathrm{short}}(x)$) and $\operatorname{Area}(\mathbb{C}/\Lambda(E_n)) = \omega_{\mathrm{base}}^2 \operatorname{Im}(\tau_{\mathcal{F}})$, raising to the $6$-th power gives $\operatorname{Area}(\mathbb{C}/\Lambda(E_n))^6 = (2\pi)^{12}|\Delta(\tau_{\mathcal{F}})|\operatorname{Im}(\tau_{\mathcal{F}})^6 / |\Delta_{\min}(E_n)|$, proving the exact equality of $-\frac{1}{2}\log\operatorname{Area}(\mathbb{C}/\Lambda(E_n))$ with the Deligne modular formula. Crucially,
$$\log|\Delta_{\min}(E_n)| = +2\log(n!) - 12\log 2, \qquad \text{whereas} \qquad \log|\Delta(\tau_{\mathcal{F}})| = -2\pi\operatorname{Im}(\tau_{\mathcal{F}}) + O(q) = -\log(64\,n!) + O\bigl((n!)^{-1}\bigr) < 0.$$
Because $|\Delta(\tau_{\mathcal{F}})| \approx (64\,n!)^{-1} \ll 1$, **subtracting** $\log|\Delta(\tau_{\mathcal{F}})|$ **adds** $+\log(n!) + 6\log 2$:
$$\frac{1}{12}\Bigl(\log|\Delta_{\min}(E_n)| - \log|\Delta(\tau_{\mathcal{F}})|\Bigr) = \frac{(2\log(n!) - 12\log 2) - (-\log(n!) - 6\log 2)}{12} + O\bigl((n!)^{-1}\bigr) = \frac{3\log(n!) - 6\log 2}{12} + O\bigl((n!)^{-1}\bigr) = \frac{1}{4}\log(n!) - \frac{1}{2}\log 2 + O\bigl((n!)^{-1}\bigr).$$
Including $-\frac{1}{2}\log\operatorname{Im}(\tau_{\mathcal{F}}) - \log(2\pi) = -\frac{1}{2}\log\log(64\,n!) - \frac{1}{2}\log(2\pi) + O((n!\log n!)^{-1})$ yields $h_{\mathrm{Fal}}^{\mathrm{Del}}(E_n) = \frac{1}{4}\log(n!) - \frac{1}{2}\log\log(64\,n!) - \frac{1}{2}\log(4\pi) + O((n!)^{-1/2})$ (independently matching $-\frac{1}{2}\log\bigl(\frac{4\pi\log(64\,n!)}{\sqrt{n!}}\bigr)$ and Silverman's $j$-height relation $\frac{1}{12}h(j(E_n)) = \frac{1}{12}\log(c_4(E_n)^3) = \frac{3}{12}\log(n!) + O(1) = \frac{1}{4}\log(n!) + O(1)$). $\blacksquare$

| Test $x$ | $\varepsilon$ | $\omega_1(E_n)$ (32 digits) | $|\omega_2(E_n)|$ (32 digits) | $\operatorname{Area}(\mathbb{C}/\Lambda(E_n))$ | Quadrature vs AGM Error | $h_{\mathrm{Fal}}^{\mathrm{Del}}(E_n)$ |
|---:|:---:|---:|---:|---:|---:|---:|
| $127$ | $-1$ | `1.737723728748409755888593315061` | `0.788493385607906571062201526614` | `1.370183666132029095184489591048` | `1.75e-46` | `-0.15747287086600043` |
| $129$ | $+1$ | `0.782356877200519184189786315290` | `1.728091116120667303462886401530` | `1.351983969126125047503368589147` | `8.76e-47` | `-0.15078656019762139` |
| $1279999$ | $-1$ | `0.040354544254314396164513723587` | `0.007853984701938755320968612782` | `0.000316943973227095763864144864` | `4.38e-47` | `4.02839277015799305` |
| $1280001$ | $+1$ | `0.007853978566015603772552021592` | `0.040354516633587486811628049190` | `0.000316943508682116279803331649` | `0.0` | `4.02839350300884236` |

## 3. Theorem F2.2: Complete $2$-Power $\mathbb{Q}$-Isogeny Class Classification, Exact Minimal Invariants, Optimal Covolume Ratio, and Manin Constant $c(E_{n,\mathrm{opt}}) = 1$

### Statement of Theorem F2.2

Let $(n, x)$ satisfy $n! + 1 = x^2$ ($x > 0, n \ge 8$), and let $\mathcal{G}(E_n)$ denote the $\mathbb{Q}$-isogeny graph of $E_n$ (whose vertices are $\mathbb{Q}$-isomorphism classes of elliptic curves over $\mathbb{Q}$ isogenous to $E_n$, and whose edges are cyclic $\mathbb{Q}$-isogenies of prime degree).

1. **(Pure $2$-Power Cyclic Isogeny Degrees.)** Every cyclic $\mathbb{Q}$-isogeny $\psi : E_n \to E'$ has degree $\deg(\psi) = 2^k$ for some $k \in \{0, 1, 2, 3\}$, and the maximal cyclic $\mathbb{Q}$-isogeny degree between any two curves in $\mathcal{G}(E_n)$ lies in $\{4, 8, 16\}$.
2. **(Exact Trichotomy of $\mathcal{G}(E_n)$ into Sizes $4$, $6$, or $8$ via Fermat Descent.)** Every curve $E' \in \mathcal{G}(E_n)$ has squarefree conductor $N(E') = n\#$ and globally minimal integral Weierstrass invariants $(c_4(E'), \Delta_{\min}(E'))$ satisfying $\gcd\bigl(c_4(E'), \Delta_{\min}(E')\bigr) = 1$, given by dividing the short-model invariants $(c_4^{\mathrm{raw}}, \Delta^{\mathrm{raw}})$ of $Y^2 = X(X^2 + A_2 X + A_4)$ below by $(u^4, u^{12})$ for the unique $2$-adic minimal scaling factor $u \in \{2, 4, 8, 16\}$:
   - **Core Star ($4$ curves, always present for all $n \ge 8$):**
     - $E_n$ (center, $E_n(\mathbb{Q})[2] \cong (\mathbb{Z}/2\mathbb{Z})^2$, $u = 2$): $c_4 = \frac{n!}{4} + 1$, $\Delta_{\min} = \bigl(\frac{n!}{64}\bigr)^2 > 0$.
     - $E_n^{(1)} := E_n / \langle T_1 \rangle$ ($T_1 = (0,0)$, globally minimal equation $Y^2 + XY = X^3 - \frac{\varepsilon x - 1}{2}X^2 - \frac{\varepsilon x - 1}{4}X - \frac{\varepsilon x - 1}{32}$, $u = 2$): $c_4 = 4\,n! + 1$, $\Delta_{\min} = \frac{n!}{64} > 0$, $\operatorname{Area}(E_n^{(1)}) = \frac{1}{2}\operatorname{Area}(E_n)$. Its non-zero $2$-torsion quadratic has discriminant $4\,n!$, which is never a rational square (by Bertrand's postulate, any prime $p \in (n/2, n]$ has $v_p(n!) = 1$), so $E_n^{(1)}$ is unconditionally a leaf.
     - $E_n^{(-)}$ (quotient by $T_2$ when $\varepsilon = +1$, and by $T_3$ when $\varepsilon = -1$; short parameters $A_2 = \varepsilon(x - 3)$, $A_4 = \bigl(\frac{x+1}{2}\bigr)^2$; $u = 2$ if $\varepsilon = +1$, $u = 4$ if $\varepsilon = -1$): $c_4^{\mathrm{raw}} = 4(x^2 - 30x + 33)$, $\Delta^{\mathrm{raw}} = -8\,n!\,(x + 1)^3 < 0$ ($1$ real component, rhombic lattice), $\operatorname{Area}(E_n^{(-)}) = \frac{1}{2}\operatorname{Area}(E_n)$ ($\varepsilon = +1$) or $2\operatorname{Area}(E_n)$ ($\varepsilon = -1$). Its quadratic discriminant is $-8(x - 1) < 0$, so $E_n^{(-)}$ is unconditionally a leaf.
     - $E_n^{(+)}$ (quotient by $T_3$ when $\varepsilon = +1$, and by $T_2$ when $\varepsilon = -1$; short parameters $A_2 = \varepsilon(x + 3)$, $A_4 = \bigl(\frac{x-1}{2}\bigr)^2$; $u = 4$ if $\varepsilon = +1$, $u = 2$ if $\varepsilon = -1$): $c_4^{\mathrm{raw}} = 4(x^2 + 30x + 33)$, $\Delta^{\mathrm{raw}} = +8\,n!\,(x - 1)^3 > 0$, $\operatorname{Area}(E_n^{(+)}) = 2\operatorname{Area}(E_n)$ ($\varepsilon = +1$) or $\frac{1}{2}\operatorname{Area}(E_n)$ ($\varepsilon = -1$). Its quadratic discriminant is $+8(x + 1) = 16\cdot\frac{x+1}{2}$.
   - **Regime I (Generic: $\frac{x+1}{2} \notin \mathbb{Z}^2$):** $E_n^{(+)}$ is a leaf, so $\#\mathcal{G}(E_n) = \mathbf{4}$ (star graph $K_{1,3}$, maximal cyclic degree $4$), and $\frac{\operatorname{Area}(E')}{\operatorname{Area}(E_n)} \in \bigl\{\frac{1}{2}, 1, 2\bigr\}$.
   - **Regime II (Square: $\frac{x+1}{2} = w^2$ with $w \in \mathbb{Z}_{\ge 2}$ not a square):** $E_n^{(+)}$ acquires $(\mathbb{Z}/2\mathbb{Z})^2$ torsion and splits into two curves at distance $2$ from $E_n$:
     - $E_n^{(+,a)}$ ($A_2 = 2\varepsilon(w^2 - 6w + 1), A_4 = (w + 1)^4$): $c_4^{\mathrm{raw}} = 16(w^4 - 60w^3 + 134w^2 - 60w + 1)$, $\Delta^{\mathrm{raw}} = -1024\,w(w - 1)^2(w + 1)^8 < 0$, quadratic discriminant $-64\,w(w - 1)^2 < 0$ (unconditional leaf).
     - $E_n^{(+,b)}$ ($A_2 = 2\varepsilon(w^2 + 6w + 1), A_4 = (w - 1)^4$): $c_4^{\mathrm{raw}} = 16(w^4 + 60w^3 + 134w^2 + 60w + 1)$, $\Delta^{\mathrm{raw}} = +1024\,w(w - 1)^8(w + 1)^2 > 0$, quadratic discriminant $+64\,w(w + 1)^2$.
     Since $w \notin \mathbb{Z}^2$, $E_n^{(+,b)}$ is a leaf, so $\#\mathcal{G}(E_n) = \mathbf{6}$ (maximal cyclic degree $8$), and $\frac{\operatorname{Area}(E')}{\operatorname{Area}(E_n)} \in \bigl\{\frac{1}{4}, \frac{1}{2}, 1, 2, 4\bigr\}$. (At the boundary Brocard solution $(n, x) = (7, 71)$, $\frac{71+1}{2} = 6^2$ realizes this exact $6$-curve Regime II graph as LMFDB isogeny class `840.j` / Cremona `840j`.)
   - **Regime III (Fourth Power: $\frac{x+1}{2} = z^4$ with $z \in \mathbb{Z}_{\ge 2}$):** $E_n^{(+,b)}$ splits into two final curves at distance $3$ from $E_n$:
     - $E_n^{(+,b1)}$: $c_4^{\mathrm{raw}} = 16(z^8 - 120z^7 + 540z^6 - 840z^5 + 1094z^4 - 840z^3 + 540z^2 - 120z + 1)$, $\Delta^{\mathrm{raw}} = -2048\,z(z^2 + 1)(z - 1)^4(z + 1)^{16} < 0$, quadratic discriminant $-128\,z(z - 1)^4(z^2 + 1) < 0$ (unconditional leaf).
     - $E_n^{(+,b2)}$: $c_4^{\mathrm{raw}} = 16(z^8 + 120z^7 + 540z^6 + 840z^5 + 1094z^4 + 840z^3 + 540z^2 + 120z + 1)$, $\Delta^{\mathrm{raw}} = +2048\,z(z^2 + 1)(z - 1)^{16}(z + 1)^4 > 0$, quadratic discriminant $+128\,z(z + 1)^4(z^2 + 1) = 64(z + 1)^4\bigl[2z(z^2 + 1)\bigr]$.
     Because the Diophantine equation $2z(z^2 + 1) = u^2$ has **no integer solution with $z \ge 2$**, $E_n^{(+,b2)}$ is unconditionally a leaf, so $\#\mathcal{G}(E_n) = \mathbf{8}$ (maximal cyclic degree $16$).
3. **(Optimal Modular Curve $E_{n,\mathrm{opt}}$, Manin Constant $c(E_{n,\mathrm{opt}}) = 1$, and Exact Covolume Ratio.)** The $\Gamma_0(n\#)$-optimal curve $E_{n,\mathrm{opt}}$ lies in $\mathcal{G}(E_n)$ ($4 \le \#\mathcal{G}(E_n) \le 8$), satisfies **unconditionally**
   $$c(E_{n,\mathrm{opt}}) = 1,$$
   and satisfies across all Regimes I–III:
   $$\frac{\operatorname{Area}\bigl(\mathbb{C}/\Lambda(E_{n,\mathrm{opt}})\bigr)}{\operatorname{Area}\bigl(\mathbb{C}/\Lambda(E_n)\bigr)} \in \left\{\frac{1}{8},\, \frac{1}{4},\, \frac{1}{2},\, 1,\, 2,\, 4,\, 8\right\}, \qquad \Bigl|h_{\mathrm{Fal}}(E_{n,\mathrm{opt}}) - h_{\mathrm{Fal}}(E_n)\Bigr| \le \frac{3}{2}\log 2.$$

### Proof of Theorem F2.2

**Part (1).** Suppose $\psi : E_n \to E'$ is a cyclic $\mathbb{Q}$-isogeny and an odd prime $\ell \ge 3$ divides $\deg(\psi)$. Then the unique subgroup $C_\ell \subset \ker(\psi)$ of order $\ell$ is $\operatorname{Gal}(\overline{\mathbb{Q}}/\mathbb{Q})$-invariant, making $\bar{\rho}_{E_n, \ell}$ reducible — contradicting Theorem 1.5(a) of `paper_padic_baker.tex` ($\bar{\rho}_{E_n, \ell}$ is absolutely irreducible for all odd $\ell \ge 3$). Thus every cyclic $\mathbb{Q}$-isogeny in the class of $E_n$ has degree $2^k$.

**Part (2).** Under $(X_0, Y_0) = (4X, 8Y + 4X)$ ($u = 2$), $E_n$ takes the form $Y_0^2 = X_0\bigl(X_0^2 + \varepsilon x X_0 + \frac{n!}{4}\bigr)$ with roots $r_1 = 0$, $r_2 = \frac{1 - \varepsilon x}{2}$, $r_3 = \frac{-1 - \varepsilon x}{2}$. For any curve $Y^2 = X(X^2 + A X + B)$, Vélu's $2$-isogeny quotient by $(0, 0)$ is $Y'^2 = X'\bigl(X'^2 - 2A X' + (A^2 - 4B)\bigr)$, whose new quadratic factor has discriminant $16 B$:
- Quotienting $E_n$ at $r_1 = 0$ ($A = \varepsilon x, A^2 - 4B = 1$) gives $Y'^2 = X'(X'^2 - 2\varepsilon x X' + 1)$; applying $X' = 4X + 1, Y' = 8Y + 4X$ divides cleanly by $64$ (since $64 \mid (\varepsilon x - 1)$) to yield the stated globally minimal model of $E_n^{(1)}$ with $\gcd(c_4, \Delta_{\min}) = \gcd(4\,n! + 1, n!/64) = 1$. Its quadratic discriminant $4(x^2 - 1) = 4\,n!$ cannot be a square because by Bertrand's postulate there exists a prime $p$ with $n/2 < p \le n$, giving $v_p(4\,n!) = 1$.
- Translating $X_0$ to $r_2$ and $r_3$ produces $E_n^{(-)}$ and $E_n^{(+)}$ with quadratic discriminants $-8(x - 1) < 0$ and $+16\cdot\frac{x+1}{2} > 0$. Thus $E_n^{(+)}$ splits further over $\mathbb{Q}$ if and only if $\frac{x+1}{2} = w^2$ ($w \in \mathbb{Z}_{\ge 2}$), in which case its quadratic $X^2 + 2\varepsilon(w^2 + 1)X + (w^2 - 1)^2 = \bigl(X + \varepsilon(w - 1)^2\bigr)\bigl(X + \varepsilon(w + 1)^2\bigr)$ produces $E_n^{(+,a)}$ (discriminant $-64w(w-1)^2 < 0$, dead end) and $E_n^{(+,b)}$ (discriminant $+64w(w+1)^2$).
- In turn, $E_n^{(+,b)}$ splits further if and only if $w = z^2$ ($z \in \mathbb{Z}_{\ge 2}$), in which case $X^2 + 2\varepsilon(z^4 + 6z^2 + 1)X + (z^2 - 1)^4 = \bigl(X + \varepsilon(z - 1)^4\bigr)\bigl(X + \varepsilon(z + 1)^4\bigr)$ produces $E_n^{(+,b1)}$ (discriminant $-128z(z-1)^4(z^2+1) < 0$, dead end) and $E_n^{(+,b2)}$ with discriminant $64(z+1)^4\bigl[2z(z^2+1)\bigr]$.
- Suppose $2z(z^2 + 1) = u^2$ for some integer $z \ge 2$. If $z$ is even, $\gcd(2z, z^2 + 1) = 1$ forces $z^2 + 1 = b^2$, impossible since $z^2 < z^2 + 1 < (z + 1)^2$. If $z$ is odd, $\gcd(z, 2(z^2 + 1)) = 1$ forces $z = a^2$ and $a^4 + 1 = 2b^2$, whence $\bigl(\frac{a^4 - 1}{2}\bigr)^2 + a^4 = b^4$; by Fermat's right-triangle descent, $a^4 - 1 = 0 \implies z = 1$, contradicting $z \ge 2$. Thus **no fifth level exists**, terminating $\mathcal{G}(E_n)$ unconditionally at size $\le 8$.

**Part (3).** Along every $2$-isogeny $\psi : E \to E'$ between semistable curves over $\mathbb{Q}$, $\psi^*(\omega_{\min}(E')) = \kappa\,\omega_{\min}(E)$ with $\kappa \in \{1, 2\}$ ($\kappa = 1$ when $\ker\psi$ is étale on the Néron model at $p = 2$, and $\kappa = 2$ when $\ker\psi \cong \mu_2$ lies in the $2$-adic formal group $\hat{E}(2\mathbb{Z}_2)[2]$), changing $\operatorname{Area}(\mathbb{C}/\Lambda)$ by $\frac{\kappa^2}{2} \in \{\frac{1}{2}, 2\}$ and $h_{\mathrm{Fal}}$ by $\mp\frac{1}{2}\log 2$. Since every vertex of $\mathcal{G}(E_n)$ has distance $\le 3$ from $E_n$, $\operatorname{Area}(E')/\operatorname{Area}(E_n) \in \{2^{-3}, \dots, 2^3\}$. Finally, for the $\Gamma_0(n\#)$-optimal curve $E_{n,\mathrm{opt}}$: Edixhoven (1991, Prop. 2) proves $c(E_{n,\mathrm{opt}}) \in \mathbb{Z}_{\ge 1}$; Mazur (1978, Cor. 4.1), Raynaud (in Abbes–Ullmo 1996, Prop. 3.1: $4 \mid c \implies 4 \mid N$), and Abbes–Ullmo (1996, *Compositio Math.* 103, Thm. A: $p \mid c \implies p \mid N$ and odd $p^2 \nmid N \implies p \nmid c$) restrict $c(E_{n,\mathrm{opt}}) \in \{1, 2\}$ for even squarefree $N = n\#$; and Česnavičius (2018, *Compositio Math.* 154, Thm. 1.1 / Thm. 2.11) proves $\operatorname{ord}_p(c(E_{\mathrm{opt}})) = 0$ whenever $p^2 \nmid N$ for **all** primes $p$ including $p = 2$, establishing $c(E_{n,\mathrm{opt}}) = 1$ unconditionally. $\blacksquare$

## 4. Theorem F2.3: Exact Zagier/Shimura–Watkins Calibration, Unconditional Super-Exponential Lower Bound, and Explicit Modular-Degree Closure

### Statement of Theorem F2.3

Let $f_n \in S_2^{\mathrm{new}}(\Gamma_0(n\#))$ be the normalized weight-$2$ Hecke newform attached to $E_n$ ($n \ge 8$), let $\phi_{n,\mathrm{opt}} : X_0(n\#) \to E_{n,\mathrm{opt}}$ be the optimal modular parametrization, and let $r(f_n)$ be the Ribet–Zagier congruence number of $f_n$.

1. **(Calibrated Zagier & Shimura–Watkins Identities and $(n, x) = (7, 71)$ Identification.)** For any modular elliptic curve $E/\mathbb{Q}$ of conductor $N$ with Petersson norm $\|f_E\|_{\mathrm{Pet}}^2 := \iint_{\Gamma_0(N)\backslash\mathfrak{H}} |f_E(u + iv)|^2\,du\,dv$ and fundamental parallelogram area $\operatorname{Area}(\mathbb{C}/\Lambda(E)) = \frac{i}{2}\int_{E(\mathbb{C})}\omega_{\min}\wedge\overline{\omega_{\min}}$,
   $$\deg(\phi_E)\cdot \operatorname{Area}\bigl(\mathbb{C}/\Lambda(E)\bigr) = c(E)^2 \cdot 4\pi^2\,\|f_E\|_{\mathrm{Pet}}^2$$
   (equivalently $\deg(\phi_E)\cdot \bigl|\int_{E(\mathbb{C})}\omega_{\min}\wedge\overline{\omega_{\min}}\bigr| = c(E)^2\cdot 8\pi^2\,\|f_E\|_{\mathrm{Pet}}^2$). When $N$ is squarefree, $\|f_E\|_{\mathrm{Pet}}^2 = \frac{N}{8\pi^3} L_{\mathrm{mot}}(\operatorname{Sym}^2 f_E, 1)$, so
   $$\deg(\phi_E) = \frac{c(E)^2\,N}{2\pi\,\operatorname{Area}(\mathbb{C}/\Lambda(E))}\,L_{\mathrm{mot}}(\operatorname{Sym}^2 f_E, 1),$$
   where $L_{\mathrm{mot}}(\operatorname{Sym}^2 f_E, s)$ is normalized with symmetry $s \leftrightarrow 1 - s$ and local factor $(1 - p^{-(s+1)})^{-1}$ at $p \parallel N$.
   At the largest known Brocard solution $(n, x) = (7, 71)$, the curve $Y^2 = X^3 - 71X^2 + 1260X$ has reduced minimal Weierstrass model $[0, 1, 0, -420, 3168]$, **LMFDB label `840.j4` (Cremona label `840j2`)**, conductor $840 = 2^3\cdot 3\cdot 5\cdot 7$ (Kodaira $\mathrm{I}_1^*$ at $p = 2$), torsion $\mathbb{Z}/2\mathbb{Z} \times \mathbb{Z}/4\mathbb{Z}$, Manin constant $1$, and **modular degree $\deg(\phi_{840j2}) = 256$**; its $\Gamma_0(840)$-optimal curve is **LMFDB `840.j5` (Cremona `840j1`)** $[0, 1, 0, -15, 90]$ with **$\deg(\phi_{840j1}) = 128$** and $\|f_{840j}\|_{\mathrm{Pet}}^2 = 3.6396897458954301854235642088688\dots$

2. **(Unconditional Super-Exponential Lower Bound on $\deg(\phi_{n,\mathrm{opt}})$, $\|f_n\|_{\mathrm{Pet}}^2$, and $r(f_n)$.)** Unconditionally for **every** solution to $n! + 1 = x^2$ with $n \ge 8$:
   $$\|f_n\|_{\mathrm{Pet}}^2 \;\ge\; \frac{0.033}{16\pi^3}\,\frac{n\#}{\log(n\#)},$$
   $$r(f_n) \;=\; \deg(\phi_{n,\mathrm{opt}}) \;\ge\; \frac{0.033}{256\pi^2\bigl(1 + \frac{1}{2(x+1)}\bigr)}\,\frac{(n\#)\,(n!)^{1/4}\sqrt{x + 1}}{\log(n\#)\,\log\bigl(8(x + 1)\bigr)} \;>\; 1.302\times 10^{-5}\,\frac{(n\#)\,\sqrt{n!}}{\vartheta(n)\,\log(64\,n!)}.$$
   In terms of $\psi(n\#) = [\mathrm{SL}_2(\mathbb{Z}) : \Gamma_0(n\#)] = (n\#)\prod_{p \le n}\bigl(1 + \frac{1}{p}\bigr) \asymp (n\#)\log n$, this satisfies with explicit exponent $A = 2$:
   $$\deg(\phi_{n,\mathrm{opt}}) \;\gg\; \frac{\psi(n\#)\,\sqrt{n!}}{n^2 (\log n)^2} \;=\; \exp\Bigl(\frac{1}{2}n\log n + \vartheta(n) - \frac{1}{2}n + O(\log n)\Bigr) \;=\; \exp\Bigl(\frac{1}{2}n\log n + \frac{1}{2}n + O\bigl(n\,e^{-c\sqrt{\log n}}\bigr)\Bigr).$$
   *(Remark on AGM gain: Because the unit-discriminant $2$-torsion roots have extreme cuspidal aspect ratio $t \asymp (n!)^{-1/2} \to 0$, Theorem F2.1(b) improves the generic discriminant lower bound $1/\operatorname{Area} \gg |\Delta_{\min}|^{1/6} \asymp (n!)^{1/3}$ of Watkins Lemma 2.1 to $1/\operatorname{Area} \asymp \sqrt{n!}/(n\log n)$, boosting the leading super-exponential growth rate of $\deg(\phi_{n,\mathrm{opt}})$ from $\frac{1}{3}n\log n$ to $\mathbf{\frac{1}{2}n\log n}$.)*

3. **(Explicit Modular-Degree Closure Thresholds $N_{\mathrm{mod}} \ll 10^{15}$ and Exact Unconditional Gap.)** Under any polynomial modular degree bound $\deg(\phi_{E_{\mathrm{opt}}}) \le C_{\deg}\,N(E)^\alpha$, $n! + 1 = x^2$ has **zero solutions** for all $n \ge N_{\mathrm{mod}} + 1$:
   - **Frey–Murty Conjecture ($\alpha = 2, C_{\deg} = 1$):** $n \le \mathbf{34}$ ($n \le 33$ in Generic Regime I; $n \le 38$ for $C_{\deg} = 100$; $n \le 49$ for $C_{\deg} = 10^6$).
   - **Watkins Bound ($\alpha = 7/3, C_{\deg} = 1$):** $n \le \mathbf{49}$ ($n \le 54$ for $C_{\deg} = 100$).
   - **Higher Polynomial Envelopes:** $n \le \mathbf{122}$ for $\deg(\phi_{E_{\mathrm{opt}}}) \le N(E)^3$, and $n \le \mathbf{898}$ for $\deg(\phi_{E_{\mathrm{opt}}}) \le N(E)^4$.
   Combined with the exhaustive sieve up to $10^{15}$ (Epstein–Glickman 2020), this closes $n! + 1 = x^2$ completely to $n \in \{4, 5, 7\}$ under any global bound up to **$\deg(\phi_{E_{\mathrm{opt}}}) \le N(E)^{17.76}$**. Unconditionally, the gap against the best published Hecke-determinant upper bound (Pasten 2024, *J. Number Theory* 254, Thm. 7.2) is:
   $$\frac{1}{2}n\log n + \frac{1}{2}n - O(\log n) \;\le\; \log\deg(\phi_{n,\mathrm{opt}}) \;\le\; \left(\frac{n\#}{12} + \frac{7\cdot 3^{\pi(n)}}{12}\right)\!\left(\vartheta(n) + \frac{4\vartheta(n)}{\log\vartheta(n)}\right) = \frac{1}{12}\,n\,(n\#)\bigl(1 + o(1)\bigr).$$

### Proof of Theorem F2.3

**Part (1).** Pulling back $\frac{i}{2}\omega_{\min}\wedge\overline{\omega_{\min}}$ along $\phi_E : X_0(N) \to E$ where $\phi_E^*(\omega_{\min}) = \pm c(E)\,2\pi i\,f_E(\tau)\,d\tau$ ($\tau = u + iv$, $\frac{i}{2}d\tau\wedge d\bar{\tau} = du\wedge dv$) yields $\deg(\phi_E)\operatorname{Area}(\mathbb{C}/\Lambda(E)) = c(E)^2 \cdot 4\pi^2 \|f_E\|_{\mathrm{Pet}}^2$. By Rankin–Selberg unfolding at squarefree level $N$ (Shimura 1976; Watkins 2004, Eq. (1.1)), $\|f_E\|_{\mathrm{Pet}}^2 = \frac{N}{8\pi^3} L_{\mathrm{mot}}(\operatorname{Sym}^2 f_E, 1)$. Both identities are verified to **34–36 decimal digits** on `11a1`, `14a1`, `15a1`, and `37a1` in `verify_frontier2.py` (Table below) via the exact Lavrik functional-equation kernel $L_{\mathrm{mot}}(\operatorname{Sym}^2 f_E, 1) = 2\sum_{m=1}^\infty \frac{B_m}{m^2}\int_0^\infty (v + 2m/Q)e^{-v^2 - m/(Qv)}\,dv$ ($Q = \frac{N}{2\pi^{3/2}}$).

| Cremona Curve | $N$ | True $\deg(\phi_E)$ | $\operatorname{Area}(\mathbb{C}/\Lambda(E))$ (28 digits) | $L_{\mathrm{mot}}(\operatorname{Sym}^2 f_E, 1)$ (28 digits) | $\|f_E\|_{\mathrm{Pet}}^2$ (28 digits) | Calibration $\|\text{err}\|$ |
|:---|---:|---:|---:|---:|---:|---:|
| `11a1` (`11.a2`) | $11$ | $1$ | `1.8515436234559593177080067118` | `1.0575992445909578493475116523` | `0.0469001478734951878229686258` | `7.67e-36` |
| `14a1` (`14.a6`) | $14$ | $1$ | `2.6262514055820161864978549689` | `1.1786588746080472231348607725` | `0.0665237252389807896635048979` | `4.95e-36` |
| `15a1` (`15.a8`) | $15$ | $1$ | `2.2357017126175291017667427821` | `0.9364885434636464771260345324` | `0.0566309859484024327059855159` | `1.96e-36` |
| `37a1` (`37.a1`) | $37$ | $2$ | `7.3381327407895767390707210033` | `2.4922620442736506784760338218` | `0.3717541475106960502750358486` | `8.95e-34` |

**Part (2).** Since $j(E_n) = \frac{(n!/4 + 1)^3}{(n!/64)^2} \notin \mathbb{Z}$ ($\gcd(n!/4 + 1, n!/64) = 1$ and $n!/64 \ge 630 > 1$ for $n \ge 8$), $E_n$ does not have complex multiplication. By Gelbart–Jacquet (1978), $\operatorname{Sym}^2 f_n$ is a cuspidal automorphic representation of $\mathrm{GL}_3(\mathbb{A}_\mathbb{Q})$, and by Kim–Shahidi (2002) and Bump–Ginzburg (1992), $\zeta(s)^2 L(\operatorname{Sym}^2 f_n, s)^3 L(\operatorname{Sym}^4 f_n, s)$ has a double pole at $s = 1$ and no Siegel zero on $[1 - \delta/\log(N^{(2)}/96),\, 1)$ with $\delta = \frac{2(5 - 2\sqrt{6})}{5} \approx 0.040408$ (Goldfeld–Hoffstein–Lieman 1994, *Ann. of Math.* 140, Appendix; made completely explicit in Watkins 2004, `arXiv:math/0408126`, Lemmas 3.1 & 3.3 for all $N^{(2)} \ge 142$). Because $n \ge 8$ implies $N = n\# \ge 8\# = 210$ and $N^{(2)} = N^2 \ge 44{,}100 \gg 142$, Watkins Lemma 3.3 applies unconditionally to every $n \ge 8$:
$$L_{\mathrm{mot}}(\operatorname{Sym}^2 f_n, 1) \;\ge\; \frac{0.033}{\log N^{(2)}} \;=\; \frac{0.033}{2\log(n\#)}.$$
Combining this with $c(E_{n,\mathrm{opt}}) = 1$ (Theorem F2.2(3)), $\operatorname{Area}(\mathbb{C}/\Lambda(E_{n,\mathrm{opt}})) \le 8\operatorname{Area}(\mathbb{C}/\Lambda(E_n))$ (Theorem F2.2(3)), and the upper bound on $\operatorname{Area}(\mathbb{C}/\Lambda(E_n))$ from Theorem F2.1(2) gives the explicit lower bound on $\deg(\phi_{n,\mathrm{opt}})$. Furthermore, by Cojocaru–Kani (2004, *Acta Arith.* 114, Thm. 1.1) we have $\deg(\phi_{n,\mathrm{opt}}) \mid r(f_n)$, and since $\operatorname{ord}_p(n\#) \le 1$ for every prime $p$, Agashe–Ribet–Stein (2012, Thm. 2.1) yields $\operatorname{ord}_p(r(f_n)) = \operatorname{ord}_p(\deg(\phi_{n,\mathrm{opt}}))$ for all primes $p$, i.e., $r(f_n) = \deg(\phi_{n,\mathrm{opt}})$.

**Part (3).** Comparing the explicit unconditional lower bound of Part (2) against $\log(C_{\deg} N^\alpha) = \log C_{\deg} + \alpha\,\vartheta(n)$ via exact prime summation for $8 \le n \le 2500$ (`verify_frontier2.py`, Stage 6) and Rosser–Schoenfeld's bounds $\vartheta(n) < 1.01624\,n$, $\log(n!) \ge n(\log n - 1)$ on $n \ge 2000$ (where $\frac{1}{2}(\log 2000 - 1) = 3.30 > 3\times 1.01624$ ensures strict monotonicity for all $\alpha \le 4$) establishes every threshold in the table below.

| Modular Degree Hypothesis | Exponent $\alpha$ | Constant $C_{\deg}$ | Covolume Cap | Max Surviving $N_{\mathrm{mod}}$ | Zero Solutions For | Closed by $10^{15}$ Sieve? |
|:---|---:|---:|---:|---:|---:|:---:|
| Frey–Murty $N^2$ (Universal Regimes I–III) | $2$ | $1$ | $8\times$ | **$34$** | $n \ge 35$ | Yes ($\{4, 5, 7\}$) |
| Frey–Murty $N^2$ (Generic Regime I) | $2$ | $1$ | $2\times$ | **$33$** | $n \ge 34$ | Yes ($\{4, 5, 7\}$) |
| Frey–Murty $100\,N^2$ | $2$ | $100$ | $8\times$ | **$38$** | $n \ge 39$ | Yes ($\{4, 5, 7\}$) |
| Frey–Murty $10^6\,N^2$ | $2$ | $10^6$ | $8\times$ | **$49$** | $n \ge 50$ | Yes ($\{4, 5, 7\}$) |
| Watkins Bound $N^{7/3}$ | $7/3$ | $1$ | $8\times$ | **$49$** | $n \ge 50$ | Yes ($\{4, 5, 7\}$) |
| Watkins Bound $100\,N^{7/3}$ | $7/3$ | $100$ | $8\times$ | **$54$** | $n \ge 55$ | Yes ($\{4, 5, 7\}$) |
| Cubic Envelope $N^3$ | $3$ | $1$ | $8\times$ | **$122$** | $n \ge 123$ | Yes ($\{4, 5, 7\}$) |
| Quartic Envelope $N^4$ | $4$ | $1$ | $8\times$ | **$898$** | $n \ge 899$ | Yes ($\{4, 5, 7\}$) |

| $n$ | $\log_{10}(n\#)$ | $\log_{10}\deg(\phi_{n,\mathrm{opt}})$ Uncond. Lower Bound | $\log_{10}\bigl((n\#)^2\bigr)$ (Frey–Murty) | $\log_{10}\bigl((n\#)^{7/3}\bigr)$ (Watkins) | $\log_{10}\deg$ Uncond. Upper Bound (Pasten 2024) | $\log_{10}\deg$ Uncond. Upper Bound (von Känel 2014) |
|---:|---:|---:|---:|---:|---:|---:|
| $8$ | `2.322` | `-1.856` | `4.644` | `5.419` | `509.108` | `1303.80` |
| $15$ | `4.478` | `3.434` | `8.955` | `10.448` | `35584.2` | `693143` |
| $34$ | `11.302` | `22.572` | `22.604` | `26.372` | `4.20747e+11` | `2.94958e+13` |
| $35$ | `11.302` | **`23.327`** | `22.604` | `26.372` | `4.20747e+11` | `2.94958e+13` |
| $49$ | `17.789` | `40.813` | `35.578` | `41.507` | `1.89359e+18` | `2.24015e+20` |
| $50$ | `17.789` | **`41.651`** | `35.578` | `41.507` | `1.89359e+18` | `2.24015e+20` |
| $100$ | `36.363` | **`106.276`** | `72.726` | `84.846` | `1.32981e+37` | `3.50976e+39` |

## 5. Key References

- A. Abbes and E. Ullmo, *À propos de la conjecture de Manin pour les courbes elliptiques modulaires*, Compositio Math. **103** (1996), 269–286.
- A. Agashe, K. A. Ribet, and W. A. Stein, *The modular degree, congruence primes, and multiplicity one*, in *Number Theory, Analysis and Geometry: In Memory of Serge Lang*, Springer, 2012, 19–49.
- K. Česnavičius, *The Manin constant in the semistable case*, Compositio Math. **154** (2018), 1889–1920.
- A. C. Cojocaru and E. Kani, *The modular degree and the congruence number of a weight 2 cusp form*, Acta Arith. **114** (2004), 159–167.
- B. Edixhoven, *On the Manin constants of modular elliptic curves*, Progr. Math. **89** (1991), 25–39.
- É. Gaudron and G. Rémond, *Théorème des périodes et degrés minimaux d'isogénies*, Comment. Math. Helv. **89** (2014), 343–403.
- S. Gelbart and H. Jacquet, *A relation between automorphic forms on $\mathrm{GL}(2)$ and $\mathrm{GL}(3)$*, Ann. Sci. Éc. Norm. Supér. (4) **11** (1978), 471–542.
- D. Goldfeld, J. Hoffstein, and D. Lieman, *Appendix: An effective zero-free region*, Ann. of Math. (2) **140** (1994), 177–181.
- M. A. Kenku, *On the number of $\mathbb{Q}$-isomorphism classes of elliptic curves in each $\mathbb{Q}$-isogeny class*, J. Number Theory **15** (1982), 199–202.
- M. R. Murty, *Bounds for congruence primes*, Proc. Sympos. Pure Math. **66** (Part 1) (1999), 177–192.
- H. Pasten, *Shimura curves and the $abc$ conjecture*, J. Number Theory **254** (2024), 214–335.
- K. A. Ribet and S. Takahashi, *Parametrizations of elliptic curves by Shimura curves and by classical modular curves*, Proc. Natl. Acad. Sci. USA **94** (1997), 11110–11114.
- R. von Känel, *Modularity and integral points on moduli schemes*, `arXiv:1310.7263v2` (2014).
- M. Watkins, *Computing the modular degree of an elliptic curve*, Experiment. Math. **11** (2002), 487–502.
- M. Watkins, *Explicit lower bounds on the modular degree of an elliptic curve*, `arXiv:math/0408126` (2004).
