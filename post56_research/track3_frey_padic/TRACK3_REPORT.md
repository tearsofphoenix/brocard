# Parallel Track 3 (Route C) Audit Summary
All symbolic and numerical claims verified in `verify_track3_all.py` (`track3_audit_summary.json`, status `ALL_PASS`).

- **Stage 1 (Frey–Hellegouarch Curve $E_n$)**:
  - Unprimitivized $Y^2 = X(X-(x-1))(X-(x+1))$ has $v_2(c_4)=6$, violating Kraus's $2$-adic integrality condition under $u=2$ ($v_2(c_4')=2 \notin \{0\}\cup\mathbb{Z}_{\ge 3}$); it is the quadratic twist by $-2\varepsilon$ of the primitive Frey curve.
  - Primitive Frey curve $E_n: Y^2 + XY = X^3 + \frac{\varepsilon x - 1}{4} X^2 + \frac{n!}{64} X$ ($\varepsilon = (-1)^{(x-1)/2}$, $n \ge 8$) is globally minimal over $\mathbb{Z}$ with $c_4 = \frac{n!}{4}+1$, $c_6 = \frac{\varepsilon x(n!-8)}{8}$, $\Delta_{\min} = \frac{(n!)^2}{2^{12}}$, $\gcd(c_4, \Delta_{\min}) = 1$, split $\mathrm{I}_{2v_2(n!)-12}$ at $p=2$ ($f_2=1$), $\mathrm{I}_{2v_p(n!)}$ at all odd $p \le n$ ($f_p=1$), and $N(E_n) = n\#$.
  - At $(n,x)=(7,71)$, $E_7^{(0)}: Y^2 = X^3 - 71 X^2 + 1260 X$ is minimal with $\Delta_{\min} = (7!)^2$, Kodaira $\mathrm{I}_1^*$ at $p=2$ ($f_2=3$), $N(E_7^{(0)}) = 840$.
  - $\bar{\rho}_{E_n,\ell}$ is reducible at $\ell=2$ and irreducible at ALL odd primes $\ell \ge 3$ (genus-0 parametrization of $\psi_3$ rules out $\ell=3$ for all $|x|>1$; Mazur torsion + semistability rules out $\ell \ge 5$).
  - Ribet lowered level satisfies $\log N_\ell = (1 - c_\ell + o(1))n$ with $c_\ell = \sum_{k\ge 1} \frac{1}{k\ell(k\ell+1)}$.
  - Frey-triple Baker (2004) cuts $N_{\mathrm{Baker}}(k)$ for $k=1..6$ from $\{663, 14609, 230593, 3084899, 37290016, 420495330\}$ down to $\{47, 830, 10016, 102734, 962141, 8678247\}$.
- **Stage 2 (Coupled Pell / Richaud–Degert & GCD Splitting)**:
  - Exact bijection between coprime 6-tuple GCD splittings and Pell classes $\delta_1 \delta_2 = D_\beta(n) - 1$; principal splits $(1, D; 1, D-1)$ and $(D, 1; D-1, 1)$ are never locally obstructed.
  - Polynomial Richaud–Degert fundamental units exist for even $\beta \in \{2, 4\}$ ($(2n-1, 2)$ and $(n^2-3n+1, 1)$) with Nagell seed bounds $1 \le Y_0 \le \lfloor\sqrt{n-1}\rfloor$ ($\beta=2$) and $1 \le Y_0 < \sqrt{(n-1)(n-2)/2}$ ($\beta=4$), whereas odd $\beta \in \{1, 3\}$ admit none by Schinzel's theorem.
  - Unconditional eliminations: all squares $n=m^2$ and non-Wilson primes $n=p, p-1$ for $\beta=1$; 100% of prime-centered gap-2 pairs $(p-1, p+1)$ ($\forall p \ge 3$) and $43.75\%$ of $n \in [8, 2000]$ via odd prime-power divisors $Q \mid n(n-1)$ exceeding $\Delta_{\max}(n) + \lfloor\sqrt{n-1}\rfloor + 1$.
- **Stage 3 (Short-Interval Wilson Sieve)**:
  - $p \le N$ gives $\mu_p = 1$ ($0\%$ obstruction) for $k=1$ vs positive-density Haar obstruction for $k \ge 2$.
  - $W_j = (j-1)!((j-1)! + (-1)^j)$ is never a square for $j \ge 2$; $p = 563$ is eliminated locally at $563^3$ ($\left(\frac{u_{563}}{563}\right) = -1$); super-exponential conductor growth $4 W_j \asymp 4((j-1)!)^2$ caps analytic character-sum control at $J \ll \log\log N / \log\log\log N$ unconditionally.
