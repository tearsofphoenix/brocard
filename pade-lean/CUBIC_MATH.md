# Phase 0 Mathematical Audit: Unconditional Formalization of `cubic_jet_repulsion_r_ge_4` and `poly_factorial_r_ge_4_bound_4_5`

This document records the complete Phase 0 mathematical audit of §2 and §3.2 of `paper_jet_kummer.tex` (lines 240–655) against the existing Lean 4 codebase in `pade-lean/PadeLean/` (`JetEndToEnd.lean`, `JetKummerBreakthrough.lean`, `Prop21EndToEnd.lean`, `DetNonzero.lean`, `RankSquare.lean`, `NagataIntegrality.lean`, `TaylorBounds.lean`, `WeightedSiegel.lean`, `PowerSeriesBridge.lean`).

**Audit Verdict**: **ZERO mathematical obstructions found.** Both target theorems `cubic_jet_repulsion_r_ge_4` and `poly_factorial_r_ge_4_bound_4_5` are 100% mathematically true as stated and unconditionally provable in Lean 4 with zero extra hypotheses and zero `axiom`/`opaque`/`native_decide`/`unsafe`.

---

## 0. Exact Target Signatures & Subtle Lean Interface Checks

### 0.1 Character-for-Character Match with `JetEndToEnd.lean`
The target theorem signatures are:
```lean
theorem cubic_jet_repulsion_r_ge_4 (r : ℕ) (hr : 4 ≤ r) :
    ∀ (s_eff : ℕ), 1 ≤ s_eff → ∀ (C_eff : ℝ), 0 < C_eff →
      ∃ (K₀ A₀ N₀ : ℕ), 1 ≤ K₀ ∧ 1 ≤ A₀ ∧
        ∀ (N : ℕ), N₀ ≤ N →
          let M : ℕ := Nat.floor ((N : ℝ) ^ ((1 : ℝ) / 5))
          2 * r ≤ M →
          ∀ (b : Fin K₀) (β : Fin 3 → ℕ),
            StrictMono β →
            (∀ i : Fin 3, r ∣ β i ∧ r ≤ β i ∧ β i ≤ M) →
            let H : ℕ := (N + K₀ - 1) / K₀
            let N_cal : ℕ := N + (b : ℕ) * H
            ∀ A_fib : Finset ℕ,
              (∀ n ∈ A_fib, N_cal ≤ n ∧ n < N_cal + H ∧
                n ∈ depressedSolutions r s_eff 1 C_eff N ∧
                ∀ i : Fin 3, n - β i ∈ depressedSolutions r s_eff 1 C_eff N) →
              (A_fib.card : ℝ) ≤ ((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4)

theorem poly_factorial_r_ge_4_bound_4_5
    (P : Polynomial ℤ) (hdeg4 : 4 ≤ P.natDegree) (s : ℤ) (hs : s ≠ 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ N : ℕ, 1 ≤ N →
      ((polyFactorialSolutions P s N).card : ℝ) ≤ C * (N : ℝ) ^ ((4 : ℝ) / 5)
```

We verified the following Lean-level interface subtleties:
1. **Exact Match with `hrep_cubic` (`JetEndToEnd.lean:1197–1211`)**: Specializing `cubic_jet_repulsion_r_ge_4` at `r = P.natDegree` and `hr = hdeg4` produces `hrep_cubic` in `poly_factorial_r_ge_4_bound_4_5_end_to_end` verbatim, so `poly_factorial_r_ge_4_bound_4_5` has the 2-line zero-`sorry` proof:
   ```lean
   (poly_factorial_r_ge_4_bound_4_5_end_to_end P hdeg4 s hs
     (cubic_jet_repulsion_r_ge_4 P.natDegree hdeg4)).1
   ```
   (Notice `depressedGapSolutions r s_eff 1 2 C_eff N` in `JetEndToEnd.lean:1228` reduces definitionally to `depressedSolutions r s_eff 1 C_eff N` at gap $d = 2$.)
2. **Automatic Subinterval Containment `N ≤ N_cal < 2 * N`**: Although `b : Fin K₀` with ceiling step `H = (N + K₀ - 1) / K₀` could in isolation satisfy `N_cal ≥ 2 * N` when `A_fib = ∅`, any proof by contradiction assumes `((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ 4) < (A_fib.card : ℝ)`. Since `A₀ ≥ 1`, `N ≥ 1`, `M ≥ 1`, the LHS is positive, so `0 < A_fib.card` (`A_fib.Nonempty`). Choosing any witness `n_wit ∈ A_fib` gives `N_cal ≤ n_wit` and `n_wit ∈ depressedSolutions r s_eff 1 C_eff N ⊆ Finset.Ico N (2 * N)`, whence **`N ≤ N_cal < 2 * N` holds automatically** whenever `A_fib` violates the cardinality bound.
3. **Ceiling Step `H = (N + K₀ - 1) / K₀` vs Paper's `⌊N / K₀⌋`**: For $K_0 = 500$ and any $N \in \mathbb{N}$, writing $N = 500 q + \mathrm{rem}$ ($0 \le \mathrm{rem} \le 499$):
   - if $\mathrm{rem} = 0$, $H = q = \lfloor N / 500 \rfloor$, so $n_0 < N_{\mathrm{cal}} + H \implies n_0 \le N_{\mathrm{cal}} + q - 1 < N_{\mathrm{cal}} + \lfloor N/500 \rfloor$;
   - if $\mathrm{rem} \ge 1$, $H = q + 1 = \lfloor N / 500 \rfloor + 1$, so strict inequality $n_0 < N_{\mathrm{cal}} + q + 1$ implies $n_0 \le N_{\mathrm{cal}} + q = N_{\mathrm{cal}} + \lfloor N / 500 \rfloor$.
   Thus in **every** case, $n_0 < N_{\mathrm{cal}} + H \implies n_0 \le N_{\mathrm{cal}} + \lfloor N / 500 \rfloor \le \frac{501}{500} N_{\mathrm{cal}}$ with **zero `+ 1` additive loss**.
4. **Positive Witness `x : ℕ` (`1 ≤ x`) in `depressedSolutions`**: `depressedSolutions r s_eff 1 C_eff N` (`Prop21EndToEnd.lean:11`) already provides `x : ℕ` with `1 ≤ x` and `|(s_eff : ℝ) * (n.factorial : ℝ) - 1 * (x : ℝ) ^ r| ≤ C_eff * (x : ℝ) ^ (r - 2)`, directly compatible with `depressed_witness_properties` (`Prop21EndToEnd.lean:114`) and `lemma23_simultaneous_approx` (`Prop21EndToEnd.lean:180`).
5. **Signed Weighted Siegel Box (`siegel_weighted_box_int`)**: Unlike single-stage `WeightedSiegel.lean` where matrix entries `A v i : ℕ` are non-negative, the three-stage Cubic Jet-Padé elimination has alternating signs across Stages 1–3 (`hat_p_{ν, u₂} ≤ 0`, while `M_{1,i,v}` and `M_{0,v}` combine positive and negative convolutions). Thus for $\tilde{\mathbf{p}} \in \mathcal{B} \subseteq \mathbb{Z}_{\ge 0}^V$, the linear forms $L_{1,i,v}(\tilde{\mathbf{p}})$ and $L_{0,v}(\tilde{\mathbf{p}})$ lie in $[-C_t, C_t] \cap \mathbb{Z}$, which has cardinality $2 C_t + 1 \le 3 C_t$ (matching `(3 C_{1,v})^3 (3 C_{0,v})` in `paper_jet_kummer.tex` line 566).

---

## 1. Explicit Coefficient Bounds $C_1, C_2(r)$ Across All 20 Polynomials $P_{\mathbf{e}}(z)$ (`lem:cubic-jet-init`(b))

Let $k = 3$, $r \ge 4$, $r \le \beta_1 < \beta_2 < \beta_3 \le \mathcal{M}$, $B_i := \beta_i - 1 \in [3, \mathcal{M}-1]$ (in general $1 \le B_i \le \mathcal{M}$), and let $\mathcal{E}_{3,3} = \{\mathbf{e} \in \mathbb{N}^3 : |\mathbf{e}| \le 3\}$ be the 20 cubic exponent tuples (`cubicJet20Exponents`, $|\mathcal{E}_{3,3}| = 1 + 3 + 6 + 10 = 20$).

### 1.1 Degree-Graded Kummer Taylor Bound (`lem:kummer-taylor`, lines 298–311)
For any $\mathbf{e}' \in \mathbb{N}^3$ with $|\mathbf{e}'| = L'$, expanding $\Phi_{\mathbf{e}'}(z) = \prod_{i=1}^3 \omega_{B_i}(z)^{e'_i} = \sum_{\ell=0}^\infty \phi_{\mathbf{e}',\ell} z^\ell \in \mathbb{Q}[\![z]\!]$:
- If $L' = 0$ ($\mathbf{e}' = \mathbf{0}$), $\Phi_{\mathbf{0}}(z) = 1$, so $\phi_{\mathbf{0},0} = 1$, $\phi_{\mathbf{0},\ell} = 0$ ($\ell \ge 1$), satisfying $r^{2\ell}\phi_{\mathbf{0},\ell} \in \mathbb{Z}_{\ge 0}$ and $0 \le \phi_{\mathbf{0},\ell} \le 1 = 2^{0 \cdot \mathcal{M}} (2\mathcal{M})^\ell$ for all $\ell \ge 0$.
- If $L' \ge 1$, $F_{\mathbf{e}'} := \sum_{i=1}^3 e'_i B_i \le L' \mathcal{M}$. Writing $\Phi_{\mathbf{e}'}(z) = \prod_{t=1}^{F_{\mathbf{e}'}} (1 - j_t z)^{-1/r}$ ($1 \le j_t \le \mathcal{M}$), each factor coefficient $c_m j_t^m = (-1)^m \binom{-1/r}{m} j_t^m$ satisfies $r^{2m}(c_m j_t^m) \in \mathbb{Z}_{\ge 0}$ (`negInvBinom_r_sq_int` in `TaylorBounds.lean`) and $0 \le c_m j_t^m \le \mathcal{M}^m$. Cauchy multiplication across the $F_{\mathbf{e}'}$ factors yields:
  $$r^{2\ell} \phi_{\mathbf{e}', \ell} \in \mathbb{Z}_{\ge 0}, \qquad 0 \le \phi_{\mathbf{e}', \ell} \le \mathcal{M}^\ell \cdot \mathrm{starsBars}(F_{\mathbf{e}'}, \ell) \le \mathcal{M}^\ell \cdot 2^{F_{\mathbf{e}'} + \ell} \le 2^{|\mathbf{e}'|\mathcal{M}} (2\mathcal{M})^\ell.$$

Using the sharp degree-graded exponent $|\mathbf{e}'|\mathcal{M}$ (rather than uniform $3\mathcal{M}$ at every stage) ensures that the $2^{\bullet\mathcal{M}}$ powers add telescopically along downward convolution chains ($|\mathbf{e} - \boldsymbol{\nu}| + |\boldsymbol{\nu} - \mathbf{u}_i| + |\mathbf{u}_i| = |\mathbf{e}| = 3$).

### 1.2 Exact Combinatorial Sums and Stage-by-Stage Bounds
Suppose the 10 free Tier-3 cubic polynomials $\widetilde{P}_{\mathbf{e}}(z) = \sum_{m=0}^D \tilde{p}_{\mathbf{e},m} z^m$ ($|\mathbf{e}| = 3$) satisfy $|\tilde{p}_{\mathbf{e},m}| \le X_0 (2\mathcal{M})^m$ ($0 \le m \le D$) with $\tilde{p}_{\mathbf{e},m} \in \mathbb{Z}$:

1. **Tier 3 ($|\mathbf{e}| = 3$, 10 polynomials)**:
   - $\widehat{P}_{\mathbf{e}}(z) := \widetilde{P}_{\mathbf{e}}(z) \in \mathbb{Z}[z]$, so $r^{2v}\hat{p}_{\mathbf{e},v} \in \mathbb{Z}$ and $|\hat{p}_{\mathbf{e},v}| \le X_0 (2\mathcal{M})^v$.
2. **Stage 1 — Tier 2 ($|\boldsymbol{\nu}| = 2$, 6 polynomials)**:
   - For each $|\boldsymbol{\nu}| = 2$ and $0 \le u_2 \le D$:
     $$\hat{p}_{\boldsymbol{\nu}, u_2} := -\sum_{\substack{|\mathbf{e}| = 3 \\ \mathbf{e} \ge \boldsymbol{\nu}}} \binom{\mathbf{e}}{\boldsymbol{\nu}} \sum_{m=0}^{u_2} \tilde{p}_{\mathbf{e}, m}\,\phi_{\mathbf{e}-\boldsymbol{\nu}, u_2 - m}.$$
   - There are exactly $3$ cubic vectors $\mathbf{e} = \boldsymbol{\nu} + \mathbf{u}_j$ ($j \in \{1,2,3\}$) with $\mathbf{e} \ge \boldsymbol{\nu}$, and $\sum_{j=1}^3 \binom{\boldsymbol{\nu} + \mathbf{u}_j}{\boldsymbol{\nu}} = \sum_{j=1}^3 (\nu_j + 1) = |\boldsymbol{\nu}| + 3 = 5$, each having $|\mathbf{e} - \boldsymbol{\nu}| = 1$.
   - Denominators: $r^{2 u_2} \phi_{\mathbf{e}-\boldsymbol{\nu}, u_2 - m} = r^{2m} \cdot \bigl(r^{2(u_2 - m)} \phi_{\mathbf{e}-\boldsymbol{\nu}, u_2 - m}\bigr) \in \mathbb{Z}$ (in fact $r^{2 D} \hat{p}_{\boldsymbol{\nu}, u_2} \in \mathbb{Z}$).
   - Magnitude ($0 \le u_2 \le D$):
     $$|\hat{p}_{\boldsymbol{\nu}, u_2}| \le 5 (D + 1) 2^{\mathcal{M}} X_0 (2\mathcal{M})^{u_2}.$$
3. **Stage 2 — Tier 1 ($|\boldsymbol{\nu}| = 1$, 3 polynomials $\mathbf{u}_1, \mathbf{u}_2, \mathbf{u}_3$)**:
   - For each $i \in \{1, 2, 3\}$ and $v \ge 0$:
     $$M_{1,i,v}(\tilde{\mathbf{p}}) := \sum_{\substack{|\boldsymbol{\nu}| = 2 \\ \nu_i \ge 1}} \nu_i \sum_{u_2=0}^{\min(D,v)} \hat{p}_{\boldsymbol{\nu}, u_2}\,\phi_{\boldsymbol{\nu}-\mathbf{u}_i, v - u_2} + \sum_{\substack{|\mathbf{e}| = 3 \\ e_i \ge 1}} e_i \sum_{m=0}^{\min(D,v)} \tilde{p}_{\mathbf{e},m}\,\phi_{\mathbf{e}-\mathbf{u}_i, v - m}.$$
   - Combinatorial weights:
     - Quadratic sum: $\sum_{|\boldsymbol{\nu}| = 2,\, \nu_i \ge 1} \nu_i = 2 + 1 + 1 = 4$, each with $|\boldsymbol{\nu} - \mathbf{u}_i| = 1$, contributing $\le 4 \cdot (D+1) \cdot 5(D+1) 2^{\mathcal{M}} \cdot 2^{\mathcal{M}} X_0 (2\mathcal{M})^v = 20 (D+1)^2 2^{2\mathcal{M}} X_0 (2\mathcal{M})^v$.
     - Cubic sum: $\sum_{|\mathbf{e}| = 3,\, e_i \ge 1} e_i = \frac{3 \cdot 10}{3} = 10$, each with $|\mathbf{e} - \mathbf{u}_i| = 2$, contributing $\le 10 (D+1) 2^{2\mathcal{M}} X_0 (2\mathcal{M})^v$.
   - Total bound for all $v \ge 0$:
     $$|M_{1,i,v}(\tilde{\mathbf{p}})| \le \bigl(20(D+1)^2 + 10(D+1)\bigr) 2^{2\mathcal{M}} X_0 (2\mathcal{M})^v \le 30 (D+1)^2 2^{2\mathcal{M}} X_0 (2\mathcal{M})^v.$$
   - Denominators: since $2 u_2 + 2(v - u_2) = 2v$, $L_{1,i,v}(\tilde{\mathbf{p}}) := r^{2v} M_{1,i,v}(\tilde{\mathbf{p}}) \in \mathbb{Z}$ for every $\tilde{\mathbf{p}} \in \mathbb{Z}^V$ (and for $0 \le u_1 \le D$, $\hat{p}_{\mathbf{u}_i, u_1} := -M_{1,i,u_1}$ satisfies $r^{2 u_1} \hat{p}_{\mathbf{u}_i, u_1} \in \mathbb{Z}$ and $r^{4D}\hat{p}_{\mathbf{u}_i, u_1} \in \mathbb{Z}$), with
     $$|L_{1,i,v}(\tilde{\mathbf{p}})| \le 30 (D+1)^2 2^{2\mathcal{M}} r^{2v} (2\mathcal{M})^v X_0 \le 200 (D+1)^2 2^{3\mathcal{M}} r^{2v} (2\mathcal{M})^v X_0 = C_{1,v}^{\mathrm{paper}}.$$
4. **Stage 3 — Tier 0 ($\boldsymbol{\nu} = \mathbf{0}$, 1 polynomial)**:
   - For $v \ge 0$:
     $$M_{0,v}(\tilde{\mathbf{p}}) := \sum_{\mathbf{e} \in \mathcal{E}_{3,3} \setminus \{\mathbf{0}\}} \sum_{u=0}^{\min(D,v)} \hat{p}_{\mathbf{e}, u}\,\phi_{\mathbf{e}, v - u}.$$
   - Splitting by $|\mathbf{e}| \in \{1, 2, 3\}$:
     - $3$ linear terms ($|\mathbf{e}| = 1$): $\le 3 \cdot (D+1) \cdot 30(D+1)^2 2^{2\mathcal{M}} \cdot 2^{\mathcal{M}} X_0 (2\mathcal{M})^v = 90 (D+1)^3 2^{3\mathcal{M}} X_0 (2\mathcal{M})^v$.
     - $6$ quadratic terms ($|\mathbf{e}| = 2$): $\le 6 \cdot (D+1) \cdot 5(D+1) 2^{\mathcal{M}} \cdot 2^{2\mathcal{M}} X_0 (2\mathcal{M})^v = 30 (D+1)^2 2^{3\mathcal{M}} X_0 (2\mathcal{M})^v$.
     - $10$ cubic terms ($|\mathbf{e}| = 3$): $\le 10 \cdot (D+1) \cdot 2^{3\mathcal{M}} X_0 (2\mathcal{M})^v$.
   - Total bound for all $v \ge 0$:
     $$|M_{0,v}(\tilde{\mathbf{p}})| \le \bigl(90(D+1)^3 + 30(D+1)^2 + 10(D+1)\bigr) 2^{3\mathcal{M}} X_0 (2\mathcal{M})^v \le 130 (D+1)^3 2^{3\mathcal{M}} X_0 (2\mathcal{M})^v.$$
   - Denominators: since $2u + 2(v - u) = 2v$, $L_{0,v}(\tilde{\mathbf{p}}) := r^{2v} M_{0,v}(\tilde{\mathbf{p}}) \in \mathbb{Z}$ for every $\tilde{\mathbf{p}} \in \mathbb{Z}^V$, with
     $$|L_{0,v}(\tilde{\mathbf{p}})| \le 130 (D+1)^3 2^{3\mathcal{M}} r^{2v} (2\mathcal{M})^v X_0 \le 2000 (D+1)^3 2^{6\mathcal{M}} r^{2v} (2\mathcal{M})^v X_0 = C_{0,v}^{\mathrm{paper}}.$$

### 1.3 Clearing by $r^{6D}$ and Uniform Bound Across All 20 Polynomials
Defining $P_{\mathbf{e}}(z) := r^{6D} \widehat{P}_{\mathbf{e}}(z)$ for all $\mathbf{e} \in \mathcal{E}_{3,3}$:
- Since $r^{2v} \hat{p}_{\mathbf{e},v} \in \mathbb{Z}$ for all $0 \le v \le D$ and $2v \le 2D \le 6D$, every $P_{\mathbf{e}}(z)$ lies in $\mathbb{Z}[z]$ (matching the paper's $r^{6D}$ clearing factor verbatim, with $r^{4D}$ spare integer divisibility).
- Every one of the **20** polynomials $\mathbf{e} \in \mathcal{E}_{3,3}$ and $0 \le v \le D$ satisfies:
  $$\bigl|[z^v] P_{\mathbf{e}}\bigr| \le 130 (D + 1)^3 2^{3\mathcal{M}} r^{6D} X_0 (2\mathcal{M})^v,$$
  because $\max\bigl(1,\; 5(D+1)2^{\mathcal{M}},\; 30(D+1)^2 2^{2\mathcal{M}},\; 130(D+1)^3 2^{3\mathcal{M}}\bigr) = 130(D+1)^3 2^{3\mathcal{M}}$.

---

## 2. Three Separate Factors of the Weighted-Box Pigeonhole Inequality & Explicit $D_0, C_1, C_2$

With $(w_0, w_1, w_2) = (\frac{14}{5}, \frac{19}{10}, 1)$, $\mathcal{O}_2 = D$, $\mathcal{O}_1 = \lfloor \frac{19}{10} D \rfloor$, $\mathcal{O}_0 = \lfloor \frac{14}{5} D \rfloor$, $\varepsilon_0 = \frac{11}{2}$, and $\alpha = \frac{467}{1100}$:
- Number of free cubic variables: $V = 10(D + 1)$ ($10 = \binom{3+2}{2}$ cubic monomials of degree $3$, so $\sum_{\mathbf{e} \in \mathcal{E}_{3,3}^{(3)}} \sum_{m=0}^D m = 10 \cdot \frac{D(D+1)}{2} = 5 D(D+1)$).
- Number of homogeneous constraints beyond degree $D$:
  $$K_1 := \mathcal{O}_1 - D \le \frac{9}{10} D, \qquad K_0 := \mathcal{O}_0 - D \le \frac{9}{5} D, \qquad K := 3 K_1 + K_0 \le \frac{9}{2} D.$$
- Excess degrees of freedom (valid for **all $D \ge 1$**, including floor effects):
  $$V - K = 10(D + 1) - K \ge \frac{11}{2} D + 10 = \varepsilon_0 D + 10 > \frac{9}{2} D \ge K.$$
  In particular, **$K < V - K$** holds strictly for every $D \ge 1$!
- Image weight sum $S_{\mathrm{img}} := 3 \sum_{v=D+1}^{\mathcal{O}_1} v + \sum_{v=D+1}^{\mathcal{O}_0} v$:
  Using $\sum_{v=D+1}^{\mathcal{O}_j} v = \frac{\mathcal{O}_j(\mathcal{O}_j + 1) - D(D+1)}{2} \le \frac{w_j^2 D^2 + w_j D - D^2 - D}{2}$:
  $$2 S_{\mathrm{img}} \le (3 w_1^2 + w_0^2 - 4) D^2 + (3 w_1 + w_0 - 4) D = \frac{1467}{100} D^2 + \frac{9}{2} D.$$

### 2.1 Pure-`ℕ` Choice of $X_0$ Valid for ALL $D \ge 1$ (and Paper Comparison)
Using the sharp bounds $|L_{1,i,v}| \le \widetilde{C}_{1,v} := 30(D+1)^2 2^{2\mathcal{M}} r^{2v}(2\mathcal{M})^v X_0$ and $|L_{0,v}| \le \widetilde{C}_{0,v} := 130(D+1)^3 2^{3\mathcal{M}} r^{2v}(2\mathcal{M})^v X_0$, both are $\le 130(D+1)^3 2^{3\mathcal{M}} r^{2v}(2\mathcal{M})^v X_0$, so $2 \widetilde{C}_{t,v} + 1 \le 3 \widetilde{C}_{t,v} \le 390(D+1)^3 2^{3\mathcal{M}} r^{2v}(2\mathcal{M})^v X_0$.
Set the pure natural-number box scale:
$$X_0 := 390 (D + 1)^3 \cdot 2^{3\mathcal{M}} \cdot r^{4 D} \cdot (2\mathcal{M})^{e_W(D)} \in \mathbb{N}, \qquad e_W(D) := \left\lfloor \frac{467 D + 1099}{1100} \right\rfloor = \left\lceil \frac{467 D}{1100} \right\rceil.$$
Because $K < V - K$, $X_0^V = X_0^K \cdot X_0^{V-K}$ and we factor $X_0^{V-K}$ against the $K$-fold image product factor-by-factor for **every $D \ge 1$**:

1. **Polynomial + $2^{\bullet \mathcal{M}}$ Factor**:
   - With sharp bounds: $\bigl(390(D+1)^3 2^{3\mathcal{M}}\bigr)^K \le \bigl(390(D+1)^3 2^{3\mathcal{M}}\bigr)^{V - K}$ simply because $K \le V - K$!
   - (In the paper's unsharp bounds $3 C_{1,v} = 600(D+1)^2 2^{3\mathcal{M}}\dots$ and $3 C_{0,v} = 6000(D+1)^3 2^{6\mathcal{M}}\dots$, the image $2^{\bullet\mathcal{M}}$ exponent is $(9 K_1 + 6 K_0)\mathcal{M} \le (9\cdot\frac{9}{10} + 6\cdot\frac{9}{5})D\mathcal{M} = \frac{189}{10} D\mathcal{M}$, while the paper's $X_0^{V-K}$ carries $2^{\frac{54}{11}(V-K)\mathcal{M}}$ with $\frac{54}{11}(V-K) \ge \frac{54}{11}(\frac{11}{2} D + 10) = 27 D + \frac{540}{11} > \frac{189}{10} D$, and $(6000(D+1)^3)^K \le (6000(D+1)^3)^{\frac{9}{2}D} < (6000(D+1)^3)^{\frac{9}{11}(V-K)}$!)
2. **$r^{\bullet}$ Factor**:
   - Exact exponent ratio in the paper: $\frac{w_0^2 + 3 w_1^2}{\varepsilon_0} = \frac{\frac{196}{25} + \frac{1083}{100}}{11/2} = \frac{1867/100}{11/2} = \frac{1867}{550} \approx 3.394545 < 4$.
   - Check for all $D \ge 1$ (including floor effects):
     $$2 S_{\mathrm{img}} \le \frac{1467}{100} D^2 + \frac{9}{2} D, \qquad \frac{1867}{550} D(V - K) \ge \frac{1867}{550} D\left(\frac{11}{2} D + 10\right) = \frac{1867}{100} D^2 + \frac{3734}{110} D = \frac{1867}{100} D^2 + \frac{1867}{55} D.$$
     Subtracting: $\frac{1867}{550} D(V - K) - 2 S_{\mathrm{img}} \ge 4 D^2 + \frac{3239}{110} D > 0$ for **every $D \ge 1$**!
   - With our pure-`ℕ` exponent $4 D$: $4 D(V - K) \ge 22 D^2 + 40 D > 2 S_{\mathrm{img}}$ in `ℕ` for **every $D \ge 1$**!
3. **$(2\mathcal{M})^{\bullet}$ Factor**:
   - Exact upper bound on $S_{\mathrm{img}} - 5 D(D + 1)$ for all $D \ge 1$:
     $$S_{\mathrm{img}} - 5 D(D+1) \le \frac{1467}{200} D^2 + \frac{9}{4} D - 5 D^2 - 5 D = \frac{467}{200} D^2 - \frac{11}{4} D = \alpha \varepsilon_0 D^2 - \frac{\varepsilon_0}{2} D.$$
   - Compare against $\alpha D(V - K) \ge \frac{467}{1100} D\left(\frac{11}{2} D + 10\right) = \frac{467}{200} D^2 + \frac{467}{110} D$:
     $$\alpha D(V - K) - \bigl(S_{\mathrm{img}} - 5 D(D+1)\bigr) \ge \left(\frac{467}{110} + \frac{11}{4}\right) D = \frac{1539}{220} D > 0 \quad \forall D \ge 1!$$
   - Since $e_W(D) = \lceil \frac{467 D}{1100} \rceil \ge \alpha D$ in $\mathbb{Q}$, $S_{\mathrm{img}} - 5 D(D+1) < e_W(D)(V - K)$ holds in pure `ℕ` for **every $D \ge 1$**!
   - Consequently:
     $$\prod_{v=D+1}^{\mathcal{O}_1} (2 \widetilde{C}_{1,v} + 1)^3 \prod_{v=D+1}^{\mathcal{O}_0} (2 \widetilde{C}_{0,v} + 1) \le \bigl(390(D+1)^3 2^{3\mathcal{M}} X_0\bigr)^K r^{2 S_{\mathrm{img}}} (2\mathcal{M})^{S_{\mathrm{img}}} \le X_0^V (2\mathcal{M})^{5 D(D+1)} < \prod_{\mathbf{e} \in \mathcal{E}_{3,3}^{(3)}} \prod_{m=0}^D \bigl(X_0 (2\mathcal{M})^m + 1\bigr)$$
     holds strictly in `ℕ` for **every $D \ge 1$ and $\mathcal{M} \ge 1$**!

### 2.2 Explicit Constants $(C_1, C_2(r), D_0)$
Substituting $X_0 = 390(D+1)^3 2^{3\mathcal{M}} r^{4D}(2\mathcal{M})^{e_W(D)}$ into Section 1.3 gives, for **every $D \ge 1$, $\mathcal{M} \ge 1$, all 20 $\mathbf{e} \in \mathcal{E}_{3,3}$, and $0 \le v \le D$**:
$$\bigl|[z^v] P_{\mathbf{e}}\bigr| \le B_{0,\mathbb{N}}(r, \mathcal{M}, D) \cdot (2\mathcal{M})^v, \qquad B_{0,\mathbb{N}}(r, \mathcal{M}, D) := 50700 (D + 1)^6 \cdot 64^{\mathcal{M}} \cdot r^{10 D} \cdot (2\mathcal{M})^{\lfloor (467 D + 1099)/1100 \rfloor}.$$
Using $e_W(D) \le \frac{467}{1100} D + 1$ and $2\mathcal{M} \le 2^{\mathcal{M}}$ (for all $\mathcal{M} \ge 1$, since $2\cdot 1 = 2^1$ and $2\mathcal{M} \le 2^{\mathcal{M}}$ for all $\mathcal{M} \ge 1$!), we have $64^{\mathcal{M}} (2\mathcal{M})^{e_W(D)} \le 128^{\mathcal{M}} \bigl((2\mathcal{M})^{467/1100}\bigr)^D$. This gives two clean closed-form pairs $(C_1, C_2(r), D_0)$:
- **Sharp threshold $D_0 = 22$**: $50700 (D + 1)^6 \le 4^D$ for all $D \ge 22$, yielding
  $$C_1 := 128, \qquad C_2(r) := 4 r^{10}, \qquad D_0 := 22, \qquad B_0 := 128^{\mathcal{M}} \Bigl(4 r^{10} (2\mathcal{M})^{467/1100}\Bigr)^D.$$
- **Universal threshold $D_0 = 1$ (valid for ALL $D \ge 1, \mathcal{M} \ge 1$)**: $50700 (D + 1)^6 \le (2^{23})^D$ for all $D \ge 1$, yielding
  $$C_1^{\mathrm{all}} := 128, \qquad C_2^{\mathrm{all}}(r) := 2^{23} r^{10}, \qquad D_0^{\mathrm{all}} := 1.$$
- *(Note: The paper's unsharp choice $X_0^{\mathrm{paper}}$ in line 564 corresponds to $C_1^{\mathrm{paper}} = 2^{3 + 54/11} = 2^{87/11} \le 256$, $C_2^{\mathrm{paper}}(r) = 2 r^{6 + 1867/550} = 2 r^{5167/550}$, and $2000(D+1)^3(6000(D+1)^3)^{9/11} \le 2^D$ for $D \ge D_0^{\mathrm{paper}} = 54$.)*

In Lean (`CubicJetSiegel.lean` and `CubicJetRepulsion.lean`), we use **`C₁ = 128`, `C₂(r) = 4 * r^10`, `D₀ = 22`** (and also record `B_{0,ℕ}` for all `D ≥ 1`).

---

## 3. Explicit $o(1)$-Free Finite-$N$ Tier 0–3 Inequalities and Concrete $(K_0, A_0, L_{\mathrm{req}}, N_0)$

### 3.1 Verification of Paper's Limiting Rational Exponents
At $\theta = \frac{1}{5}$, $\delta_C = \delta_I = \frac{1}{500}$, $K_0 = 500$, $A_0 = 10500$, $(w_0, w_1, w_2) = (\frac{14}{5}, \frac{19}{10}, 1)$, $\alpha = \frac{467}{1100}$:
- $\ell_0 = \frac{14}{5}\cdot\frac{4}{5} - \left(1 + \frac{1}{500} + \frac{467}{5500}\right) = \frac{12320 - 5978}{5500} = \frac{6342}{5500} > 0$.
- $\ell_1 = \frac{19}{10}\cdot\frac{4}{5} - \frac{5978}{5500} = \frac{8360 - 5978}{5500} = \frac{2382}{5500} > 0$, so
  $$\frac{\ell_1}{\ell_0} = \frac{2382}{6342} = \frac{397}{1057} = \frac{595500}{1585500} > \frac{1 + \delta_I}{3} = \frac{501}{1500} = \frac{529557}{1585500} > \frac{1}{3}.$$
- $\tau_2 = \frac{3(1 + \delta_I)\bigl(\frac{5978}{5500} - \frac{4}{5}\bigr)}{\ell_0} = \frac{3 \cdot \frac{501}{500} \cdot \frac{1578}{5500}}{\frac{6342}{5500}} = \frac{395289}{528500} \approx 0.747945 < 1$.
- $(1 + \delta_I)\chi_3 = \frac{501}{500} \cdot \frac{5978/5500}{6342/5500} = \frac{501 \cdot 2989}{500 \cdot 3171} = \frac{1497489}{1585500} \approx 0.944490 < 1$.

### 3.2 Concrete Pure-`ℕ` Degree Choice $D = \lfloor 8 N_{\mathrm{cal}} / (3 r) \rfloor$
Following `prop22_asymptotic_contradiction_m4` in `Prop21EndToEnd.lean`, observe that the paper's asymptotic ratio $\frac{D}{N_{\mathrm{cal}} / r} \to \frac{3(1 + \delta_I)}{\ell_0} = \frac{3 \cdot 501/500}{6342/5500} = \frac{5511}{2114} \approx 2.606906$, while the Tier-3 ceiling is $\frac{3}{5978/5500} = \frac{8250}{2989} \approx 2.760120$.
Choosing the simple pure-`ℕ` degree
$$D := \frac{8 N_{\mathrm{cal}}}{3 r} \quad (\text{integer division in } \mathbb{N},\; \lambda = \frac{8}{3} \approx 2.666667 \in \left(\frac{5511}{2114}, \frac{8250}{2989}\right))$$
makes all four Taylor tiers decay with strict negative $\frac{N \log N}{r}$-slopes $< -\frac{1}{15}$ simultaneously!

### 3.3 Complete Finite-$N$ Log Budget Across All Four Tiers
Assume $r \ge 4$, $s_{\mathrm{eff}} \ge 1$, $C_{\mathrm{eff}} > 0$, $K_0 = 500$, $A_0 = 10500$, and $N \ge N_0$ where:
$$X_{\min} := \lceil 2 C_{\mathrm{eff}} \rceil + 3, \qquad L_{\mathrm{req}} := 15 r \Bigl(303 + 23 \log(8r) + \log(2 s_{\mathrm{eff}}) + 3 \bigl|\log(2 C_{\mathrm{eff}})\bigr|\Bigr),$$
$$N_0 := \max\Bigl((200 r)^5,\; \max\bigl(\lceil (1 + C_{\mathrm{eff}}) X_{\min}^r \rceil + 1,\; \lceil \exp(L_{\mathrm{req}}) \rceil + 1\bigr)\Bigr).$$
Then for $N \ge N_0$ with $\mathcal{M} = \lfloor N^{1/5} \rfloor$, $L := \log N \ge L_{\mathrm{req}}$, and $K_r := \log(8r) > 3$:
- $\mathcal{M} \ge 200 r \ge 800$, $\mathcal{M}^5 \le N < (\mathcal{M}+1)^5 \le (2\mathcal{M})^5$, $N^{1/5} \le 2\mathcal{M}$, and $L = 5\log(N^{1/5}) \le 5 N^{1/5} \le 10 \mathcal{M}$.
- On any nonempty violating fiber $A_{\mathrm{fib}}$, $N \le N_{\mathrm{cal}} < 2N$, $N_{\mathrm{cal}} \le n_0 \le \frac{501}{500} N_{\mathrm{cal}} < 3N$, $D = \lfloor \frac{8 N_{\mathrm{cal}}}{3r} \rfloor \in [22, 2N]$, and $190 \mathcal{M} \le D$.
- Wronskian degree & multiplicity: $\deg \widetilde{\Delta}_S \le 20 D + 190 \mathcal{M} \le 21 D$, so pigeonhole over $|A_{\mathrm{fib}}| > \frac{10500 N}{\mathcal{M}^4}$ gives $n_0 \in A_{\mathrm{fib}}$ with $a := \operatorname{ord}_{1/n_0} \widetilde{\Delta}_S$ satisfying $500 (a \mathcal{M}) \le D$ and $a + 19 < N^{4/5}$. Moreover, **$a L \le a(10\mathcal{M}) = 10(a\mathcal{M}) \le \frac{D}{50} \le N$**, so $(4 r N_{\mathrm{cal}})^{a + 20}$ contributes **zero** to $D \cdot L$!
- Witness sandwich (`depressed_witness_properties` at $a = 1$, since $n_0 - \beta_i \ge N - \mathcal{M} > (1 + C_{\mathrm{eff}})X_{\min}^r$ — wait: let us check $n_0 - \beta_i > (1 + C_{\mathrm{eff}})X_{\min}^r$! To guarantee $n_0 - \beta_i > (1 + C_{\mathrm{eff}})X_{\min}^r$ even after subtracting $\beta_i \le \mathcal{M} \le N/2$, we simply require $N_0 \ge 2(\lceil (1 + C_{\mathrm{eff}})X_{\min}^r \rceil + 1)$, so $n_0 - \beta_i \ge N - \mathcal{M} \ge N / 2 > (1 + C_{\mathrm{eff}})X_{\min}^r$!):
  - $\frac{1}{2} x_0^r \le s_{\mathrm{eff}} n_0! \le \frac{3}{2} x_0^r$, giving
    $$\log x_0 \le \frac{501}{500 r} N_{\mathrm{cal}} L + \frac{1}{4}\log(2 s_{\mathrm{eff}}) + 2 N, \qquad -\log x_0 \le -\frac{1}{r} N_{\mathrm{cal}} L + N.$$
  - Simultaneous approximation (`lemma23_simultaneous_approx` at $a = 1$): $|\delta_i| = |\omega_{\beta_i - 1}(1/n_0) - p_i / x_0| \le \rho := 2 C_{\mathrm{eff}} (4N)^{\mathcal{M}} / x_0^2$, with $\log\bigl(2 C_{\mathrm{eff}} (4N)^{\mathcal{M}}\bigr) \le |\log(2 C_{\mathrm{eff}})| + 7 N$.
- Individual factor log bounds (with $B_0 = 128^{\mathcal{M}}(4 r^{10}(2\mathcal{M})^{467/1100})^D$, $Z = r^{a+19} n_0^{D + (a+19)\mathcal{M}}$, $B_{\mathrm{mat}} = (4r N_{\mathrm{cal}})^{a+20} 8^{\mathcal{M}} B_0$, $E_j = 320(D+1)(2r N_{\mathrm{cal}})^{a+19} 8^{\mathcal{M}} B_0 (4\mathcal{M}/N_{\mathrm{cal}})^{w_j D}$):
  1. $\log B_0 \le \frac{467}{5500} D L + (12 + 20 K_r) N$.
  2. $\log Z \le \frac{501}{500} D L + (138 + K_r) N$.
  3. $\log B_{\mathrm{mat}} \le \frac{467}{5500} D L + (116 + 22 K_r) N$.
  4. $\log E_j \le \left(\frac{467}{5500} - \frac{4}{5} w_j\right) D L + (143 + 22 K_r) N$ ($j \in \{0, 1, 2\}$).
- Substituting $\frac{8 N_{\mathrm{cal}}}{3r} - 1 \le D \le \frac{8 N_{\mathrm{cal}}}{3r}$ and $N_{\mathrm{cal}} \ge N$ into all four tiers:
  - **Tier 0** ($Z x_0^3 E_0$, dominant slope $-\frac{379}{5500}\frac{N_{\mathrm{cal}} L}{r} < -\frac{1}{15}\frac{N L}{r}$):
    $$\log(Z x_0^3 E_0) \le -\frac{N L}{15 r} + (297 + 23 K_r) N + \log(2 s_{\mathrm{eff}}) \le -3.$$
  - **Tier 1** ($3 Z x_0^3 E_1 \rho$, dominant slope $-\frac{841}{5500}\frac{N_{\mathrm{cal}} L}{r} < -\frac{1}{15}\frac{N L}{r}$):
    $$\log(3 Z x_0^3 E_1 \rho) \le -\frac{N L}{15 r} + (295 + 23 K_r) N + \log(2 s_{\mathrm{eff}}) + |\log(2 C_{\mathrm{eff}})| \le -3.$$
  - **Tier 2** ($6 Z x_0^3 E_2 \rho^2$, dominant slope $-\frac{323}{1375}\frac{N_{\mathrm{cal}} L}{r} < -\frac{1}{15}\frac{N L}{r}$):
    $$\log(6 Z x_0^3 E_2 \rho^2) \le -\frac{N L}{15 r} + (298 + 23 K_r) N + 2 |\log(2 C_{\mathrm{eff}})| \le -3.$$
  - **Tier 3** ($10 Z x_0^3 B_{\mathrm{mat}} \rho^3$, dominant slope $-\frac{419}{4125}\frac{N_{\mathrm{cal}} L}{r} < -\frac{1}{15}\frac{N L}{r}$):
    $$\log(10 Z x_0^3 B_{\mathrm{mat}} \rho^3) \le -\frac{N L}{15 r} + (281 + 23 K_r) N + 3 |\log(2 C_{\mathrm{eff}})| \le -3.$$
- Since $2 \le \exp(1) \implies 8 \le \exp(3) \implies \exp(-3) \le \frac{1}{8} < \frac{1}{4}$, all four tiers are strictly $< \frac{1}{4}$, contradicting $1 \le Z x_0^3 |F^{\langle u \rangle}(1/n_0, \mathbf{Y}_0)|$ via `cubic_jet_eval_taylor_contradiction`!

*(Note on `X_min` threshold in `N₀`: setting `N₀ := max ((200 * r) ^ 5) (max (2 * (Nat.ceil ((1 + C_eff) * (X_min : ℝ) ^ r) + 1)) (Nat.ceil (Real.exp L_req) + 1))` directly mimics `lemma23_simultaneous_approx`, which already takes `((a : ℝ) + C₀) * (X_min : ℝ) ^ r < (N : ℝ)` — wait: `lemma23_simultaneous_approx` takes `n₀ - β ∈ Finset.Ico N (2 * N)` directly because `n₀ - β i ∈ depressedSolutions r s_eff 1 C_eff N` means **`N ≤ n₀ - β i < 2 * N`**!! So `n₀ - β i ≥ N` already holds without even losing `M`! Including `2 * (...)` is even safer and harmless.)*

---

## 4. Independence of $D$ from $n_0$

- Both the paper's formula `(eq:cubic-D)` (`paper_jet_kummer.tex:598`),
  $$D = 1 + \left\lfloor \frac{\log\bigl(4 b^3 c \mathfrak{w}_0 (M_1!)^{3/r}\bigr)}{\log(W_0 / C)} \right\rfloor \quad \bigl(M_1 = \mathcal{N} + \lfloor N / K_0 \rfloor\bigr),$$
  and our explicit `ℕ` specialization $D = \lfloor 8 N_{\mathrm{cal}} / (3 r) \rfloor$ depend **exclusively** on $(r, N, K_0, b, \mathcal{M})$ (and $(s_{\mathrm{eff}}, C_{\mathrm{eff}})$ in the paper's formula) — **never on $n_0$ or $\beta$**!
- Therefore, for fixed $(b, \beta)$, the polynomial tuple $\{P_{\mathbf{e}} \in \mathbb{Z}[z] : \mathbf{e} \in \mathcal{E}_{3,3}\}$ and its support Wronskian $\widetilde{\Delta}_S(z) \in \mathbb{Z}[z] \setminus \{0\}$ are constructed **once** before choosing the low-multiplicity point $n_0 \in A_{\mathrm{fib}}$ via root-multiplicity pigeonhole $\sum_{n \in A_{\mathrm{fib}}} \operatorname{ord}_{1/n} \widetilde{\Delta}_S \le \deg \widetilde{\Delta}_S$.

---

## 5. Integrality, Full-Rank Nonvanishing, and Denominator Clearing ($Z x_0^3 F^{\langle u \rangle}(1/n_0, \mathbf{Y}_0) \in \mathbb{Z} \setminus \{0\}$)

1. **Monomial Integrality $x_0^3 \mathbf{Y}_0^{\mathbf{e}} \in \mathbb{N}_{\ge 1}$**:
   With $x_0 \ge 1$, $p_i := n_0^{\beta_i / r} x_i \ge 1$ ($r \mid \beta_i$), and $Y_{0,i} := p_i / x_0 \in \mathbb{Q}_{>0}$, for every $\mathbf{e} = (e_1, e_2, e_3) \in \mathcal{E}_{3,3}$ we have $|\mathbf{e}| = e_1 + e_2 + e_3 \le 3$, so:
   $$x_0^3 \mathbf{Y}_0^{\mathbf{e}} = x_0^{3 - (e_1 + e_2 + e_3)} p_1^{e_1} p_2^{e_2} p_3^{e_3} \in \mathbb{N}_{\ge 1}.$$
2. **Support Wronskian Order & Row Selection (`u ≤ a + 19`)**:
   Let $S := \{s \in \mathrm{Fin}\,20 : P_{\mathbf{e}_s} \neq 0\}$ have cardinality $q := |S|$. By `lem:cubic-jet-init`(a), at least one cubic polynomial is nonzero, so $1 \le q \le 20$.
   By `lem:kummer-wronskian`(b) (`lemma51_full_rank_submatrix` in `RankSquare.lean:406` applied to `T = polyT r M` and `TA s = kummerPolyTA B M (E_S s)` at $\alpha = 1/n_0$, where $T(1/n_0) = r \prod_{j=1}^{\mathcal{M}}(1 - j/n_0) > 0$ since $\mathcal{M} < N \le n_0$), there exist $q$ strictly increasing derivative orders $0 \le k_0 < \dots < k_{q-1} < a + q$ whose $q \times q$ evaluation matrix $\bigl(P_{\mathbf{e}_s}^{\langle k_j \rangle}(1/n_0)\bigr)_{s,j \in \mathrm{Fin}\,q}$ has nonzero determinant.
   Since $q \le 20$, every selected order $u = k_j$ satisfies:
   $$u < a + q \le a + 20 \iff u \le a + 19.$$
   Applying `support_restricted_lower_bound` (`SupportRestricted.lean:12`) to the positive integer vector $m_s := x_0^{3 - |\mathbf{e}_s|} \prod_{i=1}^3 p_i^{e_{s,i}} \ge 1$ ($s \in S$) yields $j \in \mathrm{Fin}\,q$ (hence $u := k_j \le a + 19$) such that $F^{\langle u \rangle}(1/n_0, \mathbf{Y}_0) \neq 0$.
3. **Denominator Clearing by $Z = r^{a+19} n_0^{D + (a+19)\mathcal{M}}$**:
   By `lem:jet-nagata`(a), for every $\mathbf{e} \in \mathcal{E}_{3,3}$ and $0 \le u \le a + 19$:
   - $r^u P_{\mathbf{e}}^{\langle u \rangle}(z) \in \mathbb{Z}[z]$ with $\deg\bigl(r^u P_{\mathbf{e}}^{\langle u \rangle}\bigr) \le D + u \mathcal{M}$ (via `padeAngle_add_TA` iterating across $F_{\mathbf{e}} = \sum_{i=1}^3 e_i B_i$ single factors or across the $k = 3$ shifts with multiplicities $e_i$, plus `radFactorial_dvd_pow` and `natDegree_padeScaledAngle_le`).
   - Evaluating at $z = 1/n_0$ via `int_poly_eval_one_div_denom` shows $r^u n_0^{D + u\mathcal{M}} P_{\mathbf{e}}^{\langle u \rangle}(1/n_0) \in \mathbb{Z}$.
   - Multiplying by $r^{(a+19) - u} n_0^{((a+19) - u)\mathcal{M}} \in \mathbb{N}$ (valid since $u \le a + 19$) gives $Z P_{\mathbf{e}}^{\langle u \rangle}(1/n_0) \in \mathbb{Z}$ for all $\mathbf{e} \in \mathcal{E}_{3,3}$.
   - Therefore $Z x_0^3 F^{\langle u \rangle}(1/n_0, \mathbf{Y}_0) = \sum_{\mathbf{e} \in \mathcal{E}_{3,3}} \bigl(Z P_{\mathbf{e}}^{\langle u \rangle}(1/n_0)\bigr)\bigl(x_0^3 \mathbf{Y}_0^{\mathbf{e}}\bigr) \in \mathbb{Z} \setminus \{0\}$, hence $1 \le Z x_0^3 \bigl|F^{\langle u \rangle}(1/n_0, \mathbf{Y}_0)\bigr|$.
4. **Verification of $a + 19 < N^{4/5}$**:
   From $500(a\mathcal{M}) \le D \le \frac{16 N}{3 r} \le \frac{4}{3} N$ and $\mathcal{M} \ge \frac{1}{2} N^{1/5}$, we have $a \le \frac{4 N}{1500 \mathcal{M}} \le \frac{8}{1500} N^{4/5}$. Since $N^{4/5} \ge \mathcal{M}^4 \ge 800^4 = 409{,}600{,}000{,}000$, $\frac{8}{1500} N^{4/5} + 19 < N^{4/5}$ holds with massive margin.
