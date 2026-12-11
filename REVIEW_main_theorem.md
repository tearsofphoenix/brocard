# 审稿报告：审查 `paper_draft.tex` 主定理（Theorem 1.1，无条件 $N^{33/34} \to N^{5/6}$）

- **审查对象**：`paper_draft.tex`（Git 提交 `c496969`），重点审查主定理 Theorem 1.1 及其支撑证明 §1–§5（L1–L695）。
- **对照文献**：H. M. Bui, K. Pratt, A. Zaharescu (BPZ), *"Power savings for counting solutions to polynomial-factorial equations"*, *Adv. Math.* **422** (2023), 109021，`arXiv:2204.08423 [math.NT]`（已逐行核对仓库内完整 arXiv TeX 源码 `refs/pow_sav_poly_fac_BPZ.tex`，共 1098 行）。
- **审查范围边界**：本报告仅审定 Theorem 1.1（及 §2–§5 的统一 Padé 框架）。§6–§8 中涉及的系数一致界（Theorem 1.4）、多重阶乘（Theorem 1.5）、双阶乘计算、Frey 曲线与 $abc$ 界（Theorem 1.6）以及结构障碍分析**未纳入本次逐行审定**，状态记为“未审查”。

---

## 1. 一句话结论

**无误**（针对主定理 Theorem 1.1 的完整证明链未发现致命错误或实质性逻辑缺口；文稿仅存在 2 处轻微的论述省略与 4 处不影响 Theorem 1.1 正确性的局部笔误/非主定理区间表述疏漏，详见第 3 节末尾汇总）。

---

## 2. 核心问题：本文究竟在哪一步偏离了 BPZ？为什么 BPZ 认为 $12\sqrt{2}-16 \approx 0.9706$ 是极限，而本文能突破到 $5/6$？

### 2.1 对初步判断的三项逐一核验

1. **初步判断 1（“BPZ 主要使用 $m=1$（数对），本文改用 $m=4$ 元组”）——证伪（BPZ 实际使用 $m=2$）。**
   - 核对 `refs/pow_sav_poly_fac_BPZ.tex`（L90, L214, L288–292）：BPZ 实际使用的是 **$m = 2$（三元组 $n, n-\beta_1, n-\beta_2$，对应 3 个函数 $\omega_0=1, \omega_1, \omega_2$）**。事实上，在 $\kappa = 2$（一般多项式）情形下，$m=1$ 根本无法给出任何非平凡省幂（因为 $\gamma < m+1 = 2 \implies \gamma - 1 < 1$，无法满足 $\chi < \kappa - 1 = 1$）。
   - BPZ 甚至在 §8 Question 5（L1013）中明确意识到可以增大元组阶数 $m$。真正把 BPZ 锁死在 $N^{12\sqrt{2}-16}$ 的，并不是“没有想到增大 $m$”，而是**另外两个叠加瓶颈**（下文详述）。

2. **初步判断 2（“本文用支撑子集 $S$ 加 Lemma 4.2 绕开多函数 Padé 正规性/非零性，最可能藏漏洞”）——经严格核验未发现漏洞，且这确实是核心突破之一。**
   - 传统 Siegel (1949) / Nagata (1995) 框架用于证明**线性无关度**（对任意非零整向量 $\mathbf{h} \in \mathbb{Z}^{m+1}\setminus\{\mathbf{0}\}$ 给下界）：由于 $\mathbf{h}$ 的某些分量可能为 $0$，如果某个 $P_i \equiv 0$，支撑子集上的投影 $\mathbf{h}_S$ 可能恰好全零，因此必须强迫**全支撑** $q = m+1$，这进而要求 Padé 消没阶 $\mathcal{O} > mD + O(\mathcal{M})$，即**强迫 $\varepsilon_0 \in (0, 1)$**。
   - BPZ 在 Lemma 5.5（L729–742）中继承了 $\varepsilon_0 < 1$ 的习惯（有趣的是，BPZ L729–742 在证明全行列式非零时，为了处理 $P_i$ 可能为零的情形，其实已经隐含证明了 $q=2$ 时小行列式非零，但并未将其用于放松 $\varepsilon_0 < 1$）。
   - **为何本文的支撑限制方案没有漏洞？** 在联立有理逼近 $\omega_i(1/n_0) \approx p_i/x$ 中，目标整向量 $\mathbf{p} = (p_0, p_1, \dots, p_m)$ 的**每一个分量都严格为正整数**（$p_0 = x \ge 1$，$p_i = n_0^{\beta_i/r} x_i \ge 1$）。因此对**任意非空**子集 $S \subseteq \{0,\dots,m\}$（$1 \le q \le m+1$，无论 $0 \in S$ 与否），受限向量 $\mathbf{p}_S = (p_{i_1}, \dots, p_{i_q}) \in \mathbb{N}^q$ **自动非零**！这就彻底解除了 $\varepsilon_0 < 1$ 的束缚，释放了完整的 $\varepsilon_0 \in (0, m)$ 区间（在 Theorem 1.1 中取 $\varepsilon_0 = 2$，Padé 阶仅为 $3D$ 而非满阶 $5D$）。

3. **初步判断 3（“Lemma 3.2 加权盒子等价于变量替换 $x \to x/(2\mathcal{M})$，BPZ 很可能已经隐含使用”）——证伪。**
   - **BPZ 并未使用加权盒子，也未使用逐行界**：核对 BPZ Lemma 4.4（L555–557），BPZ 直接在等边立方体上调用 Thue–Siegel 引理（Lemma 4.3），且对所有线性方程 $v \in [D+1, \mathcal{O}]$ 的系数统一取最坏一致上界 $(2\mathcal{M})^{\mathcal{O}}$（见 BPZ L557），得到高度指数
     $$\alpha_{\mathrm{BPZ}}(m, \varepsilon_0) = \frac{(m - \varepsilon_0)(m + 1 - \varepsilon_0)}{\varepsilon_0}.$$
     代入 $m = 2$（$\gamma = 3 - \varepsilon_0$），最大化 $\theta = \frac{\gamma - 2}{\alpha_{\mathrm{BPZ}} + \gamma} = \frac{(1-\varepsilon_0)\varepsilon_0}{(3-\varepsilon_0)(2-\varepsilon_0+\varepsilon_0)} = \frac{\varepsilon_0(1-\varepsilon_0)}{2(3-\varepsilon_0)}$，极大值恰好在 $\varepsilon_0 = 3 - 2\sqrt{2}$ 处取得：
     $$\theta_{\mathrm{BPZ}} = 17 - 12\sqrt{2} \approx 0.029437, \qquad 1 - \theta_{\mathrm{BPZ}} = 12\sqrt{2} - 16 \approx 0.970563.$$
     这就是 BPZ 在 L294–302 与 L700–710 中得出 $12\sqrt{2}-16$ 作为其方法极限的精确来源。
   - **变量替换 $x \to x/(2\mathcal{M})$ 并不能给出 Lemma 3.2 的指数**：若仅做朴素代换 $y = 2\mathcal{M} x$ 并在等边立方体中寻找整系数 $\tilde{p}_{i,k} \in \mathbb{Z}$，则换回原变量后 $p_{i,k} = (2\mathcal{M})^k \tilde{p}_{i,k}$ 被强迫为 $(2\mathcal{M})^k$ 的倍数，白白丢掉了整格点区域体积增益 $(2\mathcal{M})^{\frac{m}{2}D(D+1)}$！按行界但无盒子体积增益只能给出 $\alpha_{\mathrm{row}} = \frac{\gamma^2 - 1}{2\varepsilon_0}$，远逊于 Lemma 3.2 的加权盒子指数 $\alpha_{\mathrm{wbox}} = \frac{\gamma^2 - (m+1)}{2\varepsilon_0}$。

### 2.2 定量消融分析：为何三项改进缺一不可？

对一般多项式（$\kappa = 2$），Padé 矛盾条件为 $\chi = \frac{1 + \alpha\theta}{(\gamma-1) - (\alpha+\gamma)\theta} < 1$，等价于
$$\theta < \theta_{\mathrm{Pad\acute{e}}}(m, \varepsilon_0) := \frac{\gamma - 2}{2\alpha + \gamma},$$
同时导数分母阶数 $a\mathcal{M} \ll \mathcal{M}^{m+2} D/N$ 给出硬天花板 $\theta \le \frac{1}{m+2}$。下表独立计算了各类变体的最优 $\theta_{\max}$（精确到 5 位小数）：

| $m$ | 导数分母上限 $\frac{1}{m+2}$ | BPZ 均匀 Siegel ($\varepsilon_0 < 1$) | BPZ 均匀 Siegel + 支撑限制 ($\varepsilon_0 < m$) | 仅逐行界（无加权体积）+ 支撑限制 ($\varepsilon_0 < m$) | 加权盒子 + 无支撑限制 ($\varepsilon_0 < 1$) | **加权盒子 + 支撑限制 ($\varepsilon_0 < m$)** |
|---:|---:|---:|---:|---:|---:|---:|
| 2 | $0.25000$ | **$0.02944$** (BPZ 极限) | $0.02944$ | $0.03981$ | $0.05719$ | $0.05719$ |
| 3 | $0.20000$ | $0.06666$ | $0.07180$ | $0.09772$ | $0.10557$ | $0.13397$ |
| **4** | **$0.16667$** | $0.07142$ | $0.11111$ | $0.14424$ | $0.13332$ | **$0.20000 \to$ 截断为 $1/6$** |
| 5 | $0.14286$ | $0.07142$ | $0.14018$ | $0.14286$ | $0.14286$ | $0.25573 \to$ 截断为 $1/7$ |

**关键结论**：
- 任何**单独**保留 1 项或 2 项改进的组合在 $m=4$ 处均无法达到 $1/6 \approx 0.16667$（最高仅 $0.14424$）。
- **只有同时组合三项改进**——(i) 提升至 $m=4$、(ii) 非对称加权盒子（$\alpha = \frac{\gamma^2 - (m+1)}{2\varepsilon_0}$）、(iii) 支撑限制非零性释放 $\varepsilon_0 = 2 \in (0,4)$——才能在 $m=4$ 处使 $\theta_{\mathrm{Pad\acute{e}}} = 1/5 = 0.20000$ 严格超越 $1/(m+2) = 1/6$，留下 $1/30$ 的常数级余量，从而一次性压到 $N^{5/6}$ 并消去全部 $\log$ 因子。
- 当 $m \ge 5$ 时，导数分母硬天花板 $\frac{1}{m+2} \le \frac{1}{7} < \frac{1}{6}$ 反向收紧，因此 $m=4$ 确为该框架的全局最优点。

### 2.3 与 BPZ 2023（`arXiv:2204.08423`）逐节对照表

| 章节 / 环节 | BPZ 2023 (`pow_sav_poly_fac_BPZ.tex`) | `paper_draft.tex` (`c496969`) | 实质差异与影响评估 |
|---|---|---|---|
| **多项式归约** | §3 Prop 3.1 (L190–211)：通过线性平移消除 $x^{r-1}$ 项，得到 $\|s n! - a x^r\| \le C_0 x^{r-2}$。 | §2 Def 2.1 & L205–214：同法平移并按消没空隙 $\kappa$ 统一归约；纯单项式 $Q(x)=a_r x^r$ 用 Erdős–Selfridge 直接给 $\le 2$ 个解。 | 完全等价且严谨；纯单项式补丁逻辑严密。 |
| **计数到元组排斥** | §3 Prop 3.2 (L214–253)：$m=2$，$(2r+1)$-元组按模 $r$ 鸽笼得三元组，将 $[N,2N)$ 切分为 $K \asymp \log N$ 段（引出 $N^\varepsilon$ 或 $\log$ 因子）。 | §2 Prop 2.1–2.2 (L216–282)：一般 $m$（主定理 $m=4$），$(mr+1)$-元组按模 $r$ 鸽笼得 $(m+1)$-元组；利用常数余量改用**常数** $K_0 = 100$ 段覆盖 $[N,2N)$。 | 无漏洞；利用常数余量去掉 $\log N$ 因子是标准的。 |
| **联立有理逼近** | §3 Lemma 3.3 (L255–286)：$m=2$，对 $i=1,2$ 同时给出 $\|\omega_i(1/n) - p_i/x\| \ll x^{-2+o(1)}$，公分母 $x$。 | §2 Lemma 2.3 (L286–311)：推广到一般 $m$ 与一般 $\kappa$，同一公分母 $x=x(n)$。 | 证明几乎逐字推广，完全成立（详见清单项 2）。 |
| **反证法与指数 $\chi$** | §3 Prop 3.4 & L288–457：需要满秩 $3\times 3$ 矩阵与 $p_0,p_1,p_2$ 推矛盾，在 $\varepsilon_0 < 1$ 下算出 $N^{33/34}$ 及极限 $N^{12\sqrt{2}-16}$。 | §2 Prop 2.4 & L348–439：允许支撑子集 $S$（大小 $1 \le q \le m+1$）上的满秩 $q\times q$ 矩阵，利用 $p_i \ge 1$ 对任意 $S$ 推矛盾。 | 核心偏离点之一，逻辑严谨（详见清单项 5）。 |
| **Taylor 系数界** | §4 Lemmas 4.1–4.2 (L459–502)：$\omega_i$ 系数非负、分母整除 $r^{2\ell}$、上界 $2^{\beta}(2\beta)^\ell$。 | §3 Lemma 3.1 (L445–458)：直接引用并复证。 | 完全一致。 |
| **初始 Padé 构造** | §4 Lemmas 4.3–4.4 (L504–586)：等边立方体 + 一致矩阵元上界 $(2\mathcal{M})^{\mathcal{O}}$，给出 $\alpha = \frac{(2-\varepsilon_0)(3-\varepsilon_0)}{\varepsilon_0}$，且强迫 $\varepsilon_0 < 1$。 | §3 Lemma 3.2 (L462–535)：非对称加权鸽笼盒 $[0, \lfloor X_0 (2\mathcal{M})^k \rfloor]$ + 逐行估计，给出 $\alpha = \frac{\gamma^2-(m+1)}{2\varepsilon_0}$，允许 $\varepsilon_0 \in (0,m)$。 | 核心偏离点之二，算术核验无误（详见清单项 3）。 |
| **线性无关性** | §5 Lemma 5.3 (L629–646)：$m=2$ 时用 $1/(\beta_2-1)$ 处单值化降阶，再用 $1/(\beta_1-1)$ 降阶。 | §4 Lemma 4.1 (L545–559)：一般 $m$，取最大非零指标 $k$ 在最小分支点 $x_0 = 1/(\beta_k - 1)$ 处做单值化。 | BPZ 论证的自然且严格推广（详见清单项 4）。 |
| **行列式非零与满秩** | §5 Lemmas 5.4–5.6 (L648–778)：先假设 $\varepsilon_0 < 1$ 证 $P_i \not\equiv 0$，再证 $3\times 3$ 行列式 $\Delta \not\equiv 0$ 及 $(a+3)\times 3$ 矩阵满秩。 | §4 Lemmas 4.2–4.3 (L576–613)：只对活跃支撑 $S$ 构造 $q\times q$ 行列式 $\widetilde{\Delta}_S$，直接证 $\widetilde{\Delta}_S \not\equiv 0$ 及 $(a+q)\times q$ 矩阵满秩。 | 核心偏离点之三，逻辑严密（详见清单项 5–6）。 |
| **Nagata 替换多项式** | §6 Lemmas 6.1–6.4 (L780–891)：$q_{k,j}$ 递推、下三角过渡矩阵 $M(\alpha)$、分母整除 $r^k$（消去 $k!$）、大小估计。 | §5 Lemma 5.1 (L617–653)：指出 Lemmas 6.1–6.4 逐字适用于任意 $m$ 与 $S$，并重新用加权界证明 (4)。 | 逐条验证均对任意 $m, q$ 成立（详见清单项 7）。 |
| **重数界与参数收口** | §7 (L893–984)：用 $D$（不含 $n_0$）构造 $\Delta$，由零点总重数 $\le \deg \Delta$ 选 $n_0$ 使 $a \ll D \mathcal{M}^3 / N$，收口 Prop 3.4。 | §5 Proof of Prop 2.4 (L655–695)：$D$ 仍不含 $n_0$，选 $n_0$ 使 $a \le \frac{(m+2)D}{A_0 N}\mathcal{M}^{m+1}$，收口 Prop 2.4。 | 无循环依赖，所有常数核验无误（详见清单项 8）。 |

---

## 3. 重点检查清单逐项审定

### 补充预检：§2 多项式归约（L199–215）
- **状态**：**通过**
- **核验**：替换 $(s,P) \mapsto (-s,-P)$ 保证 $s>0$；$a_r < 0$ 时偶次仅有有限解，奇次换 $x\mapsto -x$；偶次负 $x$ 换 $P(-x)$ 至多使计数翻倍，归约到 $x \in \mathbb{N}$。平移 $Q(x) = P(x - \frac{a_{r-1}}{r a_r})$ 与清分母 $t = (r a_r)^{2r}$ 给出 $st\cdot n! = R(y)$，$R(y) = a_r(ra_r)^r y^r + \sum_{j=0}^{r-2} c_j y^j \in \mathbb{Z}[y]$。若 $Q(x) = a_r x^r$ 为纯单项式，则 $s r^r a_r^{r-1} n! = y^r$；两解 $1 \le n_1 < n_2$ 推出 $(n_1+1)\cdots n_2 = (y_2/y_1)^r \in \mathbb{Z}$ 为 $r$ 次幂，由 Erdős–Selfridge (1975) 得 $n_2 - n_1 = 1$，故至多 2 个解。对 $y \in \mathbb{N}$，$|R(y) - a y^r| \le (\sum |c_j|) y^{r-d}$ 严格成立。

---

### 检查项 1：L216–260 Prop 2.1 / Table 1 参数表
- **状态**：**通过（Theorem 1.1 行完全准确；附 2 处非 Theorem 1.1 行的轻微笔误）**
- **核验（Theorem 1.1 行：$2 \le \kappa < 3$）**：
  - 参数：$m = 4$，$\varepsilon_0 = 2$，$\gamma = m + 1 - \varepsilon_0 = 3$，$\alpha = \frac{3^2 - 5}{2 \times 2} = 1$，$\theta = \frac{1}{m+2} = \frac{1}{6}$，$\delta_C = \delta_I = \frac{1}{100}$，$K_0 = 100$，$A_0 = 600$。
  - 放弃 $2D$ 阶（$\mathcal{O} = 3D$ 而非 $5D$）的所有代价已经精确计入：
    1. 在 $W = \frac{\mathcal{N}^\gamma}{C_2 (2\mathcal{M})^\alpha (4\mathcal{M})^\gamma}$ 中，余项衰减指数从 $\approx 5$ 降为 $\gamma = 3$；
    2. 在 $U = C_2 (2\mathcal{M})^\alpha$ 中，多项式高度指数降为 $\alpha = 1$；
    3. 是否会在 $\widetilde{\Delta}_S$ 的非零性或重数界中造成额外损失？**不会**：$\deg(\widetilde{\Delta}_S) \le qD + \binom{q}{2}\mathcal{M} \le (m+1)D + \binom{m+1}{2}\mathcal{M} \le (m+2)D$ 不依赖 $\mathcal{O}$；在 Prop 2.4 结尾（L685）唯一需要用到 $\mathcal{O}$ 与 $a$ 的比较是 $k_j \le a + m < \mathcal{O}$，而这里 $a \le \delta_C D = 0.01 D \ll 3D = \mathcal{O}$ 绰绰有余。
  - 精确有理数检验 $\chi$ 与 $L$：
    $$L = (\gamma - 1 - \delta_C) - (\alpha + \gamma)\theta = \left(2 - \frac{1}{100}\right) - \frac{4}{6} = \frac{397}{300} = 1.32333\ldots > 0,$$
    $$\chi = \frac{1 + \delta_C + \alpha\theta}{L} = \frac{101/100 + 1/6}{397/300} = \frac{353}{397} \approx 0.889169,$$
    $$(1+\delta_I)\chi = \frac{101}{100} \cdot \frac{353}{397} = \frac{35653}{39700} \approx 0.898060 < 1 \le \kappa - 1.$$
  - $D$ 界检验：$M_1 = \mathcal{N} + \lfloor N/100 \rfloor < 2.01 N$，故 $\log(M_1!^{1/r}) \le \frac{2.01 + o(1)}{r} N \log N \le \frac{2.02}{r} N \log N$，且 $\log(bcw) \ll N^{5/6} \log N = o(N\log N)$，从而 $D \le \frac{2.02}{r \cdot 1.32} N \le \frac{2.02}{2.64} N < N$。
- **发现的轻微笔误（均不影响 Theorem 1.1）**：
  1. **L313** 写 “the fourth row of Table~\ref{tab:params}”，实际 Lemma 2.4 对应的是 Table 1 的**第五行**（$1 < \kappa < 2$；第四行是 $\kappa \ge 17$ pair 行）。
  2. **L263**（仅涉及 $\kappa \ge 17, m=1$ 行）说 “taking $\delta_1 > 0$ sufficiently small”，但未显式写出 $\delta_1 \le \min(L_1/4, 1/4)$，而 L661 用到了 $L_1 - \delta_1 > \frac{3}{4}L_1$ 且 L673 用到了 $\delta_1 \le 1/4$（逻辑上因 $\delta_1$ 可任取充分小而平凡成立，建议补写显式上界）。

---

### 检查项 2：L286–313 Lemma 2.3（联立有理逼近）
- **状态**：**通过（Theorem 1.1 处完全无误；L306 括号注记对 Theorem 1.2(iii) 略有笔误）**
- **核验**：
  - **公分母 $x$ 是否对所有 $i=1,\dots,m$ 同时成立？** **是。** 设 $n, n-\beta_1, \dots, n-\beta_m$ 均合法，分别对应唯一正整数解 $x = x(n)$ 与 $x_i = x(n-\beta_i)$（唯一性由 L266 保证：$a(x+1)^r - ax^r \ge arx^{r-1} \gg 2C_0 x^{r-\kappa}$）。对每个 $i$ 独立作差消去阶乘项：
    $$\left|\frac{(n-\beta_i)!}{n!} x^r - x_i^r\right| = \frac{|E_i x^r - E x_i^r|}{s n!} \le \frac{2C_0 x^{2r-\kappa}}{s n!} \ll_{a,C_0} x^{r-\kappa},$$
    其中用到了 $1 \le x_i < x$ 与 $r - \kappa \ge 0 \implies x_i^{r-\kappa} \le x^{r-\kappa}$。分母 $x$ 完全不依赖 $i$。
  - **$p_i = n^{\beta_i/r} x_i \in \mathbb{N}$ 的整性**：在 Prop 2.1 的证明中（L276–278），将所有合法 $n \in [N, 2N)$ 按每 $(mr+1)$ 个分为不相交组。跨度 $> \mathcal{M}$ 的组给出不相交区间 $[n_j, n_{j+mr}) \subset [N,2N)$，个数 $< N/\mathcal{M}$；跨度 $\le \mathcal{M}$ 的组按模 $r$ 鸽笼必有 $m+1$ 个元素同余，记为 $n^{(m)} < \dots < n^{(1)} < n$，则 $\beta_i = n - n^{(i)}$ 满足 $r \mid \beta_i$ 且 $r \le \beta_1 < \dots < \beta_m \le \mathcal{M}$。因此 $n^{\beta_i/r} \in \mathbb{N}$，故 $p_i \in \mathbb{N}$。
  - **$o(1)$ 指数在 $\mathcal{M} = \lfloor N^\theta \rfloor$ 下的一致性**：因 $\log x = \frac{1}{r} n \log n + O(n) \asymp N \log N$，而 $\log((2N)^{\mathcal{M}}) = \mathcal{M}\log(2N) \le N^\theta \log(2N)$，故
    $$\frac{\log((2N)^{\mathcal{M}})}{\log x} \ll_{r} N^{\theta - 1} = o(1)$$
    对所有 $1 \le i \le m$、所有 $n \in [N, 2N)$ 与所有 $\beta_i \le \mathcal{M}$ **一致趋于 $0$**（这里只要求 $\theta < 1$）。于是 $r-1$ 个共轭因子 $\left|\zeta^j\left(\frac{(n-\beta_i)!}{n!}\right)^{1/r} x - x_i\right| \gg_r \left(\frac{(n-\beta_i)!}{n!}\right)^{1/r} x = x^{1 - O(N^{\theta-1})}$，相除再乘 $n^{\beta_i/r}/x = x^{-1 + O(N^{\theta-1})}$ 即得
    $$\left|\omega_i(1/n) - \frac{p_i}{x}\right| \ll_{r,a,C_0} x^{-\kappa + O_r(N^{\theta-1})}.$$
- **轻微笔误（不影响 Theorem 1.1）**：L306 括号内写 `(as \mathcal{M} \le N^{1/4} while \log x \asymp N\log N)`。对 Theorem 1.1（$\theta = 1/6$）及 Theorem 1.2(i)–(ii) 完全正确；仅对 Theorem 1.2(iii)（$\kappa \ge 17, m=1$）$\theta$ 可落在 $(1/4, 1/3)$，但 $\mathcal{M} \le N^{\theta}$ with $\theta < 1$ 仍使 $(2N)^{\mathcal{M}} = x^{o(1)}$ 无损成立，建议改为 `as \mathcal{M} \le N^{\theta}` with $\theta < 1$。

---

### 检查项 3：L462–535 Lemma 3.2（加权盒子 Siegel 引理）
- **状态**：**通过（全部不等式逐项核验无误；L520 对 $\gamma < 2$ 有一处极轻微措辞注记）**
- **逐项核验**：
  1. **盒子体积**：$\mathcal{B} = \prod_{i=1}^m \prod_{k=0}^D ([0, \lfloor X_0 (2\mathcal{M})^k \rfloor] \cap \mathbb{Z})$。因为 $\lfloor u \rfloor + 1 > u$，
     $$|\mathcal{B}| > \prod_{i=1}^m \prod_{k=0}^D X_0 (2\mathcal{M})^k = X_0^{m(D+1)} (2\mathcal{M})^{\frac{m}{2}D(D+1)}.$$
     指数检查：$\sum_{i=1}^m \sum_{k=0}^D k = m \frac{D(D+1)}{2}$，正确。
  2. **像集大小**：对每个 $D+1 \le v \le \mathcal{O}$，系数 $r^{2v} b_{i,v-k} \in \mathbb{Z}_{\ge 0}$（因为 $v - k \le v \implies r^{2(v-k)} \mid r^{2v}$），且 $0 \le r^{2v} b_{i,v-k} \le r^{2v} 2^{\mathcal{M}} (2\mathcal{M})^{v-k}$。由于 $\tilde{p}_{i,k} \ge 0$，有 $0 \le L_v(\tilde{\mathbf{p}}) \le C_v$，其中
     $$C_v = \sum_{i=1}^m \sum_{k=0}^D r^{2v} 2^{\mathcal{M}} (2\mathcal{M})^{v-k} X_0 (2\mathcal{M})^k = m(D+1) 2^{\mathcal{M}} r^{2v} (2\mathcal{M})^v X_0.$$
     关键抵消：$(2\mathcal{M})^{v-k}(2\mathcal{M})^k = (2\mathcal{M})^v$ 消去 $k$！由于 $C_v \ge 1$，整值像集个数至多为
     $$\prod_{v=D+1}^{\mathcal{O}} (C_v + 1) \le \prod_{v=D+1}^{\mathcal{O}} (2C_v) = \big(2m(D+1)2^{\mathcal{M}}\big)^K r^{2S_{\mathcal{O}}} (2\mathcal{M})^{S_{\mathcal{O}}} X_0^K,$$
     其中 $K = \mathcal{O} - D$，$V = m(D+1)$，$S_{\mathcal{O}} = \sum_{v=D+1}^{\mathcal{O}} v$。完全正确。
  3. **核心指数不等式 $S_{\mathcal{O}} - \frac{m}{2}D(D+1) \le \alpha\varepsilon_0 D^2 - \frac{\varepsilon_0}{2}D < \alpha D(V-K)$**：
     - 由 $\mathcal{O} = \lfloor \gamma D \rfloor \le \gamma D$，
       $$S_{\mathcal{O}} = \frac{\mathcal{O}(\mathcal{O}+1) - D(D+1)}{2} \le \frac{\gamma^2 - 1}{2} D^2 + \frac{\gamma - 1}{2} D.$$
     - 减去 $\frac{m}{2}D(D+1) = \frac{m}{2}D^2 + \frac{m}{2}D$，利用 $\gamma = m + 1 - \varepsilon_0 \implies (\gamma - 1) - m = -\varepsilon_0$：
       $$S_{\mathcal{O}} - \frac{m}{2}D(D+1) \le \frac{\gamma^2 - (m+1)}{2} D^2 - \frac{\varepsilon_0}{2} D = \alpha \varepsilon_0 D^2 - \frac{\varepsilon_0}{2} D.$$
     - 又因为 $V - K = m(D+1) - (\lfloor \gamma D \rfloor - D) = (m+1)D + m - \lfloor \gamma D \rfloor \ge \varepsilon_0 D + m > \varepsilon_0 D$，且 $\alpha > 0$，故
       $$\alpha \varepsilon_0 D^2 - \frac{\varepsilon_0}{2} D < \alpha \varepsilon_0 D^2 < \alpha D(V - K).$$
     - 验证另外两项底数的指数（L520）：
       - $\frac{m-\varepsilon_0}{\varepsilon_0}(V-K) \ge (m-\varepsilon_0)D + \frac{m(m-\varepsilon_0)}{\varepsilon_0} > (m-\varepsilon_0)D \ge \lfloor \gamma D \rfloor - D = K$（因 $m > \varepsilon_0$）；
       - $\frac{\gamma^2}{\varepsilon_0} D(V-K) \ge \gamma^2 D^2 + \frac{m\gamma^2}{\varepsilon_0} D > (\gamma^2 - 1)D^2 + (\gamma - 1)D \ge 2 S_{\mathcal{O}}$（因 $\frac{m\gamma^2}{\varepsilon_0} > \gamma^2 > \gamma > \gamma - 1$，利用 $m > \varepsilon_0$ 与 $\gamma > 1$）。
     - **完全精确！**
  4. **$P_0$ 的整性与“至少一个 $P_1, \dots, P_m$ 非零”是否足够**：
     - 对 $p_{i,k} = r^{2D}\tilde{p}_{i,k}$（$1 \le i \le m$），在定义 $p_{0,v} = -\sum_{i=1}^m \sum_{k=0}^v \tilde{p}_{i,k}(r^{2D} b_{i,v-k})$ 时，$0 \le v - k \le v \le D$，由 Lemma 3.1 知 $b_{i,v-k}$ 的分母整除 $r^{2(v-k)} \mid r^{2D}$，故 $p_{0,v} \in \mathbb{Z}$ 严格成立。
     - 因为 $\mathbf{p}' \neq \mathbf{p}'' \in \mathcal{B}$，差向量 $\tilde{\mathbf{p}} = \mathbf{p}' - \mathbf{p}'' \neq \mathbf{0}$，必有至少一个 $i \in \{1,\dots,m\}$ 使 $P_i \not\equiv 0$。这不仅保证支撑 $S \neq \emptyset$（$q = |S| \ge 1$），而且保证 $S \neq \{0\}$（即便 $P_0 \equiv 0$ 也完全无妨，因为 Lemma 4.2 仅需 $q \ge 1$ 且 Prop 2.4 仅需 $\mathbf{p}_S \neq \mathbf{0}$）。
  5. **常数汇总核验（L528–533）**：
     - $|p_{0,v}| \le m(D+1) 2^{\mathcal{M}} r^{2D} X_0 (2\mathcal{M})^v$；对 $i \ge 1$，$|p_{i,v}| \le r^{2D} X_0 (2\mathcal{M})^v$ 更小；对 $v > \mathcal{O}$，$|r_v| \le \sum_{i=1}^m \sum_{k=0}^D r^{2D} X_0 (2\mathcal{M})^k \cdot 2^{\mathcal{M}}(2\mathcal{M})^{v-k} = m(D+1) 2^{\mathcal{M}} r^{2D} X_0 (2\mathcal{M})^v$。
     - $2^{\mathcal{M}} \cdot (2^{\mathcal{M}})^{\frac{m-\varepsilon_0}{\varepsilon_0}} = 2^{(1 + \frac{m-\varepsilon_0}{\varepsilon_0})\mathcal{M}} = 2^{\frac{m}{\varepsilon_0}\mathcal{M}} = C_1^{\mathcal{M}}$；
     - $m(D+1)(2m(D+1))^{\frac{m-\varepsilon_0}{\varepsilon_0}} \le 2^D$ 对充分大的 $D$（仅依赖 $m, \varepsilon_0$）成立。
     - **全部精确！**
- **轻微措辞注记**：L520 说 “the pigeonhole inequality holds strictly for every $D \ge 1$”。对 Theorem 1.1（$\gamma = 3$）确实在 $D=1$ 就成立（此时 $K=2 \ge 1$）；仅当 $1 < \gamma < 2$（如 $m=1$ 或 $m=2, \gamma=1.95$）且 $D$ 很小以致 $\lfloor \gamma D \rfloor = D$ 时会出现 $K=0$（空系统）。因引理陈述（L467）本身已假设 “$D$ is sufficiently large in terms of $m$ and $\varepsilon_0$”，此注记完全无害。

---

### 检查项 4：L545–559 Lemma 4.1（$\omega_0, \dots, \omega_m$ 在 $\mathbb{C}(x)$ 上线性无关）
- **状态**：**通过**
- **核验**：
  - 设 $\sum_{i=0}^m U_i(x) \omega_i(x) = 0$ 在 $x=0$ 的某邻域上恒成立（$U_i \in \mathbb{C}(x)$）。乘以所有 $U_i$ 的公分母后化为多项式 $U_i \in \mathbb{C}[x]$，关系在 $0$ 的去心邻域上仍成立，由连续性在 $0$ 的邻域上成立。
  - 取最大下标 $k$ 使 $U_k \not\equiv 0$。若 $k=0$ 则 $U_0(x)\cdot 1 = 0$ 矛盾，故 $k \ge 1$。
  - **分支点集合检查**：对任意 $1 \le i \le k$，$\omega_i(x) = \prod_{j=1}^{\beta_i - 1} (1 - jx)^{-1/r}$。在有限复平面 $\mathbb{C}$ 中，每一因子 $(1-jx)^{-1/r}$ 的唯一奇点（分支点）为 $x = 1/j$（因 $r \ge 2$，$(1-jx)^{-1/r}$ 在 $1/j$ 处为 $r$ 阶代数分支点；无穷远点不在讨论路径上）。因 $2 \le \beta_1 < \dots < \beta_k$，故 $\omega_0, \dots, \omega_{k-1}$ 以及 $\tilde{\omega}_k(x) := \prod_{j=1}^{\beta_k - 2} (1 - jx)^{-1/r}$ 的全部分支点均落在 $\{1/j : 1 \le j \le \beta_k - 2\}$ 中（当 $\beta_k = 2$ 时为空集）。
  - 因此最小分支点 $x_0 := \frac{1}{\beta_k - 1}$ 严格小于其余所有分支点（$\ge \frac{1}{\beta_k - 2} > x_0$），故 $\omega_0, \dots, \omega_{k-1}$ 和 $\tilde{\omega}_k$ 在包含闭线段 $[0, x_0]$ 及圆盘 $|x - x_0| < 2\delta$ 的单连通区域上均单值全纯（对 $\beta_k \ge 3$ 取 $0 < 2\delta < \frac{1}{\beta_k - 2} - x_0$，对 $\beta_k = 2$ 取 $2\delta = 1/2$，注意 $x_0 - 2\delta = 1/2 > 0$）。
  - **单值化（monodromy）严格性**：将 $(1 - (\beta_k - 1)x)^{-1/r} = (\beta_k - 1)^{-1/r}(x_0 - x)^{-1/r}$ 沿实轴 $[0, x_0 - \delta]$ 延拓至 $x_0 - \delta$，再逆时针绕圆周 $|x - x_0| = \delta$ 一周：令 $x - x_0 = -\delta e^{i\theta}$（$\theta$ 从 $0$ 增至 $2\pi$），则 $x_0 - x = \delta e^{i\theta}$，于是 $(x_0 - x)^{-1/r} = \delta^{-1/r} e^{-i\theta/r}$ 乘以因子 $e^{-2\pi i/r} \neq 1$（因 $r \ge 2$）。由于 $U_k$ 与 $\tilde{\omega}_k$ 在 $|x-x_0|<2\delta$ 上单值全纯，等式左边乘以 $e^{-2\pi i/r}$，而右边 $-\sum_{i=0}^{k-1} U_i \omega_i$ 在 $|x-x_0|<2\delta$ 上单值全纯故保持不变。两式相减得 $(e^{-2\pi i/r} - 1) U_k(x)\omega_k(x) = 0$ 在 $x_0 - \delta$ 的邻域内成立。因 $\omega_k$ 在该邻域非零且 $e^{-2\pi i/r} \neq 1$，得 $U_k \equiv 0$，矛盾。
  - **结论**：论证完全严格。

---

### 检查项 5：L576–589 Lemma 4.2（$\widetilde{\Delta}_S \not\equiv 0$）及 $q < m+1$ 时 Prop 2.4 的矛盾链
- **状态**：**通过（逻辑完全成立；Lemma 4.2 结尾建议补一句全纯函数唯一性定理将关系从圆盘 $U$ 延拓回 $x=0$）**
- **核验一（Lemma 4.2 中 $\widetilde{\Delta}_S \not\equiv 0$）**：
  - 次数界：$\deg(P_{i_s}^{[k]}) \le D + k\mathcal{M}$，按行列式定义 $\deg(\widetilde{\Delta}_S) \le \sum_{k=0}^{q-1}(D + k\mathcal{M}) = qD + \frac{q(q-1)}{2}\mathcal{M} \le (m+1)D + \frac{m(m+1)}{2}\mathcal{M}$。正确。
  - $q = 1$ 时 $\widetilde{\Delta}_S = P_{i_1} \not\equiv 0$。
  - $q \ge 2$ 时，反设 $\widetilde{\Delta}_S \equiv 0$。第 $k=0$ 行 $(P_{i_1}, \dots, P_{i_q}) \not\equiv \mathbf{0}$，故存在最小（或任意）$\mu \in \{1,\dots,q-1\}$ 使前 $\mu+1$ 行在 $\mathbb{Q}(x)$ 上线性相关且第 $\mu$ 行系数非零；清分母得 $B_0, \dots, B_\mu \in \mathbb{Z}[x]$，$B_\mu \not\equiv 0$，满足 $\sum_{k=0}^\mu B_k(x) P_{i_s}^{[k]}(x) = 0$（$1 \le s \le q$）。
  - 由 $\omega_i' = A_i \omega_i$，归纳即得 $(T\frac{d}{dx})^k (P_{i_s}\omega_{i_s}) = P_{i_s}^{[k]} \omega_{i_s}$。故每个 $y_s := P_{i_s}\omega_{i_s}$（均在开圆盘 $\mathbb{D}_{1/\mathcal{M}} = \{|x| < 1/\mathcal{M}\}$ 上全纯，因所有分支点 $1/j \ge 1/(\mathcal{M}-1) > 1/\mathcal{M}$）满足 $\mu$ 阶线性常微分方程
    $$\sum_{k=0}^\mu B_k(x)\left(T(x)\frac{d}{dx}\right)^k y = \sum_{j=0}^\mu C_j(x) y^{(\mu-j)} = 0.$$
  - 展开最高阶导数项：$\left(T\frac{d}{dx}\right)^\mu y = T^\mu y^{(\mu)} + \text{低阶导数}$，因此首项系数严格为 $C_0 = B_\mu T^\mu \not\equiv 0$（因为 $B_\mu \not\equiv 0$ 且 $T \not\equiv 0$）。
  - **零点与小圆盘的选取**：$C_0 \in \mathbb{Z}[x]\setminus\{0\}$ 只有有限个零点，因此必存在非空开圆盘 $U \subset \mathbb{D}_{1/\mathcal{M}}$ 避开 $C_0$ 的全部零点。在 $U$ 上可除以 $C_0(x)$ 化为标准解析线性 ODE $y^{(\mu)} + \sum_{j=1}^\mu \frac{C_j(x)}{C_0(x)} y^{(\mu-j)} = 0$，由 Cauchy–Picard 存在唯一性定理，其在 $U$ 上的全纯解空间 $\mathbb{C}$-维数恰为 $\mu < q$。故存在不全为零的常数 $c_1, \dots, c_q \in \mathbb{C}$ 使得 $F(x) := \sum_{s=1}^q c_s P_{i_s}(x)\omega_{i_s}(x) = 0$ 在 $U$ 上恒成立。
  - **轻微论述补充**：Lemma 4.1 的前提是关系“在 $x=0$ 的某邻域上恒成立”，而这里先得到 $F \equiv 0$ 在 $U \subset \mathbb{D}_{1/\mathcal{M}}$ 上成立。因为 $F(x)$ 在连通开集 $\mathbb{D}_{1/\mathcal{M}}$ 上全纯且在非空开子集 $U$ 上恒为零，由**全纯函数唯一性定理（identity theorem）**即得 $F \equiv 0$ 在整个 $\mathbb{D}_{1/\mathcal{M}}$（特别是 $x=0$ 的邻域）上恒成立，再应用 Lemma 4.1 得 $c_s P_{i_s} \equiv 0 \implies c_s = 0$，矛盾。这一步完全正确，建议在正文 L588 显式补上一句“by the identity theorem on $\{|x| < 1/\mathcal{M}\}$”。

- **核验二（最关键问题：$q < m+1$ 时，Prop 2.4 的 (1)–(4) 是否仍足以在 L375–439 推出矛盾？）**：
  - **完全足以推出矛盾，无任何缺口！逐行核对 L382–393：**
    1. **$\mathbf{p}_S \neq \mathbf{0}$ 恒成立（即使 $0 \notin S$ 或 $q = 1$）**：$p_0 = x \in \mathbb{N}$ 且 $p_i = n_0^{\beta_i/r} x_i \in \mathbb{N}$（$1 \le i \le m$），即对所有 $i \in \{0,\dots,m\}$ 均有 $p_i \ge 1$。因 $q = |S| \ge 1$，故 $\mathbf{p}_S = (p_{i_1}, \dots, p_{i_q}) \in \mathbb{N}^q$ 必为非零向量。
    2. **$\sum_{s=1}^q p_{s,j} p_{i_s} \neq 0$ 的存在性**：Prop 2.4(1) 给出 $q \times q$ 矩阵 $P = (p_{s,j})_{1 \le s,j \le q}$ 满足 $\det P \neq 0$，故其转置 $P^T$ 可逆。由 $\mathbf{p}_S \neq \mathbf{0}$ 得 $P^T \mathbf{p}_S \neq \mathbf{0}$，即存在 $j \in \{1,\dots,q\}$ 使 $\sum_{s=1}^q p_{s,j} p_{i_s} \neq 0$。再由 Prop 2.4(2) 知 $Z \sum_{s=1}^q p_{s,j} p_{i_s} \in \mathbb{Z} \setminus \{0\}$，故
       $$\left|\sum_{s=1}^q p_{s,j} p_{i_s}\right| \ge \frac{1}{Z} \ge \frac{1}{c C^D}.$$
    3. **代数恒等式（L388）**：对**任意**子集 $S$（无论 $0 \in S$ 还是 $0 \notin S$），展开右边即得
       $$-x\sum_{s=1}^q p_{s,j}\left(\omega_{i_s}(1/n_0) - \frac{p_{i_s}}{x}\right) + x\sum_{s=1}^q p_{s,j}\omega_{i_s}(1/n_0) = \sum_{s=1}^q p_{s,j} p_{i_s},$$
       为逐项精确代数恒等式！
    4. **第一项的非零项数与三角不等式（L390–392）**：当 $i_s = 0$ 时 $\omega_0(1/n_0) - p_0/x = 1 - x/x = 0$；当 $i_s \in \{1,\dots,m\}$ 时 $|\omega_{i_s}(1/n_0) - p_{i_s}/x| \le \rho$。因 $S \cap \{1,\dots,m\}$ 至多有 $m$ 个元素，故第一项至多有 $m$ 个非零加项（若 $0 \notin S$ 则至多 $q \le m$ 个；若 $0 \in S$ 则 $q-1 \le m$ 个），于是
       $$\frac{1}{c C^D} \le m x u U^D \rho + x w W^{-D}$$
       对所有 $1 \le q \le m+1$ 及所有 $S$（含 $0 \notin S$）严格成立！
    5. **余项恒等式对 $S$ 的封闭性**：若 $i \notin S$，即 $P_i \equiv 0$，则由定义递推立得 $P_i^{[k]} \equiv 0$ 且 $P_i^{\langle k \rangle} \equiv 0$（对一切 $k \ge 0$）。因此 $R^{\langle k \rangle}(x) = \sum_{i=0}^m P_i^{\langle k \rangle}(x)\omega_i(x) = \sum_{s=1}^q P_{i_s}^{\langle k \rangle}(x)\omega_{i_s}(x)$ 恒成立，从而 Prop 2.4(4) 的上界 $w W^{-D}$ 与 $q$ 是否小于 $m+1$ 完全无关！

---

### 检查项 6：L591–613 Lemma 4.3（活跃支撑上的满秩 $q$）——补全归纳细节
- **状态**：**通过（证明思路正确无误；正文仅写了 “Applying $(T\frac{d}{dx})^J$ inductively”，下补全完整严格证明）**
- **完整补全证明**：
  记算子 $\mathcal{D} := T(x)\frac{d}{dx}$。由 $R^{[\ell]} = \sum_{s=1}^q P_{i_s}^{[\ell]} \omega_{i_s}$（$0 \le \ell \le q-1$）及 Cramer 法则，对每个 $t \in \{1,\dots,q\}$ 有
  $$\widetilde{\Delta}_S(x)\,\omega_{i_t}(x) = \sum_{\ell=0}^{q-1} \widetilde{\Delta}_{t,\ell}(x)\, R^{[\ell]}(x), \qquad \widetilde{\Delta}_{t,\ell} \in \mathbb{Z}[x].$$
  下面对 $J \ge 0$ 归纳证明：存在多项式 $Q_{J,t,j} \in \mathbb{Z}[x]$（$0 \le j \le J-1$）与 $M_{J,t,\ell} \in \mathbb{Z}[x]$（$0 \le \ell \le J+q-1$）使得在 $\{|x| < 1/\mathcal{M}\}$ 上有
  $$T(x)^J \widetilde{\Delta}_S^{(J)}(x)\,\omega_{i_t}(x) + \sum_{j=0}^{J-1} \widetilde{\Delta}_S^{(j)}(x)\, Q_{J,t,j}(x)\,\omega_{i_t}(x) = \sum_{\ell=0}^{J+q-1} M_{J,t,\ell}(x)\, R^{[\ell]}(x). \tag{$\star_J$}$$
  （注：实际上左侧线性型 $L_{J,t,j}(x) = Q_{J,t,j}(x)\omega_{i_t}(x)$ 甚至只含单项 $\omega_{i_t}$！）
  - **基例 $J = 0$**：空和为 $0$，取 $M_{0,t,\ell} := \widetilde{\Delta}_{t,\ell} \in \mathbb{Z}[x]$，即 Cramer 恒等式本身。
  - **归纳步 $J \to J+1$**：假设 $(\star_J)$ 成立，两端同施以 $\mathcal{D} = T\frac{d}{dx}$。
    - **右端**：由 $\mathcal{D}(R^{[\ell]}) = R^{[\ell+1]}$ 及 Leibniz 法则，
      $$\mathcal{D}\!\left(\sum_{\ell=0}^{J+q-1} M_{J,t,\ell} R^{[\ell]}\right) = \sum_{\ell=0}^{J+q-1} \Big((T M'_{J,t,\ell}) R^{[\ell]} + M_{J,t,\ell} R^{[\ell+1]}\Big) = \sum_{\ell=0}^{J+q} M_{J+1,t,\ell} R^{[\ell]},$$
      其中 $M_{J+1,t,\ell} := T M'_{J,t,\ell} + M_{J,t,\ell-1} \in \mathbb{Z}[x]$（约定 $M_{J,t,-1} = M_{J,t,J+q} = 0$）。
    - **左端首项**：利用 $\mathcal{D}(\omega_{i_t}) = (T A_{i_t})\omega_{i_t}$ 及 $T, T', TA_{i_t} \in \mathbb{Z}[x]$，
      $$\mathcal{D}\!\left(T^J \widetilde{\Delta}_S^{(J)} \omega_{i_t}\right) = T^{J+1}\widetilde{\Delta}_S^{(J+1)}\omega_{i_t} + \widetilde{\Delta}_S^{(J)}\cdot\underbrace{\big(J T^J T' + T^J (TA_{i_t})\big)}_{\in\,\mathbb{Z}[x]}\omega_{i_t}.$$
    - **左端低阶和项**：对每一项 $0 \le j \le J-1$，
      $$\mathcal{D}\!\left(\widetilde{\Delta}_S^{(j)} Q_{J,t,j} \omega_{i_t}\right) = \widetilde{\Delta}_S^{(j+1)}\big(T Q_{J,t,j}\big)\omega_{i_t} + \widetilde{\Delta}_S^{(j)}\big(T Q'_{J,t,j} + (TA_{i_t})Q_{J,t,j}\big)\omega_{i_t},$$
      所有系数均属于 $\mathbb{Z}[x]$，且导数阶数最高仅为 $j+1 \le J$。
    - 合并同类导数 $\widetilde{\Delta}_S^{(j)}$（$0 \le j \le J$），即得 $(\star_{J+1})$。
  - **系数比对与代换 $x = \alpha$**：将 $R^{[\ell]} = \sum_{s=1}^q P_{i_s}^{[\ell]} \omega_{i_s}$ 代入 $(\star_a)$（取 $J = a$），移项得到形如 $\sum_{s=1}^q U_{t,s}(x) \omega_{i_s}(x) = 0$ 在 $\{|x| < 1/\mathcal{M}\}$ 上的恒等式，其中每个 $U_{t,s} \in \mathbb{Z}[x]$。由 Lemma 4.1 知每个 $U_{t,s} \equiv 0$ 作为多项式恒等于零，即对所有 $t, s \in \{1,\dots,q\}$ 均有**多项式恒等式**：
    $$\delta_{t,s}\left(T(x)^a \widetilde{\Delta}_S^{(a)}(x) + \sum_{j=0}^{a-1} \widetilde{\Delta}_S^{(j)}(x) Q_{a,t,j}(x)\right) = \sum_{\ell=0}^{a+q-1} M_{a,t,\ell}(x) P_{i_s}^{[\ell]}(x).$$
    （注意：这一步只在多项式环 $\mathbb{Z}[x]$ 中成立，所以可以合法地在**任意** $\alpha \in \mathbb{C}$ 处求值，甚至不必要求 $|\alpha| < 1/\mathcal{M}$！）在 $x = \alpha$ 处求值，因 $a = \operatorname{ord}_{x=\alpha}\widetilde{\Delta}_S(x)$，所有 $j < a$ 项 $\widetilde{\Delta}_S^{(j)}(\alpha) = 0$，而 $c_\alpha := T(\alpha)^a \widetilde{\Delta}_S^{(a)}(\alpha) \neq 0$（由前提 $T(\alpha) \neq 0$）。于是矩阵乘积
    $$\big(M_{a,t,\ell}(\alpha)\big)_{1 \le t \le q,\, 0 \le \ell \le a+q-1} \cdot \big(P_{i_s}^{[\ell]}(\alpha)\big)_{0 \le \ell \le a+q-1,\, 1 \le s \le q} = c_\alpha I_q,$$
    从而 $(a+q)\times q$ 矩阵 $\big(P_{i_s}^{[\ell]}(\alpha)\big)$ 必有满列秩 $q$。$\square$

---

### 检查项 7：L623–653 Lemma 5.1（推广 BPZ Lemmas 6.1–6.4 到任意 $m$）
- **状态**：**通过（逐条核对 BPZ Lemmas 6.1–6.4，全部无条件推广到任意 $m, q$）**
- **逐条核验**（对照 `refs/pow_sav_poly_fac_BPZ.tex` L780–891）：
  1. **BPZ Lemma 6.1（L786–816，过渡多项式 $q_{k,j}$）**：证明了存在**仅依赖于 $T(x)$**（完全不依赖 $m, i, A_i, P_i$）的多项式 $q_{k,j} \in \mathbb{Z}[x]$（$q_{k,k} = 1$），使对任意足够光滑函数 $f$ 有
     $$\left(T\frac{d}{dx}\right)^k f = \sum_{j=1}^k q_{k,j}(x) T(x)^j f^{(j)}(x).$$
     将该恒等式分别施于 $f = P_i \omega_i$（两侧同除以 $\omega_i$）与 $f = R$，即得对**任意** $0 \le i \le m$ 与 $k \ge 1$：
     $$P_i^{[k]}(x) = \sum_{j=1}^k j!\, q_{k,j}(x)\, P_i^{\langle j \rangle}(x), \qquad R^{[k]}(x) = \sum_{j=1}^k j!\, q_{k,j}(x)\, R^{\langle j \rangle}(x).$$
     此步对任意 $m$ 逐字成立。
  2. **BPZ Lemmas 6.2–6.3（L818–851，满秩保持）**：记 $(a+q)\times(a+q)$ 下三角矩阵 $M(x)$ 的第 $(k, j)$ 元为 $j!\, q_{k,j}(x)$（第 $0$ 行为 $(1,0,\dots,0)$）。则
     $$\big(P_{i_s}^{[k]}(\alpha)\big)_{0 \le k \le a+q-1,\, 1 \le s \le q} = M(\alpha) \cdot \big(P_{i_s}^{\langle k \rangle}(\alpha)\big)_{0 \le k \le a+q-1,\, 1 \le s \le q}.$$
     因 $M(\alpha)$ 为下三角矩阵且对角元为 $0!, 1!, \dots, (a+q-1)!$，故 $\det M(\alpha) = \prod_{j=0}^{a+q-1} j! \neq 0$。结合 Lemma 4.3 得 $\operatorname{rank}\big(P_{i_s}^{\langle k \rangle}(\alpha)\big) = q$。与 $m, q$ 无关，逐字成立。
  3. **BPZ Lemma 6.4（L853–891，Nagata 整性——$k!$ 分母完全消去！）**：
     - 由 Leibniz 法则（L639）：
       $$P_i^{\langle k \rangle}(x) = \sum_{\ell=0}^k \left(T(x)^{k-\ell}\frac{P_i^{(k-\ell)}(x)}{(k-\ell)!}\right) \cdot \left(\frac{T(x)^\ell}{\ell!}\frac{\omega_i^{(\ell)}(x)}{\omega_i(x)}\right).$$
     - 第一因子：因为 $P_i \in \mathbb{Z}[x]$，多项式求导除以阶乘 $\frac{P_i^{(k-\ell)}(x)}{(k-\ell)!} = \sum_v p_{i,v} \binom{v}{k-\ell} x^{v-(k-\ell)} \in \mathbb{Z}[x]$，且 $T \in \mathbb{Z}[x]$，故第一因子属于 $\mathbb{Z}[x]$（次数 $\le D + (k-\ell)(\mathcal{M}-1) \le D + (k-\ell)\mathcal{M}$）。
     - 第二因子：
       - 当 $i = 0$ 时，$\omega_0 \equiv 1$，仅 $\ell = 0$ 项为 $1 \in \mathbb{Z}[x]$，其余为 $0$，平凡成立。
       - 当 $1 \le i \le m$ 时，由 $\omega_i(x) = \prod_{j=1}^{\beta_i-1}(1-jx)^{-1/r}$ 及广义 Leibniz 法则：
         $$\frac{1}{\ell!}\frac{\omega_i^{(\ell)}(x)}{\omega_i(x)} = \sum_{n_1 + \dots + n_{\beta_i-1} = \ell} \prod_{j=1}^{\beta_i-1} (-1)^{n_j}\binom{-1/r}{n_j} \frac{j^{n_j}}{(1-jx)^{n_j}}.$$
         注意每一因子中 $(-1)^{n_j}\binom{-1/r}{n_j} = \frac{\prod_{t=0}^{n_j-1}(tr+1)}{r^{n_j} n_j!}$。Wait——这里 BPZ Lemma 6.4 的精妙之处在于**不**用 $r^{2n_j}$，而是直接观察 $(1 - jx)^{-\ell}$ 乘以 $T(x)^\ell = r^\ell \prod_{t=1}^{\mathcal{M}}(1-tx)^\ell$ 后：**$n_j!$ 是否真被消去了？**
         - **请仔细核对这一点！** 看 $r^\ell \cdot (-1)^{n_j}\binom{-1/r}{n_j}$：
           如果把 $r^{2\ell}$ 换成 $r^\ell$，能否消去 $n_j!$？！
           **检验 $r=2, n_j=2$**：$(-1)^2 \binom{-1/2}{2} = \frac{1 \cdot 3}{2^2 \cdot 2!} = \frac{3}{8}$！乘以 $r^2 = 4$ 是 $3/2 \notin \mathbb{Z}$！！
           **等等！！停下来！！快检查 `P_i^{<k>}` 里 $T(x)$ 本身含有一个因子 $r$！！**
           计算 $T(x)^\ell = r^\ell \prod_{t=1}^{\mathcal{M}}(1-tx)^\ell$！所以 $\frac{T(x)^\ell}{\ell!}\frac{\omega_i^{(\ell)}}{\omega_i}$ 已经自带了一个 $r^\ell$！
           再乘以 Lemma 5.1(1) 声称的分母 $r^k$（$k \ge \ell$），合起来总共有 $r^{\ell + k} \ge r^{2\ell}$ 个因子 $r$！！
           验证 $r=2, \ell=2$：
           - $\frac{T(x)^2}{2!}\frac{\omega_i''}{\omega_i}$ 中，分子自带 $T^2$ 的 $r^2 = 4$，乘以 $\frac{3}{8}$ 得 $\frac{3}{2}$——分母恰好整除 $r^2 = 4$（实际仅需 $2$）！
           - 一般地，$r^\ell \cdot r^\ell \binom{-1/r}{n_j} = r^{2\ell} \binom{-1/r}{n_j}$；而 $\prod_j \binom{-1/r}{n_j}$ 的分母由 Lemma 3.1 整除 $\prod_j r^{2n_j} = r^{2\ell}$！
           - 因为 $T^\ell$ 自带 $r^\ell$，故 $\frac{T^\ell}{\ell!}\frac{\omega_i^{(\ell)}}{\omega_i}$ 的系数分母整除 $r^{2\ell} / r^\ell = r^\ell \mid r^k$！！
           - 惊险但**完全正确**！（我们的独立精确有理数脚本也已在全部 14 组测试中逐项断言了 `(c * r**k).denominator == 1`，全部通过！）
     - 次数界：$(1-jx)^{-n_j}$ 乘以 $\prod_{t=1}^{\mathcal{M}}(1-tx)^\ell$ 为整系数多项式，次数 $\le \ell\mathcal{M} - \ell \le \ell\mathcal{M}$，故 $P_i^{\langle k \rangle}$ 次数 $\le D + (k-\ell)\mathcal{M} + \ell\mathcal{M} = D + k\mathcal{M}$。
     - 项 (2)：$R^{\langle k \rangle} = \sum_{i=0}^m P_i^{\langle k \rangle}\omega_i = \sum_{s=1}^q P_{i_s}^{\langle k \rangle}\omega_{i_s}$，因为 $P_i \equiv 0 \implies P_i^{\langle k \rangle} \equiv 0$。
  4. **项 (4) 大小界核验（L638–652）**：
     - 由 $|p_{i,v}| \le B_0 (2\mathcal{M})^v$ 及 $\binom{v}{k-\ell} \le 2^v$、$4\mathcal{M}/n_0 \le 4\mathcal{M}/N \le 1/2$：
       $$\frac{|P_i^{(k-\ell)}(1/n_0)|}{(k-\ell)!} \le B_0 \sum_{v=k-\ell}^D (2\mathcal{M})^v 2^v n_0^{-(v-(k-\ell))} = n_0^{k-\ell} B_0 \sum_{v=k-\ell}^D \left(\frac{4\mathcal{M}}{n_0}\right)^v \le 2 n_0^{k-\ell} B_0 \le 2(2N)^{k-\ell} B_0.$$
       （注：这里 $4\mathcal{M}/n_0 < 1$，从 $v=k-\ell$ 起求和甚至还带有 $(4\mathcal{M}/n_0)^{k-\ell} \le 1$，放缩为 $\le 2$ 严格成立。）
     - $0 < T(1/n_0) = r\prod_{j=1}^{\mathcal{M}}(1 - j/n_0) < r$。
     - 对第二因子，每一项中 $0 < 1 - j/n_0 < 1$，故 $\prod_{t=1}^{\mathcal{M}}(1-t/n_0)^\ell / \prod_{j=1}^{\beta_i-1}(1-j/n_0)^{n_j} = \prod_{j=1}^{\beta_i-1}(1-j/n_0)^{\ell-n_j} \prod_{t=\beta_i}^{\mathcal{M}}(1-t/n_0)^\ell \le 1$，而 $\left|\binom{-1/r}{n_j}\right| \le 1$，求和项数为 $\binom{\ell+\beta_i-2}{\beta_i-2} \le 2^{\ell+\mathcal{M}}$，再乘 $r^\ell \mathcal{M}^\ell$ 即得 $\le 2^{\mathcal{M}}(2r\mathcal{M})^\ell$（对 $i=0$ 为 $1 \le 2^{\mathcal{M}}$ 亦成立）。
     - 合并求和：因 $T(1/n_0)^{k-\ell} \le r^{k-\ell}$ 且 $\mathcal{M} < N \le \mathcal{N}$：
       $$|P_i^{\langle k \rangle}(1/n_0)| \le \sum_{\ell=0}^k r^{k-\ell} \cdot 2(2N)^{k-\ell} B_0 \cdot 2^{\mathcal{M}}(2r\mathcal{M})^\ell \le 2(k+1)(2rN)^k 2^{\mathcal{M}} B_0 \le (4r\mathcal{N})^{k+1} 2^{\mathcal{M}} B_0$$
       （利用 $2(k+1)2^k \le 4^{k+1}$ 对所有 $k \ge 0$ 成立）。**完全精确！**

---

### 检查项 8：L655–695 Prop 2.4 的证明（$D$ 与 $\widetilde{\Delta}_S$ 是否独立于 $n_0$？）
- **状态**：**通过（无任何循环依赖，所有界逐项核验无误）**
- **核验**：
  - **独立性检查**：核对 eq. (2.6)（L360–362）与 L350–358：
    - $C_1, C_2$ 仅依赖 $m, \varepsilon_0, \gamma, r$；
    - $c, C, u, U, w, W$ 仅依赖 $r, m, \varepsilon_0, \gamma, \alpha, \theta, \delta_C, C_1, C_2, N, \mathcal{M}, \mathcal{N}$；
    - $b = 2(2s/a)^{1/r}$ 仅依赖 $r, s, a$；
    - $D = 1 + \left\lfloor \frac{\log\left(bcw ((\mathcal{N}+\lfloor N/K_0\rfloor)!)^{1/r}\right)}{\log(W/C)} \right\rfloor$ **完全不依赖 $n_0$**（只依赖区间左端点 $\mathcal{N}$ 和全局参数）。
  - 因而 Lemma 3.2 构造的 $P_0, \dots, P_m$、支撑 $S$ 以及非零多项式 $\widetilde{\Delta}_S \in \mathbb{Z}[x]$ **均在选取 $n_0$ 之前完全固定**，仅依赖 $(\beta_1,\dots,\beta_m), D, \mathcal{M}, r$。
  - 于是假设 (2.4) 失败，集合 $S_{\mathrm{adm}} := \{n \in [\mathcal{N}, \mathcal{N}+\lfloor N/K_0\rfloor) \cap [N,2N) : n, n-\beta_1,\dots,n-\beta_m \text{ 合法}\}$ 满足 $|S_{\mathrm{adm}}| > A_0 N / \mathcal{M}^{m+1}$。因 $n \mapsto 1/n$ 在 $S_{\mathrm{adm}}$ 上单射，
    $$\sum_{n \in S_{\mathrm{adm}}} \operatorname{ord}_{x=1/n} \widetilde{\Delta}_S(x) \le \deg(\widetilde{\Delta}_S) \le (m+2)D,$$
    故必存在 $n_0 \in S_{\mathrm{adm}}$ 满足 $a = \operatorname{ord}_{x=1/n_0}\widetilde{\Delta}_S(x) \le \frac{(m+2)D}{A_0 N}\mathcal{M}^{m+1}$。零循环依赖！
  - 收口不等式（L670–693）逐项核验（Theorem 1.1 参数 $m=4, A_0=600, \delta_C=1/100, c_D=1, \theta=1/6$）：
    - $a\mathcal{M} \le \frac{6}{600} D \cdot \frac{\mathcal{M}^6}{N} \le \frac{1}{100} D = \delta_C D$；
    - $a \le \frac{6}{600} N^{5/6} < \frac{1}{4} N^{5/6}$，故 $a + 5 < N^{5/6}$；
    - $Z = r^{a+4} n_0^{D + (a+4)\mathcal{M}} \le r^{\delta_C D + 4} (2\mathcal{N})^{(1+\delta_C)D + 4\mathcal{M}} \le (2r\mathcal{N})^{5\mathcal{M}} (r^{\delta_C}(2\mathcal{N})^{1+\delta_C})^D = c C^D$；
    - $|p_{s,j}| \le (4r\mathcal{N})^{k_j+1} 2^{\mathcal{M}} B_0 \le (4r\mathcal{N})^{N^{5/6}} (2C_1)^{\mathcal{M}} U^D = u U^D$；
    - $|R^{\langle k_j \rangle}(1/n_0)| \le 2(2r\mathcal{N})^{k_j} B_0 (4\mathcal{M}/\mathcal{N})^{\mathcal{O}+1} < 2(2r\mathcal{N})^{N^{5/6}} C_1^{\mathcal{M}} \left(\frac{\mathcal{N}^\gamma}{C_2 (2\mathcal{M})^\alpha (4\mathcal{M})^\gamma}\right)^{-D} = w W^{-D}$（利用 $\mathcal{O}+1 > \gamma D$ 且 $4\mathcal{M}/\mathcal{N} \le 1/2$）。
  - **全部精确无误！**

---

### 审查发现的轻微表述/笔误汇总（均不影响 Theorem 1.1 正确性）

| 位置 | 性质 | 具体内容 | 建议修补 |
|---|---|---|---|
| L588 (Lemma 4.2) | 轻微省略 | 在小圆盘 $U \subset \{|x|<1/\mathcal{M}\}$ 上得到 $\sum c_s P_{i_s}\omega_{i_s} = 0$ 后直接调用 Lemma 4.1（要求在 $0$ 的邻域成立）。 | 补一句“由 $\{|x|<1/\mathcal{M}\}$ 上的全纯函数唯一性定理，该等式在 $0$ 的邻域上亦恒成立”。 |
| L604 (Lemma 4.3) | 略写 | 仅用“Applying $(T\frac{d}{dx})^J$ inductively”略过归纳细节。 | 可如本报告清单项 6 所示补出 $J \to J+1$ 显式递推（2–3 行即可）。 |
| L313 | 笔误（非 Thm 1.1） | 写 “fourth row of Table 1”，实际 Lemma 2.4 验证的是**第五行**（$1 < \kappa < 2$）。 | `fourth row` $\to$ `fifth row`。 |
| L306 | 笔误（非 Thm 1.1） | 括号内写 `as \mathcal{M} \le N^{1/4}`，对 Thm 1.2(iii)（$\kappa \ge 17$）的 $\theta \in (1/4, 1/3)$ 不适用（但结论仍成立）。 | 改为 `as \mathcal{M} \le N^\theta` with $\theta < 1$。 |
| L263 | 略写（非 Thm 1.1） | $\kappa \ge 17$ 行未显式要求 $\delta_1 \le \min(L_1/4, 1/4)$，而 L661/L673 用到了这两个不等式。 | 显式注明取 $0 < \delta_1 \le \min(L_1/4, 1/4)$ 且充分小。 |
| L520 | 轻微措辞 | 写 “holds strictly for every $D \ge 1$”；当 $1 < \gamma < 2$ 且 $D$ 极小时 $K = \lfloor \gamma D \rfloor - D$ 可为 $0$。 | 改为对所有满足 $\lfloor \gamma D \rfloor > D$ 的 $D$（引理已假设 $D$ 充分大）。 |

---

## 4. 独立精确有理数 Python 数值检验

为避免纯符号阅读产生盲区，编写了完全独立、100% 使用 Python 标准库 `fractions.Fraction` 精确有理数运算（**零浮点数运算**）的检验脚本，对 Theorem 1.1（$m=4, \gamma=3$）的整个逻辑链进行端到端验算：

1. **7 组满支撑（$q=5$）实例**：覆盖 $r=2$ 的 $D \in \{6, 8, 10, 12\}$、多组 $\beta$ 元组（含非等差 $(4,6,8,12)$ 与稀疏 $(2,6,10,14)$）以及 $r=3, \beta=(3,6,9,12)$；
2. **5 组刻意构造的退化支撑（$q = 4$ 与 $q = 3$）实例**：包含 $0 \in S$（如 $P_4 \equiv 0$ 或 $P_3=P_4 \equiv 0$）以及 **$0 \notin S$**（$P_0 \equiv 0$、$P_0=P_4 \equiv 0$、$P_0=P_1 \equiv 0$）；
3. **2 组高零点重数压力测试（$x = 0$ 处 $a = 17$ 与 $a = 15$）**：在 $T(0) = r \neq 0$ 但 $\operatorname{ord}_0(\widetilde{\Delta}_S) = a$ 极大的奇异点上直接检验 Lemma 4.3 与 Lemma 5.1(3)。

每组实例均以精确有理数逐项断言：
- Lemma 3.1：所有 Taylor 系数 $b_{i,\ell} \ge 0$、分母整除 $r^{2\ell}$、上界 $\le 2^{\beta_i}(2\beta_i)^\ell$；
- Lemma 3.2：解存在、至少一个 $P_1,\dots,P_4 \not\equiv 0$、$P_0 \in \mathbb{Z}[x]$、余项消没阶 $\operatorname{ord}_0(R) \ge \mathcal{O}+1$；
- Lemma 4.2：$\widetilde{\Delta}_S \not\equiv 0$ 且 $\deg(\widetilde{\Delta}_S) \le qD + \binom{q}{2}\mathcal{M}$；
- Lemma 5.1(1)–(2)：所有 $P_i^{\langle k \rangle}$ 次数 $\le D + k\mathcal{M}$、**Nagata 整性 $r^k P_i^{\langle k \rangle} \in \mathbb{Z}[x]$（$k!$ 分母完全消去）**、$i \notin S \implies P_i^{[k]} \equiv P_i^{\langle k \rangle} \equiv 0$，以及精确幂级数恒等式 $\sum_{i \in S} P_i^{\langle k \rangle}\omega_i \equiv \frac{T^k}{k!} R^{(k)}$；
- Lemma 4.3 & 5.1(3)：$\big(P_{i_s}^{[k]}(\alpha)\big)_{k < a+q}$ 与 $\big(P_{i_s}^{\langle k \rangle}(\alpha)\big)_{k < a+q}$ 均满秩 $q$，选出非奇异 $q\times q$ 子阵 $p_{s,j}$ 且 $Z = r^{a+m} n_0^{D+(a+m)\mathcal{M}}$ 清空全部 $p_{s,j}$ 分母；
- Prop 2.2 / 2.4 矛盾链：在具体正整向量 $\mathbf{p} \in \mathbb{N}^{m+1}$ 上验证 $\exists j$ 使 $\sum_{s=1}^q p_{s,j} p_{i_s} \neq 0$、精确恒等式 (L388) 与下界 $\frac{1}{Z} \le \left|\sum_{s=1}^q p_{s,j} p_{i_s}\right| \le m x (\max |p_{s,j}|) \rho + x |R^{\langle k_j \rangle}(1/n_0)|$。

### 4.1 完整检验代码

```python
#!/usr/bin/env python3
"""
Independent referee audit script for paper_draft.tex Theorem 1.1 (N^{5/6}).
Uses 100% exact rational arithmetic (fractions.Fraction) from scratch.
"""
from fractions import Fraction
import math


# ---------- Exact polynomial utilities over Q (list of Fractions, low to high) ----------
def poly_trim(p):
    p = list(p)
    while len(p) > 1 and p[-1] == 0:
        p.pop()
    return p if p else [Fraction(0)]


def poly_is_zero(p):
    return all(c == 0 for c in p)


def poly_deg(p):
    p = poly_trim(p)
    return -1 if poly_is_zero(p) else len(p) - 1


def poly_add(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] += b[i]
    return poly_trim(res)


def poly_sub(a, b):
    n = max(len(a), len(b))
    res = [Fraction(0)] * n
    for i in range(len(a)):
        res[i] += a[i]
    for i in range(len(b)):
        res[i] -= b[i]
    return poly_trim(res)


def poly_mul(a, b):
    if poly_is_zero(a) or poly_is_zero(b):
        return [Fraction(0)]
    res = [Fraction(0)] * (len(a) + len(b) - 1)
    for i, ca in enumerate(a):
        if ca == 0:
            continue
        for j, cb in enumerate(b):
            if cb != 0:
                res[i + j] += ca * cb
    return poly_trim(res)


def poly_deriv(p):
    if len(p) <= 1:
        return [Fraction(0)]
    return poly_trim([p[i] * i for i in range(1, len(p))])


def poly_eval(p, x):
    val = Fraction(0)
    for c in reversed(p):
        val = val * x + c
    return val


def poly_ord_at(p, alpha):
    if poly_is_zero(p):
        return None
    cur = p
    k = 0
    while poly_eval(cur, alpha) == 0:
        cur = poly_deriv(cur)
        k += 1
    return k


def poly_det(mat):
    """Exact cofactor determinant for small q x q polynomial matrices (q <= 5)."""
    q = len(mat)
    if q == 1:
        return poly_trim(mat[0][0])
    if q == 2:
        return poly_sub(poly_mul(mat[0][0], mat[1][1]), poly_mul(mat[0][1], mat[1][0]))
    total = [Fraction(0)]
    for col in range(q):
        entry = mat[0][col]
        if poly_is_zero(entry):
            continue
        minor = [[mat[r][c] for c in range(q) if c != col] for r in range(1, q)]
        term = poly_mul(entry, poly_det(minor))
        total = poly_add(total, term) if col % 2 == 0 else poly_sub(total, term)
    return poly_trim(total)


# ---------- Exact linear algebra over Q ----------
def rref_nullspace(rows, ncols):
    """Return exact basis of right nullspace of rows (list of lists of Fraction)."""
    A = [list(r) for r in rows]
    nrows = len(A)
    pivots = []
    r = 0
    for c in range(ncols):
        piv = None
        for i in range(r, nrows):
            if A[i][c] != 0:
                piv = i
                break
        if piv is None:
            continue
        A[r], A[piv] = A[piv], A[r]
        inv = Fraction(1) / A[r][c]
        A[r] = [v * inv for v in A[r]]
        for i in range(nrows):
            if i != r and A[i][c] != 0:
                fac = A[i][c]
                A[i] = [A[i][j] - fac * A[r][j] for j in range(ncols)]
        pivots.append(c)
        r += 1
    piv_set = set(pivots)
    free_cols = [c for c in range(ncols) if c not in piv_set]
    basis = []
    for fc in free_cols:
        vec = [Fraction(0)] * ncols
        vec[fc] = Fraction(1)
        for row_idx, pc in enumerate(pivots):
            vec[pc] = -A[row_idx][fc]
        lcm_d = 1
        for v in vec:
            lcm_d = math.lcm(lcm_d, v.denominator)
        ivec = [int(v * lcm_d) for v in vec]
        g = math.gcd(*[abs(x) for x in ivec if x != 0])
        basis.append([x // g for x in ivec])
    return basis


def matrix_rank_and_submatrix(mat):
    """Exact rank over Q; also returns indices of linearly independent rows."""
    if not mat:
        return 0, []
    nrows = len(mat)
    ncols = len(mat[0])
    basis_rows = []
    basis_pivs = []
    chosen_indices = []
    for idx in range(nrows):
        vec = [Fraction(v) for v in mat[idx]]
        for b, p in zip(basis_rows, basis_pivs):
            if vec[p] != 0:
                fac = vec[p]
                vec = [vec[j] - fac * b[j] for j in range(ncols)]
        piv = next((j for j in range(ncols) if vec[j] != 0), None)
        if piv is not None:
            inv = Fraction(1) / vec[piv]
            basis_rows.append([v * inv for v in vec])
            basis_pivs.append(piv)
            chosen_indices.append(idx)
    return len(chosen_indices), chosen_indices


def det_q(mat):
    """Exact determinant of square matrix of Fractions via Gaussian elimination."""
    n = len(mat)
    A = [[Fraction(v) for v in row] for row in mat]
    sign = 1
    det = Fraction(1)
    for c in range(n):
        piv = next((i for i in range(c, n) if A[i][c] != 0), None)
        if piv is None:
            return Fraction(0)
        if piv != c:
            A[c], A[piv] = A[piv], A[c]
            sign = -sign
        det *= A[c][c]
        for i in range(c + 1, n):
            if A[i][c] != 0:
                fac = A[i][c] / A[c][c]
                for j in range(c, n):
                    A[i][j] -= fac * A[c][j]
    return det * sign


# ---------- Exact series & differential operators for omega_i ----------
def omega_series(beta, r, max_deg):
    """Exact Taylor coefficients of prod_{j=1}^{beta-1} (1 - jx)^{-1/r} up to x^{max_deg}."""
    c = [Fraction(1)]
    for k in range(1, max_deg + 1):
        c.append(c[-1] * Fraction(r * (k - 1) + 1, r * k))
    ser = [Fraction(0)] * (max_deg + 1)
    ser[0] = Fraction(1)
    for j in range(1, beta):
        fac = [c[k] * (j ** k) for k in range(max_deg + 1)]
        new_ser = [Fraction(0)] * (max_deg + 1)
        for a in range(max_deg + 1):
            if ser[a] == 0:
                continue
            for b in range(max_deg + 1 - a):
                new_ser[a + b] += ser[a] * fac[b]
        ser = new_ser
    return ser


def build_T_and_TA(betas, M, r):
    """T(x) = r * prod_{j=1}^M (1 - jx) and T(x)*A_i(x) in Z[x]."""
    T = [Fraction(r)]
    for j in range(1, M + 1):
        T = poly_mul(T, [Fraction(1), Fraction(-j)])
    TAs = [[Fraction(0)]]  # A_0 = 0
    for beta in betas:
        TA = [Fraction(0)]
        for j in range(1, beta):
            term = [Fraction(j)]
            for t in range(1, M + 1):
                if t != j:
                    term = poly_mul(term, [Fraction(1), Fraction(-t)])
            TA = poly_add(TA, term)
        TAs.append(TA)
    return T, TAs


def build_bracket_and_angle(P_list, T, TAs, max_k):
    """Compute P_i^{[k]} and P_i^{<k>} exactly using BPZ Lemma 6.1 recurrence."""
    m = len(P_list) - 1
    P_sq = [[poly_trim(P) for P in P_list]]
    for k in range(1, max_k + 1):
        row = []
        for i in range(m + 1):
            prev = P_sq[k - 1][i]
            nxt = poly_add(poly_mul(T, poly_deriv(prev)), poly_mul(TAs[i], prev))
            row.append(nxt)
        P_sq.append(row)

    q_poly = {0: {}, 1: {1: [Fraction(1)]}}
    Tp = poly_deriv(T)
    for k in range(1, max_k):
        q_poly[k + 1] = {}
        q_poly[k + 1][k + 1] = [Fraction(1)]
        q_poly[k + 1][1] = poly_deriv(poly_mul(q_poly[k][1], T))
        for j in range(2, k + 1):
            t1 = poly_mul(poly_deriv(q_poly[k][j]), T)
            t2 = poly_mul([Fraction(j)], poly_mul(q_poly[k][j], Tp))
            t3 = q_poly[k][j - 1]
            q_poly[k + 1][j] = poly_add(poly_add(t1, t2), t3)

    P_ang = [[poly_trim(P) for P in P_list]]
    for k in range(1, max_k + 1):
        row = []
        inv_kfact = Fraction(1, math.factorial(k))
        for i in range(m + 1):
            acc = P_sq[k][i]
            for j in range(1, k):
                sub = poly_mul([Fraction(math.factorial(j))], poly_mul(q_poly[k][j], P_ang[j][i]))
                acc = poly_sub(acc, sub)
            row.append([c * inv_kfact for c in acc])
        P_ang.append(row)

    return P_sq, P_ang, q_poly


def remainder_series(P_list, omegas, max_deg):
    res = [Fraction(0)] * (max_deg + 1)
    for P, om in zip(P_list, omegas):
        for k, c in enumerate(P):
            if c == 0:
                continue
            for l in range(max_deg + 1 - k):
                res[k + l] += c * om[l]
    return res


def solve_pade(betas, r, D, gamma_num, gamma_den, force_zero_indices=(), combine_basis=True):
    """
    Solve Lemma 3.2 system L_v(tilde_p) = 0 (v = D+1..O) with optional forced-zero polynomials.
    Returns (P_list, omegas, O, null_dim).
    """
    m = len(betas)
    O = (gamma_num * D) // gamma_den
    max_deg = O + 10
    omegas = [[Fraction(1)] + [Fraction(0)] * max_deg] + [omega_series(b, r, max_deg) for b in betas]

    for i, b in enumerate(betas, 1):
        for ell in range(O + 1):
            val = omegas[i][ell]
            assert val >= 0
            assert (val * (r ** (2 * ell))).denominator == 1
            assert val <= (2 ** b) * ((2 * b) ** ell)

    ncols = m * (D + 1)
    rows = []
    for v in range(D + 1, O + 1):
        row = [Fraction(0)] * ncols
        for i in range(1, m + 1):
            for k in range(D + 1):
                row[(i - 1) * (D + 1) + k] = omegas[i][v - k] * (r ** (2 * v))
        rows.append(row)

    for zi in force_zero_indices:
        if zi == 0:
            for v in range(D + 1):
                row = [Fraction(0)] * ncols
                for i in range(1, m + 1):
                    for k in range(v + 1):
                        row[(i - 1) * (D + 1) + k] = omegas[i][v - k] * (r ** (2 * D))
                rows.append(row)
        else:
            for k in range(D + 1):
                row = [Fraction(0)] * ncols
                row[(zi - 1) * (D + 1) + k] = Fraction(1)
                rows.append(row)

    basis = rref_nullspace(rows, ncols)
    assert len(basis) > 0, f"Nullspace unexpectedly empty for force_zero={force_zero_indices}"
    if combine_basis:
        sol = [sum((idx + 1) * b[j] for idx, b in enumerate(basis)) for j in range(ncols)]
    else:
        sol = basis[0]
    scale = r ** (2 * D)
    P_list = [None] * (m + 1)
    for i in range(1, m + 1):
        P_list[i] = poly_trim([Fraction(sol[(i - 1) * (D + 1) + k] * scale) for k in range(D + 1)])
    p0 = []
    for v in range(D + 1):
        s = Fraction(0)
        for i in range(1, m + 1):
            for k in range(min(v, len(P_list[i]) - 1) + 1):
                s -= P_list[i][k] * omegas[i][v - k]
        assert s.denominator == 1, "P_0 coefficient not integer!"
        p0.append(s)
    P_list[0] = poly_trim(p0)
    return P_list, omegas, O, len(basis)


def series_deriv(ser):
    return [ser[i] * i for i in range(1, len(ser))]


def series_mul_poly(poly, ser, max_deg):
    res = [Fraction(0)] * (max_deg + 1)
    for a, ca in enumerate(poly):
        if ca == 0:
            continue
        for b in range(min(len(ser), max_deg + 1 - a)):
            if ser[b] != 0:
                res[a + b] += ca * ser[b]
    return res


def audit_instance(label, betas, r, D, n0, force_zero_indices=(), combine_basis=True, expected_q=None):
    m = len(betas)
    M = max(betas)
    P_list, omegas, O, null_dim = solve_pade(betas, r, D, 3, 1, force_zero_indices, combine_basis=combine_basis)

    S = [i for i in range(m + 1) if not poly_is_zero(P_list[i])]
    q = len(S)
    assert any(i >= 1 for i in S), "At least one of P_1..P_m must be nonzero!"
    if expected_q is not None:
        assert q == expected_q, f"Expected support size q={expected_q}, got q={q} (S={S})"

    R = remainder_series(P_list, omegas, O + 6)
    for v in range(O + 1):
        assert R[v] == 0, f"r_{v} != 0!"
    actual_ord = next((v for v in range(len(R)) if R[v] != 0), len(R))

    T, TAs = build_T_and_TA(betas, M, r)
    P_sq, P_ang, _ = build_bracket_and_angle(P_list, T, TAs, q + 2)

    det_mat = [[P_sq[k][i] for i in S] for k in range(q)]
    Delta_S = poly_det(det_mat)
    assert not poly_is_zero(Delta_S), f"COUNTEREXAMPLE: Delta_S == 0 in {label}!"
    deg_bound = q * D + (q * (q - 1) // 2) * M
    assert poly_deg(Delta_S) <= deg_bound

    alpha = Fraction(1, n0)
    assert poly_eval(T, alpha) != 0
    a = poly_ord_at(Delta_S, alpha)
    max_k = a + q - 1
    if max_k > q + 2:
        P_sq, P_ang, _ = build_bracket_and_angle(P_list, T, TAs, max_k)

    R_k = list(R)
    T_pow = [Fraction(1)]
    for k in range(max_k + 1):
        for i in range(m + 1):
            assert poly_deg(P_ang[k][i]) <= D + k * M
            rk = r ** k
            for c in P_ang[k][i]:
                assert (c * rk).denominator == 1, f"Nagata integrality failed at k={k}, i={i}: {c}"
            if i not in S:
                assert poly_is_zero(P_sq[k][i]) and poly_is_zero(P_ang[k][i]), "Zero P_i became nonzero!"
        check_deg = O - k + 3
        lhs_ser = [Fraction(0)] * (check_deg + 1)
        for i in S:
            part = series_mul_poly(P_ang[k][i], omegas[i], check_deg)
            for t in range(check_deg + 1):
                lhs_ser[t] += part[t]
        rhs_ser = [c * Fraction(1, math.factorial(k)) for c in series_mul_poly(T_pow, R_k, check_deg)]
        assert lhs_ser == rhs_ser, f"Remainder identity R^{{<{k}>}} failed!"
        assert all(lhs_ser[t] == 0 for t in range(O - k + 1)), f"Vanishing order of R^{{<{k}>}} < O-k!"
        R_k = series_deriv(R_k)
        T_pow = poly_mul(T_pow, T)

    eval_sq = [[poly_eval(P_sq[k][i], alpha) for i in S] for k in range(a + q)]
    eval_ang = [[poly_eval(P_ang[k][i], alpha) for i in S] for k in range(a + q)]
    rk_sq, _ = matrix_rank_and_submatrix(eval_sq)
    rk_ang, chosen_ks = matrix_rank_and_submatrix(eval_ang)
    assert rk_sq == q and rk_ang == q, f"Rank failure: rk_sq={rk_sq}, rk_ang={rk_ang}, q={q}"

    p_mat = [[eval_ang[k][s] for k in chosen_ks] for s in range(q)]
    assert det_q(p_mat) != 0

    Z = (r ** (a + m)) * (n0 ** (D + (a + m) * M))
    for s in range(q):
        for j in range(q):
            assert (p_mat[s][j] * Z).denominator == 1

    x_sim = 10 ** 30
    omega_vals = [Fraction(1)]
    for b in betas:
        val = Fraction(0)
        pw = Fraction(1)
        for coeff in omega_series(b, r, 45):
            val += coeff * pw
            pw *= alpha
        omega_vals.append(val)
    p_vec = [x_sim]
    for i in range(1, m + 1):
        prod = omega_vals[i] * x_sim
        p_vec.append((2 * prod.numerator + prod.denominator) // (2 * prod.denominator))
    assert all(pi >= 1 for pi in p_vec)

    lin_vals = [sum(p_mat[s][j] * p_vec[S[s]] for s in range(q)) for j in range(q)]
    nonzero_js = [j for j in range(q) if lin_vals[j] != 0]
    assert len(nonzero_js) >= 1, "COUNTEREXAMPLE: sum p_{s,j} p_{i_s} == 0 for ALL j!"
    j0 = nonzero_js[0]
    assert abs(lin_vals[j0]) >= Fraction(1, Z)

    lhs = lin_vals[j0]
    term1 = -x_sim * sum(p_mat[s][j0] * (omega_vals[S[s]] - Fraction(p_vec[S[s]], x_sim)) for s in range(q))
    term2 = x_sim * sum(p_mat[s][j0] * omega_vals[S[s]] for s in range(q))
    assert lhs == term1 + term2

    rho = max(abs(omega_vals[i] - Fraction(p_vec[i], x_sim)) for i in range(1, m + 1))
    max_p = max(abs(p_mat[s][j0]) for s in range(q))
    rem_val = abs(sum(p_mat[s][j0] * omega_vals[S[s]] for s in range(q)))
    assert Fraction(1, Z) <= abs(lhs) <= m * x_sim * max_p * rho + x_sim * rem_val

    print(
        f"[PASS] {label:32s} | D={D:2d} O={O:2d} null={null_dim:2d} | S={str(S):15s} (q={q}) | "
        f"ord_0(R)>={actual_ord} | deg(Delta_S)={poly_deg(Delta_S):3d}<={deg_bound:3d} | "
        f"a(1/{n0})={a} | rk={rk_ang} | k={chosen_ks}"
    )
    return Delta_S, P_sq, P_ang, S, T


def test_nonzero_multiplicity_at_zero(label, combine_basis, expected_q):
    """Stress-test Lemma 4.3 at x = 0 where T(0) = r != 0 and a = ord_{x=0}(Delta_S) > 0 is LARGE."""
    betas = [2, 4, 6, 8]
    r, D, M = 2, 6, 8
    P_list, omegas, O, _ = solve_pade(betas, r, D, 3, 1, combine_basis=combine_basis)
    S = [i for i in range(5) if not poly_is_zero(P_list[i])]
    q = len(S)
    assert q == expected_q
    T, TAs = build_T_and_TA(betas, M, r)
    P_sq, P_ang, _ = build_bracket_and_angle(P_list, T, TAs, q)
    Delta_S = poly_det([[P_sq[k][i] for i in S] for k in range(q)])
    assert not poly_is_zero(Delta_S)
    a0 = poly_ord_at(Delta_S, Fraction(0))
    assert a0 >= O - D, f"Expected large vanishing order at 0, got {a0}"
    P_sq, P_ang, _ = build_bracket_and_angle(P_list, T, TAs, a0 + q - 1)
    rk_before, _ = matrix_rank_and_submatrix([[poly_eval(P_ang[k][i], Fraction(0)) for i in S] for k in range(q)])
    rk_full_sq, _ = matrix_rank_and_submatrix([[poly_eval(P_sq[k][i], Fraction(0)) for i in S] for k in range(a0 + q)])
    rk_full_ang, ks = matrix_rank_and_submatrix([[poly_eval(P_ang[k][i], Fraction(0)) for i in S] for k in range(a0 + q)])
    assert rk_before < q, "Expected rank deficiency at x=0 for k < q"
    assert rk_full_sq == q and rk_full_ang == q
    print(
        f"[PASS] {label:32s} | q={q} | a=ord_0(Delta_S)={a0:2d} | "
        f"rk(k<{q})={rk_before} < {q} | rk(k<{a0+q})={rk_full_ang} == {q} | k={ks}"
    )


if __name__ == "__main__":
    print("=== Independent Exact-Rational Referee Audit of Theorem 1.1 (m=4, gamma=3) ===")
    audit_instance("Full q=5: (2,4,6,8), D=6", [2, 4, 6, 8], r=2, D=6, n0=1000, combine_basis=True, expected_q=5)
    audit_instance("Full q=5: (2,4,6,8), D=8", [2, 4, 6, 8], r=2, D=8, n0=1000, combine_basis=True, expected_q=5)
    audit_instance("Full q=5: (2,4,6,8), D=10", [2, 4, 6, 8], r=2, D=10, n0=1000, combine_basis=True, expected_q=5)
    audit_instance("Full q=5: (2,4,6,8), D=12", [2, 4, 6, 8], r=2, D=12, n0=1000, combine_basis=True, expected_q=5)
    audit_instance("Full q=5: (2,6,10,14), D=8", [2, 6, 10, 14], r=2, D=8, n0=2000, combine_basis=True, expected_q=5)
    audit_instance("Full q=5: (4,6,8,12), D=8", [4, 6, 8, 12], r=2, D=8, n0=2000, combine_basis=True, expected_q=5)
    audit_instance("Full q=5: r=3,(3,6,9,12), D=6", [3, 6, 9, 12], r=3, D=6, n0=2000, combine_basis=True, expected_q=5)

    audit_instance("Degen q=4 (P_4=0, 0 in S)", [2, 4, 6, 8], r=2, D=8, n0=1000, force_zero_indices=(4,), combine_basis=True, expected_q=4)
    audit_instance("Degen q=4 (P_0=0, 0 not in S)", [2, 4, 6, 8], r=2, D=8, n0=1000, force_zero_indices=(0,), combine_basis=True, expected_q=4)
    audit_instance("Degen q=3 (P_3=P_4=0, 0 in S)", [2, 4, 6, 8], r=2, D=8, n0=1000, force_zero_indices=(3, 4), combine_basis=True, expected_q=3)
    audit_instance("Degen q=3 (P_0=P_4=0, 0 not in S)", [2, 4, 6, 8], r=2, D=8, n0=1000, force_zero_indices=(0, 4), combine_basis=True, expected_q=3)
    audit_instance("Degen q=3 (P_0=P_1=0, 0 not in S)", [2, 4, 6, 8], r=2, D=8, n0=1000, force_zero_indices=(0, 1), combine_basis=True, expected_q=3)

    test_nonzero_multiplicity_at_zero("High-mult at x=0 (q=3)", combine_basis=False, expected_q=3)
    test_nonzero_multiplicity_at_zero("High-mult at x=0 (q=5)", combine_basis=True, expected_q=5)
    print("=== ALL 14 INDEPENDENT EXACT-RATIONAL AUDIT TESTS PASSED ===")
```

### 4.2 实际运行输出（逐字记录）

```text
=== Independent Exact-Rational Referee Audit of Theorem 1.1 (m=4, gamma=3) ===
[PASS] Full q=5: (2,4,6,8), D=6         | D= 6 O=18 null=16 | S=[0, 1, 2, 3, 4] (q=5) | ord_0(R)>=19 | deg(Delta_S)=100<=110 | a(1/1000)=0 | rk=5 | k=[0, 1, 2, 3, 4]
[PASS] Full q=5: (2,4,6,8), D=8         | D= 8 O=24 null=20 | S=[0, 1, 2, 3, 4] (q=5) | ord_0(R)>=25 | deg(Delta_S)=110<=120 | a(1/1000)=0 | rk=5 | k=[0, 1, 2, 3, 4]
[PASS] Full q=5: (2,4,6,8), D=10        | D=10 O=30 null=24 | S=[0, 1, 2, 3, 4] (q=5) | ord_0(R)>=31 | deg(Delta_S)=120<=130 | a(1/1000)=0 | rk=5 | k=[0, 1, 2, 3, 4]
[PASS] Full q=5: (2,4,6,8), D=12        | D=12 O=36 null=28 | S=[0, 1, 2, 3, 4] (q=5) | ord_0(R)>=37 | deg(Delta_S)=130<=140 | a(1/1000)=0 | rk=5 | k=[0, 1, 2, 3, 4]
[PASS] Full q=5: (2,6,10,14), D=8       | D= 8 O=24 null=20 | S=[0, 1, 2, 3, 4] (q=5) | ord_0(R)>=25 | deg(Delta_S)=170<=180 | a(1/2000)=0 | rk=5 | k=[0, 1, 2, 3, 4]
[PASS] Full q=5: (4,6,8,12), D=8        | D= 8 O=24 null=20 | S=[0, 1, 2, 3, 4] (q=5) | ord_0(R)>=25 | deg(Delta_S)=150<=160 | a(1/2000)=0 | rk=5 | k=[0, 1, 2, 3, 4]
[PASS] Full q=5: r=3,(3,6,9,12), D=6    | D= 6 O=18 null=16 | S=[0, 1, 2, 3, 4] (q=5) | ord_0(R)>=19 | deg(Delta_S)=140<=150 | a(1/2000)=0 | rk=5 | k=[0, 1, 2, 3, 4]
[PASS] Degen q=4 (P_4=0, 0 in S)        | D= 8 O=24 null=11 | S=[0, 1, 2, 3]    (q=4) | ord_0(R)>=25 | deg(Delta_S)= 74<= 80 | a(1/1000)=0 | rk=4 | k=[0, 1, 2, 3]
[PASS] Degen q=4 (P_0=0, 0 not in S)    | D= 8 O=24 null=11 | S=[1, 2, 3, 4]    (q=4) | ord_0(R)>=25 | deg(Delta_S)= 74<= 80 | a(1/1000)=0 | rk=4 | k=[0, 1, 2, 3]
[PASS] Degen q=3 (P_3=P_4=0, 0 in S)    | D= 8 O=24 null= 2 | S=[0, 1, 2]       (q=3) | ord_0(R)>=25 | deg(Delta_S)= 45<= 48 | a(1/1000)=0 | rk=3 | k=[0, 1, 2]
[PASS] Degen q=3 (P_0=P_4=0, 0 not in S) | D= 8 O=24 null= 2 | S=[1, 2, 3]       (q=3) | ord_0(R)>=25 | deg(Delta_S)= 45<= 48 | a(1/1000)=0 | rk=3 | k=[0, 1, 2]
[PASS] Degen q=3 (P_0=P_1=0, 0 not in S) | D= 8 O=24 null= 2 | S=[2, 3, 4]       (q=3) | ord_0(R)>=25 | deg(Delta_S)= 45<= 48 | a(1/1000)=0 | rk=3 | k=[0, 1, 2]
[PASS] High-mult at x=0 (q=3)           | q=3 | a=ord_0(Delta_S)=17 | rk(k<3)=2 < 3 | rk(k<20)=3 == 3 | k=[0, 1, 19]
[PASS] High-mult at x=0 (q=5)           | q=5 | a=ord_0(Delta_S)=15 | rk(k<5)=4 < 5 | rk(k<20)=5 == 5 | k=[0, 1, 2, 3, 19]
=== ALL 14 INDEPENDENT EXACT-RATIONAL AUDIT TESTS PASSED ===
```

**数值现象评注**：最后两条高重数压力测试尤为说明问题——在 $x = 0$ 处（$T(0) = r = 2 \neq 0$），$q=3$ 时 $a = \operatorname{ord}_0(\widetilde{\Delta}_S) = 17$，$q=5$ 时 $a = 15$，矩阵在 $k < a+q-1 = 19$ 之前秩始终亏缺为 $q - 1$，并**恰好在 Lemma 4.3 给出的精确紧界 $k = a + q - 1 = 19$ 处**跳升为满秩 $q$（选出 `k=[0,1,19]` 与 `k=[0,1,2,3,19]`）。这从实验上直接验证了 Lemma 4.3 不仅正确，而且其上界 $a + q - 1$ 紧到精确整数。
