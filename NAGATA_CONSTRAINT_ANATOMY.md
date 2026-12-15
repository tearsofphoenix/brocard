# 多項式—階乘方程 $O_{P,s}(N^{5/6})$ 之 Nagata 導數分母約束解剖、$p$-進二項式整除銳度與路徑 I／II 結構障礙分析

本技術筆記針對多項式—階乘丟番圖方程 $s \cdot n! = P(x)$（其中 $s \in \mathbb{Z} \setminus \{0\}$，$\deg P = r \ge 2$，重點涵蓋虧格間隙 $\kappa = d = 2$ 之經典 Brocard–Ramanujan 方程 $n! + 1 = x^2$；數值搜尋由 Epstein–Glickman (2020) 驗證至 $n \le 10^{15}$，$abc$ 猜想下有限性由 Overholt (1993)〔狀態：Lean 有條件（顯式假設 `PadeLean.ABC`，見 `PadeLean/OverholtAbc.lean`）〕與 Luca (2002) 給出，先前無條件解析上界為 Bui–Pratt–Zaharescu (2023) 之 $O(N^{33/34})$）的二進區間解數無條件上界 $O_{P,s}(N^{5/6})$〔狀態：Lean 端到端，`Theorem11Main.lean`〕，進行完整的**約束解剖（Constraint Anatomy）**與兩條潛在破局路徑之嚴格代數／算術審計。

全文嚴格區分驗證狀態與角色標籤：`〔狀態：Lean 端到端〕`（主計數定理）、`〔狀態：結構／障礙引理（Lean 4 形式化）〕`、`〔狀態：Lean 有條件（列出假設）〕`、`〔狀態：僅紙面〕`（探索性負面結果分析筆記，非定理背書）。所有新增代數恆等式、$p$-進二項式整除因子與晶格秩／極小值斷崖數據均經純標準庫精確有理數（`fractions.Fraction`）算術核驗。

## 1. $N^{5/6}$ 的四環不等式解剖：Siegel–Minkowski 曲線 vs. Nagata 導數分母斷崖

在平移重數 $m \ge 1$（最優取 $m = 4$）、二進區間 $[N, 2N)$、平移視窗 $\mathcal{M} = \lfloor N^\theta \rfloor$（$0 < \theta < 1$）與同餘平移組 $r \le \beta_1 < \dots < \beta_m \le \mathcal{M}$（$r \mid \beta_i$）下，設局部平移纖維為
$$\mathcal{F}_{\boldsymbol{\beta}} := \bigl\{n \in [N, 2N) : n,\, n - \beta_1,\, \dots,\, n - \beta_m \text{ 皆有整數解}\bigr\}, \qquad R_{\max} := \max_{\boldsymbol{\beta}} |\mathcal{F}_{\boldsymbol{\beta}}|.$$
定義階乘商展開級數 $\omega_0(x) = 1$，$\omega_i(x) = \prod_{j=1}^{\beta_i - 1}(1 - jx)^{-1/r}$（$1 \le i \le m$），其一階有理對數導數系統為
$$T(x)\omega_i'(x) = (T A_i)(x)\omega_i(x), \qquad T(x) := r \prod_{j=1}^{\mathcal{M}}(1 - jx) \in \mathbb{Z}[x] \quad (\deg T = \mathcal{M}),$$
其中 $(T A_i)(x) \in \mathbb{Z}[x]$ 且 $\deg(T A_i) = \mathcal{M} - 1$（$i \ge 1$；$A_0 \equiv 0$）。指數天花板 $\theta \le \frac{1}{m+2} = \frac{1}{6}$ 並非單一公式的產物，而是由以下四條不等式首尾咬合而成：

### 1.1 產生 $\theta \le \frac{1}{m+2}$ 的精確四環鏈條

1. **第一環（寬窄元組計數平衡）〔狀態：Lean 端到端，`PadeLean.nagata_coupled_wide_narrow_ge_rpow`〕**：
   同餘子集解數上界為 $R \ll_{m,r} \frac{N}{\mathcal{M}} + \mathcal{M}^m R_{\max}$。欲使窄區塊項不超過寬區塊項 $\frac{N}{\mathcal{M}} \asymp N^{1-\theta}$，必須設定纖維排斥閾值為
   $$R_{\max} = \left\lfloor \frac{A_0 N}{\mathcal{M}^{m+1}} \right\rfloor \asymp A_0 N^{1 - (m+1)\theta}.$$

2. **第二環（Wronskian 全局次數與鴿籠零點重數）〔狀態：Lean 端到端，`AsymptoticClosure.lean` 之 `prop24_exists_low_multiplicity_point`〕**：
   對非零支撐集 $S = \{i : P_i \neq 0\}$（$q = |S| \in \{1, \dots, m+1\}$），多項式化微分算子 $P_i^{[k]} := \bigl(T(\frac{d}{dx} + A_i)\bigr)^k P_i \in \mathbb{Z}[x]$ 構造之 Wronskian $\widetilde{\Delta}_S(x) = \det\bigl(P_{i_s}^{[k]}(x)\bigr)_{0 \le k < q,\, s \in S} \neq 0$ 滿足次數上界
   $$\deg \widetilde{\Delta}_S \le q D + \binom{q}{2}(\mathcal{M} - 1) \le (m + 2) D \qquad (\mathcal{M} \ll D).$$
   在 $|\mathcal{F}_{\boldsymbol{\beta}}| > R_{\max}$ 下對 $\sum_{n \in \mathcal{F}_{\boldsymbol{\beta}}} \operatorname{ord}_{1/n} \widetilde{\Delta}_S \le \deg \widetilde{\Delta}_S$ 施用鴿籠原理，選出低重數中心 $n_0 \in \mathcal{F}_{\boldsymbol{\beta}}$，其消失重數 $a := \operatorname{ord}_{1/n_0} \widetilde{\Delta}_S$ 滿足
   $$a \le \left\lfloor \frac{(m + 2) D}{R_{\max} + 1} \right\rfloor \le \frac{m + 2}{A_0} \frac{\mathcal{M}^{m+1}}{N} D.$$

3. **第三環（Nagata 算子精確次數、首項係數與單點求值分母）〔狀態：整數性為 Lean 端到端，`NagataIntegrality.lean`；精確首項公式為僅紙面〕**：
   定義正規化 Nagata 算子 $P_i^{\langle u \rangle}(x) := \frac{T(x)^u}{u!} \omega_i(x)^{-1} \frac{d^u}{dx^u}\bigl(P_i(x)\omega_i(x)\bigr)$。由 Nagata (1995) 二項式鏈式法則知 $r^u P_i^{\langle u \rangle}(x) \in \mathbb{Z}[x]$。進一步比較 $T \frac{d}{dx}$ 與乘法項 $(T A_i)$ 的最高次項（$\deg T = \mathcal{M}$ vs. $\deg(T A_i) = \mathcal{M} - 1$），可得**精確次數與首項係數恆等式**：對 $\deg P_i = D$（首項係數 $p_{i,D} \neq 0$），記 $\nu_0 := 0$ 及 $\nu_i := \beta_i - 1$（$i \ge 1$），則
   $$\deg P_i^{\langle u \rangle}(x) = D + u(\mathcal{M} - 1), \qquad [x^{D + u(\mathcal{M}-1)}] P_i^{\langle u \rangle}(x) = p_{i,D} \frac{\bigl((-1)^{\mathcal{M}} \mathcal{M}!\bigr)^u}{u!} \prod_{t=0}^{u-1} \Bigl(\frac{(D - t)r - \nu_i}{r}\Bigr).$$
   特別地，當 $r \mid \beta_i$（$i \ge 1$）時，分子 $(D - t)r - (\beta_i - 1) \equiv 1 \not\equiv 0 \pmod r$ **永不為零**，故次數恆精確達到 $D + u(\mathcal{M} - 1)$（僅比粗糙上界 $D + u\mathcal{M}$ 少一個微不足道的 $u \ll D/\mathcal{M}$）。為跨越重數 $a$ 提取滿秩子矩陣，需取到階數 $u \le a + q - 1 \le a + m$，在 $x = 1/n_0$ 求值時的整數化公分母為
   $$Z_{\mathrm{tight}} = r^u n_0^{D + u(\mathcal{M} - 1)} \mid r^{a+m} n_0^{D + (a+m)(\mathcal{M}-1)}.$$
   定義正規化額外分母膨脹率 $\delta_C(N) := \frac{\log(Z / n_0^D)}{D \log N}$。注意冪因子 $r^{a+m}$ 的貢獻為
   $$\frac{(a + m)\log r}{D \log N} \ll \frac{\mathcal{M}^{m+1} \log r}{N \log N} \asymp \frac{N^{(m+1)\theta - 1}}{\log N} = o(1) \qquad \Bigl(\forall \theta \le \frac{1}{m+1}\Bigr),$$
   故 **$r^u$ 從來不是漸近瓶頸**；真正的主導項完全來自 $n_0^{a\mathcal{M}}$：
   $$\delta_C(N) = \frac{a(\mathcal{M} - 1)\log n_0}{D \log N} + o(1) \le \frac{m + 2}{A_0} N^{(m+2)\theta - 1} + o(1).$$

4. **第四環（含 $\delta_C$ 的 Siegel–Minkowski 非零整數上下界夾擠）〔狀態：固定參數為 Lean 端到端；一般 $\delta_C$ 包絡線為僅紙面〕**：
   加權盒 Siegel 引理（`paper_draft.tex` Lemma 3.2）在消零階 $\mathcal{O} = \lfloor \gamma D \rfloor$（$\gamma = m + 1 - \varepsilon_0$，$\varepsilon_0 \in (0, m-1)$）下給出高度指數
   $$\alpha(m, \varepsilon_0) = \frac{\gamma^2 - (m + 1)}{2\varepsilon_0}, \qquad [x^v] P_i \ll C_1^{\mathcal{M}} \bigl(C_2 (2\mathcal{M})^\alpha\bigr)^D (2\mathcal{M})^v.$$
   對滿秩挑出的非零整數 $I_u = Z \sum_{i=0}^m P_i^{\langle u \rangle}(1/n_0) p_i(n_0) \in \mathbb{Z} \setminus \{0\}$，欲在 $\kappa = d = 2$（有理逼近誤差 $x(n_0)^{-2 + o(1)}$）下迫使 $|I_u| < 1$ 產生矛盾，充要漸近條件為雙重不等式：
   $$\begin{cases}
   \text{逼近誤差項 } < 1: & 1 + \delta_C + \alpha\theta < (\kappa - 1)\bigl(\gamma - 1 - \delta_C - (\alpha + \gamma)\theta\bigr) \quad (\text{取最優 } D \text{ 後等價於下式}), \\
   \text{有效壓縮比 } \chi(\theta, \delta_C) < 1: & \chi(\theta, \delta_C) := \dfrac{1 + \delta_C + \alpha\theta}{\gamma - 1 - \delta_C - (\alpha + \gamma)\theta} < \kappa - 1 = 1 \iff \delta_C < \dfrac{\gamma - 2 - (2\alpha + \gamma)\theta}{2}.
   \end{cases}$$

### 1.2 精確 $(\theta, \delta_C)$ 邊界公式與「垂直斷崖」效應

利用恆等式 $2\alpha(m, \varepsilon_0) + \gamma = \frac{(m+1)(m - \varepsilon_0)}{\varepsilon_0}$，對固定 $(m, \delta_C)$ 關於 $\gamma \in (2 + 2\delta_C, m + 1)$ 極大化 $\theta$，唯一最優消零比為 $\gamma_*(m, \delta_C) = 1 + \sqrt{m(1 + 2\delta_C)}$，給出精確閉式 Minkowski 包絡線〔狀態：僅紙面〕：
$$\theta_{\mathrm{Mink}}(m; \delta_C) = \frac{\bigl(\sqrt{m} - \sqrt{1 + 2\delta_C}\bigr)^2}{m + 1}, \qquad \delta_C^{\max}(m, \theta) = \frac{\bigl(\sqrt{m} - \sqrt{(m + 1)\theta}\bigr)^2 - 1}{2}.$$
在 $m = 4, \theta = \frac{1}{6}$ 處，Siegel 端其實留有顯著的常數級分母餘裕：
- 固定整數參數 $\gamma = 3, \varepsilon_0 = 2, \alpha = 1$ 時：$\delta_C^{\max}(4, 1/6)\big|_{\gamma=3} = \frac{1 - 5(1/6)}{2} = \frac{1}{12} \approx 0.083333$（論文取 $\delta_C = \frac{1}{100} < \frac{1}{12}$，$A_0 = 600$）；
- 最優實參數 $\gamma_* \approx 3.17427$ 時：$\delta_C^{\max}(4, 1/6) = \frac{23 - 4\sqrt{30}}{12} \approx 0.090924$。

**核心解剖結論（L 形階躍斷崖）**：卡住 $\theta = \frac{1}{6}$ 的原因**不是** $\delta_C^{\max} \approx 0.0909$ 不夠大，而是第三環的 $\delta_C(N) \asymp \frac{m+2}{A_0} N^{(m+2)\theta - 1}$ 作為 $\theta$ 的函數在 $N \to \infty$ 時是一道**垂直指數斷崖**：
- 當 $\theta \le \frac{1}{6}$ 時，$N^{6\theta - 1} \le 1$，只需調大常數 $A_0$ 即可把 $\delta_C$ 壓到任意小正數；
- 一旦 $\theta = \frac{1}{6} + \eta$（任意固定 $\eta > 0$），則 $\delta_C(N) \asymp N^{6\eta} \to +\infty$，瞬間衝破任何有限天花板 $\delta_C^{\max} < \infty$。

因此：**任何僅將對數分母 $a \mathcal{M} \log N$ 乘上常數因子 $c \in (0, 1)$ 的改進（例如省去 $17\%$ 或 $99\%$ 的對數分母），僅能等比例縮小常數 $A_0$，所換來的指數增益嚴格為 $\Delta\theta = 0$！** 要獲得 $\Delta\theta > 0$（即 $O_{P,s}(N^{5/6 - \delta})$），充要條件是把單點總分母對數從 $\mathcal{M}\log N$ 乘積級別壓低至冪次次線性級別：

| 放鬆後有效分母條件（對全部 $m \ge 2$ 最優均在 $m = 4$） | 參數 $\lambda$（其中 $\delta_C \ll \frac{\mathcal{M}^{m+1+\lambda}}{N}$） | 視窗上限 $\theta_{\max}(4, \lambda) = \frac{1}{5 + \lambda}$ | 指數增益 $\Delta\theta$ | 對應解數上界 $O_{P,s}(N^{1-\theta})$ |
| :--- | :---: | :---: | :---: | :---: |
| 現有基準（無指數級相消） | $\lambda = 1$ | $\frac{1}{6} \approx 0.16667$ | $0$ | $N^{5/6} \approx N^{0.83333}$ |
| $10\%$ 冪次相消（如有效極點數 $\mathcal{M}^{9/10}$ 或 $a \ll \frac{D}{R_{\max}}\mathcal{M}^{-1/10}$） | $\lambda = \frac{9}{10}$ | $\frac{10}{59} \approx 0.16949$ | $+\frac{1}{354} \approx +0.00282$ | $N^{49/59} \approx N^{0.83051}$ |
| $25\%$ 冪次相消 | $\lambda = \frac{3}{4}$ | $\frac{4}{23} \approx 0.17391$ | $+\frac{1}{138} \approx +0.00725$ | $N^{19/23} \approx N^{0.82609}$ |
| $50\%$ 冪次相消 | $\lambda = \frac{1}{2}$ | $\frac{2}{11} \approx 0.18182$ | $+\frac{1}{66} \approx +0.01515$ | $N^{9/11} \approx N^{0.81818}$ |
| $75\%$ 冪次相消 | $\lambda = \frac{1}{4}$ | $\frac{4}{21} \approx 0.19048$ | $+\frac{1}{42} \approx +0.02381$ | $N^{17/21} \approx N^{0.80952}$ |
| 完全消除導數分母（觸及 Siegel 極限 $\theta_{\mathrm{Mink}}(4)$） | $\lambda = 0$ | $\frac{1}{5} = 0.20000$ | $+\frac{1}{30} \approx +0.03333$ | $N^{4/5} = N^{0.80000}$ |

（註：即便令 $\lambda = 0$，對一般 $m \ge 1$ 線性 Padé 系統而言，$\theta_{\mathrm{Mink}}(m; 0) = \frac{(\sqrt{m}-1)^2}{m+1}$ 在整數 $m$ 上的全局最大值恰在 $m = 4$ 與 $m = 9$ 處取到 $\frac{1}{5}$，故 $N^{4/5}$ 亦為單線性基 $\{1, \omega_1, \dots, \omega_m\}$ 的絕對 Minkowski 極限。）

## 2. Chudnovsky / Rhin–Viola / Hata $p$-進二項式公因子定理與雙重銳度證明

本節嚴格檢驗無理性證明（Chudnovsky (1983)、Rickert (1993)、Hata (1993)、Rhin–Viola (1996)）中的 $p$-進二項式／階乘公因子抵消機制在 $x = 1/n_0$ 求值時究竟能抵消多少分母。

### 2.1 普適整除因子 $\Phi_1(\mathcal{M})^u = \bigl(\mathcal{M}! / \operatorname{lcm}(1, \dots, \mathcal{M})\bigr)^u$ 定理

**定理 2.1（Nagata 求值向量的普適二項式公因子，狀態：僅紙面，經 $1,260/1,260$ 組精確有理數算術核驗）**
設 $r \ge 2$，$\mathcal{M} \ge 1$，$0 \le \beta_i \le \mathcal{M}$，$P_i(x) \in \mathbb{Z}[x]$（$\deg P_i \le D$），並定義整數
$$\Phi_1(\mathcal{M}) := \frac{\mathcal{M}!}{\operatorname{lcm}(1, 2, \dots, \mathcal{M})} \in \mathbb{Z}_{\ge 1}.$$
則對**任意**階數 $u \ge 0$、任意分支 $0 \le i \le m$ 及**任意**整數 $n_0 > \mathcal{M}$，皆有精確整除關係：
$$r^u n_0^{D + u(\mathcal{M} - 1)} P_i^{\langle u \rangle}\!\left(\frac{1}{n_0}\right) \in \Phi_1(\mathcal{M})^u \cdot \mathbb{Z}.$$

**證明**：
將單步算子拆寫為 $r P^{\langle 1 \rangle}(x) = r T(x) P'(x) + r (T A_i)(x) P(x)$，其中 $T(x) = r \prod_{t=1}^{\mathcal{M}}(1 - tx)$，而對 $i \ge 1$，
$$r (T A_i)(x) = r \sum_{j=1}^{\beta_i - 1} B^{(j)}(x), \qquad B^{(j)}(x) := j \prod_{\substack{1 \le t \le \mathcal{M} \\ t \neq j}} (1 - tx) \in \mathbb{Z}[x] \quad (\deg B^{(j)} = \mathcal{M} - 1).$$
在 $x = 1/n_0$（$n_0 > \mathcal{M}$）處代入並提取 $n_0$ 的冪次：
1. 對主項 $T(1/n_0)$：
   $$n_0^{\mathcal{M}} T\!\left(\frac{1}{n_0}\right) = r \prod_{t=1}^{\mathcal{M}} (n_0 - t) = r \cdot \mathcal{M}! \binom{n_0 - 1}{\mathcal{M}} \in r \mathcal{M}! \mathbb{Z} \subseteq r \Phi_1(\mathcal{M}) \mathbb{Z},$$
   且對 $P'(1/n_0)$ 乘以 $n_0^{D-1}$ 已為整數，故 $n_0^{D + \mathcal{M} - 1} T(1/n_0) P'(1/n_0) \in r \mathcal{M}! \mathbb{Z} \subseteq \Phi_1(\mathcal{M}) \mathbb{Z}$。
2. 對極點餘數項 $B^{(j)}(1/n_0)$（$1 \le j \le \mathcal{M}$）：
   $$n_0^{\mathcal{M} - 1} B^{(j)}\!\left(\frac{1}{n_0}\right) = j \prod_{t=1}^{j-1}(n_0 - t) \cdot (-1)^{\mathcal{M}-j} \prod_{t=j+1}^{\mathcal{M}}(t - n_0) \equiv \pm j \cdot (j-1)! \binom{n_0 - 1}{j - 1} \cdot (\mathcal{M} - j)! \binom{n_0 - j - 1}{\mathcal{M} - j}$$
   $$= \pm \frac{\mathcal{M}!}{\binom{\mathcal{M}}{j}} \binom{n_0 - 1}{j - 1} \binom{n_0 - j - 1}{\mathcal{M} - j}.$$
   由 Kummer 二項式進位定理，對任意質數 $p \le \mathcal{M}$ 及任意 $1 \le j \le \mathcal{M}$，恆有 $p^{v_p(\binom{\mathcal{M}}{j})} \le \mathcal{M} \implies v_p\bigl(\binom{\mathcal{M}}{j}\bigr) \le \lfloor \log_p \mathcal{M} \rfloor = v_p\bigl(\operatorname{lcm}(1, \dots, \mathcal{M})\bigr)$，故 $\binom{\mathcal{M}}{j} \mid \operatorname{lcm}(1, \dots, \mathcal{M})$，從而 $\Phi_1(\mathcal{M}) \mid \frac{\mathcal{M}!}{\binom{\mathcal{M}}{j}}$ 對一切 $1 \le j \le \mathcal{M}$ 一致成立！

對算子迭代 $u$ 次並注意每次對已含因子求導時，算子 $T(x)\frac{d}{dx}$ 在 $x = 1/n_0$ 處再次乘入 $n_0^{\mathcal{M}-1} T(1/n_0) \in \mathcal{M}!\mathbb{Z} \subseteq \Phi_1(\mathcal{M})\mathbb{Z}$（而除數 $u!$ 已在 Nagata 二項式展開 $\binom{u}{v}$ 中於多項式層級整除消去：更精確地，展開 $P_i^{\langle u \rangle}(x) = \sum_{v=0}^u T(x)^v \frac{P_i^{(v)}(x)}{v!} \omega_i^{-1} \frac{T(x)^{u-v}}{(u-v)!}\omega_i^{(u-v)}(x)$，其中 $\frac{P_i^{(v)}(x)}{v!} \in \mathbb{Z}[x]$，而 $\omega_i^{-1} \frac{r^{u-v} T(x)^{u-v}}{(u-v)!}\omega_i^{(u-v)}(x)$ 為色散極點項 $B^{(j)}(x)$ 與 $T(x)\frac{d}{dx}$ 構成之齊次 $(u-v)$ 階整係數多項式，在 $x=1/n_0$ 處乘以 $n_0^{(u-v)(\mathcal{M}-1)}$ 後每一項皆含 $\Phi_1(\mathcal{M})^{u-v}$ 因子，前因子 $n_0^{v\mathcal{M}} T(1/n_0)^v$ 則含 $(\mathcal{M}!)^v \in \Phi_1(\mathcal{M})^v \mathbb{Z}$），兩者相乘即證整體可被 $\Phi_1(\mathcal{M})^u$ 整除。證畢。

### 2.2 定量折減率與為何 $\Delta\theta = 0$

由質數定理 $\log \operatorname{lcm}(1, \dots, \mathcal{M}) = \psi(\mathcal{M}) = \mathcal{M}(1 + o(1))$ 與 Stirling 公式 $\log(\mathcal{M}!) = \mathcal{M}\log\mathcal{M} - \mathcal{M} + O(\log\mathcal{M})$，每個微分階數可無條件約去的公因子對數大小為
$$\log \Phi_1(\mathcal{M}) = \mathcal{M}\log\mathcal{M} - 2\mathcal{M} + o(\mathcal{M}) = \bigl(\theta - o(1)\bigr) \mathcal{M}\log N.$$
因此，約去 $\Phi_1(\mathcal{M})^u$ 後，每階導數的有效對數分母從 $\mathcal{M}\log N$ 嚴格下降為
$$\log(n_0^{\mathcal{M}-1}) - \log \Phi_1(\mathcal{M}) = \bigl(1 - \theta + o(1)\bigr) \mathcal{M}\log N.$$
在 $\theta = \frac{1}{6}$ 處，這相當於**無條件消去了 $1/6 \approx 16.67\%$ 的導數對數分母**（可將論文常數 $A_0$ 從 $600$ 直接降至 $500$）。然而，因為主係數 $1 - \theta = \frac{5}{6} > 0$ 依然是正的常數（對應表 1 之 $\lambda = 1$），在垂直斷崖 $\delta_C(N) \asymp (1 - \theta)\frac{m+2}{A_0} N^{(m+2)\theta - 1}$ 面前，所得指數增益嚴格為 **$\Delta\theta = 0$**。

### 2.3 雙重算術銳度定理：為何任何 $p$-進抵消都不可能超越 $(1 - \theta)\mathcal{M}\log N$

經典 Chudnovsky / Rhin–Viola / Hata 方法在固定有理點（如 $x = 1/q$，$q = O(1)$）求值時，$q^{\mathcal{M}} = e^{O(\mathcal{M})}$ 與 $\Phi_1(\mathcal{M})$ 同屬 $e^{O(\mathcal{M})}$ 量級，故公因子可改變指數；但在我們的動態二進尺度中，$n_0 \in [N, 2N)$ 隨 $N$ 增長，致使 $n_0^{\mathcal{M}} = e^{\mathcal{M}\log N}$ 比 $(\mathcal{M}!) = e^{\theta \mathcal{M}\log N}$ 大出整整 $(1-\theta)$ 階指數。以下兩條銳度定理證明這道 $(1-\theta)\mathcal{M}\log N$ 缺口在算術上**絕對不可壓縮**〔狀態：僅紙面，經算術實證〕：

1. **銳度定理 A（大質數 $n_0$ 處的零約分剛性）**：
   將 $n_0^{D + u(\mathcal{M}-1)} r^u P_i^{\langle u \rangle}(1/n_0)$ 對 $n_0$ 取模，僅最高次項 $[x^{D + u(\mathcal{M}-1)}] r^u P_i^{\langle u \rangle}(x)$ 留存：
   $$n_0^{D + u(\mathcal{M}-1)} r^u P_i^{\langle u \rangle}\!\left(\frac{1}{n_0}\right) \equiv p_{i,D} \frac{\bigl((-1)^{\mathcal{M}} \mathcal{M}!\bigr)^u}{u!} \prod_{t=0}^{u-1}\bigl((D - t)r - \nu_i\bigr) \pmod{n_0}.$$
   當解點 $n_0 \in [N, 2N)$ 為質數（或與右側整數互質，注意 $n_0 \ge N \gg \max(\mathcal{M}, u)$，故 $n_0 \nmid \frac{(\mathcal{M}!)^u}{u!}$ 恆成立；且在 $r \mid \beta_i, D < n_0/r$ 時若 $n_0 \nmid p_{i,D}$ 及 $(D-t)r - \nu_i \not\equiv 0 \pmod{n_0}$），右側模 $n_0$ **非零**！此時約分後的最簡分母精確保留 $n_0^{D + u(\mathcal{M}-1)}$ 的**每一個冪次**（$0\%$ 的 $n_0$-因子相消）。
   - *實證數據*：對實際 $m = 4, r = 2$（Brocard）、$\boldsymbol{\beta} = (2, 4, 6, 8), D = 6, \mathcal{O} = 18$ 的 LLL 約化 Padé 矩陣在質數 $n_0 = 101$ 與 $n_0 = 127$ 處求值，第 $u = 4$ 階整列有理數的最簡公分母分別精確等於 $2 \times 101^{34}$ 與 $2 \times 127^{34}$（其中 $34 = D + u(\mathcal{M}-1) = 6 + 4 \times 7$），**連一個 $n_0$ 冪次都無法約去**。

2. **銳度定理 B（小質數 $p \le \mathcal{M}$ 處的 Kummer 零進位極值）**：
   對所有質數 $p \le \mathcal{M}$，當 $n_0 \equiv \mathcal{M} + 1 \pmod{p^K}$（$K > \log_p N$）時，$n_0 - 1$ 的 $p$-進展開在低位恰與 $\mathcal{M}$ 完全一致，故減法 $(n_0 - 1) - \mathcal{M}$ 在 $p$-進位下產生**零次借位／進位**，由 Kummer 定理得 $v_p\bigl(\binom{n_0 - 1}{\mathcal{M}}\bigr) = 0$，即
   $$v_p\Bigl(\prod_{t=1}^{\mathcal{M}}(n_0 - t)\Bigr) = v_p(\mathcal{M}!).$$
   因此即便對與 $n_0$ 互質的外部小質數因子取最大可能公因數，其對數總和亦不可能超過 $u \log(\mathcal{M}!) = (\theta + o(1)) u \mathcal{M}\log N$。

3. **極點預吸收（Pole Pre-Absorption）的次數—高度守恆對偶**：
   若仿照無理性證明在構造初始 Padé 多項式時預先強迫 $U_i(x)^E \mid P_i(x)$（其中 $U_i(x) = \prod_{j=1}^{\beta_i-1}(1 - jx)$，$E = a + m$），則每次作用 $\omega_i^{-1}\frac{d}{dx}(\cdot \omega_i)$ 僅消耗一層 $U_i(x)$ 而不必乘上 $T(x)$，求值分母確實保持為 $n_0^D$！但多項式非零條件 $\deg P_m \ge E \deg U_m = (a + m)(\beta_m - 1)$ 立即要求 $(a + m)(\mathcal{M} - 1) \le D \implies a\mathcal{M} \le D$（且為留出 $\varepsilon_0 D$ 自由度需 $a\mathcal{M} \le c_0 D$），**一字不差地還原回完全相同的天花板 $R_{\max} \gg \mathcal{M} \implies \theta \le \frac{1}{m+2} = \frac{1}{6}$**。

## 3. 路徑 I 嚴格解剖：Siegel 核空間自由度、Fuchsian 零點預算與 Bombieri–Vaaler 餘維放大律

既然單次導數的分母代價 $(1 - \theta)\mathcal{M}\log N$ 不可壓縮，路徑 I 轉而追問：**能否利用 Fuchsian 微分系統結構或維數高達 $K_{\mathrm{ker}} = 2D + 4$ 的 Siegel 核空間多基底自由度，壓低所需的微分階數 $a = \operatorname{ord}_{1/n_0}\widetilde{\Delta}_S$（甚至對單點 $R_{\max} = 1$ 直接挑出低階非零短向量）？**

### 3.1 Fuchsian 奇點剝離與 $\varepsilon_0 \to 0^+$ 時的高度爆炸定理

1. **奇點因子精確剝離與普通點零點預算〔狀態：僅紙面，Fuchsian 局部指數計算〕**：
   利用恆等式 $\widetilde{\Delta}_S(x) \prod_{s \in S} \omega_{i_s}(x) = T(x)^{\binom{q}{2}} W\bigl(P_{i_1}\omega_{i_1}, \dots, P_{i_q}\omega_{i_q}\bigr)$：
   - 在 $x = 0$ 處：$R(x) = \sum_{s \in S} P_{i_s}\omega_{i_s}$ 消失至階 $\mathcal{O} + 1 = \lfloor \gamma D \rfloor + 1$，故解析 Wronskian 至少含因子 $x^{\max(0, \mathcal{O} + 2 - q)}$；
   - 在有限分歧點 $x = 1/j$（$1 \le j \le \mathcal{M}$）處：設 $S$ 中在 $1/j$ 無極點與有極點的指標數分別為 $c_j$ 與 $p_j$（$c_j + p_j = q$），則 $(1 - jx)^{\binom{c_j}{2} + \binom{p_j}{2}} \mid \widetilde{\Delta}_S(x)$。
   剝離上述全部確定性因子後，商多項式 $\Delta_{\mathrm{ord}}(x) \in \mathbb{Q}[x]$ 承載所有普通點 $x = 1/n$（$n \ge N > \mathcal{M}$）的零點重數，其精確次數上界為：
   $$\sum_{n \in \mathcal{F}_{\boldsymbol{\beta}}} \operatorname{ord}_{1/n} \widetilde{\Delta}_S \le \deg \Delta_{\mathrm{ord}} \le (q D - \mathcal{O} + q - 2) + \sum_{1 \le u < v \le q} (\beta_{i_v} - \beta_{i_u} - 1) = (q - \gamma) D + O_m(\mathcal{M}) \le \varepsilon_0 D + O_m(\mathcal{M}).$$
   （算術核驗：在 $m = 4, \gamma = 3, \varepsilon_0 = 2, \boldsymbol{\beta} = (0, 2, 4, 6, 8)$ 及 $D = 2, \dots, 8$ 上，$\deg \Delta_{\mathrm{ord}}$ 精確等於 $2D + 29 = 33, 35, 37, 39, 41, 43, 45$，僅將鴿籠分子常數從 $(m+2)D = 6D$ 壓至 $\varepsilon_0 D = 2D$。）

2. **兩點 Padé 核對抗銳度〔狀態：僅紙面，經精確有理數核驗〕**：
   單純固定單一向量無法獲得低於 $\varepsilon_0 D$ 的先驗零點界：在維數 $K_{\mathrm{ker}} \ge \varepsilon_0 D + 4$ 的核空間 $\mathcal{K}_D$ 中，對任意普通有理點 $\alpha = 1/n_0$ 額外施加 $\operatorname{ord}_{x=\alpha}\bigl(P_i(x)\omega_i(x) - \frac{\omega_i(\alpha)}{\omega_0(\alpha)}\dots\bigr)$ 型兩點消零條件，存在本原整多項式組使 $\operatorname{ord}_{1/n_0}\Delta_{\mathrm{ord}} \ge \varepsilon_0 D - 1$（在 $D = 2, \dots, 8, \alpha = 1/11$ 上實測達精確值 $2D - 1 = 3, 5, 7, 9, 11, 13, 15$，且五個 $P_i(1/11)$ 全不為零）。

3. **令 $\varepsilon_0 \to 0^+$（或 $\varepsilon_0 = \mathcal{M}^{-\sigma}$）壓縮零點預算的精確反噬定理〔狀態：僅紙面〕**：
   若企圖令 $\varepsilon_0 \to 0^+$（即 $\gamma = m + 1 - \varepsilon_0 \to m + 1$）使零點預算 $\varepsilon_0 D$ 隨之縮減，代回加權盒高度公式 $2\alpha(m, \varepsilon_0) + \gamma = \frac{(m+1)(m - \varepsilon_0)}{\varepsilon_0}$，即使在**完全免除導數分母（$\delta_C = 0$）**的理想極限下，Siegel 容許視窗上限亦坍縮為有理閉式：
   $$\theta_{\mathrm{Siegel}}(m, \varepsilon_0) := \frac{\gamma - 2}{2\alpha(m, \varepsilon_0) + \gamma} = \frac{\varepsilon_0 (m - 1 - \varepsilon_0)}{(m + 1)(m - \varepsilon_0)}.$$
   特別地，當 $m = 4$ 時：
   $$\theta_{\mathrm{Siegel}}(4, \varepsilon_0) = \frac{\varepsilon_0(3 - \varepsilon_0)}{5(4 - \varepsilon_0)} > \frac{1}{6} \iff 6\varepsilon_0^2 - 23\varepsilon_0 + 20 < 0 \iff \varepsilon_0 \in \left(\frac{4}{3},\, \frac{5}{2}\right)!$$
   一旦將 $\varepsilon_0$ 壓低至 $\le \frac{4}{3}$（例如 $\varepsilon_0 = 1 \implies \theta_{\mathrm{Siegel}} = \frac{2}{15} \approx 0.1333 < \frac{1}{6}$；若取 $\varepsilon_0 = \mathcal{M}^{-\sigma} \to 0$，則 $\alpha\theta \asymp \theta N^{\sigma\theta} \to +\infty$ 且基底常數 $C_2 = 2 r^{2 + \gamma^2/\varepsilon_0}$ 同步指數爆炸），Siegel 高度邊界本身即跌破 $\frac{1}{6}$；而在唯一可行區間 $\varepsilon_0 \in (\frac{4}{3}, \frac{5}{2})$ 內，$\varepsilon_0 > \frac{4}{3}$ 為絕對正常數，故 $\deg\Delta_{\mathrm{ord}} \asymp D$ 量級不變，$\Delta\theta = 0$。

### 3.2 核空間求值滿射性、連續極小值斷崖與 Bombieri–Vaaler 餘維放大 AM–GM 定理

現檢驗更精妙的構想：**不預先固定單一組 $\mathbf{P}$，而是針對給定解點 $n_0$ 的未知正整數向量 $\mathbf{p} = \mathbf{p}(n_0) \in \mathbb{N}^5 \setminus \{\mathbf{0}\}$，直接在維數 $K_{\mathrm{ker}} = \varepsilon_0 D + 4 = 2D + 4$ 的整數核晶格 $\Lambda_D$ 的連續極小值 $\lambda_1 \le \lambda_2 \le \dots \le \lambda_{K_{\mathrm{ker}}}$ 中挑選一個使低階導數（$0 \le u \le E \ll D/\mathcal{M}$）非零的短向量！**

1. **壞子空間 $V_{\mathrm{bad}}(\mathbf{p}, E)$ 的精確餘維度為 $E + 1$〔狀態：僅紙面，經精確有理數 RREF 核驗〕**：
   由 Popov–Mahler 列約化基底定理，秩 $5$ 自由 $\mathbb{Q}[x]$-模 $\mathcal{M}_{\mathcal{O}} = \{\mathbf{P} \in \mathbb{Q}[x]^5 : \operatorname{ord}_0 \sum P_i\omega_i > \mathcal{O}\}$ 具備列約化基底 $\mathbf{B}^{(0)}, \dots, \mathbf{B}^{(4)}$，滿足 $\det \mathbf{B}(x) = c x^{\mathcal{O}+1}$（$c \in \mathbb{Q}^\times$）及 Fuchs 準正規次數界 $|\deg \mathbf{B}^{(r)} - \frac{3}{5}D| \le 8\mathcal{M} + 4$。故當 $D \gg \mathcal{M}$ 時，$\mathcal{K}_D = \bigoplus_{r=0}^4 \mathbb{Q}[x]_{\le D - d_r} \mathbf{B}^{(r)}(x)$。在任意點 $\alpha = 1/n_0 \neq 0$ 處：
   - 因 $\det \mathbf{B}(\alpha) = c \alpha^{\mathcal{O}+1} \neq 0$，零階求值像 $\operatorname{Ev}_\alpha(\mathcal{K}_D) = \mathbb{Q}^5$ 恆為 **$5$ 維滿射**（即使 $\mathbf{p}$ 極度逼近 $(1, \omega_1(\alpha), \dots, \omega_4(\alpha))$，泛函 $L_{\mathbf{p},0}(\mathbf{P}) = \sum_{i=0}^4 P_i(\alpha)p_i$ 在 $\mathcal{K}_D$ 上亦絕不恆為零！）；
   - 對任意固定 $\mathbf{p} \in \mathbb{Q}^5 \setminus \{\mathbf{0}\}$ 及任意 $0 \le E \le D - \max_r d_r = \frac{2}{5}D - O(\mathcal{M})$，因存在某個生成元 $\mathbf{B}^{(r_*)}$ 滿足 $\langle \mathbf{B}^{(r_*)}(\alpha), \mathbf{p} \rangle \neq 0$，對測試族 $\{(x - \alpha)^u \mathbf{B}^{(r_*)}(x)\}_{u=0}^E \subset \mathcal{K}_D$ 作用 $0 \le u \le E$ 階 Nagata 導數泛函 $L_{\mathbf{p},u}$ 會形成對角元全為 $\langle \mathbf{B}^{(r_*)}(\alpha), \mathbf{p} \rangle T(\alpha)^u \neq 0$ 的**嚴格上三角非奇異矩陣**！
   因此，壞子空間 $V_{\mathrm{bad}}(\mathbf{p}, E) := \bigcap_{u=0}^E \ker L_{\mathbf{p}, u} \subset \mathcal{K}_D$ 的餘維度**精確等於 $E + 1$**（維數精確為 $K_{\mathrm{ker}} - (E + 1)$；在 $D = 5, K_{\mathrm{ker}} = 14, n_0 = 101$ 及 $10^{-10}$-逼近向量 $\mathbf{p}$ 上實測 $E = 0, \dots, 5$ 之秩依序精確為 $1, 2, 3, 4, 5, 6$）。

2. **Bombieri–Vaaler 餘維放大與 Nagata 分母的 AM–GM 死鎖定理〔狀態：僅紙面〕**：
   要無條件避開一個維數為 $K_{\mathrm{ker}} - (E + 1)$ 的子空間 $V_{\mathrm{bad}}(\mathbf{p}, E)$，前 $K_{\mathrm{ker}} - (E + 1)$ 個極小向量 $\mathbf{v}^{(1)}, \dots, \mathbf{v}^{(K_{\mathrm{ker}} - E - 1)}$ 可以全部落入 $V_{\mathrm{bad}}(\mathbf{p}, E)$ 內，因此**必須取到第 $K_{\mathrm{ker}} - E$ 個連續極小值 $\lambda_{K_{\mathrm{ker}} - E}$**！
   由 Bombieri–Vaaler (1983) 連續極小值乘積不等式，加權晶格滿足 $\prod_{\ell=1}^{K_{\mathrm{ker}}} \lambda_\ell^{(\mathcal{W})} \le C_1^{\mathcal{M} K_{\mathrm{ker}}} C_2^{D K_{\mathrm{ker}}} (2\mathcal{M})^{\alpha K_{\mathrm{ker}} D}$。另一方面，對落在 $V_{\mathrm{bad}}(\mathbf{p}, E)$ 內的前段非零整向量 $\mathbf{P}(x) = x^{v_{\min}}\tilde{\mathbf{P}}(x) \in \Lambda_D$（其加權範數 $\ge (2\mathcal{M})^{-v_{\min}}$），將 $\tilde{\mathbf{P}}$（次數 $\le D - v_{\min}$，$x = 0$ 消零階 $\ge 3D + 1 - v_{\min}$）代入 Wronskian 次數界得 $(q - 1)v_{\min} \le (q - 3)D + \binom{q}{2}(\mathcal{M} - 1) + q - 2$，於 $q = m + 1 = 5$ 取極大值 $v_{\min} \le \frac{\varepsilon_0}{m}D + O(\mathcal{M}) = \frac{1}{2}D + O(\mathcal{M})$，給出最緊無條件下界
   $$\lambda_1^{(\mathcal{W})} \ge (2\mathcal{M})^{-\frac{\varepsilon_0}{m}D - O(\mathcal{M})} = (2\mathcal{M})^{-\frac{1}{2}D - O(\mathcal{M})}, \qquad \Delta\alpha := \alpha + \frac{\varepsilon_0}{m} = \frac{3}{2}$$
   （即便樂觀假設 $\lambda_1^{(\mathcal{W})} \ge 1$，仍有 $\Delta\alpha = \alpha = 1 > 0$）。由此得 $\lambda_{K_{\mathrm{ker}} - E}$ 的最壞有效高度指數為 $\alpha_{\mathrm{eff}}(E) = \alpha + \bigl(\frac{K_{\mathrm{ker}}}{E + 1} - 1\bigr)\Delta\alpha$。
   將 $u \le E$ 階 Nagata 分母代價 $\delta_C(E) = \frac{E \mathcal{M}}{D}$ 與高度代價聯立代入 $\chi(E) < 1$（令 $x := \frac{E + 1}{D}$），充要條件化為總懲罰不等式：
   $$\Phi(x) := \frac{2\theta\varepsilon_0 \Delta\alpha}{x} + 2\mathcal{M}x - 2\theta\Delta\alpha < (\gamma - 2) - \theta(2\alpha + \gamma) \quad (= 1 - 5\theta \text{ 當 } \varepsilon_0 = 2).$$
   由 AM–GM 不等式，$\Phi(x)$ 在唯一極小點 $x^* = \sqrt{\frac{\theta\varepsilon_0\Delta\alpha}{\mathcal{M}}}$（即 $E^* \asymp \frac{D}{\sqrt{\mathcal{M}}}$）處取最小值：
   - **單點（$R_{\max} = 1$）無條件發散**：$\min_{E \ge 0}\Phi(E) = 4\sqrt{\theta\varepsilon_0\Delta\alpha\,\mathcal{M}} - 2\theta\Delta\alpha = 4\sqrt{3\theta}\,N^{\theta/2} - 3\theta \to +\infty$，在 $\Delta\alpha = \frac{3}{2}$ 下僅容許 $\mathcal{M}\log\mathcal{M} < \frac{1}{48}\log N$（即 $\theta \le \frac{\log\log N}{\log N} = o(1)$，零冪次增益）。
   - **$R_{\max}$ 點聯合 Hermite 插值精確閉合回 $R_{\max} \asymp \mathcal{M}$**：同時對纖維內 $R_{\max}$ 個相異解點施加 $E$ 階消零條件（在 $R_{\max}(E+1) \le \frac{2}{5}D - 8\mathcal{M}$ 下聯合餘維度精確為 $r_{\mathrm{joint}} = R_{\max}(E + 1)$），AM–GM 極小條件 $\min_E \Phi_{\mathrm{joint}}(E) = 4\sqrt{\frac{\theta\varepsilon_0\Delta\alpha\,\mathcal{M}}{R_{\max}}} - 2\theta\Delta\alpha < 1 - 5\theta$ 解出精確閾值：
     $$R_{\max} > \frac{16\theta\varepsilon_0\Delta\alpha}{\bigl(1 - 5\theta + 2\theta\Delta\alpha\bigr)^2}\,\mathcal{M}.$$
     在 $\theta = \frac{1}{6}, \varepsilon_0 = 2, \Delta\alpha = \frac{3}{2}$ 下，這雖將純 Wronskian 鴿籠常數從 $24\mathcal{M}$ 壓低至 $18\mathcal{M}$，但對 $\mathcal{M}$ 的冪次嚴格鎖定為 $1$，依舊閉合於 $\theta \le \frac{1}{m + 2} = \frac{1}{6}$！

3. **歪斜平移斷崖實證、一般偶平移 $2 \mid \beta_i$ 之模 $4$ 二進超平面反例與 $4 \mid \beta_i$ 高度阻斷〔狀態：僅紙面，不可作為結論引用〕**：
   - **歪斜斷崖**：在左聚團組 $\boldsymbol{\beta} = (2, 4, 6, 128), D = 4, \mathcal{M} = 128$（$K_{\mathrm{ker}} = 12$）上，前 $D + 3 = 7$ 個極小向量全部塌縮入與 $\mathcal{M}$ 無關的座標子模 $\{P_4 \equiv 0\}$，第 $8$ 個極小值瞬間跳躍 $\|v_8\|_{\mathcal{W}}/\|v_7\|_{\mathcal{W}} = 5.665 \times 10^{12}$（在 $\mathcal{M} = 32$ 時亦跳躍近 $10^7$ 倍；右聚團組 $(122,124,126,128)$ 則因 $\{P_0 \equiv 0\}$ 跳躍 $1.182 \times 10^7$ 倍）；小規模 $4$-整除等距組 $(32,64,96,128)$（$D = 4$）上雖觀測到 $\|v_{12}\|_{\mathcal{W}}/\|v_1\|_{\mathcal{W}} = 2.6215$，但這僅為特定模 $4$ 同餘且極低次數（$D = 4$）單例現象。
   - **未過濾偶良間距組（$2 \mid \beta_i$ 但不全被 $4$ 整除）之嚴格反例證偽〔經精確模對偶 HNF 整飽和與 GMP 整 LLL 核驗至 $D = 14$〕**：作代換 $z = 2w$，由 $(1 - 2w)^2 \equiv 1 \pmod 4$ 知當 $4 \mid \beta_i$ 時 $\omega_i(2w) \in \mathbb{Z}[[w]]$，而當 $\beta_i \equiv 2 \pmod 4$ 時 $\omega_i(2w) = (1 - 2w)^{-1/2} H_i(w)$（$H_i \in \mathbb{Z}_2[[w]],\; H_i(0) = 1$）保留真實 $2$-進分歧奇點。在標準等差良間距組 $\boldsymbol{\beta} = (2, 4, 6, 8)$（$\mathcal{M} = 8$）上，$\beta_1 = 2, \beta_3 = 6 \equiv 2 \pmod 4$ 迫使飽和整核晶格 $\Lambda_D$ 中**每一個向量**皆滿足常數項超平面整除 $2^{E(D)} \mid \bigl(P_1(0) + P_3(0)\bigr)$，在 $D = 2, 4, 6, 8, 10, 12, 14$ 上精確測得 $E(D) = 6, 11, 16, 21, 27, 32, 37$（斜率 $E(D) = \frac{5}{2}D + O(\log D)$）。前 $K_{\mathrm{ker}} - 2$ 個極小向量全數躲入超平面 $\{P_1(0) + P_3(0) = 0\}$（$\alpha_{\mathrm{covol}} \approx 0.439$），而跳出該超平面的基向量被迫滿足 $\lambda_{K_{\mathrm{ker}}}^{(\mathcal{W})} \ge 2^{E(D)-1}$，將跨度永久鎖死在 $\liminf_{D \to \infty} \delta_{\mathrm{span}}(D, 8) \ge \frac{5/2}{4} - 0.440 = 0.185 > 0$（$D = 14$ 處實測與無鬆弛 Gram–Schmidt 下界均為 $0.22051$）。故**一般偶平移 $2 \mid \beta_i$ 下的良圓性假說為假（已被證偽）**。
   - **模 $4$ 同餘良間距組（$4 \mid \beta_i$）之二次 Popov 高度與餘維放大阻斷（非定理）**：若先按模 $4$ 分桶強制 $4 \mid \beta_i$（如 $(4,8,12,16)$ 與 $(8,16,24,32)$）並配合 $B = \lceil \log N \rceil$ 進位樹篩出良間距組，則 $\omega_i(2w) \in \mathbb{Z}[[w]]$ 使上述 $2$-進超平面消失（$D = 14, \mathcal{M} = 16$ 實測 $\delta_{\mathrm{span}} = 0.00693$；$D = 12, \mathcal{M} = 32$ 實測 $0.00619$）。然而在 `paper_draft.tex` 的真實雙極限尺度 $D \asymp N \gg \mathcal{M}' \asymp N^\theta \to \infty$ 下，規範 $\mathbb{Q}[z]$-模 Popov 生成元次數譜恆準正規（$d_r \approx \frac{3}{5}D$）且本原整係數對數高度呈**二次爆炸** $\log_{2\mathcal{M}'} H(\widetilde{\mathbf{B}}^{(r)}) = \Theta(D^2)$（子模指標達 $(2\mathcal{M}')^{\Theta(D^3)}$），而以行列式與 $\lambda_1$ 控制高階極小值 $\lambda_{K_{\mathrm{ker}} - E}$ 時誤差被餘維比 $\frac{K_{\mathrm{ker}} - E - 1}{E + 1} \asymp \frac{2\mathcal{M}'}{\delta_C} \asymp N^\theta \to \infty$ 放大。**必須嚴格指出：$4 \mid \beta_i$ 細化版在 $D \asymp N \gg \mathcal{M}' \to \infty$ 下是否仍滿足良圓性毫無理論證明支持，僅屬未經驗證的啟發式推測，不得作為結論或已證等價定理引用。**

## 4. 路徑 II 嚴格解剖：跨解點多中心求值、有限差分商與重參數化

路徑 II 試圖繞過單點高階微分，改用同一纖維（或鄰近解點）上的多點零階求值、跨點 Newton 均差或多中心／重參數化 Padé。以下四組定理證明路徑 II 的四個分支在無條件框架下均存在嚴格的自由度虧損或高度—分母守恆屏障。

| 路徑 II 分支方案 | 單式分母對數 ($\log_N$) | 未知座標數 vs. 獨立零階方程數 | 核心代數／組合阻斷機制 | 無條件突破 $N^{5/6}$ 結論 |
| :--- | :--- | :--- | :--- | :--- |
| **II-A** 跨點零階求值與近距耦合 | $D$（無 $a\mathcal{M}$） | $\|A - B\| \ge s + m$ vs. $s$ | 無扭差集恆留零空間 $\ge m = 4$；近距點對充要門檻 $\Theta(N^{1-\theta/2}) > N^{9/10}$ | 不可行（門檻嚴格高於 $N^{5/6}$） |
| **II-B** 核空間多形式單點零階求值 | $D$（無導數） | $m + 1 = 5$ vs. $\operatorname{rank}\mathcal{E}_{n_0} = 5$ | $5$ 短向量可塌縮入秩 $1$ 子模 $\{x^t \mathbf{P}^{(1)}\}$；Bombieri–Vaaler 放大因子 $\frac{K_{\mathrm{ker}}-R}{R} \asymp \frac{N}{R_{\max}}$ | 與路徑 I 同構：化約為晶格良圓性猜想 |
| **II-C** 跨點 Newton 均差 $\Delta_{z_0,\dots,z_u}$ | $k D + \log_N \prod x(n_t)$ | 分離點 $5k$（重疊 $\ge k+4$）vs. $k$ | $[z_0,\dots,z_u]R \in \operatorname{span}\{R(z_t)\}$ 零新方程；僅對 $P_i$ 差分產生 $\Theta(U^D)$ 洩漏 | 不可行（自由度赤字 $\ge 4$） |
| **II-D** 多中心 Padé／有理重參數化 | $\ge D + u(\mathcal{M} - O(1))$ | $5(D+1)$ vs. $\mathcal{O}_0 + 2^m \mathcal{O}_*$ | $z_* = 1/n_*$ 注入 $N^{\Theta(\mathcal{M}D)}$ 係數分母；Riemann–Hurwitz 鎖死 $\frac{\deg T_{\mathrm{eff}}}{d_\varphi} \ge \mathcal{M} - 4$ | 不可行（高度與極點雙重守恆） |

### 4.1 方案 II-A：無扭差集零空間下界與 Erdős–Turán 週期區塊 Sidon 閾值

在整個 $\theta < \frac{1}{5}$（$m = 4, \gamma = 3, \alpha = 1, \delta_C = 0$）內，零階求值 $I(n_t) = n_t^D \sum_{i=0}^4 P_i(1/n_t) p_i(n_t) \in \mathbb{Z}$ 確實對纖維 $\mathcal{F}_{\boldsymbol{\beta}}$ 內**每一個** $n_t$ 無條件滿足 $|I(n_t)| < 1 \implies I(n_t) = 0$，即
$$\sum_{i=0}^m \bigl(n_t^{D + \beta_i/r} P_i(1/n_t)\bigr) x(n_t - \beta_i) = 0 \qquad (\forall n_t \in \mathcal{F}_{\boldsymbol{\beta}}).$$
1. **無扭差集零空間下界定理〔狀態：僅紙面〕**：
   對任意 $s$ 元子集 $A = \{n_0 < \dots < n_{s-1}\} \subseteq \mathcal{F}_{\boldsymbol{\beta}}$ 與平移集 $B = \{0 < \beta_1 < \dots < \beta_m\}$（$|B| = m + 1$），即便把所有平移重疊 $n_t - \beta_i = n_{t'} - \beta_j$ 對應的相同未知正整數 $x(k)$ 完全合併，底層未知數個數 $|A - B|$ 恆滿足無扭群和集不等式
   $$|A - B| \ge |A| + |B| - 1 = s + m \implies \dim_{\mathbb{Q}} \ker(M_{A,B}) \ge |A - B| - s \ge m = 4.$$
   （等號僅當 $A, B$ 為同公差等差數列時成立；分離點時更達 $5s - s = 4s$ 維自由零空間，經精確有理數 RREF 在 $s = 5$ 點上核驗為秩 $5 / 25$，留有 $20$ 個自由未知數。）單組 Padé 多項式的零階求值永遠無法消去非零正向量。
2. **近距點對階乘商耦合的充要閾值定理〔狀態：僅紙面；單區塊 Sidon 基石對應 `PadeLean.erdosTuranFn_diff_inj`〕**：
   若取 $0 < n_1 - n_0 = \Delta \le \mathcal{M}$ 並用 $(n_1!/n_0!)^{-1/r}$ 耦合兩簇：第一，由 Erdős–Selfridge (1975) 定理知 $\prod_{j=0}^{\Delta-1}(n_1 - j)$ 非完全 $r$ 次方，故必須將合集 $\{n_0, n_1\} - B = n_1 - (B \cup (B + \Delta))$ 併入以 $1/n_1$ 為單一中心的擴充 $(m' + 1)$-元組（$m' + 1 \ge m + 2$），仍需單中心消元；第二，對任意解集 $S \subseteq [N, 2N) \cap (c + r\mathbb{Z})$，**存在某個 $\boldsymbol{\beta} \in ([1, \mathcal{M}] \cap r\mathbb{Z})^m$ 使 $\mathcal{F}_{\boldsymbol{\beta}}(S)$ 含距離 $\le \mathcal{M}$ 點對的充要解數門檻為**
   $$|S|_{\mathrm{crit}} = \Theta_{m,r}\bigl(N \mathcal{M}^{-1/2}\bigr) = \Theta_{m,r}\bigl(N^{1 - \theta/2}\bigr).$$
   其必要性反例由 **Erdős–Turán (1941) $3\mathcal{M}$-週期平鋪偶平移 Sidon 集** $S^* = \bigsqcup_q \bigl(3\mathcal{M}q + \{r(2pa + (a^2 \bmod p)) : 0 \le a < p\}\bigr)$（奇質數 $p \asymp (\mathcal{M}/r)^{1/2}$，已在 $r=2, p=19$ 上核驗 $171/171$ 正差唯一）嚴格給出：在整個 $\theta < \frac{1}{5}$ 內，$N^{1 - \theta/2} > N^{9/10} \gg N^{5/6}$，門檻比現有界退步逾 $N^{1/15}$。

### 4.2 方案 II-B：Mahler 子模平移塌縮

在單點 $1/n_0$ 取 $5$ 組 $\mathbb{Q}$-線性無關短向量 $\mathbf{P}^{(1)}, \dots, \mathbf{P}^{(5)} \in \Lambda_D$ 做零階求值，除第 3.2 節揭示的歪斜座標子模 $\{P_4 \equiv 0\}$ 斷崖與 Bombieri–Vaaler 餘維放大因子 $\frac{K_{\mathrm{ker}} - R}{R} \asymp \frac{N}{R_{\max}} \ge N^{1/6}$ 外，還存在**低維 $\mathbb{Q}[x]$-子模平移塌縮**〔狀態：僅紙面〕：若 $\mathbf{P}^{(1)} \in \Lambda_{D-4}$ 為最短非零向量，則
$$\mathbf{P}^{(1)}(x),\; x\mathbf{P}^{(1)}(x),\; x^2\mathbf{P}^{(1)}(x),\; x^3\mathbf{P}^{(1)}(x),\; x^4\mathbf{P}^{(1)}(x) \in \Lambda_D$$
是 $5$ 個 $\mathbb{Q}$-線性無關且加權高度幾乎相等的短整向量，但它們全部落在同一個**秩 $1$ 的 $\mathbb{Q}[x]$-子模**內（一般秩 $s \in \{1,2,3,4\}$ 子模在 $\mathcal{K}_D$ 中容量高達 $\frac{2s}{5}D + O(\mathcal{M})$），在 $x = 1/n_0$ 處求值完全共線（秩為 $1$，行列式恆為 $0$）。這正是經典 Dyson / Siegel–Shidlovskii 理論必須只取單一 $\lambda_1$ 最短向量並靠微分算子 $T(\frac{d}{dx} + A_i)$ 跨出子模的根本幾何原因。

### 4.3 方案 II-C：跨點 Newton 均差的張成塌縮與離散 Leibniz 洩漏

對 $R(z) = \sum_{i=0}^m P_i(z)\omega_i(z)$ 在相異點 $z_t = 1/n_t$（$t = 0, \dots, k-1$）上滿足精確離散 Leibniz 恆等式：
$$[z_0, \dots, z_u] R = \sum_{i=0}^m \bigl([z_0, \dots, z_u] P_i\bigr) \omega_i(z_0) + \sum_{v=0}^{u-1} \sum_{i=0}^m \bigl([z_0, \dots, z_v] P_i\bigr)\bigl([z_v, \dots, z_u]\omega_i\bigr) = \sum_{t=0}^u c_{u,t} R(z_t).$$
- **對完整 $R$ 取均差**：$\operatorname{span}_{\mathbb{Q}}\{[z_{t_0},\dots,z_{t_u}]R\} = \operatorname{span}_{\mathbb{Q}}\{R(z_0),\dots,R(z_{k-1})\}$，在 $\theta < \frac{1}{5}$ 下僅是已知零等式 $I(n_t) = 0$ 的線性組合，**新增獨立方程數為 $0$**（$k$ 個分離點的 $5k$ 個未知數仍缺 $4k$ 條方程；等差重疊組既缺 $4$ 條方程，若取多形式又受制於 $x\mathbf{P}^{(1)}$ 共線退化與 Behrend (1946) 無 $3$-項等差數列集 $N \exp(-c\sqrt{\log N}) \gg N^{5/6}$ 屏障）；而在 $|I(n_t)| \ge 1$ 區間跨點清去互質分母 $\prod_{t=0}^u x(n_t) \asymp (N!)^{(u+1)/r}$ 更會直接引爆高度。
- **僅對多項式 $P_i$ 取均差（偽 Nagata 差分）**：左端第一項 $\sum_{i=0}^m ([z_0, \dots, z_u]P_i)\omega_i(z_0)$ 雖僅涉及單點未知向量且無 $T(z_0)^u$ 分母，但離散交叉項 $-\sum_{v < u}\sum_i ([z_0,\dots,z_v]P_i)([z_v,\dots,z_u]\omega_i)$ 失去 $z = 0$ 消零抵消，量級達 $\Theta(U^D N^u) \to \infty$（在 $D = 5, \boldsymbol{\beta} = (0,4,8,12,16), z_0 = 1/100, z_1 = 1/102$ 上實測從 $|R(z_0)| = 5.97 \times 10^{-13}$ 暴增 $17$ 個數量級至 $3.18 \times 10^5$）。

### 4.4 方案 II-D：多中心同步消零與有理重參數化 $z = \varphi(w)$ 的 Riemann–Hurwitz 守恆律

1. **雙中心 $(0, \infty)$ 與有限有理點 $(0, z_*)$ Padé〔狀態：僅紙面〕**：
   - 在 $z = \infty$（$u = 1/z, r = 2, 2 \mid \beta_i$）：$\omega_i(1/u) \propto \bigl((\beta_i - 1)!\bigr)^{-1/2} u^{(\beta_i-1)/2}(1 + O(u))$。由 Erdős–Selfridge (1975) 與 Besicovitch (1940) 根式線性無關定理，無平方部分 $\operatorname{sf}((\beta_i-1)!)$ 兩兩互異且具半整數分歧，故在 $\infty$ 施加消零階僅等價於逐一壓低 $\deg P_i$，毫無跨分支相消增益。
   - 在有限有理點 $z_* = 1/n_* \neq 0$：$\omega_i(z_*) \notin \mathbb{Q}$ 在 $\mathbb{Q}$ 上分裂成多達 $2^m$ 條代數共軛約束，且有理代理展開 $\prod(1 - \frac{j n_*}{n_* - j} w)^{-1/r}$ 將泰勒係數分母從 $z = 0$ 處的 $r^{2k}$ 引爆為 $\operatorname{lcm}_{j < \beta}(n_* - j)^k \asymp N^{(\mathcal{M}-1)k}$（在 $n_* = 101, \beta = 8, k = 6$ 處即達 $6.40 \times 10^{69}$），使 Siegel 係數高度增加 $N^{\Theta(\mathcal{M}D)}$，同時微分方程極點多項式 $T(z)$ 絲毫不變。
2. **有理重參數化 $z = \varphi(w)$（$\deg \varphi = d_\varphi \ge 1$）的極點折疊不可能定理〔狀態：僅紙面〕**：
   設企圖以次數 $d_\varphi$ 的有理映射 $\varphi : \mathbb{P}^1_w \to \mathbb{P}^1_z$ 將 $B = \beta_m - 1$ 個有限分歧點 $z_j = 1/j$ 折疊為偶重根，使拉回後的奇重分歧點個數（即新極點多項式次數 $\deg_w T_{\mathrm{eff}}$）大幅低於 $d_\varphi B$。注意在求值點 $w_0 \in \varphi^{-1}(1/n_0)$ 處，代數高度／範數清分母會使有效單極點分母按 $\bigl(H(w_0)^{d_\varphi}\bigr)^{\deg_w T_{\mathrm{eff}} / d_\varphi} \asymp n_0^{\deg_w T_{\mathrm{eff}} / d_\varphi}$ 縮放，故真實分母斜率取決於正規化極點數 $\frac{\deg_w T_{\mathrm{eff}}}{d_\varphi}$。
   對每個分歧點 $z_j$，記纖維 $\varphi^{-1}(z_j)$ 中奇分歧指數與偶分歧指數點數分別為 $\mathrm{odd}(z_j)$ 與 $\mathrm{even}(z_j)$。由 $d_\varphi = \sum_{Q \in \varphi^{-1}(z_j)} e_Q \ge \mathrm{odd}(z_j) + 2\,\mathrm{even}(z_j)$ 得
   $$\sum_{Q \in \varphi^{-1}(z_j)} (e_Q - 1) = d_\varphi - \mathrm{odd}(z_j) - \mathrm{even}(z_j) \ge \frac{d_\varphi - \mathrm{odd}(z_j)}{2}.$$
   對 $j = 1, \dots, B$ 求和並代入 $\mathbb{P}^1_w \to \mathbb{P}^1_z$ 的 **Riemann–Hurwitz 公式** $\sum_{P \in \mathbb{P}^1_w}(e_P - 1) = 2 d_\varphi - 2$（若同時計入無窮遠分歧點 $z = \infty$，共 $B + 1 = \beta_m$ 個分歧點）：
   $$\sum_{z \in \{1,\frac{1}{2},\dots,\frac{1}{B},\infty\}} \frac{d_\varphi - \mathrm{odd}(z)}{2} \le 2 d_\varphi - 2 \implies \sum_{z} \mathrm{odd}(z) \ge (\beta_m - 4) d_\varphi + 4.$$
   扣除至多 $1$ 個位於 $w = \infty$ 的奇分歧點後，有限極點次數恆滿足
   $$\frac{\deg_w T_{\mathrm{eff}}}{d_\varphi} \ge \beta_m - 4 + \frac{3}{d_\varphi} = \mathcal{M} - O(1).$$
   在整個黎曼球面上，任何代數重參數化最多只能折疊掉 **$4$ 個常數級極點**（Möbius 變換 $d_\varphi = 1$ 時更僅在 $\{\beta_m - 1, \beta_m\}$ 間變動），對 $\mathcal{M} \asymp N^\theta \to \infty$ 的指數貢獻嚴格為 $\Delta\theta = 0$。

## 5. 綜合診斷與核心命題三級驗證狀態總表

綜合上述約束解剖與路徑 I、II 全域排查，在單變數平移視窗寬窄 $(m+1)$-元組框架下，針對 $r = 2, d = 2$（含 Brocard 方程 $n! + 1 = x^2$）的 $O_{P,s}(N^{5/6})$ 邊界具有高度自洽的**高度—次數—分母守恆剛性**：
1. **$p$-進二項式公因子路線已達算術極限**：$\Phi_1(\mathcal{M})^u = \bigl(\mathcal{M}!/\operatorname{lcm}(1,\dots,\mathcal{M})\bigr)^u$ 真實存在且把每階導數對數分母從 $\mathcal{M}\log N$ 壓至 $(1 - \theta)\mathcal{M}\log N$（省去 $1/6$ 常數比例），但因大質數 $n_0$ 零約分剛性與 Kummer 零進位極值，無法跨越 $\delta_C(N) \asymp N^{6\theta - 1}$ 的垂直斷崖（$\Delta\theta = 0$）。
2. **所有純線性代數／差分／重參數化繞道均閉合回同一守恆律**：無論是極點預吸收 $U_i^E \mid P_i$、Fuchsian $\varepsilon_0 \to 0^+$ 壓縮、Bombieri–Vaaler $R(E+1)$ 餘維放大、跨點零階求值（無扭差集零空間 $\ge 4$ 與 Erdős–Turán 週期 Sidon $N^{1-\theta/2}$ 屏障）、Newton 均差還是有理重參數化（Riemann–Hurwitz $\mathcal{M} - 4$ 下界），全部精確退化或閉合至 $\theta \le \frac{1}{6}$。
3. **關於殘留推測方向的嚴格邊界聲明（不構成可引用結論）**：
   - *開口 A（良間距核晶格良圓性假說 — 一般 $2 \mid \beta_i$ 已證偽，$4 \mid \beta_i$ 未經驗證）*：**〔警示：僅紙面推測，不可當成結論引用〕** 第 3.2 節已嚴格證偽一般偶良間距組（如 $\boldsymbol{\beta} = (2,4,6,8)$）：$2$-進分歧強迫常數項滿足 $2^{\frac{5}{2}D + O(\log D)} \mid (P_1(0) + P_3(0))$，使 $\liminf_{D \to \infty} \delta_{\mathrm{span}}(D, 8) \ge 0.185 > 0$；即便進一步限制為模 $4$ 平移 $4 \mid \beta_i$，在真實漸近區間 $D \asymp N \gg \mathcal{M}' \asymp N^\theta \to \infty$ 內亦受 $\Theta(D^2)$ Popov 生成元高度與 $\Theta(N^\theta)$ 餘維放大阻斷，毫無理論證明支持，宣稱其能將 $r = 2$ 推進至 $N^{4/5}$ 僅屬未經驗證的假設性推演。
   - *開口 B（Brocard 專屬互質分解／Pell 耦合 — 亦已在增長平移下受阻）*：跳出單變數階乘商、改用 $x^2 - 1 = (x-1)(x+1)$ 互質分解（見 `BROCARD_PARTITION_STUDY.md`）或增長間距廣義 Pell 耦合（見 `post56_research/pell_beta_growth/REPORT_pell_beta_growth.md`），在 $\beta \ge 5$ 時同樣遭遇基本單位溢位、素數條件與 $x$ 解耦及超立方體最大割 $> 1/4$ 等障礙，未能產生優於 $O(N^{5/6})$ 的計數上界。

| 命題／定理模組 | 核心定量結論 | 現有驗證狀態與分檔 |
| :--- | :--- | :--- |
| 一般 $r \ge 2$（含 Brocard）二進解數上界 | $O_{P,s}(N^{5/6})$（$m=4, \gamma=3, \alpha=1, \theta=1/6, A_0=600$） | 〔狀態：Lean 端到端・主計數定理〕（`Theorem11Main.lean`） |
| 高次 $r \ge 4$ 三次多變數 Kummer Jet-Padé 上界 | $O_{P,s}(N^{4/5})$（$k=3, L=3$） | 〔狀態：Lean 端到端・主計數定理〕（`PadeLean.poly_factorial_r_ge_4_bound_4_5`） |
| 稀疏缺項 $d \ge 3$ 雙移位二次 Jet-Padé 上界 | $O_{P,s}(N^{3/4})$（$k=2, L=\mu_0=2$） | 〔狀態：Lean 端到端・主計數定理〕（`PadeLean.sparse_poly_factorial_d_ge_3_bound_3_4`） |
| 稀疏缺項 $d \ge 7$ 部分層消去上界 | $O_{P,s}(N^{2/3})$（$k=1, L=6$） | 〔狀態：Lean 端到端・主計數定理〕（`PadeLean.sparse_poly_factorial_d_ge_7_bound_2_3`） |
| 寬窄泛函下界、Nagata 視窗上限與 $r=2$ Kummer 坍縮 | $\frac{N}{M}+M^k R_{\max} \ge N^{1/2}$（$R_{\max}\ge M$ 時 $\ge N^{2/3}$），Sidon $\Omega(N^{1/2})$ 見證集，$r=2$ 單項式線性相依 | 〔狀態：結構／障礙引理（Lean 4 形式化）〕（`PadeLean/RepulsionBarriers.lean`） |
| Overholt (1993) 弱 $abc$ 蘊含 Brocard 有限性 | 在顯式弱 $abc$ 命題假設 `PadeLean.ABC` 下 $n! + 1 = x^2$ 僅有限多解 | 〔狀態：Lean 有條件（顯式假設 `PadeLean.ABC`）〕（`PadeLean/OverholtAbc.lean`） |
| $r \ge 3$ 二次 Jet-Padé 與 $d = 6$ 條件排斥推演 | $O_{P,s}(N^{401/500})$（假設 `hrep3`）、$O_{P,s}(N^{92/125})$（假設 `hrep1`） | 〔狀態：Lean 有條件（顯式排斥假設 `hrep3` / `hrep1`）〕 |
| Nagata 首項公式與普適二項式公因子 $\Phi_1(\mathcal{M})^u$ | $\deg P_i^{\langle u \rangle} = D + u(\mathcal{M}-1)$，$\Phi_1(\mathcal{M})^u \mid r^u n_0^{D+u(\mathcal{M}-1)} P_i^{\langle u \rangle}(1/n_0)$，省去 $\theta\mathcal{M}\log N$（$\Delta\theta=0$） | 〔狀態：僅紙面〕（經 $1,260$ 組精確有理數算術核驗） |
| 大質數 $n_0$ 零約分剛性與 Kummer 零進位銳度 | 質數 $n_0$ 處分母精確保留 $n_0^{D+u(\mathcal{M}-1)}$；$n_0 \equiv \mathcal{M}+1 \pmod{p^K}$ 鎖死 $\mathcal{M}!$ 上界 | 〔狀態：僅紙面〕（經 $438$ 組質數見證與實際 $m=4$ Padé 矩陣核驗） |
| 路徑 I：Fuchsian $\varepsilon_0$ 權衡、Bombieri–Vaaler 律與模 $4$ 二進反例 | $\theta_{\mathrm{Siegel}}(4,\varepsilon_0) > \frac{1}{6} \iff \varepsilon_0 \in (\frac{4}{3},\frac{5}{2})$；單點餘維放大 $\ge 4\sqrt{\alpha\varepsilon_0\theta\mathcal{M}} \to \infty$；一般 $2 \mid \beta_i$ 良圓性被 $2^{\frac{5}{2}D} \mid (P_1(0)+P_3(0))$ 證偽 | 〔狀態：僅紙面〕（經 $D \le 14$ 精確飽和 HNF 與 GMP LLL 核驗） |
| 路徑 II：無扭差集零空間、週期 Sidon 門檻、均差與 Riemann–Hurwitz | 零階零空間 $\ge 4$；近距耦合門檻 $\Theta(N^{1-\theta/2}) > N^{9/10}$；均差零新方程；$\frac{\deg T_{\mathrm{eff}}}{d_\varphi} \ge \mathcal{M} - 4$ | 〔狀態：僅紙面〕（經 RREF、$p=19$ Sidon 與均差實證核驗） |
