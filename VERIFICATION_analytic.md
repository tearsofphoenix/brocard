# `brocard` 主定理（Theorem 1.1，$N^{5/6}$）未形式化分析部分逐行審核報告

- **審核分支**：`gemini/analytic-verification`（基於 `main` commit `5ca44fa`，在 `e26b284` 之後）
- **審核範圍**：`paper_draft.tex` 中 **Theorem 1.1**（$\kappa = 2, m = 4, \varepsilon_0 = 2, \gamma = 3, \alpha = 1, \theta = 1/6, \delta_C = \delta_I = 1/100, K_0 = 100, A_0 = 600$）所有未在 `Brocard.lean`／`pade-lean/` 中形式化的分析與代數—分析銜接步驟
- **對照文獻**：H. M. Bui, K. Pratt, A. Zaharescu, *Power savings for counting solutions to polynomial-factorial equations*, Adv. Math. **422** (2023), 109021, `arXiv:2204.08423`（本地原始碼 `refs/pow_sav_poly_fac_BPZ.tex`，共 1097 行）
- **隨附可執行驗證腳本**：
  - `verify_nagata.py`（純標準庫精確有理數多項式算術 `fractions.Fraction`，涵蓋 $r \in \{2,3,4,6\}, k \le 10$ 共 1,760 組 Nagata 整性／分母斷言、遷移矩陣 $c_{k,\ell}(x)$ 與 $m=4$ 退化支撐秩轉移測試）
  - `verify_asymptotics_m4.py`（150 位有效數字 `decimal.Decimal` + `fractions.Fraction` + Robbins 顯式雙邊 Stirling 不等式，零 $o(1)$ 驗證所有對數上下界與顯式 $N_0$ 門檻）

## 審核總表（Summary Table）

評級標準嚴格依循任務規範：凡原稿以 `"verbatim from BPZ"`、`"immediately"`、`"as in BPZ"`、`"cf. BPZ"` 略過證明，或存在邊界分類順序瑕疵、未顯式寫出局部前提／遞推式／門檻者，一律標為 **🔧 有缺口但已修補**（均已在 commit `fcdcf55` 寫入 `paper_draft.tex` 並通過 `pdflatex` 零警告、零錯誤、零 `Overfull \hbox` 編譯驗證）；原稿論證本身已完整嚴密、僅需逐行核實或展開顯式常數者標為 **✅ 已完整驗證**。本次審核未發現無法修補之數學錯誤（無 **❌** 項，亦無需更動主定理陳述或 Table 1–2 參數表）。

| 編號 | 審核項目 | 結論 | 原稿行號 | 修改後行號 | 對照 BPZ 2023 原文 | 對 Thm 1.2–1.5 之影響 |
| :--- | :--- | :---: | :--- | :--- | :--- | :--- |
| **§1.1** | $\omega_i(z)$ 分支點集合與主枝在 $[0, x_0)$ 上解析延拓良定性 | 🔧 | L511–526 | L523–548 | Lemma 5.1 (L599), Lemma 5.3 (L644) | 同樣適用於任意 $m \ge 1$（Thm 1.2–1.5） |
| **§1.2** | $\beta_{k-1} \le \beta_k - r \le \beta_k - 2$ 推出 $x_0$ 鄰域全純性（修正 $\beta_k=2$ 先寫 $1/(\beta_k-2)$ 之順序瑕疵並補 `be integers`） | 🔧 | L518, L525–528 | L533, L542–546 | 無對應（BPZ Lemma 5.3 用 $r$ 次方取對數導數，限 $m=2$） | Thm 1.5 多重階乘將 $x_0$ 換為 $\frac{1}{k(\tilde{\beta}_k-1)}$，完全同構 |
| **§1.3** | 繞 $x_0$ 迴路單值化因子 $e^{-2\pi i/r} \neq 1$ 與清分母至 $\C[x]$ | 🔧 | L524, L528–531 | L541, L545–548 | 無對應（本文新引理） | 同上 |
| **§1.4** | 「$U_i \in \C(x)$ 於 $0$ 鄰域成立」與 Lemmas 4.2、4.3（$\Z[x]$ 係數比較）介面相容性 | ✅ | L520, L558, L586 | L535, L579, L611 | Lemma 5.3–5.5 (L644–762) | 全部定理共用同一介面 |
| **§2.1** | Lemma 4.2：極小 $\mu \le q-1$ 清分母至 $\Z[x]$、$C_0 = B_\mu T^\mu$、避零圓盤解空間維數 $\le \mu$（Taylor 唯一性 + Cauchy 定理）、恆等定理延拓至 $\|x\| < 1/\mathcal{M}$ | 🔧 | L548–561 | L565–580 | Lemma 5.4 (L684–711) | 支撐集限制 $q \times q$ 是 Thm 1.2 ($m=2,3,\varepsilon_0>1$) 與 Thm 1.3 ($\varepsilon_0 \asymp m$) 的核心基礎 |
| **§2.2** | $P_i^{[k]}$ 性質 (i)–(iv) 歸納證明 + Lemma 4.3 對 $J$ 歸納（補齊 $(\ell,t)$-餘因子、$Q_{J+1,t,j}$ 遞推、Kronecker $\delta_{t,s}$ 係數比較、$x=\alpha, J=a$ 求值） | 🔧 | L533–537, L563–593 | L550–556, L582–618 | Lemma 5.2 (L633–641), Lemma 5.5 (L717–762) | 同上 |
| **§2.3** | 本文 $q \times q$ 支撐集限制系統 vs BPZ $(m+1)\times(m+1)$ 完整系統依賴逐條對照 | ✅ | L356–361, L539–593 | L356–361, L558–618 | Prop 3.2 (L199–205), Lemmas 5.3–5.5 (L644–762) | 解鎖 $\varepsilon_0 \in (0, m)$ 全區間 |
| **§3.1** | Lemma 5.1(1) 最優先：Nagata 整性 $r^k P_i^{\langle k \rangle} \in \Z[x]$ 自包含證明（取代 `"verbatim from BPZ"`）與 $T$ 乘積範圍 $1 \le j \le \mathcal{M}$ 必要性 | 🔧 | L599–618 | L622–657 | Lemma 6.2 (L819–839), Lemma 6.4 (L880–916) | 消除全文最主要外包引用；Thm 1.2–1.5 同步受惠 |
| **§3.2** | $P_i^{\langle k \rangle}(1/n_0)$ 分母整除 $r^k n_0^{D+k\mathcal{M}}$ 與公倍分母 $Z = r^{a+m} n_0^{D+(a+m)\mathcal{M}} \le c C^D$ | 🔧 | L606, L617, L659–662 | L631, L657, L698–701 | Lemma 6.4 (L883, L915), Prop 3.4 (L382–390) | 同上 |
| **§3.3** | 遷移矩陣 $(T\mathcal{L}_i)^k = \sum_\ell c_{k,\ell} T^\ell \mathcal{L}_i^\ell$ 遞推、獨立於 $(A_i, P_i)$、$\det M(\alpha) = \prod \ell! \neq 0$ 與秩 $q$ 轉移（取代 `"immediately"` / `"verbatim"`） | 🔧 | L601, L608, L617 | L633, L659–663 | Lemma 6.1 (L776–816), Lemma 6.3 (L841–858) | 同上 |
| **§3.4** | Lemma 5.1(4)：自包含證明 $\|G_{i,\ell}(1/n_0)\| \le 2^{\mathcal{M}}(2r\mathcal{M})^\ell$（取代 `"as in BPZ"`）、補上顯式前提 $4\mathcal{M} \le N/2$ 並核對求和界 $(4r\mathcal{N})^{k+1} 2^{\mathcal{M}} B_0$ | 🔧 | L604, L610–632 | L629, L635–638, L665–671 | Lemma 6.4 (L918–935) | 同上 |
| **§3.5** | Prop 2.4(4) 剩餘項 $R^{\langle k_j \rangle}(1/n_0)$ 上界：$\binom{v}{k_j} \le 2^v$、$\mathcal{N} \le n_0 < 2\mathcal{N}$ 方向與 $(4\mathcal{M}/\mathcal{N})^{\mathcal{O}+1} < (4\mathcal{M}/\mathcal{N})^{\gamma D}$ | ✅ | L665–673 | L704–713 | Prop 3.4 (L397–418) | 所有區間均滿足 $\mathcal{O}+1 > \gamma D$ 且 $4\mathcal{M}/\mathcal{N} \le 1/2 < 1$ |
| **§4.1** | Lemma 3.1：$b_\ell$ 分母整除 $r^\ell \prod_{p\mid r} p^{v_p(\ell!)} \mid r^{2\ell}$ 之自包含證明（不再外包 BPZ Lemma 4.1）與三步上界 $b_\ell \le 2^\beta(2\beta)^\ell$ | 🔧 | L415–430 | L415–442 | Lemma 4.1 (L429–465), Lemma 4.2 (L468–495) | 同時支撐 §3.1 Nagata 整性證明 |
| **§4.2** | Lemma 3.2：$p_{i,k} = r^{2D}\tilde{p}_{i,k}$ 使 $p_{0,v} \in \Z$ 且 $0 \le v \le \mathcal{O}$ 全消零 | ✅ | L492–497 | L504–509 | Lemma 4.4 (L563–574) | 所有區間通用 |
| **§4.3** | Lemma 3.2 係數界 (2)、剩餘項界 (3) 與吸收不等式 $32(D+1)^2 \le 2^D$ 之顯式最佳門檻 $D_0 = 13$ | 🔧 | L498–507 | L510–519 | Lemma 4.4 (L575–592) | 各區間對應不同顯式 $D_0(m,\varepsilon_0)$ |
| **§5.1** | $c, C, u, U, w, W, D, x, \rho$ 無 $o(1)$ 的顯式雙邊對數界（含 Robbins Stirling 與 Lemma 2.3 中 $(2N)^{\mathcal{M}}$ 顯式因子） | ✅ | L258–283, L323–335 | L258–283, L323–335 | Lemma 3.3 (L232–286), Prop 3.4 (L303–320) | 與 Thm 1.4 係數一致有效界直接相容 |
| **§5.2** | Prop 2.2 矛盾不等式 $(1+\delta_I)\chi < 1 - \eta$ 連同所有 $O(1/\log N)$ 與次主項之顯式 $N_0$（Brocard: $N_0 = 10^{57}$；一般參數封閉式） | ✅ | L347–393 | L347–393 | Prop 3.2 (L214–230) | 確認 Thm 1.4 中 $N \log N \ge C_r' \log(2\|s\|H)$ 結構正確 |
| **§5.3** | Prop 2.4 六項不等式（$D\le N, a\mathcal{M}\le\delta_C D, a+5<N^{5/6}, 4\mathcal{M}/N\le 1/2, T(1/n_0)\neq 0, \deg\widetilde{\Delta}_S \le 6D$）之顯式 $N$ 門檻 | ✅ | L635–664 | L674–703 | Prop 3.4 (L341–395) | 僅審 $m=4$ |
| **§5.4** | Prop 2.1 $(mr+1)$-tuple 模 $r$ 鴿籠、短區間覆蓋數 $\le K_0+2$（$N \ge 5000$）與 $R \le C(P,s) N^{5/6}$ 隱含常數依賴性（另修補 §2 開頭符號歸約為自包含論證） | 🔧 | L171, L247–254 | L171, L247–254 | Remark 1.3 (L83–90), Prop 3.1 (L156–180) | Thm 1.5 改用 $(mkr+1)$-tuple 模 $kr$ 鴿籠 |
| **§5.5** | $x^{o(1)} = \exp(O(N^{1/6}\log N))$ 顯式吸收、$D$ 不依賴 $n_0$ 之非循環性、不同 $n_0$ 對應不同 $\alpha = 1/n_0$ 之根重數計數 | ✅ | L280–282, L332, L648–652 | L280–282, L332, L687–691 | Lemma 7.1 (L946–955), Prop 3.4 (L363–371) | 全部定理共用 |

---

## §1. Lemma 4.1 `lem:lin-indep`（monodromy 線性獨立，原 L517–531／新 L532–548）

### 1.1 分支點集合與主枝在 $[0, x_0)$ 上的解析延拓（🔧 已補齊主枝定義）

對每個整數 $j \ge 1$，令主對數 $\operatorname{Log} : \C \setminus (-\infty, 0] \to \C$ 滿足 $\operatorname{Log}(1) = 0$ 且 $\operatorname{Im}\operatorname{Log} \in (-\pi, \pi)$。當 $z \in \C \setminus [1/j, +\infty)$ 時，$1 - jz \notin (-\infty, 0]$，因此主枝分數冪
\[
(1 - jz)^{-1/r} := \exp\!\left(-\frac{1}{r}\operatorname{Log}(1 - jz)\right)
\]
在單連通割線平面 $\C \setminus [1/j, +\infty)$ 上單值全純且處處非零（其 Taylor 展開在 $|jz| < 1$ 上與二項式級數 $\sum_{n \ge 0} (-1)^n \binom{-1/r}{n} j^n z^n$ 完全一致）。

對 $1 \le i \le m$，$\omega_i(z) = \prod_{j=1}^{\beta_i - 1} (1 - jz)^{-1/r}$ 的有限分支點集合恰為
\[
\mathcal{B}_i = \left\{ \frac{1}{j} : 1 \le j \le \beta_i - 1 \right\}
\]
（因為每個因子 $(1 - jz)^{-1/r}$ 在 $z_j = 1/j$ 附近的局部單值化因子為 $e^{-2\pi i/r} \neq 1$，且不同 $j$ 對應的 $1/j$ 兩兩相異，不會互相抵消；另在 $\infty$ 處可能分支，但證明僅在有界集內進行）。對 $\omega_0, \dots, \omega_k$（$k \ge 1$），所有有限分支點的聯集為
\[
\bigcup_{i=0}^k \mathcal{B}_i = \left\{ \frac{1}{j} : 1 \le j \le \beta_k - 1 \right\},
\]
其最小元素為 $x_0 := \frac{1}{\beta_k - 1} > 0$。在半開實區間 $[0, x_0)$ 上，對所有 $1 \le j \le \beta_k - 1$ 皆有 $1 - jx > 1 - \frac{j}{\beta_k - 1} \ge 0$，故 $\C \setminus [x_0, +\infty) = \bigcap_{j=1}^{\beta_k - 1} (\C \setminus [1/j, +\infty))$ 是包含 $[0, x_0)$ 與開圓盤 $\{|z| < x_0\}$ 的單連通開集。因此 $\omega_0, \dots, \omega_k$ 的主枝在 $\C \setminus [x_0, +\infty)$（特別是在 $[0, x_0)$ 的複開鄰域）上作為單值全純函數良定，沿 $[0, x_0 - \delta]$ 的解析延拓完全不依賴路徑選取。

### 1.2 $\beta_{k-1} \le \beta_k - r \le \beta_k - 2$ 與 $\beta_k = 2$ 邊界情況（🔧 修正原稿 L518 與 L526 瑕疵）

**審核發現兩處局部書寫瑕疵（均不影響定理真偽，已修補）：**
1. 原稿 L518 寫 `Let $r \ge 2$ and $2 \le \beta_1 < \beta_2 < \dots < \beta_m$.`，漏寫 `be integers`（$\prod_{j=1}^{\beta_i - 1}$ 的上界要求 $\beta_i \in \Z$）。
2. 原稿 L525–528 寫：
   > `Every branch point of $\omega_0, \dots, \omega_k$ lies in $\{\frac{1}{j} : 1 \le j \le \beta_k - 1\}$, and every branch point other than $x_0$ satisfies $\frac{1}{j} \ge \frac{1}{\beta_k - 2} > x_0$.`
   
   隨後才在括號內區分 `if $\beta_k \ge 3$, and $2\delta = 1/2$ if $\beta_k = 2$`。雖然在 Brocard 定理的應用中若 $k = 1, \beta_1 = r = 2$，集合 $\{\frac{1}{j} : 1 \le j \le \beta_k - 1\} \setminus \{x_0\} = \{1\} \setminus \{1\} = \emptyset$（全稱命題在空集上真值為真），但在 $\beta_k = 2$ 時字面上先寫出分母為零的式子 $\frac{1}{\beta_k - 2} = \frac{1}{0}$ 屬於不嚴謹書寫。

**修補後嚴格論證**：
- 在應用中 $r \mid \beta_i$ 且 $r \le \beta_1 < \dots < \beta_m$，故當 $k \ge 2$ 時 $\beta_{k-1} \le \beta_k - r \le \beta_k - 2$；即使在 Lemma 4.1 的一般整數假設 $2 \le \beta_1 < \dots < \beta_m$ 下，只要 $k \ge 2$ 亦必有 $\beta_{k-1} \le \beta_k - 1$，故 $\beta_{k-1} - 1 \le \beta_k - 2$（且此時 $\beta_k \ge \beta_1 + 1 \ge 3$）。
- 出現在 $\omega_0, \dots, \omega_{k-1}$ 或 $\tilde{\omega}_k(x) := \prod_{j=1}^{\beta_k - 2} (1 - jx)^{-1/r}$ 中的所有因子 $(1 - jx)^{-1/r}$ 皆滿足 $1 \le j \le \beta_k - 2$：
  - **邊界情況 $\beta_k = 2$**：此時必有 $k = 1$（因 $\beta_1 \ge 2$），滿足 $1 \le j \le 0$ 的因子集合為空，$\omega_0(x) \equiv 1$ 與空乘積 $\tilde{\omega}_1(x) \equiv 1$ 在整個 $\C$ 上全純且恆為 $1$，直接取 $\delta := 1/4$（此時 $x_0 = 1$，$x_* = 3/4$）。
  - **一般情況 $\beta_k \ge 3$**：此時 $\beta_k - 2 \ge 1$，每個 $1 \le j \le \beta_k - 2$ 的分支點滿足 $\frac{1}{j} \ge \frac{1}{\beta_k - 2} > \frac{1}{\beta_k - 1} = x_0$，取 $0 < \delta < \frac{1}{2}\min\!\big(x_0,\, \frac{1}{\beta_k - 2} - x_0\big)$。
- 在兩種情況下，管狀開鄰域 $V := \{x \in \C : \operatorname{dist}(x, [0, x_0]) < 2\delta\}$（包含圓盤 $D(x_0, 2\delta) = \{|x - x_0| < 2\delta\}$）均與射線 $[\frac{1}{\beta_k - 2}, +\infty)$（$\beta_k \ge 3$ 時）無交集，故 $\omega_0, \dots, \omega_{k-1}$ 與 $\tilde{\omega}_k$ 在單連通開集 $V$ 上皆單值全純，且 $\tilde{\omega}_k$ 在 $V$ 上處處非零。

### 1.3 清分母與繞 $x_0$ 的單值化因子（🔧 已補齊清分母連續性與顯式迴路）

1. **清分母步驟**：設 $U_0, \dots, U_m \in \C(x)$ 使 $\sum_{i=0}^m U_i(x)\omega_i(x) = 0$ 在 $0$ 的某開鄰域 $W_0 \subset \{|x| < x_0\}$（扣掉 $U_i$ 極點集 $P$）上成立。取非零公分母多項式 $Q(x) \in \C[x] \setminus \{0\}$ 使 $\widetilde{U}_i := Q U_i \in \C[x]$，則全純函數 $\sum_{i=0}^m \widetilde{U}_i(x)\omega_i(x)$ 在稠密開集 $W_0 \setminus (P \cup Z(Q))$ 上為 $0$，由連續性在整個開鄰域 $W_0$ 上恆為 $0$；且 $Q \not\equiv 0$ 在整環 $\C(x)$ 中可消去（$\widetilde{U}_i = 0 \iff U_i = 0$）。因此不失一般性可設 $U_0, \dots, U_m \in \C[x]$ 為全純多項式，不會在 $x_0$ 或任何有限點引入新的分支或極點。
2. **顯式單值化計算**：由 $[0, x_0 - \delta] \subset V \setminus [x_0, +\infty)$，恆等式
   \[
   U_k(x)(1 - (\beta_k - 1)x)^{-1/r}\tilde{\omega}_k(x) = -\sum_{i=0}^{k-1} U_i(x)\omega_i(x)
   \]
   從 $W_0$ 沿 $[0, x_0 - \delta]$ 唯一解析延拓至基點 $x_* := x_0 - \delta \in D(x_0, 2\delta)$ 的小開圓盤鄰域 $W_* \subset D(x_0, 2\delta) \setminus [x_0, +\infty)$。沿逆時針圓周迴路
   \[
   \gamma(t) := x_0 - \delta e^{it}, \qquad t \in [0, 2\pi] \quad (\gamma(0) = \gamma(2\pi) = x_*)
   \]
   作解析延拓：
   - 右式 $-\sum_{i=0}^{k-1} U_i(x)\omega_i(x)$ 與左式因子 $U_k(x)\tilde{\omega}_k(x)$ 在整個圓盤 $D(x_0, 2\delta)$ 上單值全純，故繞 $\gamma$ 一圈回到 $x_*$ 時函數芽（germ）完全不變；
   - 對因子 $(1 - (\beta_k - 1)x)^{-1/r}$，在 $\gamma(t)$ 上有
     \[
     1 - (\beta_k - 1)\gamma(t) = (\beta_k - 1)\delta e^{it},
     \]
     其幅角從 $0$ 連續遞增至 $2\pi$，故對數連續分支從 $\ln((\beta_k - 1)\delta)$ 變為 $\ln((\beta_k - 1)\delta) + 2\pi i$，使得 $(1 - (\beta_k - 1)x)^{-1/r}$ 回到 $W_*$ 時精確乘上常數因子
     \[
     \zeta := e^{-2\pi i / r}.
     \]
   - 因 $r \ge 2$ 是整數，$0 < \frac{2\pi}{r} \le \pi < 2\pi$，故 $\zeta \neq 1$。將延拓前後在 $W_*$ 上的兩個等式相減，得
     \[
     (e^{-2\pi i/r} - 1)\, U_k(x)\, (1 - (\beta_k - 1)x)^{-1/r}\, \tilde{\omega}_k(x) = 0 \qquad (\forall x \in W_*).
     \]
   - 在 $W_*$ 上 $e^{-2\pi i/r} - 1 \neq 0$、$(1 - (\beta_k - 1)x)^{-1/r} \neq 0$、$\tilde{\omega}_k(x) \neq 0$，故對所有 $x \in W_*$ 有 $U_k(x) = 0$。由於 $U_k \in \C[x]$ 且非空開集 $W_*$ 含無窮多點，必有 $U_k \equiv 0$，與 $U_k \not\equiv 0$ 矛盾。

### 1.4 與 Lemma 4.2 及 Lemma 4.3 的介面相容性（✅ 已完整驗證）

1. **在 Lemma 4.2 中的調用**：恆等定理將 $\sum_{s=1}^q c_s P_{i_s}(x)\omega_{i_s}(x) = 0$（$c_s \in \C, P_{i_s} \in \Z[x]$）延拓至開圓盤 $D_0 = \{|x| < 1/\mathcal{M}\}$（這是 $x = 0$ 的一個開鄰域）。令
   \[
   U_i(x) := \begin{cases} c_s P_{i_s}(x) \in \C[x] \subset \C(x), & \text{若 } i = i_s \in S, \\ 0, & \text{若 } i \notin S, \end{cases}
   \]
   則 $\sum_{i=0}^m U_i(x)\omega_i(x) = 0$ 在 $D_0$ 上恆成立。直接套用 Lemma 4.1 得 $U_i = 0 \in \C(x)$（即多項式 $c_s P_{i_s} \equiv 0 \in \C[x]$）。因 $i_s \in S \implies P_{i_s} \not\equiv 0$，整環 $\C[x]$ 無零因子立得 $c_s = 0$。
2. **在 Lemma 4.3 中的調用**：在 $D_0 = \{|x| < 1/\mathcal{M}\}$ 上將 $R^{[\ell]} = \sum_{s=1}^q P_{i_s}^{[\ell]}\omega_{i_s}$ 代入歸納恆等式並移項後，形如 $\sum_{s=1}^q F_{J,t,s}(x)\omega_{i_s}(x) = 0$，其中每個係數
   \[
   F_{J,t,s}(x) := \delta_{t,s}\!\left(T(x)^J \widetilde{\Delta}_S^{(J)}(x) + \sum_{j=0}^{J-1} \widetilde{\Delta}_S^{(j)}(x) Q_{J,t,j}(x)\right) - \sum_{\ell=0}^{J+q-1} M_{J,t,\ell}(x) P_{i_s}^{[\ell]}(x)
   \]
   皆屬於 $\Z[x]$。單射嵌入 $\Z[x] \hookrightarrow \C[x] \hookrightarrow \C(x)$ 將 $F_{J,t,s}$ 視為 $\C(x)$ 元（對 $i \notin S$ 同樣取 $U_i \equiv 0$）。套用 Lemma 4.1 得 $F_{J,t,s} = 0 \in \C(x)$；由 $\Z[x] \hookrightarrow \C(x)$ 的單射性，$F_{J,t,s}(x) = 0$ 作為 $\Z[x]$ 中的多項式恆等式（逐係數為 $0$）嚴格成立。介面百分百吻合。

### 1.5 純微分代數證明版本與形式化路線比較

除了已修補寫入 `paper_draft.tex` 的複分析單值化證明外，我們給出一份**完全不需要複數、分支切割、路徑延拓、Puiseux 展開或伽羅瓦上同調**的**純微分代數證明**（在形式冪級數環 $\Q[[x]]$ 與其分式體形式 Laurent 級數體 $\Q((x))$，或任意特徵 $0$ 體 $K$ 的 $K((x))$ 上直接成立）：

> **定理（Lemma 4.1 的形式冪級數微分代數版）**  
> 設 $K$ 為特徵 $0$ 的體（例如 $K = \Q$ 或 $\C$），整數 $r \ge 2$ 及 $2 \le \beta_1 < \dots < \beta_m$。在形式冪級數環 $K[[x]]$ 中定義 $\omega_0 := 1$ 及
> \[
> \omega_i(x) := \prod_{j=1}^{\beta_i - 1} \left(\sum_{n=0}^\infty (-1)^n \binom{-1/r}{n} j^n x^n\right) \in K[[x]]^\times \qquad (1 \le i \le m).
> \]
> 若多項式 $U_0, \dots, U_m \in K[x]$ 滿足 $\sum_{i=0}^m U_i \omega_i = 0 \in K[[x]]$，則 $U_0 = \dots = U_m = 0$。
>
> **完整證明**：
> 1. 形式導數算子 $D = \frac{d}{dx} : K((x)) \to K((x))$ 滿足常數體 $\ker D = K$，且直接對二項式級數逐項求導驗證 $(1 - jx)^{-1/r}$ 在 $K[[x]]$ 中滿足 $D((1-jx)^{-1/r}) = \frac{j/r}{1-jx}(1-jx)^{-1/r}$（其中 $(1-jx)^{-1} = \sum_{n\ge 0} j^n x^n \in K[[x]]$）。由乘積法則，$D(\omega_i) = A_i \omega_i$，其中 $A_0 = 0$，$A_i = \sum_{j=1}^{\beta_i - 1} \frac{j/r}{1-jx} \in K(x) \cap K[[x]]$。
> 2. 假設存在不全為零的關係 $\sum_{i \in I} V_i \omega_i = 0 \in K((x))$，其中 $I \subseteq \{0, \dots, m\}$ 非空且對所有 $i \in I$ 有 $V_i \in K(x)^\times$。選取支撐集大小 $|I| \ge 1$ **最小**的此類非平凡關係，將 $I$ 寫為 $\{i_1 < \dots < i_t\}$（$t = |I|$）。
> 3. 若 $t = 1$，則 $V_{i_1} \omega_{i_1} = 0$；但 $\omega_{i_1}(0) = 1 \implies \omega_{i_1} \in K[[x]]^\times \subset K((x))^\times$ 可逆，故 $V_{i_1} = 0$，矛盾。故 $t \ge 2$，特別地 $i_t \ge 1$ 且 $\beta_{i_{t-1}} < \beta_{i_t}$。
> 4. 將關係式除以 $V_{i_t} \in K(x)^\times$，改寫為
>    \[
>    \omega_{i_t} + \sum_{s=1}^{t-1} W_s \omega_{i_s} = 0, \qquad W_s := \frac{V_{i_s}}{V_{i_t}} \in K(x)^\times.
>    \]
>    對上式作用算子 $D - A_{i_t}$：因 $(D - A_{i_t})\omega_{i_t} = 0$ 且 $(D - A_{i_t})(W_s \omega_{i_s}) = \big(W_s' + W_s(A_{i_s} - A_{i_t})\big)\omega_{i_s}$，得到支撐在 $\{i_1, \dots, i_{t-1}\}$（大小 $< t$）上的 $K(x)$-線性組合：
>    \[
>    \sum_{s=1}^{t-1} \Big(W_s' + W_s(A_{i_s} - A_{i_t})\Big) \omega_{i_s} = 0.
>    \]
> 5. 由 $t = |I|$ 的極小性，上式每個係數在 $K(x)$ 中必恆為 $0$。特別取 $s = t - 1$，因 $W_{t-1} \in K(x)^\times$，得有理函數恆等式：
>    \[
>    \frac{W'_{t-1}(x)}{W_{t-1}(x)} = A_{i_t}(x) - A_{i_{t-1}}(x) = \sum_{j = \beta_{i_{t-1}}}^{\beta_{i_t} - 1} \frac{j/r}{1 - jx} \in K(x).
>    \]
> 6. 令 $x_0 := \frac{1}{\beta_{i_t} - 1} \in \Q^\times \subseteq K^\times$（注意 $\beta_{i_t} \ge \beta_2 > \beta_1 \ge 2 \implies \beta_{i_t} - 1 \ge 2$，事實上即使 $\beta_{i_t} = 2$ 亦有 $x_0 = 1 \in \Q^\times$，**完全不需區分 $\beta_k = 2$ 與 $\beta_k \ge 3$**！）。在有理函數體 $K(x)$ 中考慮點 $x_0$ 處的離散賦值 $d_0 := \ord_{x=x_0}(W_{t-1}) \in \Z$，寫 $W_{t-1}(x) = (x - x_0)^{d_0} g(x)$，其中 $g \in K(x)$ 在 $x_0$ 處既無零點亦無極點（$g(x_0) \in K^\times$）。則
>    \[
>    (x - x_0)\frac{W'_{t-1}(x)}{W_{t-1}(x)} = d_0 + (x - x_0)\frac{g'(x)}{g(x)} \xrightarrow{x \to x_0} d_0 \in \Z.
>    \]
>    然而右式乘以 $(x - x_0)$ 後：對所有 $\beta_{i_{t-1}} \le j \le \beta_{i_t} - 2$ 有 $1 - j x_0 \neq 0$，故 $(x - x_0)\frac{j/r}{1 - jx}$ 在 $x = x_0$ 求值為 $0$；而唯一極點項 $j = \beta_{i_t} - 1 = 1/x_0$ 滿足
>    \[
>    (x - x_0)\frac{(\beta_{i_t} - 1)/r}{1 - (\beta_{i_t} - 1)x} = (x - x_0)\frac{1/(r x_0)}{-(x - x_0)/x_0} = -\frac{1}{r}.
>    \]
>    兩邊在 $x = x_0$ 求值（即比較 $K(x)$ 在 $(x - x_0)$ 處的一階極點留數）立即得出
>    \[
>    d_0 = -\frac{1}{r} \in \Z,
>    \]
>    與 $r \ge 2$ 矛盾！ $\blacksquare$

**為何此微分代數版遠比單值化、Puiseux 或 Kummer 理論更適合 Lean 4 + Mathlib 形式化**：
1. **對比複分析單值化版**：Mathlib4 目前沒有沿分段光滑路徑的多值解析函數芽延拓（analytic continuation of germs along paths）與單值化群 API，要從零建立割線鄰域拼貼與同倫不變性需數千行前置建設。
2. **對比 $x_0$ 處 Puiseux 展開或 Kummer 理論**：雖然 Puiseux 與 Kummer 皆屬代數方法，但在 $x = 0$ 定義的冪級數 $\omega_i \in \Q[[x]]$ 要轉到**另一個點** $x_0 = \frac{1}{\beta_k - 1}$ 處的 Puiseux 級數體 $\C(( (x-x_0)^{1/r} ))$，仍須先透過複解析延拓才能將 $x=0$ 的級數芽與 $x=x_0$ 的局部展開連接起來；而 Kummer 理論（證明 $(1 - (\beta_k-1)x)^{1/r} \notin \C(x)(\{(1-jx)^{1/r}\}_{j < \beta_k - 1})$）需要域擴張的 Kummer 配對 $L^\times/(L^\times)^r \cong \operatorname{Hom}(\operatorname{Gal}, \mu_r)$ 與不同素理想分歧指數獨立性，在 Mathlib4 中同樣厚重。
3. **微分代數版的壓倒性優勢**：整個論證**只在單一點 $x = 0$ 的形式冪級數環 $\Q[[x]]$ 與有理函數體 $\Q(x)$ 內完成**！唯一跨到 $x_0 = \frac{1}{\beta_{i_t}-1} \in \Q$ 的地方只是對**有理函數** $W_{t-1} \in \Q(x)^\times$（而非冪級數 $\omega_i$！）比較 $(x - x_0)\frac{W'_{t-1}}{W_{t-1}}$ 在 $x = x_0$ 的有理數求值 $d_0 = -1/r$。這在 Mathlib4 中只需要 `PowerSeries ℚ`、`Polynomial ℚ`、`RatFunc ℚ` 與多項式因式分解 `Polynomial.rootMultiplicity`，零複分析、零拓撲、零伽羅瓦理論！

### 1.6 `paper_draft.tex` 修補前後 LaTeX Diff（Section 4 開頭與 Lemma 4.1）

```diff
-\section{Support-Restricted Linear Independence and Nonvanishing}\label{sec:indep}
-
-Recall from~\cite{BPZ2023} that $\omega_i'(x) = A_i(x)\omega_i(x)$ where $A_0(x) = 0$ and $A_i(x) = \sum_{j=1}^{\beta_i - 1} \frac{j}{r}\frac{1}{1-jx}$ ($1 \le i \le m$). Setting
+\section{Support-Restricted Linear Independence and Nonvanishing}\label{sec:indep}
+
+Throughout Sections~\ref{sec:indep}--\ref{sec:proof-key}, for each integer $j \ge 1$ we define $(1 - jx)^{-1/r} := \exp\!\big(-\frac{1}{r}\operatorname{Log}(1 - jx)\big)$ on the slit plane $\C \setminus [1/j, +\infty)$ using the principal logarithm ($\operatorname{Log}(1) = 0$). In particular, each $\omega_i(x) = \prod_{j=1}^{\beta_i - 1} (1 - jx)^{-1/r}$ ($1 \le i \le m$) and $\omega_0(x) \equiv 1$ is holomorphic and nowhere zero on $\C \setminus [1/\mathcal{M}, +\infty) \supset \{|x| < 1/\mathcal{M}\}$, and satisfies $\omega_i'(x) = A_i(x)\omega_i(x)$ where $A_0(x) := 0$ and $A_i(x) := \sum_{j=1}^{\beta_i - 1} \frac{j/r}{1 - jx}$ ($1 \le i \le m$). Setting
 \begin{equation}\label{eq:T-def}
 T(x) := r \prod_{j=1}^{\mathcal{M}} (1 - jx) \in \Z[x],
 \end{equation}
-we have $T(x) A_i(x) \in \Z[x]$ and $\deg(T) = \mathcal{M}$, $\deg(TA_i) \le \mathcal{M}$ for all $0 \le i \le m$.
+we have $\deg(T) = \mathcal{M}$, and since $\beta_i - 1 < \mathcal{M}$ for all $1 \le i \le m$,
+\[
+T(x) A_i(x) = \sum_{j=1}^{\beta_i - 1} j \prod_{\substack{1 \le t \le \mathcal{M} \\ t \neq j}} (1 - tx) \in \Z[x], \qquad \deg(T A_i) \le \mathcal{M} - 1 < \mathcal{M}.
+\]
 
 \begin{lemma}[Linear independence of $\omega_0, \dots, \omega_m$ for arbitrary $m$]\label{lem:lin-indep}
-Let $r \ge 2$ and $2 \le \beta_1 < \beta_2 < \dots < \beta_m$. If $U_0, U_1, \dots, U_m \in \C(x)$ satisfy
+Let $r \ge 2$ and $2 \le \beta_1 < \beta_2 < \dots < \beta_m$ be integers. If $U_0, U_1, \dots, U_m \in \C(x)$ satisfy
 \[
 \sum_{i=0}^m U_i(x) \omega_i(x) = 0
 \]
-identically on a neighborhood of $x = 0$, then $U_0 = U_1 = \dots = U_m = 0$.
+identically on an open neighborhood of $x = 0$, then $U_0 = U_1 = \dots = U_m = 0$.
 \end{lemma}
 
 \begin{proof}
-Clearing denominators, we may assume $U_0, U_1, \dots, U_m \in \C[x]$ are polynomials. Suppose for contradiction that not all $U_i$ vanish, and let $k \in \{0, 1, \dots, m\}$ be the largest index with $U_k \not\equiv 0$; clearly $k \ge 1$ since $\omega_0 = 1$. Consider the point $x_0 := \frac{1}{\beta_k - 1}$. Every branch point of $\omega_0, \dots, \omega_k$ lies in $\{\frac{1}{j} : 1 \le j \le \beta_k - 1\}$, and every branch point other than $x_0$ satisfies $\frac{1}{j} \ge \frac{1}{\beta_k - 2} > x_0$. Thus $\omega_0, \dots, \omega_{k-1}$ and $\tilde{\omega}_k(x) := \prod_{j=1}^{\beta_k - 2} (1 - jx)^{-1/r}$ extend holomorphically to a neighborhood of the closed segment $[0, x_0]$, and in particular to a disk $|x - x_0| < 2\delta$ (with $0 < 2\delta < \frac{1}{\beta_k - 2} - x_0$ if $\beta_k \ge 3$, and $2\delta = 1/2$ if $\beta_k = 2$). Analytically continuing the identity
+Multiplying by a nonzero common denominator in $\C[x]$ (whose zeros are isolated, so the cleared relation holds on the full neighborhood of $0$ by continuity), we may assume $U_0, U_1, \dots, U_m \in \C[x]$. Suppose for contradiction that not all $U_i$ vanish, and let $k \in \{0, 1, \dots, m\}$ be the largest index with $U_k \not\equiv 0$; clearly $k \ge 1$ since $\omega_0 \equiv 1$. Set $x_0 := \frac{1}{\beta_k - 1} \in (0, 1]$ and $\tilde{\omega}_k(x) := \prod_{j=1}^{\beta_k - 2} (1 - jx)^{-1/r}$ (an empty product equal to $1$ if $\beta_k = 2$), so that $\omega_k(x) = (1 - (\beta_k - 1)x)^{-1/r} \tilde{\omega}_k(x)$ near $0$.
+
+Every factor $(1 - jx)^{-1/r}$ occurring in $\omega_0, \dots, \omega_{k-1}$ or $\tilde{\omega}_k$ has $1 \le j \le \beta_k - 2$ (since $\beta_{k-1} - 1 \le \beta_k - 2$ for $k \ge 2$). If $\beta_k = 2$ (forcing $k = 1$), no such factors occur, so $\omega_0 \\equiv \tilde{\omega}_1 \equiv 1$ are entire and we set $\delta := 1/4$. If $\beta_k \ge 3$, every such $j$ satisfies $\frac{1}{j} \ge \frac{1}{\beta_k - 2} > x_0$, and we choose $0 < \delta < \frac{1}{2}\min\!\big(x_0,\, \frac{1}{\beta_k - 2} - x_0\big)$. In either case, $\omega_0, \dots, \omega_{k-1}$ and $\tilde{\omega}_k$ are single-valued holomorphic functions on $V := \{x \in \C : \operatorname{dist}(x, [0, x_0]) < 2\delta\}$ (in particular on the disk $D(x_0, 2\delta) := \{|x - x_0| < 2\delta\}$), with $\tilde{\omega}_k$ nowhere zero on $V$. On $[0, x_0)$, $1 - (\beta_k - 1)x > 0$, so the identity
 \[
 U_k(x) (1 - (\beta_k - 1)x)^{-1/r} \tilde{\omega}_k(x) = -\sum_{i=0}^{k-1} U_i(x) \omega_i(x)
 \]
-from $0$ along $[0, x_0 - \delta]$ and then counterclockwise around the circle $|x - x_0| = \delta$ leaves the right-hand side invariant (since it is holomorphic on $|x - x_0| < 2\delta$), while multiplying the left-hand side by $e^{-2\pi i/r} \neq 1$. Subtracting yields $(e^{-2\pi i/r} - 1) U_k(x)\omega_k(x) = 0$, contradicting $U_k \not\equiv 0$.
+extends analytically from $0$ along $[0, x_0 - \delta]$ to an open neighborhood of $x_* := x_0 - \delta \in D(x_0, 2\delta)$. Continuing both sides counterclockwise along the circle $\gamma(t) = x_0 - \delta e^{it}$ ($0 \le t \le 2\pi$) leaves the right-hand side and $U_k(x)\tilde{\omega}_k(x)$ unchanged (as they are single-valued holomorphic on $D(x_0, 2\delta)$), whereas $1 - (\beta_k - 1)\gamma(t) = (\beta_k - 1)\delta e^{it}$ winds once counterclockwise around $0$, multiplying $(1 - (\beta_k - 1)x)^{-1/r}$ by $e^{-2\pi i/r} \neq 1$ (since $r \ge 2$). Subtracting the two determinations on a neighborhood of $x_*$ yields $(e^{-2\pi i/r} - 1) U_k(x) (1 - (\beta_k - 1)x)^{-1/r} \tilde{\omega}_k(x) = 0$; since $(1 - (\beta_k - 1)x)^{-1/r} \tilde{\omega}_k(x) \neq 0$ near $x_*$, $U_k$ vanishes near $x_*$, contradicting $U_k \not\equiv 0$.
 \end{proof}
```

---

## §2. Lemma 4.2 `lem:det-nonzero` 與 Lemma 4.3 `lem:rank-square`（原 L533–593／新 L550–618）

### 2.1 Lemma 4.2 `lem:det-nonzero` 完整審核與證明（🔧 已補齊細節）

1. **次數上界**：對每個置換 $\sigma \in \mathfrak{S}_q$，$\deg\!\big(\prod_{k=0}^{q-1} P_{i_{\sigma(k+1)}}^{[k]}\big) \le \sum_{k=0}^{q-1}(D + k\mathcal{M}) = qD + \frac{q(q-1)}{2}\mathcal{M}$。因 $1 \le q \le m+1$，此界 $\le (m+1)D + \frac{m(m+1)}{2}\mathcal{M}$。
2. **由 $\widetilde{\Delta}_S \equiv 0$ 導出極小 $\mu \le q-1$ 與 $\Z[x]$ 係數（完整線性代數論證）**：
   - 若 $q = 1$，則 $\widetilde{\Delta}_S(x) = P_{i_1}(x) \not\equiv 0$（由支撐集 $S = \{i : P_i \not\equiv 0\}$ 定義），無從恆為 $0$。
   - 設 $q \ge 2$ 且 $\widetilde{\Delta}_S(x) \equiv 0 \in \Z[x]$。將 $q \times q$ 矩陣 $A(x) = (P_{i_s}^{[k]}(x))_{0 \le k \le q-1,\, 1 \le s \le q}$ 視為有理函數體 $F := \Q(x)$ 上的方陣，則 $\det_F A = \widetilde{\Delta}_S = 0_F$，故其 $q$ 個列向量 $\mathbf{v}_k := (P_{i_1}^{[k]}, \dots, P_{i_q}^{[k]}) \in \Z[x]^q \subset F^q$（$0 \le k \le q-1$）在體 $F$ 上線性相依。
   - 考慮非空集合 $E := \{r \in \{0, \dots, q-1\} : \mathbf{v}_0, \dots, \mathbf{v}_r \text{ 在 } F \text{ 上線性相依}\}$（因 $q - 1 \in E$ 故非空）。由於 $i_1 \in S \implies P_{i_1} \not\equiv 0$，首列 $\mathbf{v}_0 = (P_{i_1}, \dots, P_{i_q}) \neq \mathbf{0}_{F^q}$，故 $\{\mathbf{v}_0\}$ 在 $F$ 上線性獨立，$0 \notin E$。因此 $\mu := \min E$ 滿足 $1 \le \mu \le q - 1$。
   - 由 $\mu$ 的極小性，$\mathbf{v}_0, \dots, \mathbf{v}_{\mu-1}$ 在 $F$ 上線性獨立，而 $\mathbf{v}_0, \dots, \mathbf{v}_\mu$ 在 $F$ 上線性相依：設 $\sum_{k=0}^\mu \lambda_k \mathbf{v}_k = \mathbf{0}$（$\lambda_k \in F$ 不全為 $0$），若 $\lambda_\mu = 0$ 則與 $\mathbf{v}_0, \dots, \mathbf{v}_{\mu-1}$ 線性獨立矛盾，故 $\lambda_\mu \neq 0$，從而 $\mathbf{v}_\mu = \sum_{k=0}^{\mu-1} (-\lambda_k / \lambda_\mu) \mathbf{v}_k \in \operatorname{Span}_F(\mathbf{v}_0, \dots, \mathbf{v}_{\mu-1})$。
   - 將每個有理函數 $-\lambda_k / \lambda_\mu \in \Q(x)$ 寫成整係數多項式之比 $f_k / g_k$（$f_k \in \Z[x], g_k \in \Z[x] \setminus \{0\}$），令 $B_\mu(x) := \prod_{k=0}^{\mu-1} g_k(x) \in \Z[x] \setminus \{0\}$（因整環 $\Z[x]$ 無零因子故 $B_\mu \not\equiv 0$），並對 $0 \le k \le \mu - 1$ 令 $B_k(x) := f_k(x) \prod_{t \neq k} g_t(x) \in \Z[x]$，即得 $B_0, \dots, B_\mu \in \Z[x]$，$B_\mu \not\equiv 0$，且對每個座標 $1 \le s \le q$ 有 $\sum_{k=0}^\mu B_k(x) P_{i_s}^{[k]}(x) = 0 \in \Z[x]$。
3. **ODE 展開與領頭係數 $C_0 = B_\mu T^\mu \not\equiv 0$**：
   - 先對 $k \ge 1$ 歸納證明算子展開式
     \[
     \left(T(x)\frac{d}{dx}\right)^k y = T(x)^k y^{(k)} + \sum_{t=1}^{k-1} E_{k,t}(x) y^{(t)}, \qquad E_{k,t} \in \Z[x].
     \]
     $k = 1$ 時即 $T y'$（空和）；設對 $k$ 成立，左乘 $T\frac{d}{dx}$ 得
     \[
     T\frac{d}{dx}\!\left(T^k y^{(k)} + \sum_{t=1}^{k-1} E_{k,t} y^{(t)}\right) = T^{k+1} y^{(k+1)} + k T^k T' y^{(k)} + \sum_{t=1}^{k-1} \big(T E'_{k,t} y^{(t)} + T E_{k,t} y^{(t+1)}\big),
     \]
     由於 $T, T' \in \Z[x]$，整理係數後確具上述形式且 $E_{k+1,t} \in \Z[x]$。注意當 $k = 0$ 時 $(T\frac{d}{dx})^0 y = y = y^{(0)}$。
   - 因此對任意 $1 \le s \le q$，令 $y_s(x) := P_{i_s}(x)\omega_{i_s}(x)$，由 $(T\frac{d}{dx})^k y_s = P_{i_s}^{[k]}\omega_{i_s}$ 得
     \[
     0 = \left(\sum_{k=0}^\mu B_k(x) P_{i_s}^{[k]}(x)\right)\omega_{i_s}(x) = \sum_{k=0}^\mu B_k(x)\left(T(x)\frac{d}{dx}\right)^k y_s(x) = \sum_{j=0}^\mu C_j(x) y_s^{(\mu - j)}(x),
     \]
     其中最高階導數 $y^{(\mu)}$（$j = 0$）僅來自 $k = \mu$ 項的領頭項 $B_\mu(x) T(x)^\mu y^{(\mu)}$，故
     \[
     C_0(x) = B_\mu(x) T(x)^\mu \in \Z[x].
     \]
     由於 $B_\mu \not\equiv 0$ 且 $T(0) = r \ge 2 \implies T \not\equiv 0$，在無零因子環 $\Z[x]$ 中 $C_0 \not\equiv 0$。
4. **避開 $C_0$ 零點的小圓盤 $U$ 上解空間維數 $= \mu$（自包含上界 + Cauchy 存在唯一性定理）**：
   - 因非零多項式 $C_0 \in \Z[x]$ 至多有 $\deg C_0 < \infty$ 個複根，而非空開圓盤 $D_0 := \{x \in \C : |x| < 1/\mathcal{M}\}$ 不可數，必存在點 $x_* \in D_0$ 使 $C_0(x_*) \neq 0$，且由連續性與 $D_0$ 為開集，存在以 $x_*$ 為圓心的開圓盤 $U = D(x_*, \rho_*) \subset D_0$（$\rho_* > 0$）使得對所有 $x \in U$ 有 $C_0(x) \neq 0$。
   - 在單連通開圓盤 $U$ 上令 $a_j(x) := -C_j(x)/C_0(x)$（$1 \le j \le \mu$），皆為 $U$ 上的全純函數；方程化為正規型
     \[
     y^{(\mu)}(x) = \sum_{j=1}^\mu a_j(x) y^{(\mu - j)}(x) \qquad (x \in U).
     \]
   - **自包含維數上界 $\dim_{\C} \mathcal{S}(U) \le \mu$（證明僅需上界即可推出 $q > \mu$ 個解線性相依！）**：考慮線性初值映射 $\Phi : \mathcal{S}(U) \to \C^\mu$，$\Phi(y) := (y(x_*), y'(x_*), \dots, y^{(\mu-1)}(x_*))$。若 $y \in \ker\Phi$，對正規型方程兩邊求 $n$ 階導數（$n \ge 0$）並在 $x_*$ 用 Leibniz 法則展開：
     \[
     y^{(\mu + n)}(x_*) = \sum_{j=1}^\mu \sum_{m=0}^n \binom{n}{m} a_j^{(n-m)}(x_*)\, y^{(\mu - j + m)}(x_*),
     \]
     右端出現的所有導數階數 $\mu - j + m$ 皆滿足 $0 \le \mu - j + m \le \mu + n - 1$，故由強數學歸納法立即推得對**所有** $k \ge 0$ 有 $y^{(k)}(x_*) = 0$。因為全純函數 $y$ 在圓盤 $U = D(x_*, \rho_*)$ 上等於其在圓心 $x_*$ 的收斂冪級數 $\sum_{k=0}^\infty \frac{y^{(k)}(x_*)}{k!}(x - x_*)^k$，故 $y \equiv 0$ 於 $U$。這證明 $\Phi$ 為單射，故 $\dim_{\C} \mathcal{S}(U) \le \mu$。
   - **精確維數 $= \mu$ 之經典定理引用**：由複平面全純線性常微分方程的 **Cauchy 存在唯一性定理**（見例如 E. Hille, *Ordinary Differential Equations in the Complex Domain*, Dover, 1976, Theorem 2.2.1，或 L. Fuchs / Cauchy 大優級數法：若 $a_1, \dots, a_\mu$ 在開圓盤 $U = D(x_*, \rho_*)$ 上全純，則對任意初值向量 $\mathbf{v} = (v_0, \dots, v_{\mu-1}) \in \C^\mu$，初值問題 $y^{(\mu)} = \sum_{j=1}^\mu a_j y^{(\mu-j)}$, $y^{(k)}(x_*) = v_k$ ($0 \le k < \mu$) 在整個圓盤 $U$ 上存在唯一全純解），映射 $\Phi : \mathcal{S}(U) \xrightarrow{\sim} \C^\mu$ 為 $\C$-線性同構，故 $\dim_{\C}\mathcal{S}(U) = \mu < q$。
5. **恆等定理延拓到 $|x| < 1/\mathcal{M}$**：
   - $T(x) = r\prod_{j=1}^{\mathcal{M}}(1 - jx)$ 的零點集合為 $\{1/j : 1 \le j \le \mathcal{M}\}$。對每個 $1 \le j \le \mathcal{M}$ 有 $|1/j| = 1/j \ge 1/\mathcal{M}$，全部落在開圓盤 $D_0 = \{|x| < 1/\mathcal{M}\}$ 的邊界（$j = \mathcal{M}$）或外部（$1 \le j < \mathcal{M}$），故 $T$ 在 $D_0$ 內無零點。
   - 同理，對每個 $x \in D_0$ 與 $1 \le j \le \beta_i - 1 \le \mathcal{M} - 1 < \mathcal{M}$，$|jx| < \frac{j}{\mathcal{M}} < 1 \implies \operatorname{Re}(1 - jx) > 0$，故每個 $\omega_{i_s}$ 與 $y_s = P_{i_s}\omega_{i_s}$ 在開且連通的圓盤 $D_0$ 上單值全純。
   - 因 $y_1|_U, \dots, y_q|_U \in \mathcal{S}(U)$（$q > \mu = \dim_{\C}\mathcal{S}(U)$），存在不全為零的常數 $c_1, \dots, c_q \in \C$ 使 $F(x) := \sum_{s=1}^q c_s P_{i_s}(x)\omega_{i_s}(x)$ 在非空開子集 $U \subset D_0$ 上恆為 $0$。由於 $F$ 在連通開集 $D_0$ 上全純且零點集含非空開集 $U$（故在 $D_0$ 內有聚點 $x_* \in U$），由單複變全純函數**恆等定理（Identity Theorem）**，$F(x) = 0$ 對所有 $x \in D_0$ 成立。特別地 $0 \in D_0$，故在 $0$ 的開鄰域 $D_0$ 上套用 Lemma 4.1 得 $c_s P_{i_s} \equiv 0$（$1 \le s \le q$），結合 $i_s \in S \implies P_{i_s} \not\equiv 0$ 得 $c_1 = \dots = c_q = 0$，矛盾！

> **附註（供 §6 形式化使用之純代數 Wronskian 替代證明）**：若在形式 Laurent 級數微分體 $(K((x)), D)$（$K = \Q$, $\ker D = \Q$）上工作，對矩陣 $(P_{i_s}^{[k]}\omega_{i_s}) = ((T D)^k y_s)$ 作初等列運算消去低階導數 $E_{k,t} y_s^{(t)}$，即得精確代數恆等式
> \[
> \widetilde{\Delta}_S(x) \prod_{s=1}^q \omega_{i_s}(x) = \det\!\big((T D)^k y_s\big)_{0 \le k < q,\, 1 \le s \le q} = T(x)^{\binom{q}{2}}\, W(y_1, \dots, y_q),
> \]
> 其中 $W(y_1, \dots, y_q) = \det(D^k y_s)$ 為形式 Wronskian。因 $\omega_{i_s}(0) = 1$ 且 $T(0) = r \neq 0$，它們在 $\Q((x))$ 中皆非零，故 $\widetilde{\Delta}_S = 0 \iff W(y_1, \dots, y_q) = 0 \in \Q((x))$。而在任意特徵 $0$ 微分體 $(F, D)$ 上，經典的 10 行 Wronskian 歸納引理（利用 $W(u z_1, \dots, u z_q) = u^q W(z_1, \dots, z_q)$ 取 $u = y_1^{-1}$ 將階數從 $q$ 降為 $q-1$ 並套用 $D(z_1) = 0 \implies z_1 \in \ker D$）直接給出 $W(y_1, \dots, y_q) = 0 \implies \exists c_1, \dots, c_q \in \Q$ 不全為 $0$ 使 $\sum_{s=1}^q c_s P_{i_s}\omega_{i_s} = 0 \in \Q[[x]]$，再接 §1.5 的微分代數版 Lemma 4.1 即得矛盾——**完全不需要 Cauchy 定理或複變恆等定理**！

### 2.2 $P_i^{[k]}$ 歸納性質與 Lemma 4.3 `lem:rank-square` 逐項重做（🔧 已補齊歸納細節）

1. **$P_i^{[k]}, R^{[k]}$ 的四項性質（原稿 L537 僅寫 `By induction (cf. BPZ Lemma 5.2)`，且查核 BPZ 原文 L633–641 發現 BPZ Lemma 5.2 自身也未寫證明！現已在 `paper_draft.tex` 補齊完整歸納證明）**：
   - $k = 0$：$P_i^{[0]} = P_i \in \Z[x]$，$\deg P_i \le D = D + 0\cdot\mathcal{M}$，$P_i \equiv 0 \implies P_i^{[0]} \equiv 0$，$R^{[0]} = R = \sum_{i=0}^m P_i\omega_i$。
   - $k \to k+1$：$P_i^{[k+1]} = T\big(\frac{d}{dx} + A_i\big) P_i^{[k]} = T\cdot (P_i^{[k]})' + (T A_i) P_i^{[k]}$。
     - (i) 由歸納假設 $P_i^{[k]} \in \Z[x]$，且 $T \in \Z[x]$, $T A_i \in \Z[x]$，故 $P_i^{[k+1]} \in \Z[x]$；
     - (ii) 若 $P_i^{[k]} \equiv 0$ 則 $P_i^{[k+1]} \equiv 0$；若 $\deg P_i^{[k]} \ge 1$，則 $\deg(T(P_i^{[k]})') = \mathcal{M} + \deg P_i^{[k]} - 1 < D + (k+1)\mathcal{M}$，（若 $\deg P_i^{[k]} = 0$ 則 $(P_i^{[k]})' = 0$），同時 $\deg((TA_i)P_i^{[k]}) \le (\mathcal{M}-1) + D + k\mathcal{M} < D + (k+1)\mathcal{M}$，故 $\deg P_i^{[k+1]} \le D + (k+1)\mathcal{M}$；
     - (iii) 若 $P_i \equiv 0$ 則歸納有 $P_i^{[k]} \equiv 0 \implies P_i^{[k+1]} \equiv 0$；
     - (iv) 在 $D_0 = \{|x| < 1/\mathcal{M}\}$ 上，$(P_i^{[k]}\omega_i)' = (P_i^{[k]})'\omega_i + P_i^{[k]}(A_i\omega_i) = \big((P_i^{[k]})' + A_i P_i^{[k]}\big)\omega_i$，乘以 $T$ 得 $(T\frac{d}{dx})(P_i^{[k]}\omega_i) = P_i^{[k+1]}\omega_i$；對 $0 \le i \le m$ 求和即得 $R^{[k+1]} = (T\frac{d}{dx}) R^{[k]} = \sum_{i=0}^m P_i^{[k+1]}\omega_i$。

2. **Lemma 4.3 對 $J \ge 0$ 的完整歸納展開**：
   - 固定 $t \in \{1, \dots, q\}$。記 $q \times q$ 矩陣 $A(x) = (P_{i_s}^{[k]}(x))_{0 \le k \le q-1,\, 1 \le s \le q}$（列指標 $0 \le \ell \le q-1$ 為 0-indexed，行指標 $1 \le s \le q$ 為 1-indexed），令其 $(\ell, t)$-餘因子為
     \[
     \widetilde{\Delta}_{t,\ell}(x) := (-1)^{(\ell + 1) + t} \det\!\big(P_{i_s}^{[k]}(x)\big)_{\substack{0 \le k \le q-1,\, k \neq \ell \\ 1 \le s \le q,\, s \neq t}} \in \Z[x].
     \]
     由行列式按行展開（Cramer 法則），對所有 $1 \le t, s \le q$ 有
     \[
     \sum_{\ell=0}^{q-1} \widetilde{\Delta}_{t,\ell}(x) P_{i_s}^{[\ell]}(x) = \delta_{t,s} \widetilde{\Delta}_S(x).
     \]
     兩邊乘以 $\omega_{i_s}(x)$ 並對 $1 \le s \le q$ 求和，因 $\sum_{s=1}^q P_{i_s}^{[\ell]}\omega_{i_s} = R^{[\ell]}$，得 $J = 0$ 基底恆等式：
     \[
     \widetilde{\Delta}_S(x)\omega_{i_t}(x) = \sum_{\ell=0}^{q-1} M_{0,t,\ell}(x) R^{[\ell]}(x), \qquad M_{0,t,\ell} := \widetilde{\Delta}_{t,\ell} \in \Z[x]
     \]
     （左端 $\sum_{j=0}^{-1}$ 為空和 $= 0$）。
   - **歸納步 $J \to J+1$**：假設對 $J \ge 0$ 已存在 $Q_{J,t,j} \in \Z[x]$（$0 \le j \le J-1$）與 $M_{J,t,\ell} \in \Z[x]$（$0 \le \ell \le J+q-1$）使得在 $D_0 = \{|x| < 1/\mathcal{M}\}$ 上
     \[
     T(x)^J \widetilde{\Delta}_S^{(J)}(x) \omega_{i_t}(x) + \sum_{j=0}^{J-1} \widetilde{\Delta}_S^{(j)}(x) Q_{J,t,j}(x) \omega_{i_t}(x) = \sum_{\ell=0}^{J+q-1} M_{J,t,\ell}(x) R^{[\ell]}(x).
     \]
     對兩邊作用微分算子 $\mathcal{D} := T(x)\frac{d}{dx}$（注意 $\mathcal{D}(R^{[\ell]}) = R^{[\ell+1]}$ 且 $\mathcal{D}(\omega_{i_t}) = (T A_{i_t})\omega_{i_t}$）：
     - **右端展開與邊界約定**：令 $M_{J,t,-1} := 0$ 且 $M_{J,t,J+q} := 0$，則
       \begin{align*}
       \mathcal{D}\!\left(\sum_{\ell=0}^{J+q-1} M_{J,t,\ell} R^{[\ell]}\right)
       &= \sum_{\ell=0}^{J+q-1} (T M'_{J,t,\ell}) R^{[\ell]} + \sum_{\ell=0}^{J+q-1} M_{J,t,\ell} R^{[\ell+1]} \\
       &= \sum_{\ell=0}^{J+q} (T M'_{J,t,\ell}) R^{[\ell]} + \sum_{\ell=0}^{J+q} M_{J,t,\ell-1} R^{[\ell]}
       = \sum_{\ell=0}^{J+q} M_{J+1,t,\ell}(x) R^{[\ell]}(x),
       \end{align*}
       其中遞推式為（對所有 $0 \le \ell \le J+q$）：
       \[
       M_{J+1,t,\ell} := T M'_{J,t,\ell} + M_{J,t,\ell-1} \in \Z[x]
       \]
       （特別地 $\ell = 0$ 時 $M_{J+1,t,0} = T M'_{J,t,0}$；$\ell = J+q$ 時因 $M_{J,t,J+q} = 0 \implies M'_{J,t,J+q} = 0$，故 $M_{J+1,t,J+q} = M_{J,t,J+q-1}$）。
     - **左端首項 $\mathcal{D}(T^J \widetilde{\Delta}_S^{(J)} \omega_{i_t})$ 展開**（無論 $J = 0$ 或 $J \ge 1$ 皆成立，因 $J = 0$ 時 $(T^0)' = 0 = 0 \cdot T^{-1} T'$）：
       \begin{align*}
       \mathcal{D}\!\left(T^J \widetilde{\Delta}_S^{(J)} \omega_{i_t}\right)
       &= T \Big( J T^{J-1} T' \widetilde{\Delta}_S^{(J)} \omega_{i_t} + T^J \widetilde{\Delta}_S^{(J+1)} \omega_{i_t} + T^J \widetilde{\Delta}_S^{(J)} A_{i_t}\omega_{i_t} \Big) \\
       &= T^{J+1} \widetilde{\Delta}_S^{(J+1)} \omega_{i_t} + \widetilde{\Delta}_S^{(J)} \Big(J T^J T' + T^J (T A_{i_t})\Big)\omega_{i_t}.
       \end{align*}
     - **左端求和項 $\sum_{j=0}^{J-1} \mathcal{D}(\widetilde{\Delta}_S^{(j)} Q_{J,t,j} \omega_{i_t})$ 展開與邊界約定**：對每個 $0 \le j \le J-1$，
       \[
       \mathcal{D}\!\left(\widetilde{\Delta}_S^{(j)} Q_{J,t,j} \omega_{i_t}\right)
       = \widetilde{\Delta}_S^{(j+1)} (T Q_{J,t,j})\omega_{i_t} + \widetilde{\Delta}_S^{(j)}\Big(T Q'_{J,t,j} + (T A_{i_t}) Q_{J,t,j}\Big)\omega_{i_t}.
       \]
       約定 $Q_{J,t,-1} := 0$（當 $J = 0$ 時這使 $Q_{0,t,-1} = 0$），將第一項指標平移 $j' = j + 1 \in \{1, \dots, J\}$，按 $\widetilde{\Delta}_S^{(j)}$（$0 \le j \le J$）合併同類項即得顯式遞推：
       \begin{align*}
       Q_{J+1,t,j} &:= T Q_{J,t,j-1} + T Q'_{J,t,j} + (T A_{i_t}) Q_{J,t,j} \in \Z[x] \qquad (0 \le j \le J-1), \\
       Q_{J+1,t,J} &:= T Q_{J,t,J-1} + J T^J T' + T^J (T A_{i_t}) \in \Z[x].
       \end{align*}
       由於 $T, T', T A_{i_t} \in \Z[x]$，所有 $Q_{J+1,t,j}$ 與 $M_{J+1,t,\ell}$ 皆嚴格落在 $\Z[x]$ 中，完成對 $J$ 的歸納。

3. **代入 $R^{[\ell]}$ 後比較係數（確認對 $s = t$ 與 $s \neq t$ 均成立）**：
   將 $R^{[\ell]}(x) = \sum_{s=1}^q P_{i_s}^{[\ell]}(x)\omega_{i_s}(x)$ 代入右端並交換有限和號：
   \[
   \left(T(x)^J \widetilde{\Delta}_S^{(J)}(x) + \sum_{j=0}^{J-1} \widetilde{\Delta}_S^{(j)}(x) Q_{J,t,j}(x)\right)\omega_{i_t}(x)
   = \sum_{s=1}^q \left(\sum_{\ell=0}^{J+q-1} M_{J,t,\ell}(x) P_{i_s}^{[\ell]}(x)\right) \omega_{i_s}(x).
   \]
   注意左端**只含單一函數 $\omega_{i_t}(x)$**（即對 $s \neq t$，左端中 $\omega_{i_s}(x)$ 的係數為 $0 = \delta_{t,s}(\cdots)$）！移項後利用 §1.4 的 Lemma 4.1 比較每個 $\omega_{i_s}$（$1 \le s \le q$）的多項式係數，對**所有** $1 \le s \le q$ 同時給出 $\Z[x]$ 恆等式：
   - 當 $s = t$ 時：$T(x)^J \widetilde{\Delta}_S^{(J)}(x) + \sum_{j=0}^{J-1} \widetilde{\Delta}_S^{(j)}(x) Q_{J,t,j}(x) = \sum_{\ell=0}^{J+q-1} M_{J,t,\ell}(x) P_{i_t}^{[\ell]}(x)$；
   - 當 $s \neq t$ 時：$0 = \sum_{\ell=0}^{J+q-1} M_{J,t,\ell}(x) P_{i_s}^{[\ell]}(x)$。
   
   統一寫成 $\delta_{t,s}\big(T^J \widetilde{\Delta}_S^{(J)} + \sum_{j=0}^{J-1} \widetilde{\Delta}_S^{(j)} Q_{J,t,j}\big) = \sum_{\ell=0}^{J+q-1} M_{J,t,\ell} P_{i_s}^{[\ell]}$，兩邊乘以獨立變元 $y_s$ 並對 $s = 1, \dots, q$ 求和，因 $\sum_{s=1}^q \delta_{t,s} y_s = y_t$，即得 $\Z[x][y_1,\dots,y_q]$ 中的多項式恆等式：
   \[
   \left(T(x)^J \widetilde{\Delta}_S^{(J)}(x) + \sum_{j=0}^{J-1} \widetilde{\Delta}_S^{(j)}(x) Q_{J,t,j}(x)\right) y_t = \sum_{\ell=0}^{J+q-1} M_{J,t,\ell}(x) \sum_{s=1}^q P_{i_s}^{[\ell]}(x) y_s.
   \]

4. **在 $x = \alpha$ 取 $J = a$ 求值**：
   - 由 Lemma 4.2，$\widetilde{\Delta}_S \not\equiv 0$，故在 $\alpha \in \C \setminus \{0\}$ 處的零點重數 $a := \ord_{x=\alpha} \widetilde{\Delta}_S(x) \in \Z_{\ge 0}$ 有限良定。
   - 由重數定義，寫 $\widetilde{\Delta}_S(x) = (x - \alpha)^a H(x)$（$H \in \C[x], H(\alpha) \neq 0$），則對所有 $0 \le j \le a - 1$ 有 $\widetilde{\Delta}_S^{(j)}(\alpha) = 0$，而 $\widetilde{\Delta}_S^{(a)}(\alpha) = a!\, H(\alpha) \neq 0$。
   - 又由假設 $T(\alpha) \neq 0$，故 $T(\alpha)^a \neq 0$（含 $a = 0$ 時 $T(\alpha)^0 = 1 \neq 0$），從而
     \[
     \lambda_a := T(\alpha)^a \widetilde{\Delta}_S^{(a)}(\alpha) \neq 0.
     \]
   - 在多項式恆等式中代入 $x = \alpha, J = a$（注意這是對多項式恆等式求值，**即使 $|\alpha| \ge 1/\mathcal{M}$ 亦完全合法**，不過在本文應用中 $\alpha = 1/n_0 \le 1/N < 1/\mathcal{M}$ 本身也在 $D_0$ 內），所有 $0 \le j < a$ 項歸零，兩邊除以 $\lambda_a \neq 0$ 得
     \[
     y_t = \sum_{\ell=0}^{a+q-1} \frac{M_{a,t,\ell}(\alpha)}{\lambda_a} \left(\sum_{s=1}^q P_{i_s}^{[\ell]}(\alpha) y_s\right) \qquad (1 \le t \le q).
     \]
     這表明矩陣 $B := (P_{i_s}^{[\ell]}(\alpha))_{0 \le \ell \le a+q-1,\, 1 \le s \le q}$ 具有左逆 $L := \big(\lambda_a^{-1} M_{a,t,\ell}(\alpha)\big)_{1 \le t \le q,\, 0 \le \ell \le a+q-1}$（$L B = I_q$），故 $\operatorname{rank}(B) = q$。

### 2.3 新設定（$q \times q$ 支撐集限制）vs BPZ 2023（$(m+1)\times(m+1)$ 完整系統）逐條對照（✅ 已完整驗證）

先定位 BPZ 2023（`refs/pow_sav_poly_fac_BPZ.tex`）的確切對應引理編號：
- **BPZ Lemma 5.2**（L633–641）$\leftrightarrow$ 本文 §4 $P_i^{[k]}, R^{[k]}$ 性質 (i)–(iv)
- **BPZ Lemma 5.3**（L644–679）$\leftrightarrow$ 本文 **Lemma 4.1** `lem:lin-indep`
- **BPZ Lemma 5.4**（L684–711）$\leftrightarrow$ 本文 **Lemma 4.2** `lem:det-nonzero`
- **BPZ Lemma 5.5**（L717–762）$\leftrightarrow$ 本文 **Lemma 4.3** `lem:rank-square`
- **BPZ Proposition 3.2**（L186–254）$\leftrightarrow$ 本文 **Proposition 2.2** `prop:repulsion`

下表逐條列出 BPZ 證明中所有依賴「$m=2$」、「全部 $P_i \not\equiv 0$」或「$0 \in S$」的步驟，並核實本文如何將這些依賴徹底替換：

| 步驟位置 | BPZ 2023 原文的依賴與寫法 | 為何在 $\varepsilon_0 \ge 1$ 或 $m=4$ 下失效 | 本文 $q \times q$ 版本的替換機制與驗證 |
| :--- | :--- | :--- | :--- |
| **1. $\C(x)$-線性獨立** | **BPZ Lemma 5.3 (L644–679)**：設 $U_0 + U_1\omega_1 + U_2\omega_2 = 0$，**假設其中恰兩個或三個非零**，移項後兩邊取 $r$ 次方得 $(U_0 + U_1\omega_1)^r = (-U_2)^r \omega_2^r \in \C(x)$，對 $m=2$ 展開二項式並取對數導數比較極點。 | 取 $r$ 次方對 $m \ge 3$（如 $m=4$ 有 5 個根式之和）展開後仍含大量交叉根式，無法消成有理函數！ | **Lemma 4.1**：改在最大活躍指標 $k$ 的最小分支點 $x_0 = \frac{1}{\beta_k - 1}$ 處作局部單值化（或 §1.5 微分代數消去法），對**任意 $m \ge 1$** 一次成立。 |
| **2. ODE 矛盾推導 $\Delta \not\equiv 0$** | **BPZ Lemma 5.4 (L684–711)**：在引理假設中**硬性要求 `Assume that none of the $P_i$ is identically zero`**（L685–686）；最後由 $\sum_{i=0}^2 c_i P_i \omega_i = 0$ 得 $c_i P_i \equiv 0$，**必須靠每個 $P_i \not\equiv 0$** 才能推出 $c_0 = c_1 = c_2 = 0$（L709–710）。 | 一旦某個 $P_{i_0} \equiv 0$，$(m+1)\times(m+1)$ 矩陣第 $i_0$ 行全為 $0$（因 $P_{i_0}^{[k]} \equiv 0$），完整行列式 $\Delta(x) \equiv 0$ 恆成立（取 $c_{i_0} = 1$ 即為平凡零解）！ | **Lemma 4.2**：先抽取非空活躍支撐集 $S = \{i : P_i \not\equiv 0\} = \{i_1 < \dots < i_q\}$（Lemma 3.2(1) 保證 $\exists i \ge 1, P_i \not\equiv 0 \implies q \ge 1$）。因 $i \notin S \implies P_i^{[k]} \equiv 0$，餘項自動收縮為 $R^{[k]} = \sum_{s=1}^q P_{i_s}^{[k]}\omega_{i_s}$。在 $S$ 上每個 $P_{i_s} \not\equiv 0$ **按定義恆真**，故 $q \times q$ 子行列式 $\widetilde{\Delta}_S \not\equiv 0$ 無條件成立！ |
| **3. 迫使 $P_i \not\equiv 0$ 的消失階門檻** | **BPZ Lemma 5.5 (L718–738)**：為了滿足 Lemma 5.4 的前提 $P_0 P_1 P_2 \not\equiv 0$，必須在 L720 要求 **`$D > \frac{\mathcal{M}+2}{1 - \epsilon_0}$`（即強制 $\epsilon_0 < 1$，$\mathcal{O} > 2D$）**，再用反證法對大小為 2 的子系統證明若某 $P_i \equiv 0$ 則 $R(x)$ 在 $0$ 的消失階 $> 2D + \mathcal{M}$ 超過 $2\times 2$ 行列式次數！ | 這道 $\varepsilon_0 < 1$ 枷鎖正是鎖死 BPZ 的致命瓶頸：在 $m = 4, \varepsilon_0 = 2$ 時 $\mathcal{O} = 3D < 4D$，Siegel 盒**完全無法排除**部分 $P_i \equiv 0$（例如可能只有 3 或 4 個 $P_i$ 非零，甚至可能 $P_0 \equiv 0$）！ | **Lemma 4.3**：完全刪除「先證 $P_0 \cdots P_m \not\equiv 0$」這一段（BPZ L724–738），直接在 $q \times q$ 活躍支撐矩陣上套用 Cramer 法則與 $J$-歸納，無需任何 $\varepsilon_0 < 1$ 條件，解鎖全部 $\varepsilon_0 \in (0, m)$！ |
| **4. 選定非零線性型的整數向量** | **BPZ Prop 3.2 (L199–205)**：令整數向量為 $(x, n^{\beta_1/r} x_1, n^{\beta_2/r} x_2)$，用 **`Since $x \neq 0$ and the matrix has nonzero determinant`**（依賴第 $0$ 座標 $x \neq 0$，暗含第 $0$ 行在系統內）選取 $\sum_{i=0}^2 p_{i,j}(\cdots) \neq 0$。 | 在支撐集限制下，有可能 $P_0 \equiv 0$（即 **$0 \notin S$**），此時第 $0$ 座標 $p_0 = x$ 根本不在限制後的 $q$ 維系統中！若其餘座標可能為 $0$，限制向量 $\mathbf{p}_S$ 就會變成零向量！ | **Prop 2.2 證明（L356–361）**：關鍵算術觀察——對每一個可容許解 $n_0 - \beta_i$，對應的 $x_i \in \N$（正整數 $\ge 1$）且 $n_0 \ge N \ge 1$，故**每一個座標** $p_0 = x \ge 1$ 與 $p_i = n_0^{\beta_i/r} x_i \ge 1$（$1 \le i \le m$）**嚴格為正**！因此只要 $q = |S| \ge 1$，限制向量 $\mathbf{p}_S = (p_{i_1}, \dots, p_{i_q}) \in \N^q$ **恆為非零整數向量（無論 $0 \in S$ 與否）**；而恆等式 $\sum_{s=1}^q p_{s,j} p_{i_s} = -x\sum_{s=1}^q p_{s,j}(\omega_{i_s}(1/n_0) - p_{i_s}/x) + x\sum_{s=1}^q p_{s,j}\omega_{i_s}(1/n_0)$ 對任意子集 $S$ 恆成立（$0 \in S$ 時首和少一項，$\le q-1 \le m$ 項；$0 \notin S$ 時 $q \le m$，首和至多 $q \le m$ 項，三角不等式係數 $m$ 在兩種情形下均嚴格成立）！ |

---

## §3. Lemma 5.1 `lem:rank-angle`（Nagata 整性與交替 Padé 多項式，原 L597–633／新 L620–672）—— 最優先

原稿 L601 寫 `we immediately obtain:`、L617 寫 `Items (1)--(3) follow verbatim from~\cite[Lemmas~6.1--6.4]{BPZ2023}`、L625 寫 `(as in~\cite[Lemma~6.4]{BPZ2023})`，且引理陳述未顯式寫出證明第 (4) 項用到的前提 $4\mathcal{M} \le N/2$。本節給出 **100% 自包含的完整證明**（已寫入 `paper_draft.tex`，並由 `verify_nagata.py` 對 $r \in \{2,3,4,6\}, k \le 10$ 完成 1,760 組精確驗證）。

### 3.1 Nagata 整性：$r^k P_i^{\langle k \rangle}(x) \in \Z[x]$ 的完整自包含證明（🔧 已修補）

回憶定義：對 $k \ge 0$ 與 $0 \le i \le m$，令 $\mathcal{L}_i := \frac{d}{dx} + A_i(x)$，其中 $A_0(x) = 0$，$A_i(x) = \sum_{j=1}^{\beta_i - 1} \frac{j/r}{1 - jx}$（$1 \le i \le m$），$T(x) = r\prod_{j=1}^{\mathcal{M}}(1 - jx) \in \Z[x]$，且
\[
P_i^{\langle k \rangle}(x) := \frac{T(x)^k}{k!} \mathcal{L}_i^k P_i(x), \qquad R^{\langle k \rangle}(x) := \frac{T(x)^k}{k!} R^{(k)}(x).
\]

**第一步：算子共軛與 Leibniz 分解**  
在開圓盤 $D_0 = \{|x| < 1/\mathcal{M}\}$ 上，$\omega_i(x)$ 全純且處處非零，$\omega_i' = A_i\omega_i$。對任意光滑函數 $f$，$(f\omega_i)' = f'\omega_i + f A_i\omega_i = (\mathcal{L}_i f)\omega_i$。對 $k \ge 0$ 歸納即得
\[
(P_i \omega_i)^{(k)} = (\mathcal{L}_i^k P_i)\,\omega_i, \qquad \text{即} \qquad \frac{1}{k!}\mathcal{L}_i^k P_i = \frac{1}{\omega_i}\cdot \frac{(P_i\omega_i)^{(k)}}{k!}.
\]
（由此亦立見：若 $P_i \equiv 0$ 則 $P_i^{\langle k \rangle} \equiv 0$；將 $R = \sum_{i=0}^m P_i\omega_i$ 求 $k$ 階導數並乘以 $T^k / k!$ 即得 $R^{\langle k \rangle} = \sum_{i=0}^m P_i^{\langle k \rangle}\omega_i = \sum_{s=1}^q P_{i_s}^{\langle k \rangle}\omega_{i_s}$，證畢 Lemma 5.1(2)。）

對 $(P_i\omega_i)^{(k)}$ 應用二項 Leibniz 公式並乘以 $T(x)^k / (k!\,\omega_i(x))$：
\[
P_i^{\langle k \rangle}(x) = \sum_{\ell=0}^k \left(\frac{T(x)^{k-\ell}}{(k-\ell)!} P_i^{(k-\ell)}(x)\right) G_{i,\ell}(x), \qquad G_{i,\ell}(x) := \frac{T(x)^\ell}{\ell!}\frac{\omega_i^{(\ell)}(x)}{\omega_i(x)}.
\]
對第一因子，因 $P_i(x) = \sum_{v=0}^D p_{i,v} x^v \in \Z[x]$，有
\[
\frac{P_i^{(k-\ell)}(x)}{(k-\ell)!} = \sum_{v=k-\ell}^D p_{i,v} \binom{v}{k-\ell} x^{v - (k-\ell)} \in \Z[x]
\]
（因 $\binom{v}{k-\ell} \in \Z$），且 $T(x)^{k-\ell} \in \Z[x]$，故對所有 $0 \le \ell \le k$ 恆有
\[
\frac{T(x)^{k-\ell}}{(k-\ell)!} P_i^{(k-\ell)}(x) \in \Z[x],
\]
其次數在 $k - \ell \le D$ 時 $\le D - (k-\ell) + (k-\ell)\mathcal{M}$（在 $k - \ell > D$ 時該多項式恆為 $0$）。因此，要證 $\deg P_i^{\langle k \rangle} \le D + k\mathcal{M}$ 與 $r^k P_i^{\langle k \rangle} \in \Z[x]$，只需對每個 $0 \le \ell \le k$ 證明 $G_{i,\ell}(x) \in \Q[x]$、$\deg G_{i,\ell} \le \ell\mathcal{M}$ 且 $r^k G_{i,\ell}(x) \in \Z[x]$（事實上我們證明更強的 $\big(\prod_{p\mid r} p^{v_p(\ell!)}\big) G_{i,\ell}(x) \in \Z[x]$，從而 $r^\ell G_{i,\ell}(x) \in \Z[x]$！）。

**第二步：$G_{i,\ell}(x)$ 的多項式 Leibniz 展開與 $T(x)$ 各因子的精確抵消分工**  
- 當 $i = 0$（$\omega_0 \equiv 1$）時：$G_{0,0}(x) = 1 \in \Z[x]$，且對 $\ell \ge 1$ 有 $G_{0,\ell}(x) = 0 \in \Z[x]$，結論平凡成立。
- 當 $1 \le i \le m$ 時（注意 $\beta_i \ge r \ge 2 \implies \beta_i - 1 \ge 1$，且 $\beta_i \le \mathcal{M} \implies \beta_i - 1 < \mathcal{M}$）：將多項因子廣義 Leibniz 公式作用於乘積 $\omega_i(x) = \prod_{j=1}^{\beta_i - 1} f_j(x)$（其中 $f_j(x) := (1 - jx)^{-1/r}$）：
  \[
  \frac{\omega_i^{(\ell)}(x)}{\ell!} = \sum_{\substack{n_1 + \dots + n_{\beta_i - 1} = \ell \\ n_j \ge 0}} \prod_{j=1}^{\beta_i - 1} \frac{f_j^{(n_j)}(x)}{n_j!}.
  \]
  逐因子求 $n_j$ 階導數：
  \[
  \frac{f_j^{(n_j)}(x)}{n_j!} = \frac{1}{n_j!} \prod_{t=0}^{n_j - 1}\!\left(-\frac{1}{r} - t\right)(-j)^{n_j} (1 - jx)^{-1/r - n_j} = (-1)^{n_j} \binom{-1/r}{n_j} j^{n_j} (1 - jx)^{-n_j} f_j(x).
  \]
  代回並除以 $\omega_i(x) = \prod_{j=1}^{\beta_i - 1} f_j(x)$，分數冪因子 $f_j(x)$ 全部約去，得有理函數表達式：
  \[
  \frac{1}{\ell!}\frac{\omega_i^{(\ell)}(x)}{\omega_i(x)} = \sum_{n_1 + \dots + n_{\beta_i - 1} = \ell} \prod_{j=1}^{\beta_i - 1} (-1)^{n_j} \binom{-1/r}{n_j} j^{n_j} (1 - jx)^{-n_j}.
  \]
  現在乘上 $T(x)^\ell = r^\ell \prod_{j=1}^{\mathcal{M}} (1 - jx)^\ell$，並利用 $\sum_{j=1}^{\beta_i - 1} n_j = \ell$ 將純量 $r^\ell$ 拆成 $\prod_{j=1}^{\beta_i - 1} r^{n_j}$，同時將線性因子乘積 $1 \le j \le \mathcal{M}$ 拆為兩段 $1 \le j \le \beta_i - 1$ 與 $\beta_i \le j \le \mathcal{M}$：
  \[
  G_{i,\ell}(x) = \sum_{n_1 + \dots + n_{\beta_i - 1} = \ell} \left(\prod_{j=1}^{\beta_i - 1} (-1)^{n_j} r^{n_j} \binom{-1/r}{n_j} j^{n_j} (1 - jx)^{\ell - n_j}\right) \prod_{j = \beta_i}^{\mathcal{M}} (1 - jx)^\ell.
  \]

這裡清楚展現了 $T(x)^k$ 與外部因子 $r^k$ 的**三重精確抵消機制**：
1. **線性極點抵消**：在 $T(x)^\ell$ 中，$1 \le j \le \beta_i - 1$ 這一段的 $(1 - jx)^\ell$ 乘上極點 $(1 - jx)^{-n_j}$，因為 $0 \le n_j \le \sum_t n_t = \ell$，指數 $\ell - n_j \ge 0$ 恆為非負整數！這將有理函數 $\omega_i^{(\ell)}/\omega_i$ 的所有極點全部清除，使每一項變成多項式，且其次數恰為
   \[
   \sum_{j=1}^{\beta_i - 1} (\ell - n_j) + \sum_{j = \beta_i}^{\mathcal{M}} \ell = (\beta_i - 1)\ell - \ell + (\mathcal{M} - \beta_i + 1)\ell = \ell\mathcal{M} - \ell \le \ell\mathcal{M}.
   \]
   因此 $\deg P_i^{\langle k \rangle} \le \max_{0 \le \ell \le k,\, k-\ell \le D} \big(D - (k-\ell) + (k-\ell)\mathcal{M} + \ell\mathcal{M}\big) \le D + k\mathcal{M}$。
2. **二項式主分母 $r^\ell$ 抵消**：由 §4.1（Lemma 3.1 證明）將證明的精確公式，$\binom{-1/r}{n_j} = \frac{(-1)^{n_j}\prod_{t=0}^{n_j - 1}(tr + 1)}{r^{n_j} n_j!}$ 的既約分母**恰好等於** $r^{n_j} \prod_{p \mid r} p^{v_p(n_j!)}$。$T(x)^\ell$ 自帶的前導常數 $r^\ell = \prod_{j=1}^{\beta_i - 1} r^{n_j}$ **一比一精確抵消**了每個因子分母中的主冪次 $r^{n_j}$，使得乘積
   \[
   \prod_{j=1}^{\beta_i - 1} (-1)^{n_j} r^{n_j} \binom{-1/r}{n_j}
   \]
   的既約分母整除 $\prod_{p \mid r} p^{\sum_{j=1}^{\beta_i - 1} v_p(n_j!)}$！
3. **外部因子 $r^k$ 抵消階乘質因子 $\prod_{p \mid r} p^{v_p(k!)}$**：當 $n_1 + \dots + n_{\beta_i - 1} = \ell$ 時，多項式係數 $\frac{\ell!}{n_1! \cdots n_{\beta_i - 1}!} \in \Z$ 為整數，故對每個質數 $p \mid r$，取 $p$-進賦值得
   \[
   \sum_{j=1}^{\beta_i - 1} v_p(n_j!) \le v_p(\ell!) \le v_p(k!) \qquad (\forall 0 \le \ell \le k).
   \]
   再由 Legendre 公式 $v_p(k!) = \sum_{s \ge 1} \lfloor k/p^s \rfloor = \frac{k - s_p(k)}{p - 1}$（其中 $s_p(k)$ 為 $k$ 的 $p$ 進位數位和）：當 $k = 0$ 時 $v_p(0!) = 0 = 0 \cdot v_p(r)$；當 $k \ge 1$ 時 $s_p(k) \ge 1$ 且 $p - 1 \ge 1$，故 $v_p(k!) \le k - 1 < k \le k v_p(r)$（對所有 $p \mid r$ 皆有 $v_p(r) \ge 1$）。因此
   \[
   \prod_{p \mid r} p^{\sum_{j=1}^{\beta_i - 1} v_p(n_j!)} \;\Big|\; \prod_{p \mid r} p^{v_p(\ell!)} \;\Big|\; \prod_{p \mid r} p^{v_p(k!)} \;\Big|\; r^{\max(0, k-1)} \;\Big|\; r^k.
   \]
   這證明對所有 $0 \le \ell \le k$ 有 $r^k G_{i,\ell}(x) \in \Z[x]$，從而 $r^k P_i^{\langle k \rangle}(x) \in \Z[x]$！

**為何 $T(x)$ 的乘積範圍必須取統一的 $1 \le j \le \mathcal{M}$，而不是 $1 \le j \le \beta_i - 1$？**  
若僅看單一指標 $i$ 的整性，乘 $\tilde{T}_i(x) = r\prod_{j=1}^{\beta_i - 1}(1 - jx)$ 雖已足夠清除 $A_i(x)$ 的極點，但整個 Padé 系統是對所有通道 $i \in \{0, \dots, m\}$ **同時耦合**的線性組合 $R(x) = \sum_{i=0}^m P_i(x)\omega_i(x)$：
1. **保持餘項關係 $R^{[k]} = \sum_i P_i^{[k]}\omega_i$ 與 $R^{\langle k \rangle} = \sum_i P_i^{\langle k \rangle}\omega_i$**：對 $R(x)$ 左乘同一個微分算子 $(T(x)\frac{d}{dx})^k$ 或 $\frac{T(x)^k}{k!}\frac{d^k}{dx^k}$ 時，為了讓算子能直接穿過求和號 $\sum_{i=0}^m$ 對每個 $P_i\omega_i$ 同步作用，乘子 $T(x)$ **絕對不能依賴通道指標 $i$**！故 $T(x)$ 必須同時清除所有 $1 \le i \le m$ 的 $A_i(x)$ 極點，至少要包含 $\prod_{j=1}^{\beta_m - 1}(1 - jx)$。
2. **遷移矩陣 $M(\alpha)$ 獨立於通道指標 $i$（§3.3）**：矩陣分解 $(P_{i_s}^{[k]}(\alpha)) = M(\alpha)(P_{i_s}^{\langle \ell \rangle}(\alpha))$ 之所以能寫成**左乘同一個可逆方陣 $M(\alpha)$** 從而保持矩陣秩 $q$，關鍵在於 $c_{k,\ell}(x)$ 只依賴 $T(x)$ 而與列指標 $s$（即通道 $i_s$）無關！若每個通道用不同的 $\tilde{T}_i$，$c_{k,\ell}$ 就會變成依賴行指標 $s$ 的 $c_{k,\ell}^{(i_s)}(\alpha)$，無法提成左矩陣乘積！
3. **統一上界 $\mathcal{M}$ 而非 $\beta_m - 1$**：取 $1 \le j \le \mathcal{M}$ 使 $T(x)$ 與次數界 $D + k\mathcal{M}$、公分母 $Z = r^{a+m} n_0^{D+(a+m)\mathcal{M}}$ 的定義完全不依賴具體的位移組 $(\beta_1, \dots, \beta_m)$（僅需 $\beta_m \le \mathcal{M}$），且對所有 $1 \le j \le \mathcal{M}$ 在 $x = 1/n_0$ 處額外因子 $0 < (1 - j/n_0)^\ell < 1$ 在 §3.4 估計中直接縮小絕對值，不損失任何上界常數。

**`verify_nagata.py` 擴大抽查驗證結果**：
腳本對 $r \in \{2, 3, 4, 6\}$、$\beta \in \{r, 2r\}$、$\mathcal{M} = 2r + 1$、$D \in \{0, 1, 3, 5\}$（含確定性極端多項式 $x^D, (1+x)^D$ 與隨機種子整係數多項式共 160 個 $P$）、以及全部 $0 \le k \le 10$（共 $160 \times 11 = 1{,}760$ 組 $(r, \beta, P, k)$），用純精確有理數驗算算子遞推定義 $\frac{T^k}{k!}(\frac{d}{dx}+A)^k P$ 與 Leibniz 多項式公式 (3.1) 逐項相等、$r^k P^{\langle k \rangle}(x) \in \Z[x]$ 百分之百成立，且其中有 **412 組見證精確達到緊致分母界 $\prod_{p \mid r} p^{v_p(k!)}$**（例如 $r = 2, k = 8$ 時 $v_2(8!) = 7$，$P^{\langle 8 \rangle}(x)$ 的既約係數分母精確達到 $2^7 = 128 \mid 2^8 = 256$），證實質數賦值界完全緊致、無多餘鬆弛。

### 3.2 $P_i^{\langle k \rangle}(1/n_0)$ 的分母與公倍分母 $Z$（🔧 已修補）

由 §3.1，寫 $r^k P_i^{\langle k \rangle}(x) = \sum_{u=0}^{d_k} a_u x^u \in \Z[x]$，其中 $d_k := \deg P_i^{\langle k \rangle} \le D + k\mathcal{M}$，$a_u \in \Z$。代入 $x = 1/n_0$（$n_0 \in \N$）並兩邊同乘正整數 $r^k n_0^{D + k\mathcal{M}}$：
\[
r^k n_0^{D + k\mathcal{M}} P_i^{\langle k \rangle}(1/n_0) = \sum_{u=0}^{d_k} a_u n_0^{(D + k\mathcal{M}) - u}.
\]
因 $0 \le u \le d_k \le D + k\mathcal{M}$，每個指數 $(D + k\mathcal{M}) - u \ge 0$ 為非負整數，故右端為整數之和 $\in \Z$。這證明 $P_i^{\langle k \rangle}(1/n_0)$ 的既約分母整除 $r^k n_0^{D + k\mathcal{M}}$。

在 Proposition 2.4 證明中，所選取的 $q$ 個導數階滿足 $0 \le k_1 < \dots < k_q \le a + q - 1 \le a + m$（因 $q = |S| \le m + 1$）。對每個 $1 \le j \le q$，因 $k_j \le a + m$ 且 $D + k_j\mathcal{M} \le D + (a+m)\mathcal{M}$，有
\[
r^{k_j} n_0^{D + k_j\mathcal{M}} \;\Big|\; r^{a+m} n_0^{D + (a+m)\mathcal{M}} =: Z,
\]
故 $Z \in \N$ 確實同時整除所有 $p_{s,j} = P_{i_s}^{\langle k_j \rangle}(1/n_0)$（$1 \le s, j \le q$）的分母，即 $Z p_{s,j} \in \Z$。再結合 $a \le a\mathcal{M} \le \delta_C D$（因 $\mathcal{M} \ge 1$）與 $n_0 < 2N \le 2\mathcal{N}$：
\[
Z = r^{a + m} n_0^{D + a\mathcal{M} + m\mathcal{M}} \le r^{\delta_C D + m} (2\mathcal{N})^{(1 + \delta_C)D + m\mathcal{M}} \le (2r\mathcal{N})^{(m+1)\mathcal{M}} \big(r^{\delta_C}(2\mathcal{N})^{1+\delta_C}\big)^D = c C^D
\]
（此處用到 $r^m (2\mathcal{N})^{m\mathcal{M}} \le r^{(m+1)\mathcal{M}} (2\mathcal{N})^{(m+1)\mathcal{M}} = (2r\mathcal{N})^{(m+1)\mathcal{M}} = c$，因為 $\mathcal{M} \ge r \ge 2 \implies m < (m+1)\mathcal{M}$）。

### 3.3 遷移矩陣 $c_{k,\ell}(x)$ 與秩 $q$ 轉移（🔧 已修補）

1. **交換子與 $c_{k,\ell}(x)$ 的遞推構造**：  
   在 $D_0 = \{|x| < 1/\mathcal{M}\}$ 上的光滑函數空間上考慮一階微分算子 $\mathcal{L}_i = \frac{d}{dx} + A_i(x)$ 與乘法算子 $T(x)$。對任意光滑函數 $g$ 與整數 $\ell \ge 0$，計算
   \[
   \mathcal{L}_i(T^\ell g) = (T^\ell g)' + A_i T^\ell g = \ell T^{\ell-1} T' g + T^\ell g' + T^\ell A_i g = \ell T^{\ell-1} T' g + T^\ell \mathcal{L}_i(g)
   \]
   （當 $\ell = 0$ 時首項係數為 $0$，理解為 $\mathcal{L}_i(g)$）。**關鍵觀察**：函數 $A_i(x)$ 在兩項中完全併入右端的 $\mathcal{L}_i(g)$，前項係數 $\ell T^{\ell-1} T'$ **只依賴多項式 $T(x)$，與 $A_i(x)$ 毫無關係**！

   現對 $k \ge 0$ 歸納定義整係數多項式族 $c_{k,\ell}(x) \in \Z[x]$（$0 \le \ell \le k$）：
   - $k = 0$：$c_{0,0}(x) := 1$；
   - $k \to k+1$（邊界約定 $c_{k,-1}(x) := 0,\; c_{k,k+1}(x) := 0$）：對 $0 \le \ell \le k+1$，定義
     \[
     c_{k+1,\ell}(x) := T(x) c'_{k,\ell}(x) + \ell T'(x) c_{k,\ell}(x) + c_{k,\ell-1}(x) \in \Z[x].
     \]
   立刻由歸納驗證三項性質：
   - **僅依賴 $T$**：初值 $c_{0,0} = 1$ 與遞推係數 $T, T' \in \Z[x]$ 均只含 $T$，故 $c_{k,\ell}(x) \in \Z[x]$ 完全獨立於通道 $i$（即獨立於 $A_i$）與初始多項式 $P_i$（且 $\deg c_{k,\ell} \le (k-\ell)\mathcal{M}$；當 $k \ge 1$ 時 $c_{k,0}(x) \equiv 0$）；
   - **對角線恆為 $1$**：取 $\ell = k+1$，因 $c_{k,k+1} \equiv 0$，得 $c_{k+1,k+1} = T\cdot 0 + (k+1)T'\cdot 0 + c_{k,k} = c_{k,k} \equiv 1$；
   - **算子恆等式 $(T\mathcal{L}_i)^k = \sum_{\ell=0}^k c_{k,\ell}(x) T(x)^\ell \mathcal{L}_i^\ell$**：$k = 0$ 為恆等算子 $1 = c_{0,0} T^0 \mathcal{L}_i^0$；設對 $k$ 成立，左乘 $T\mathcal{L}_i$ 作用於任意 $f$：
     \begin{align*}
     (T\mathcal{L}_i)^{k+1} f
     &= \sum_{\ell=0}^k T\, \mathcal{L}_i\!\Big(c_{k,\ell} T^\ell (\mathcal{L}_i^\ell f)\Big) \\
     &= \sum_{\ell=0}^k T \Big( c'_{k,\ell} T^\ell (\mathcal{L}_i^\ell f) + c_{k,\ell} \big(\ell T^{\ell-1} T' (\mathcal{L}_i^\ell f) + T^\ell (\mathcal{L}_i^{\ell+1} f)\big) \Big) \\
     &= \sum_{\ell=0}^k \big(T c'_{k,\ell} + \ell T' c_{k,\ell}\big) T^\ell \mathcal{L}_i^\ell f + \sum_{\ell=0}^k c_{k,\ell} T^{\ell+1} \mathcal{L}_i^{\ell+1} f \\
     &= \sum_{\ell=0}^{k+1} \big(T c'_{k,\ell} + \ell T' c_{k,\ell} + c_{k,\ell-1}\big) T^\ell \mathcal{L}_i^\ell f
     = \sum_{\ell=0}^{k+1} c_{k+1,\ell}(x) T(x)^\ell \mathcal{L}_i^\ell f.
     \end{align*}

2. **下三角矩陣分解與秩 $q$ 轉移**：  
   將上述算子恆等式作用於 $f = P_{i_s}$（$1 \le s \le q$）。左端即 $P_{i_s}^{[k]}(x)$，右端因 $T(x)^\ell \mathcal{L}_{i_s}^\ell P_{i_s}(x) = \ell!\, P_{i_s}^{\langle \ell \rangle}(x)$，得 $\Q[x]$ 中的多項式恆等式
   \[
   P_{i_s}^{[k]}(x) = \sum_{\ell=0}^k \big(\ell!\, c_{k,\ell}(x)\big) P_{i_s}^{\langle \ell \rangle}(x) \qquad (\forall k \ge 0,\; 1 \le s \le q).
   \]
   令 $L_{\mathrm{rows}} := a + q$，定義 $L_{\mathrm{rows}} \times L_{\mathrm{rows}}$ 矩陣（在 $x = \alpha$ 求值）：
   \[
   M_{k,\ell}(\alpha) := \begin{cases} \ell!\, c_{k,\ell}(\alpha), & \text{若 } 0 \le \ell \le k \le a+q-1, \\ 0, & \text{若 } 0 \le k < \ell \le a+q-1. \end{cases}
   \]
   則 $(a+q) \times q$ 矩陣 $B := (P_{i_s}^{[k]}(\alpha))$ 與 $\widetilde{B} := (P_{i_s}^{\langle \ell \rangle}(\alpha))$ 滿足精確矩陣乘積關係
   \[
   B = M(\alpha)\, \widetilde{B}.
   \]
   因為 $M(\alpha)$ 為下三角方陣，其對角線元素為 $M_{\ell,\ell}(\alpha) = \ell!\, c_{\ell,\ell}(\alpha) = \ell! \ge 1$，故行列式為
   \[
   \det M(\alpha) = \prod_{\ell=0}^{a+q-1} \ell! \ge 1 \neq 0
   \]
   （注意此非零性甚至不依賴 $\alpha$ 的選取！）。因此 $M(\alpha) \in \mathrm{GL}_{a+q}(\C)$ 可逆，左乘可逆方陣不改變矩陣的秩：由 Lemma 4.3 得 $\operatorname{rank}(\widetilde{B}) = \operatorname{rank}(M(\alpha)^{-1} B) = \operatorname{rank}(B) = q$。證畢 Lemma 5.1(3)。

### 3.4 上界 (4) 的完整自包含證明（🔧 已補齊前提與推導）

顯式假設 $4\mathcal{M} \le N/2$（即 $8\mathcal{M} \le N$；在 $m=4, \mathcal{M} = \lfloor N^{1/6}\rfloor$ 下對所有 $N \ge 8$ 成立），且 $n_0 \in [N, 2N)$，$N \le \mathcal{N}$。

1. **證明 $|G_{i,\ell}(1/n_0)| = \frac{T(1/n_0)^\ell}{\ell!}\big|\frac{\omega_i^{(\ell)}(1/n_0)}{\omega_i(1/n_0)}\big| \le 2^{\mathcal{M}}(2r\mathcal{M})^\ell$**：
   - 對每個 $1 \le j \le \mathcal{M}$，因 $n_0 \ge N \ge 8\mathcal{M} > \mathcal{M}$，有 $0 < \frac{j}{n_0} \le \frac{\mathcal{M}}{N} \le \frac{1}{8} < 1$，故 $0 < 1 - \frac{j}{n_0} < 1$，從而
     \[
     0 < T(1/n_0) = r \prod_{j=1}^{\mathcal{M}} \left(1 - \frac{j}{n_0}\right) < r.
     \]
   - 若 $i = 0$（$\omega_0 \equiv 1$）：當 $\ell = 0$ 時 $|G_{0,0}(1/n_0)| = 1 \le 2^{\mathcal{M}} = 2^{\mathcal{M}}(2r\mathcal{M})^0$（因 $\mathcal{M} \ge r \ge 2 \implies 2^{\mathcal{M}} \ge 4$）；當 $\ell \ge 1$ 時 $|G_{0,\ell}(1/n_0)| = 0 \le 2^{\mathcal{M}}(2r\mathcal{M})^\ell$。
   - 若 $1 \le i \le m$：在 §3.1 推導出的精確多項式公式 `eq:G-multinomial` 中代入 $x = 1/n_0$：
     \[
     G_{i,\ell}(1/n_0) = \sum_{n_1 + \dots + n_{\beta_i - 1} = \ell} \left(\prod_{j=1}^{\beta_i - 1} (-1)^{n_j} r^{n_j} \binom{-1/r}{n_j} j^{n_j} \left(1 - \frac{j}{n_0}\right)^{\ell - n_j}\right) \prod_{j = \beta_i}^{\mathcal{M}} \left(1 - \frac{j}{n_0}\right)^\ell.
     \]
     注意上式**每一項都是正實數**，且滿足四個逐因子初等上界：
     - $0 < (-1)^{n_j}\binom{-1/r}{n_j} = \prod_{t=0}^{n_j - 1} \frac{tr + 1}{(t+1)r} \le 1$；
     - $\prod_{j=1}^{\beta_i - 1} r^{n_j} = r^{\sum n_j} = r^\ell$，且 $\prod_{j=1}^{\beta_i - 1} j^{n_j} \le \prod_{j=1}^{\beta_i - 1} (\beta_i - 1)^{n_j} < \mathcal{M}^{\sum n_j} = \mathcal{M}^\ell$（或對 $\ell = 0$ 兩邊均為 $1 = \mathcal{M}^0$）；
     - 對 $1 \le j \le \beta_i - 1$，因 $0 < 1 - j/n_0 < 1$ 且 $\ell - n_j \ge 0$，有 $0 < (1 - j/n_0)^{\ell - n_j} \le 1$；
     - 對 $\beta_i \le j \le \mathcal{M}$，因 $0 < 1 - j/n_0 < 1$ 且 $\ell \ge 0$，有 $0 < (1 - j/n_0)^\ell \le 1$。
     
     因此，結合隔板法（$\ell$ 個無區別球放入 $\beta_i - 1 \ge 1$ 個盒子的非負整數解個數為 $\binom{\ell + \beta_i - 2}{\beta_i - 2}$）以及 $\beta_i \le \mathcal{M} \implies \beta_i - 2 \le \mathcal{M} - 2 < \mathcal{M}$：
     \[
     0 < G_{i,\ell}(1/n_0) \le r^\ell \mathcal{M}^\ell \sum_{n_1 + \dots + n_{\beta_i - 1} = \ell} 1 = (r\mathcal{M})^\ell \binom{\ell + \beta_i - 2}{\beta_i - 2} \le (r\mathcal{M})^\ell 2^{\ell + \beta_i - 2} < (r\mathcal{M})^\ell 2^{\ell + \mathcal{M}} = 2^{\mathcal{M}} (2r\mathcal{M})^\ell.
     \]
     （完全不需引用 `as in BPZ Lemma 6.4`！）

2. **核對多項式導數項與對 $0 \le \ell \le k$ 求和**：
   - 由 Lemma 3.2(2)，$|p_{i,v}| \le B_0 (2\mathcal{M})^v$（其中 $B_0 := C_1^{\mathcal{M}}(C_2(2\mathcal{M})^\alpha)^D$）。對任意 $m := k - \ell \in \{0, \dots, k\}$，若 $m > D$ 則 $P_i^{(m)} \equiv 0$；若 $m \le D$，用 $\binom{v}{m} \le \sum_{j=0}^v \binom{v}{j} = 2^v$、$0 < \frac{4\mathcal{M}}{n_0} \le \frac{4\mathcal{M}}{N} \le \frac{1}{2}$ 及 $n_0 < 2N$：
     \begin{align*}
     \frac{|P_i^{(m)}(1/n_0)|}{m!}
     &\le \sum_{v=m}^D |p_{i,v}| \binom{v}{m} n_0^{-(v - m)}
     \le n_0^m B_0 \sum_{v=m}^D (2\mathcal{M})^v \cdot 2^v \cdot n_0^{-v} \\
     &= n_0^m B_0 \sum_{v=m}^D \left(\frac{4\mathcal{M}}{n_0}\right)^v
     \le n_0^m B_0 \sum_{v=0}^\infty \left(\frac{1}{2}\right)^v
     = 2 n_0^m B_0 \le 2 (2N)^{k-\ell} B_0.
     \end{align*}
   - 乘上 $0 < T(1/n_0)^{k-\ell} < r^{k-\ell}$ 得 $\big|\frac{T(1/n_0)^{k-\ell}}{(k-\ell)!} P_i^{(k-\ell)}(1/n_0)\big| \le 2 (2rN)^{k-\ell} B_0$。
   - 代入 Leibniz 分解式並用 $\mathcal{M} < N \le \mathcal{N}$：
     \begin{align*}
     |P_i^{\langle k \rangle}(1/n_0)|
     &\le \sum_{\ell=0}^k 2 (2rN)^{k-\ell} B_0 \cdot 2^{\mathcal{M}} (2r\mathcal{M})^\ell \\
     &\le 2^{\mathcal{M}} B_0 \sum_{\ell=0}^k 2 (2rN)^{k-\ell} (2rN)^\ell
     = 2(k+1) (2rN)^k \cdot 2^{\mathcal{M}} B_0.
     \end{align*}
   - 最後核對常數吸收 $2(k+1)(2rN)^k \le (4r\mathcal{N})^{k+1}$ 對**所有** $k \ge 0$ 成立：
     - 當 $k = 0$ 時：$2(0+1)(2rN)^0 = 2 < 8 \le 4r\mathcal{N} = (4r\mathcal{N})^{0+1}$（因 $r \ge 2, \mathcal{N} \ge N \ge 1$）；
     - 當 $k \ge 1$ 時：由二項展開 $2^k = (1+1)^k \ge 1 + k = k + 1$，故
       \[
       2(k+1)(2rN)^k \le 2 \cdot 2^k \cdot 2^k (r\mathcal{N})^k = 2 \cdot 4^k (r\mathcal{N})^k < 4^{k+1} (r\mathcal{N})^{k+1} = (4r\mathcal{N})^{k+1}.
       \]
     因此 $|P_i^{\langle k \rangle}(1/n_0)| \le (4r\mathcal{N})^{k+1} 2^{\mathcal{M}} B_0$ 對所有 $k \ge 0, 0 \le i \le m$ 嚴格成立。

### 3.5 剩餘項 $R^{\langle k_j \rangle}(1/n_0)$ 的上界（Prop 2.4 property (4)，新 L704–713）（✅ 已完整驗證）

逐項檢查不等式方向與指數單調性：
1. **級數收斂與起點 $v \ge \mathcal{O} + 1$**：  
   由 Lemma 3.2(3)，$R(x) = \sum_{v = \mathcal{O}+1}^\infty r_v x^v$，其中 $|r_v| \le B_0 (2\mathcal{M})^v$，故冪級數收斂半徑 $\ge \frac{1}{2\mathcal{M}}$。因 $n_0 \ge N \ge 8\mathcal{M} > 2\mathcal{M}$，點 $x = 1/n_0$ 嚴格落在收斂圓盤內部，可逐項求 $k_j$ 階導數。又因 $k_j \le a + m \le \delta_C D + m < 3D = \mathcal{O}$（對 $m=4, \gamma=3$，一旦 $D \ge 2$ 即有 $0.01D + 4 < 3D$），所有指標 $v \ge \mathcal{O} + 1$ 自動滿足 $v > k_j$，故
   \[
   R^{\langle k_j \rangle}(1/n_0) = \frac{T(1/n_0)^{k_j}}{k_j!} R^{(k_j)}(1/n_0) = T(1/n_0)^{k_j} \sum_{v = \mathcal{O}+1}^\infty r_v \binom{v}{k_j} n_0^{-(v - k_j)}.
   \]
2. **$\binom{v}{k_j} \le 2^v$ 與 $\mathcal{N} \le n_0 < 2\mathcal{N}$ 的兩個相反使用方向核驗**：
   - 將 $n_0^{-(v - k_j)}$ 拆為 $n_0^{k_j} \cdot n_0^{-v}$：
     - 對正冪次因子 $n_0^{k_j}$（$k_j \ge 0$）：因 $n_0 \in [\mathcal{N}, \mathcal{N} + \lfloor N/K_0\rfloor) \cap [N, 2N)$ 且 $N \le \mathcal{N}$，有 **$n_0 < 2N \le 2\mathcal{N}$**，故 $n_0^{k_j} \le (2\mathcal{N})^{k_j}$（向上放大，方向正確！）；
     - 對負冪次因子 $n_0^{-v}$（$v \ge \mathcal{O}+1 > 0$）：因 **$n_0 \ge \mathcal{N}$**，取倒數反號得 $n_0^{-v} \le \mathcal{N}^{-v}$（同樣向上放大，方向完全正確！注意若誤寫成 $(2\mathcal{N})^{-v}$ 則方向會反，原稿此處使用 $\mathcal{N} \le n_0 < 2\mathcal{N}$ 兩端各司其職，毫無差錯）。
   - 對二項式係數：因 $0 \le k_j < v$，$0 < \binom{v}{k_j} \le 2^v$（向上放大，方向正確）。
   - 對前因子：$0 < T(1/n_0) < r \implies |T(1/n_0)|^{k_j} \le r^{k_j}$（含 $k_j = 0$ 時 $1 \le 1$）。
   - 合併得：
     \[
     |R^{\langle k_j \rangle}(1/n_0)| \le r^{k_j} (2\mathcal{N})^{k_j} B_0 \sum_{v = \mathcal{O}+1}^\infty (2\mathcal{M})^v \cdot 2^v \cdot \mathcal{N}^{-v} = (2r\mathcal{N})^{k_j} B_0 \sum_{v = \mathcal{O}+1}^\infty \left(\frac{4\mathcal{M}}{\mathcal{N}}\right)^v.
     \]
   - 因公比 $\frac{4\mathcal{M}}{\mathcal{N}} \le \frac{4\mathcal{M}}{N} \le \frac{1}{2}$，無窮等比級數和為 $\frac{(4\mathcal{M}/\mathcal{N})^{\mathcal{O}+1}}{1 - 4\mathcal{M}/\mathcal{N}} \le 2 \left(\frac{4\mathcal{M}}{\mathcal{N}}\right)^{\mathcal{O}+1}$。
3. **關鍵指數不等式 $(4\mathcal{M}/\mathcal{N})^{\mathcal{O}+1} < (4\mathcal{M}/\mathcal{N})^{\gamma D}$ 方向核驗**：
   - 由定義 $\mathcal{O} = \lfloor \gamma D \rfloor$，根據下取整函數基本性質 $\lfloor y \rfloor > y - 1$，恆有嚴格不等式
     \[
     \mathcal{O} + 1 = \lfloor \gamma D \rfloor + 1 > \gamma D
     \]
     （特別在 Theorem 1.1 中 $\gamma = 3 \in \Z$，$\mathcal{O} + 1 = 3D + 1 > 3D = \gamma D$）。
   - 因為底數滿足 **$0 < \frac{4\mathcal{M}}{\mathcal{N}} \le \frac{1}{2} < 1$**，在 $(0, 1)$ 底數上指數函數 $t \mapsto (4\mathcal{M}/\mathcal{N})^t$ **嚴格遞減**，故由 $\mathcal{O} + 1 > \gamma D$ 確實推出
     \[
     \left(\frac{4\mathcal{M}}{\mathcal{N}}\right)^{\mathcal{O}+1} < \left(\frac{4\mathcal{M}}{\mathcal{N}}\right)^{\gamma D} = \frac{(4\mathcal{M})^{\gamma D}}{\mathcal{N}^{\gamma D}}.
     \]
   - 代回 $B_0 = C_1^{\mathcal{M}}(C_2(2\mathcal{M})^\alpha)^D$ 與 $k_j \le a + m < N^{(m+1)\theta}$（且 $2r\mathcal{N} \ge 4 > 1$）：
     \[
     |R^{\langle k_j \rangle}(1/n_0)| \le 2(2r\mathcal{N})^{a+m} C_1^{\mathcal{M}} \left(\frac{C_2 (2\mathcal{M})^\alpha (4\mathcal{M})^\gamma}{\mathcal{N}^\gamma}\right)^D \le 2(2r\mathcal{N})^{N^{(m+1)\theta}} C_1^{\mathcal{M}} W^{-D} = w W^{-D}.
     \]
     每一步方向皆嚴格核實無誤。

### 3.6 `paper_draft.tex` 修補前後 LaTeX Diff（Lemma 4.2, Lemma 4.3 與 Lemma 5.1）

```diff
-By induction (cf.~\cite[Lemma~5.2]{BPZ2023}), for every $k \ge 0$: (i) $P_i^{[k]} \in \Z[x]$, (ii) $\deg(P_i^{[k]}) \le D + k\mathcal{M}$, (iii) $P_i \equiv 0 \implies P_i^{[k]} \equiv 0$, and (iv) $R^{[k]}(x) = \sum_{i=0}^m P_i^{[k]}(x)\omega_i(x)$.
+We check by induction on $k \ge 0$ (compare~\cite[Lemma~5.2]{BPZ2023}) that: (i)~$P_i^{[k]} \in \Z[x]$, (ii)~$\deg(P_i^{[k]}) \le D + k\mathcal{M}$, (iii)~$P_i \equiv 0 \implies P_i^{[k]} \equiv 0$, and (iv)~$R^{[k]}(x) = \sum_{i=0}^m P_i^{[k]}(x)\omega_i(x)$ on $\{|x| < 1/\mathcal{M}\}$. Indeed, $k = 0$ holds by definition of $P_i$ and $R$; assuming (i)--(iv) for $k$, the recurrence $P_i^{[k+1]} = T (P_i^{[k]})' + (T A_i) P_i^{[k]}$ together with $T, T A_i \in \Z[x]$ and $\deg(T), \deg(T A_i) \le \mathcal{M}$ gives (i)--(iii) for $k+1$, while differentiating $R^{[k]} = \sum_{i=0}^m P_i^{[k]}\omega_i$ via $(P_i^{[k]}\omega_i)' = \big((P_i^{[k]})' + A_i P_i^{[k]}\big)\omega_i$ and multiplying by $T$ gives $(T\frac{d}{dx})(P_i^{[k]}\omega_i) = P_i^{[k+1]}\omega_i$ and hence (iv).
...
 \begin{section}{Alternate Pad\'e Polynomials and Proof of Proposition~\ref{prop:good-rationals}}\label{sec:proof-key}
-By~\cite[Lemmas~6.1--6.3]{BPZ2023} (whose lower-triangular transition matrix $M(x)$ with $\det M(\alpha) = \prod_{j=0}^{a+q-1} j! \neq 0$ depends only on $T$, not on $A_i$ or $P_i$), we immediately obtain:
+We establish their integrality, rank transfer, and evaluation bounds directly (compare~\cite[Lemmas~6.1--6.4]{BPZ2023} in the full-support $m=2$ case).
 
 \begin{lemma}[Properties and full rank of $P_{i_s}^{\langle k \rangle}$]\label{lem:rank-angle}
-Let $\alpha = 1/n_0$ with $n_0 \in [N, 2N)$ (so $T(\alpha) \neq 0$), and $a = \ord_{x=\alpha} \widetilde{\Delta}_S(x)$. Then:
+Assume $4\mathcal{M} \le N/2$, let $n_0 \in [N, 2N)$ with $N \le \mathcal{N}$, set $\alpha := 1/n_0$ (so $T(\alpha) \neq 0$), and let $a := \ord_{x=\alpha} \widetilde{\Delta}_S(x)$. Then:
...
 \begin{proof}
-Items (1)--(3) follow verbatim from~\cite[Lemmas~6.1--6.4]{BPZ2023} combined with Lemma~\ref{lem:rank-square}. For item~(4), Leibniz's rule gives
+Write $\mathcal{L}_i := \frac{d}{dx} + A_i(x)$. Since $(f\omega_i)' = (\mathcal{L}_i f)\omega_i$, induction on $k \ge 0$ yields $(P_i\omega_i)^{(k)} = (\mathcal{L}_i^k P_i)\omega_i$ on $\{|x| < 1/\mathcal{M}\}$. In particular, $P_i \equiv 0 \implies P_i^{\langle k \rangle} \equiv 0$, so differentiating $R = \sum_{i=0}^m P_i\omega_i$ $k$ times and multiplying by $T(x)^k / k!$ proves item~(2).
+
+For item~(1), expanding $(P_i\omega_i)^{(k)}$ by Leibniz's rule and dividing by $k!\,\omega_i(x)$ gives
+\begin{equation}\label{eq:P-angle-leibniz}
+P_i^{\langle k \rangle}(x) = \sum_{\ell=0}^k \left(\frac{T(x)^{k-\ell}}{(k-\ell)!} P_i^{(k-\ell)}(x)\right) G_{i,\ell}(x), \qquad G_{i,\ell}(x) := \frac{T(x)^\ell}{\ell!} \frac{\omega_i^{(\ell)}(x)}{\omega_i(x)}.
+\end{equation}
+[... full self-contained proofs of (1), (3), and (4) without outsourcing to BPZ ...]
 \end{proof}
```

---

## §4. Lemma 3.1 與 Lemma 3.2 的分析部分（原 L417–507／新 L417–519）

### 4.1 Lemma 3.1 `lem:taylor`：$b_\ell$ 的分母與三步上界（🔧 已改寫為自包含證明）

1. **對照 BPZ Lemma 4.1（L429–465）與 Lemma 4.2（L468–495）原文**：
   - BPZ Lemma 4.1 用 Kummer 進位定理證明：對不整除 $r$ 的質數 $p$，$v_p\!\big(\prod_{t=0}^{k-1}(tr+1)\big) \ge v_p(k!)$（透過對每個 $p^j \le k$ 驗證算術級數 $\{tr+1\}_{0\le t < k}$ 中能被 $p^j$ 整除的元素個數 $\ge \lfloor k/p^j\rfloor$）；對 $p \mid r$，$\gcd(tr+1, p) = 1$ 且 $v_p(k!) \le \lfloor k/(p-1)\rfloor$，從而得出 $\binom{-1/r}{k}$ 的分母整除 $r^k \prod_{p \mid r} p^{\lfloor k/(p-1)\rfloor}$。
   - **本文寫入 `paper_draft.tex` 的更簡潔 6 行模 $p^e$ 自包含證明**（同時給出 §3.1 所需的精確分母 $r^k \prod_{p\mid r} p^{v_p(k!)}$）：
     \[
     (-1)^k \binom{-1/r}{k} = \frac{\prod_{t=0}^{k-1}(tr + 1)}{r^k k!}.
     \]
     - 若質數 $p \nmid r$ 且 $e := v_p(k!) \ge 1$，因 $\gcd(r, p^e) = 1$，取正整數 $u \in \N$ 使 $ru \equiv 1 \pmod{p^e}$，則對每個 $0 \le t < k$ 有 $tr + 1 \equiv tr + ru = r(u + t) \pmod{p^e}$，相乘得
       \[
       \prod_{t=0}^{k-1}(tr + 1) \equiv r^k \prod_{t=0}^{k-1}(u + t) = r^k k! \binom{u + k - 1}{k} \equiv 0 \pmod{p^e}
       \]
       （因 $\binom{u+k-1}{k} \in \Z$ 且 $p^e \mid k!$），故分子中 $p$ 的冪次 $\ge v_p(k!) = v_p(r^k k!)$，任何 $p \nmid r$ 均不整除既約分母。
     - 若質數 $p \mid r$，則對每個 $t$ 有 $tr + 1 \equiv 1 \pmod p$，分子與 $p$ 互質，分母中 $p$ 的精確冪次為 $k v_p(r) + v_p(k!)$。
     - 故 $\binom{-1/r}{k}$ 的既約分母**精確等於** $r^k \prod_{p \mid r} p^{v_p(k!)}$。
     - 在展開式 $b_\ell = \sum_{k_1 + \dots + k_{\beta - 1} = \ell} \prod_{j=1}^{\beta - 1} (-1)^{k_j}\binom{-1/r}{k_j} j^{k_j}$ 中，由 $\frac{\ell!}{k_1! \cdots k_{\beta-1}!} \in \Z$ 得 $\sum_{j=1}^{\beta-1} v_p(k_j!) \le v_p(\ell!)$，故每個求和項（從而 $b_\ell$）的既約分母整除
       \[
       r^\ell \prod_{p \mid r} p^{v_p(\ell!)} \;\Big|\; r^\ell \prod_{p \mid r} p^{\lfloor \ell/(p-1) \rfloor} \;\Big|\; r^\ell \prod_{p \mid r} p^\ell \;\Big|\; r^{2\ell}
       \]
       （最後一步因不同質數 $p \mid r$ 的無平方因子乘積 $\prod_{p\mid r} p = \operatorname{rad}(r) \mid r$）。

2. **三步上界 $0 \le b_\ell \le 2^\beta (2\beta)^\ell$ 逐不等式核實**：
   - **非負性與單項二項係數 $\le 1$**：對 $k = 0$ 為 $1$；對 $k \ge 1$，因 $r \ge 2 \ge 1$，每個因子滿足 $0 < tr + 1 < tr + r = (t+1)r$，故 $0 < (-1)^k\binom{-1/r}{k} = \prod_{t=0}^{k-1}\frac{tr+1}{(t+1)r} \le 1$，從而 $b_\ell \ge 0$ 且
     \[
     b_\ell \le \sum_{k_1 + \dots + k_{\beta - 1} = \ell} \prod_{j=1}^{\beta - 1} j^{k_j}. \qquad \text{（第一步）}
     \]
   - **幾何因子放大與弱組合計數**：因 $\beta \ge 2$，對每個 $1 \le j \le \beta - 1$ 有 $j \le \beta - 1 < \beta$，故 $\prod_{j=1}^{\beta-1} j^{k_j} \le \beta^{\sum k_j} = \beta^\ell$；而 $\beta - 1 \ge 1$ 個非負整數之和等於 $\ell$ 的組數（stars-and-bars）恰為 $\binom{\ell + (\beta - 1) - 1}{(\beta - 1) - 1} = \binom{\ell + \beta - 2}{\beta - 2}$，得
     \[
     \sum_{k_1 + \dots + k_{\beta - 1} = \ell} \prod_{j=1}^{\beta - 1} j^{k_j} \le \beta^\ell \binom{\ell + \beta - 2}{\beta - 2}. \qquad \text{（第二步）}
     \]
   - **二項式總和上界**：因 $\beta \ge 2 \implies \ell + \beta - 2 \ge 0$，有 $\binom{\ell + \beta - 2}{\beta - 2} \le \sum_{m=0}^{\ell + \beta - 2} \binom{\ell + \beta - 2}{m} = 2^{\ell + \beta - 2} = \frac{1}{4} 2^{\ell + \beta} < 2^{\ell + \beta}$，得
     \[
     \beta^\ell \binom{\ell + \beta - 2}{\beta - 2} \le \beta^\ell 2^{\ell + \beta} = 2^\beta (2\beta)^\ell. \qquad \text{（第三步）}
     \]

### 4.2 $P_0$ 的整性與 $0 \le v \le \mathcal{O}$ 消零（✅ 已完整驗證）

由加權盒鴿籠構造得到非零整數解 $\tilde{p}_{i,k} \in \Z$（$1 \le i \le m, 0 \le k \le D$）滿足 $L_v(\tilde{\mathbf{p}}) = \sum_{i=1}^m \sum_{k=0}^D (r^{2v} b_{i,v-k})\tilde{p}_{i,k} = 0$（$D+1 \le v \le \mathcal{O}$，約定負指標 $b_{i,\ell} := 0$）。令 $p_{i,k} := r^{2D} \tilde{p}_{i,k} \in \Z$（$1 \le i \le m, 0 \le k \le D$）：
- 對 $0 \le v \le D$ 與 $0 \le k \le v$：因 $0 \le v - k \le v \le D$，由 Lemma 3.1 知 $r^{2(v-k)} b_{i,v-k} \in \Z$，而 $2D - 2(v - k) \ge 0$，故
  \[
  r^{2D} b_{i, v-k} = r^{2(D - v + k)} \cdot \left(r^{2(v-k)} b_{i, v-k}\right) \in \Z.
  \]
  因此定義 $p_{0,v} := -\sum_{i=1}^m \sum_{k=0}^v \tilde{p}_{i,k} (r^{2D} b_{i, v-k}) \in \Z$ 給出整係數多項式 $P_0(x) = \sum_{v=0}^D p_{0,v} x^v \in \Z[x]$。
- 驗證 $R(x) = P_0(x) + \sum_{i=1}^m P_i(x)\omega_i(x) = \sum_{v=0}^\infty r_v x^v$ 的係數：
  - 對 $0 \le v \le D$：$r_v = p_{0,v} + \sum_{i=1}^m \sum_{k=0}^v p_{i,k} b_{i,v-k} = 0$（直接由 $p_{0,v}$ 定義）；
  - 對 $D + 1 \le v \le \mathcal{O}$：因 $\deg P_0 \le D$，$[x^v]P_0 = 0$，故 $r_v = \sum_{i=1}^m \sum_{k=0}^D (r^{2D}\tilde{p}_{i,k}) b_{i,v-k} = r^{2(D - v)} L_v(\tilde{\mathbf{p}}) = 0$。

### 4.3 係數界 (2)、剩餘項界 (3) 與顯式門檻 $D_0 = 13$（🔧 已於 `paper_draft.tex` 註明 $D \ge 13$）

1. **三類係數的統一上界**：因 $\mathbf{p}', \mathbf{p}'' \in \prod_{i=1}^m \prod_{k=0}^D [0, \lfloor X_0(2\mathcal{M})^k\rfloor]$，其差 $\tilde{\mathbf{p}} = \mathbf{p}' - \mathbf{p}''$ 滿足 $|\tilde{p}_{i,k}| \le \lfloor X_0(2\mathcal{M})^k\rfloor \le X_0(2\mathcal{M})^k$，故 $|p_{i,k}| \le r^{2D} X_0 (2\mathcal{M})^k$（$1 \le i \le m$）。又由 Lemma 3.1 與 $\beta_i \le \mathcal{M}$，有 $0 \le b_{i,\ell} \le 2^{\beta_i}(2\beta_i)^\ell \le 2^{\mathcal{M}}(2\mathcal{M})^\ell$。因此：
   - 對 $i = 0, 0 \le v \le D$：$|p_{0,v}| \le \sum_{i=1}^m \sum_{k=0}^v r^{2D} X_0(2\mathcal{M})^k \cdot 2^{\mathcal{M}}(2\mathcal{M})^{v-k} = m(v+1) 2^{\mathcal{M}} r^{2D} X_0 (2\mathcal{M})^v \le m(D+1) 2^{\mathcal{M}} r^{2D} X_0 (2\mathcal{M})^v$；
   - 對 $1 \le i \le m, 0 \le v \le D$：$|p_{i,v}| \le r^{2D} X_0 (2\mathcal{M})^v \le m(D+1) 2^{\mathcal{M}} r^{2D} X_0 (2\mathcal{M})^v$（因 $m(D+1)2^{\mathcal{M}} \ge 1 \cdot 1 \cdot 4 > 1$）；
   - 對 $v > \mathcal{O}$：$|r_v| = \big|\sum_{i=1}^m \sum_{k=0}^D p_{i,k} b_{i,v-k}\big| \le \sum_{i=1}^m \sum_{k=0}^D r^{2D} X_0(2\mathcal{M})^k \cdot 2^{\mathcal{M}}(2\mathcal{M})^{v-k} = m(D+1) 2^{\mathcal{M}} r^{2D} X_0 (2\mathcal{M})^v$。

2. **常數吸收不等式 $m(D+1)(2m(D+1))^{\frac{m-\varepsilon_0}{\varepsilon_0}} \le 2^D$ 的顯式最佳門檻 $D_0$**：  
   在 Theorem 1.1 的參數 $m = 4, \varepsilon_0 = 2$ 下，$\frac{m - \varepsilon_0}{\varepsilon_0} = \frac{2}{2} = 1$（且注意此處鴿籠方程數 $K = \mathcal{O} - D = 3D - D = 2D \ge 2$ 對所有 $D \ge 1$ 已非空！），不等式化為
   \[
   4(D+1) \cdot 8(D+1) = 32(D+1)^2 \le 2^D.
   \]
   逐點檢查與歸納證明：
   - 對 $1 \le D \le 12$：$D = 12$ 時 $32 \times 13^2 = 5408 > 4096 = 2^{12}$（對 $1 \le D \le 11$ 亦均不成立）；
   - 對 $D = 13$：$32 \times 14^2 = 6272 < 8192 = 2^{13}$；
   - 對所有 $D \ge 13$：相鄰比值為 $\frac{32(D+2)^2}{32(D+1)^2} = \left(\frac{D+2}{D+1}\right)^2 \le \left(\frac{15}{14}\right)^2 = \frac{225}{196} < 2 = \frac{2^{D+1}}{2^D}$，故由數學歸納法對**所有整數 $D \ge D_0 := 13$** 嚴格成立！
   - （附一般區間顯式公式：記 $E := 1 + \frac{m - \varepsilon_0}{\varepsilon_0} = \frac{m}{\varepsilon_0}$，左端 $\le (2m)^E (D+1)^E$，利用 $\ln(D+1) \le \frac{4}{\ln 2}(D+1)^{1/4}$ 或直接求解，取 $D_0(m,\varepsilon_0) = \lceil \frac{8m}{\varepsilon_0}\log_2(\frac{8m}{\varepsilon_0})\rceil$ 恆充分；對本文 Table 2 前三列精確最佳值分別為：$m=4,\varepsilon_0=2 \implies D_0 = 13$；$m=3,\varepsilon_0=3/2 \implies 18(D+1)^2 \le 2^D \implies D_0 = 12$；$m=2,\varepsilon_0=21/20 \implies D_0 = 10$。）

---

## §5. $N$ 的顯式漸近：將所有「for $N$ sufficiently large」變為無 $o(1)$ 顯式界（$\kappa = 2, m = 4$）

固定 Theorem 1.1 的參數：$m = 4, \varepsilon_0 = 2, \gamma = 3, \alpha = 1, \theta = 1/6, \delta_C = \delta_I = 1/100, K_0 = 100, A_0 = 600$，此時 $\mathcal{M} = \lfloor N^{1/6}\rfloor$，$C_1 = 2^{4/2} = 4$，$C_2 = 2 r^{2 + 9/2} = 2 r^{13/2}$，$b = 2(2s/a)^{1/r}$。以下所有不等式均**完全不含 $o(1)$ 或隱含漸近記號**，並由 `verify_asymptotics_m4.py` 逐式通過 150 位精度斷言。

### 5.1 各量的無 $o(1)$ 顯式雙邊對數界（對所有 $\mathcal{N} \in [N, 2N)$、$n_0 \in [\mathcal{N}, \mathcal{N}+\lfloor N/100\rfloor) \cap [N, 2N)$ 一致成立）

基礎工具採用 **Robbins (1955) 帶顯式誤差項的雙邊 Stirling 公式**（對**所有**正整數 $M \ge 1$ 嚴格成立）：
\[
M\log M - M + \frac{1}{2}\log(2\pi M) + \frac{1}{12M + 1} \;<\; \log(M!) \;<\; M\log M - M + \frac{1}{2}\log(2\pi M) + \frac{1}{12M},
\]
以及當 $N \ge 8^6 = 262{,}144$（故 $N^{1/6} \ge 8$）時，由 $N^{1/6} - 1 < \mathcal{M} = \lfloor N^{1/6}\rfloor \le N^{1/6}$ 與 $-\log(1 - t) \le \frac{8}{7}t$（$0 < t \le 1/8$）所得的顯式雙邊界
\[
\frac{1}{6}\log N - \frac{8}{7} N^{-1/6} \;<\; \log \mathcal{M} \;\le\; \frac{1}{6}\log N.
\]

1. **$c = (2r\mathcal{N})^{5\mathcal{M}}$**：
   \begin{align*}
   \log c &> 5 N^{1/6}\log N + 5\log(2r)\, N^{1/6} - 5\log N - 5\log(2r), \\
   \log c &< 5 N^{1/6}\log N + 5\log(4r)\, N^{1/6}.
   \end{align*}
2. **$C = r^{1/100}(2\mathcal{N})^{101/100}$**：
   \[
   \frac{101}{100}\log N + \frac{101}{100}\log 2 + \frac{1}{100}\log r \;\le\; \log C \;<\; \frac{101}{100}\log N + \frac{202}{100}\log 2 + \frac{1}{100}\log r.
   \]
3. **$u = (4r\mathcal{N})^{N^{5/6}} (2C_1)^{\mathcal{M}} = (4r\mathcal{N})^{N^{5/6}} 8^{\mathcal{M}}$**：
   \begin{align*}
   \log u &> N^{5/6}\log N + \log(4r)\, N^{5/6} + (3\log 2)\, N^{1/6} - 3\log 2, \\
   \log u &< N^{5/6}\log N + \log(8r)\, N^{5/6} + (3\log 2)\, N^{1/6}.
   \end{align*}
4. **$U = C_2 (2\mathcal{M})^\alpha = 4 r^{13/2} \mathcal{M}$**：
   \[
   \frac{1}{6}\log N + 2\log 2 + \frac{13}{2}\log r - \frac{8}{7} N^{-1/6} \;<\; \log U \;\le\; \frac{1}{6}\log N + 2\log 2 + \frac{13}{2}\log r.
   \]
5. **$w = 2(2r\mathcal{N})^{N^{5/6}} C_1^{\mathcal{M}} = 2(2r\mathcal{N})^{N^{5/6}} 4^{\mathcal{M}}$**：
   \begin{align*}
   \log w &> N^{5/6}\log N + \log(2r)\, N^{5/6} + (2\log 2)\, N^{1/6} - \log 2, \\
   \log w &< N^{5/6}\log N + \log(4r)\, N^{5/6} + (2\log 2)\, N^{1/6} + \log 2.
   \end{align*}
6. **$W = \frac{\mathcal{N}^3}{2 r^{13/2} (2\mathcal{M})(4\mathcal{M})^3} = \frac{\mathcal{N}^3}{256 r^{13/2} \mathcal{M}^4}$**：
   \[
   \frac{7}{3}\log N - 8\log 2 - \frac{13}{2}\log r \;\le\; \log W \;<\; \frac{7}{3}\log N - 5\log 2 - \frac{13}{2}\log r + \frac{32}{7} N^{-1/6}.
   \]
   由此立即導出構成 $\chi = \frac{\log(CU)}{\log(W/C)}$ 的分子與分母顯式雙邊界（注意到 $\frac{101}{100} + \frac{1}{6} = \frac{353}{300}$，$\frac{7}{3} - \frac{101}{100} = \frac{397}{300}$）：
   \begin{align*}
   \frac{353}{300}\log N + 3.01\log 2 + 6.51\log r - \frac{8}{7}N^{-1/6} &< \log(CU) < \frac{353}{300}\log N + 4.02\log 2 + 6.51\log r, \\
   \frac{397}{300}\log N - 9.01\log 2 - 6.51\log r &\le \log(W/C) < \frac{397}{300}\log N - 7.02\log 2 - 6.51\log r + \frac{32}{7}N^{-1/6}.
   \end{align*}
7. **Padé 次數 $D$（式 `eq:def-D`）**：  
   記 $M_1 := \mathcal{N} + \lfloor N/100\rfloor \in [1.01\mathcal{N} - 1,\, 1.01\mathcal{N}] \subseteq [1.01 N - 1,\, 2.01 N - 1]$。分子對數 $\mathcal{A}(\mathcal{N}) := \frac{1}{r}\log(M_1!) + \log w + \log c + \log b$ 滿足顯式雙邊界：
   \begin{align*}
   \mathcal{A}(\mathcal{N}) &> \frac{1}{r}\big(\mathcal{N}\log\mathcal{N} - \mathcal{N}\big) + N^{5/6}\log N + \log(2r) N^{5/6} + 5 N^{1/6}\log N - 5\log(2rN) + \log\!\left(\frac{b}{2}\right), \\
   \mathcal{A}(\mathcal{N}) &< \frac{1.01}{r}\mathcal{N}\log\mathcal{N} - \frac{1.01(1 - \log 1.01)}{r}\mathcal{N} + \frac{\frac{1}{2}\log(4.04\pi N) + 1}{r} \\
   &\qquad + N^{5/6}\log(4rN) + \big(5\log(4rN) + 2\log 2\big)N^{1/6} + \log(2b).
   \end{align*}
   當 $\log(W/C) > 0$（對 $N \ge 113 r^5$ 恆成立）時，由 $t < 1 + \lfloor t \rfloor \le 1 + t$ 得無 $o(1)$ 顯式雙邊界：
   \[
   \frac{\mathcal{A}(\mathcal{N})}{\frac{397}{300}\log N - 7.02\log 2 - 6.51\log r + \frac{32}{7}N^{-1/6}} \;<\; D \;\le\; 1 + \frac{\mathcal{A}(\mathcal{N})}{\frac{397}{300}\log N - 9.01\log 2 - 6.51\log r}.
   \]
   特別地在 $\mathcal{N} \in [N, 2N)$ 上主階為 $\frac{300}{397 r} N\log N \lesssim D \lesssim \frac{603}{397 r} N\log N / \log N = \frac{603}{397 r} N$（對 $r \ge 2$ 主係數 $\le \frac{603}{794} \approx 0.7594 < 1$）。
8. **解 $x = x(n_0) \asymp (n_0!)^{1/r}$ 的顯式雙邊對數界與唯一性門檻**：  
   設 $s\cdot n! > 2a \max\!\big(1, (6C_0/a)^r\big)$（對所有 $n \ge n_0 - \beta_m \ge N - \mathcal{M}$）。若 $|s n! - a x^r| \le C_0 x^{r-2}$（$x \in \N$）：
   - 先證 $a x^r > \frac{1}{2} s n!$：若不然 $a x^r \le \frac{1}{2} s n!$，則 $x \le (\frac{s n!}{2a})^{1/r}$，代入得 $s n! \le a x^r + C_0 x^{r-2} \le \frac{1}{2} s n! \big(1 + \frac{C_0}{a}(\frac{s n!}{2a})^{-2/r}\big) < \frac{1}{2} s n!(1 + \frac{1}{36}) < s n!$，矛盾！同理 $a x^r < \frac{3}{2} s n!$。
   - 故 $\big|\frac{a x^r}{s n!} - 1\big| \le \frac{C_0 x^{r-2}}{s n!} = \frac{C_0}{a}\frac{a x^r}{s n!} x^{-2} < \frac{3 C_0}{2a}\left(\frac{2a}{s n!}\right)^{2/r} =: \varepsilon_x(n) \le \frac{1}{24}$。
   - **唯一性**：相鄰冪次差 $a(x+1)^r - a x^r > r a x^{r-1} \ge 2 a x^{r-1}$；而 $x > (\frac{s n!}{2a})^{1/r} > \frac{6 C_0}{a} \implies 2 a x^{r-1} > 12 C_0 x^{r-2} > 2 C_0(x+1)^{r-2}$，故每個可容許 $n$ 對應的 $x(n) \in \N$ **嚴格唯一**！
   - 利用 $|\log(1 + u)| \le 2|u|$（$|u| \le 1/2$）與 Robbins Stirling 公式，對所有 $n_0 \in [\mathcal{N}, 2N)$ 得無 $o(1)$ 雙邊界：
     \begin{align*}
     \log x(n_0) &> \frac{1}{r}\!\left(n_0\log n_0 - n_0 + \frac{1}{2}\log(2\pi n_0) + \frac{1}{12 n_0 + 1}\right) + \frac{\log(s/a)}{r} - \frac{2\varepsilon_x(N)}{r}, \\
     \log x(n_0) &< \frac{1}{r}\!\left(n_0\log n_0 - n_0 + \frac{1}{2}\log(2\pi n_0) + \frac{1}{12 n_0}\right) + \frac{\log(s/a)}{r} + \frac{2\varepsilon_x(N)}{r}.
     \end{align*}
     且因 $\varepsilon_x(N) \le \frac{1}{24} < 2^{1/r} - 1$，恆有 $x(n_0) < (2s n_0!/a)^{1/r} = \frac{b}{2}(n_0!)^{1/r}$（Prop 2.2 證明中 $2cwx \le (W/C)^D$ 所需之顯式不等式）。
9. **$\rho$（Lemma 2.3）：明確拆出 $x^{o(1)}$ 中被吃掉的精確因子 $(2N)^{\mathcal{M}}$**：  
   在上述同一顯式門檻下，對每個 $1 \le i \le m$，$n_0 - \beta_i \ge N - \mathcal{M}$ 亦滿足 $a x_i^r < \frac{3}{2} s(n_0 - \beta_i)! \le \frac{3}{2}\frac{s n_0!}{N(N-1)} < \frac{1}{2} s n_0! < a x^r$（當 $N \ge 3$），故 $1 \le x_i < x$ 且 $x_i^{r-2} < x^{r-2}$。因此
   \[
   \left|\frac{(n_0 - \beta_i)!}{n_0!} x^r - x_i^r\right| = \frac{|E_i x^r - E x_i^r|}{s n_0!} \le \frac{2 C_0 x^{2r - 2}}{s n_0!} < \frac{2 C_0 x^{2r - 2}}{\frac{2}{3} a x^r} = \frac{3 C_0}{a} x^{r - 2}.
   \]
   在 $r$ 次單位根因式分解 $\prod_{j=0}^{r-1} |\zeta^j \lambda_i x - x_i|$（其中 $\lambda_i := ((n_0 - \beta_i)!/n_0!)^{1/r} > 0, \zeta = e^{2\pi i/r}$）中：對每個 $1 \le j \le r - 1$，若 $\zeta^j = -1$ 則 $|-\lambda_i x - x_i| = \lambda_i x + x_i > \lambda_i x \ge \frac{2}{r}\lambda_i x$；若 $\zeta^j \neq -1$ 則 $|\zeta^j \lambda_i x - x_i| \ge |\operatorname{Im}(\zeta^j)| \lambda_i x = \sin\!\left(\frac{\pi \min(j, r-j)}{r}\right)\lambda_i x \ge \sin(\pi/r)\lambda_i x \ge \frac{2}{r}\lambda_i x$（利用在 $(0, \pi/2]$ 上 $\sin t \ge \frac{2}{\pi} t$）。故其餘 $r - 1$ 個因子的乘積 $\ge \left(\frac{2}{r}\lambda_i x\right)^{r-1}$，兩邊相除再乘以 $n_0^{\beta_i / r} / x$（注意 $\lambda_i = n_0^{-\beta_i/r}\omega_i(1/n_0)$），兩個指數合併得：
   \[
   \left(\frac{n_0!}{(n_0 - \beta_i)!}\right)^{\frac{r-1}{r}} \cdot n_0^{\frac{\beta_i}{r}} < \left(n_0^{\beta_i}\right)^{\frac{r-1}{r}} \cdot n_0^{\frac{\beta_i}{r}} = n_0^{\beta_i} \le n_0^{\mathcal{M}} < (2N)^{\mathcal{M}}!
   \]
   因此 Lemma 2.3 完全無 $o(1)$ 的**精確顯式不等式**為：
   \[
   \rho = \max_{1 \le i \le m} \left|\omega_i(1/n_0) - \frac{p_i}{x}\right| \;<\; \frac{3 C_0}{a}\left(\frac{r}{2}\right)^{r-1} (2N)^{\mathcal{M}}\, x^{-2},
   \]
   即對數上界：
   \[
   \log\rho \;<\; -2\log x + N^{1/6}\log N + (\log 2) N^{1/6} + \log\!\left(\frac{3 C_0}{a}\left(\frac{r}{2}\right)^{r-1}\right).
   \]
   **這清楚揭示了原稿 $x^{-\kappa + o(1)}$ 中 $x^{o(1)}$ 吃掉的全部因子正是 $\frac{3C_0}{a}(\frac{r}{2})^{r-1} n_0^{\beta_i} < \frac{3C_0}{a}(\frac{r}{2})^{r-1}(2N)^{\mathcal{M}}$**（注意 $(n_0!/(n_0-\beta_i)!)^{\frac{r-1}{r}}$ 與 $n_0^{\beta_i/r}$ 合併後指數剛好是 $1 \cdot \beta_i \le \mathcal{M}$，連常數因子都沒有多出額外的 $r$ 次冪！）。

### 5.2 Proposition 2.2 矛盾不等式 $(1+\delta_I)\chi < \kappa - 1 - \eta$ 與完整無 $o(1)$ 顯式門檻 $N_0$（✅ 已完整驗證）

1. **含精確 $O(1/\log N)$ 項的 $(1 + \delta_I)\chi$ 上界**：  
   對任意 $\mathcal{N} \in [N, 2N)$，記 $t := \log\mathcal{N} \in [\log N, \log(2N))$。因 $\log(CU) \le 1.01 t + \frac{1}{6}\log N + 3.01\log 2 + 6.51\log r \le \frac{353}{300} t + 3.01\log 2 + 6.51\log r$ 且 $\log(W/C) \ge \frac{397}{300} t - 9.01\log 2 - 6.51\log r > 0$，分式 $t \mapsto \frac{\frac{353}{300} t + A_+}{\frac{397}{300} t - B_-}$（$A_+, B_- > 0$）對 $t$ 嚴格遞減，故最大值在 $t = \log N$ 處取到：
   \[
   (1 + \delta_I)\chi \;\le\; \frac{101}{100}\cdot \frac{\frac{353}{300}\log N + 3.01\log 2 + 6.51\log r}{\frac{397}{300}\log N - 9.01\log 2 - 6.51\log r}
   = \frac{35653}{39700} + \frac{300 \big(101(3.01\log 2 + 6.51\log r)\cdot\frac{397}{300} + 356.53(9.01\log 2 + 6.51\log r)\big)}{39700\big(\frac{397}{300}\log N - 9.01\log 2 - 6.51\log r\big)}.
   \]
   這裡漸近主值為精確有理數 $\frac{101}{100}\cdot\frac{353}{397} = \frac{35653}{39700} \approx 0.89806045$，距離 $\kappa - 1 = 1$ 有固定常數餘裕 $\frac{4047}{39700} > \frac{1}{10}$：
   - **使 $(1+\delta_I)\chi < 1$（$\eta \to 0^+$）的顯式條件**：解上述分式 $< 1$ 得
     \[
     \frac{4047}{30000}\log N > (9.01 + 1.01 \times 3.01)\log 2 + (6.51 + 1.01 \times 6.51)\log r = 12.0501\log 2 + 13.0851\log r.
     \]
     對 $r = 2$（Brocard 方程）：$\log N > \frac{30000}{4047} \times 25.1352\log 2 \approx 129.153 \implies N \ge e^{129.16} \approx 1.24 \times 10^{56}$（若對 $\mathcal{M} = \lfloor N^{1/6}\rfloor$ 直接代入精確值而非連續上界，門檻同樣位於 $10^{56} \sim 10^{57}$）。
   - **使 $(1+\delta_I)\chi \le 1 - \eta$（取固定正餘裕 $\eta = \frac{1}{20} = 0.05$，即 $(1+\delta_I)\chi \le 0.95$）的顯式條件**：解分式 $\le \frac{19}{20}$ 得
     \[
     \log N \ge \frac{15000}{1031}\big(11.5996\log 2 + 12.7596\log r\big)
     \]
     （因 $0.95 \times \frac{397}{300} - \frac{35653}{30000} = \frac{2062}{30000} = \frac{1031}{15000}$）。對 $r = 2$ 為 $\log N \ge 245.65 \implies$ **$N \ge 10^{107}$**；對一般 $r \ge 2$ 為 $\log N \ge 117 + 186\log r$（故 $\log N \ge 250 + 190\log r$ 綽綽有餘）。

2. **連同所有次主項（$\log c, \log u, \log w, \log(CU), \log b, (2N)^{\mathcal{M}}$, Robbins Stirling 項）的完整無 $o(1)$ 矛盾門檻 $N_0$**：  
   在 Proposition 2.2 證明中，將 Padé 下界
   \[
   \log\rho \ge -\log x - \chi\left(\frac{\log(M_1!)}{r} + \log w + \log c + \log b\right) - \log(8 c u C U)
   \]
   與 §5.1(9) 的顯式上界 $\log\rho < -2\log x + \mathcal{M}\log(2N) + \log\!\big(\frac{3C_0}{a}(\frac{r}{2})^{r-1}\big)$ 相減，矛盾條件 $\Delta_{\log\rho} := \log\rho_{\mathrm{lower}} - \log\rho_{\mathrm{upper}} > 0$ 完全展開為：
   \[
   \Delta_{\log\rho} \;\ge\; \underbrace{\frac{1 - (1+\delta_I)\chi}{r}\,\mathcal{N}\log\mathcal{N} - \frac{1 - 1.01\chi(1-\log 1.01)}{r}\,\mathcal{N}}_{\text{主正增益項 } \ge \frac{0.05}{r}N\log N - \frac{0.15}{r}N} \;-\; \underbrace{\Big((1+\chi)N^{5/6}\log(8rN) + O_r(N^{1/6}\log N) + \text{常數項}\Big)}_{\text{所有次主損失項總和}}.
   \]
   `verify_asymptotics_m4.py` 的 `check_full_contradiction_at_lnN` 將上式每一項（不省略任何常數）以 150 位精度直接核驗：
   - **Brocard 方程（$r = 2, s = 1, a = 1, C_0 = 1$）**：
     - 在 $N = 10^{56}$ 時，$(1+\delta_I)\chi$ 上界為 $1.000174 > 1$（尚未過界）；
     - 在 **$N \ge N_0(\text{Brocard}) := 10^{57}$** 時，$(1+\delta_I)\chi \le 0.998264 < 1$，且包含全部次主項與 $(2N)^{\mathcal{M}}$ 後的總矛盾餘裕 **$\Delta_{\log\rho} > 0.1039\, N > 0$ 嚴格為正**！（對固定 $\eta = 0.05$ 則對所有 **$N \ge 10^{107}$** 成立。）
   - **一般參數 $(r, s, a, C_0)$ 的統一顯式封閉門檻**：
     \[
     N_0(r, s, a, C_0) := \max\!\left(\left\lceil e^{250}\, r^{190} \right\rceil,\; \left\lceil 40\log(2s + 2a + 2C_0) \right\rceil^6\right) \;\le\; \max\!\left(10^{109} r^{190},\; \big(41\log(2s+2a+2C_0)\big)^6\right)
     \]
     對任意 $r \ge 2, s, a \in \N, C_0 > 0$（腳本已對高達 $r = 30$ 及極端高度 $C_0 = 10^{5000}$ 逐一驗證）同時保證 $(1+\delta_I)\chi \le 0.95$、Prop 2.4 所有不等式成立，且 $\Delta_{\log\rho} > 0$。

### 5.3 Proposition 2.4 六項不等式的顯式 $N$ 門檻（✅ 已完整驗證）

下表列出 Proposition 2.4（及 Lemma 3.2、Lemma 5.1）中每一項不等式在 $\kappa = 2, m = 4$ 下的**精確門檻**（Brocard 欄為 $r=2, s=1, a=1$；一般參數欄對任意 $r \ge 2, s, a \in \N$ 成立）：

| 序號 | 不等式 | 等價顯式條件（$m=4, \mathcal{M}=\lfloor N^{1/6}\rfloor$） | Brocard ($r=2,s=1,a=1$) 精確門檻 | 一般 $(r,s,a)$ 顯式充分門檻 |
| :---: | :--- | :--- | :--- | :--- |
| **1** | $T(1/n_0) \neq 0$（$n_0 \in [N, 2N)$） | $n_0 > \mathcal{M} \iff N > \lfloor N^{1/6}\rfloor$ | **$N \ge 2$**（僅 $N=1$ 時 $1 = \lfloor 1^{1/6}\rfloor$ 失敗） | **$N \ge 2$**（完全獨立於參數） |
| **2** | $\frac{4\mathcal{M}}{N} \le \frac{1}{2}$ | $8\lfloor N^{1/6}\rfloor \le N$ | **$N \ge 8$**（$1 \le N \le 7$ 失敗；$N=8$ 時 $8\times 1 \le 8$） | **$N \ge 8$**（完全獨立於參數） |
| **3** | $\deg\widetilde{\Delta}_S \le (m+2)D = 6D$（及 $\log(W/C) > 0$, $D \ge 13$） | Lemma 4.2 給 $\deg\widetilde{\Delta}_S \le 5D + 10\mathcal{M}$，故只需 $10\mathcal{M} \le D$（且分母 $\log(W/C) > 0$, $D \ge D_0 = 13$） | **$N \ge 3{,}390$**（$N=3388$ 起 $\log(W/C) > 0$ 且 $D_{\min} \ge 34{,}000 \gg 10\mathcal{M} = 30$） | **$N \ge \max(113 r^5,\; \lceil 10\log(2a/s)\rceil)$** |
| **4** | $a\mathcal{M} \le \delta_C D = \frac{1}{100}D$ | 一旦 $\deg\widetilde{\Delta}_S \le 6D$ 成立，由鴿籠得 $a \le \frac{6D}{600 N}\mathcal{M}^5 = \frac{D}{100 N}\mathcal{M}^5$，乘以 $\mathcal{M}$ 後因 $\mathcal{M}^6 = \lfloor N^{1/6}\rfloor^6 \le N$，**恆有 $a\mathcal{M} \le \frac{D}{100}\frac{\mathcal{M}^6}{N} \le \frac{1}{100}D$**！ | **$N \ge 3{,}390$**（一旦 $\deg\widetilde{\Delta}_S \le 6D$ 即**對所有 $N \ge 1$ 自動成立**，因 $\frac{6}{600} = \frac{1}{100}$ 無漸近誤差！） | 同左（一旦 $10\mathcal{M} \le D$ 即自動成立） |
| **5** | $D \le N$ | $1 + \frac{\mathcal{A}(\mathcal{N})}{\log(W/C)} \le N$（主階 $\frac{603}{397 r} N \le 0.76 N < N$，需 $\log(W/C)$ 吸收次主項 $N^{5/6}\log(4rN)$ 與常數偏移 $15.52\log 2$） | **$N \ge 2.9 \times 10^{14}$**（特別地 **$N \ge 10^{15}$**；在 $N=10^{14}$ 時 $D_{\max}/N \approx 1.031 > 1$，在 $N=10^{15}$ 時 $D_{\max}/N \approx 0.960 < 1$） | **$N \ge \max\!\big(\lceil e^{33} r^{26}\rceil,\, \lceil 6\log(4s/a)\rceil^6\big)$** |
| **6** | $a + m + 1 < N^{(m+1)\theta}$（即 $a + 5 < N^{5/6}$） | 由 $a \le \frac{D}{100 N}\mathcal{M}^5 \le \frac{D}{100 N} N^{5/6}$：當 $D \le N$（且 $N > (500/99)^{6/5} \approx 7.0$）時，$a + 5 \le \frac{1}{100} N^{5/6} + 5 < N^{5/6}$ 自動成立！ | **$N \ge 2.9 \times 10^{14}$**（透過論文路線 $D \le N$；若不借道 $D \le N$ 直接代 $a \le \frac{D}{100 N} N^{5/6}$，則 $N \ge 3{,}390$ 已滿足 $a + 5 < N^{5/6}$！） | 同上 |

### 5.4 Proposition 2.1 中 $(mr+1)$-tuple 鴿籠原理、$R \ll N/\mathcal{M} = N^{5/6}$ 與隱含常數（🔧 已將 §2 符號歸約自包含化）

1. **符號與定義域歸約（原稿 L171 `as in BPZ Remark 1.3`，已在 `paper_draft.tex` 展開為自包含論證）**：  
   對原方程 $s\cdot n! = P(x)$（$\deg P = r \ge 2, a_r \neq 0, s \in \Z \setminus \{0\}$）：
   - $x = 0$ 至多給出 1 個解 $n!$ = $P(0)/s$；
   - 將 $x \in \Z \setminus \{0\}$ 拆為兩組 $x \in \N$ 與 $-x \in \N$（後者以 $\widetilde{P}(y) := P(-y)$ 代換，次數仍為 $r$），故只需分別對 $P(x)$ 與 $P(-x)$ 計數 $x \in \N$ 的解並相加（常數乘 $2$）；
   - 對固定的 $(s, Q)$（$x \in \N$），若 $s$ 與首項係數 $q_r$ 異號，當 $x > 1 + \frac{1}{|q_r|}\sum_{j=0}^{r-1}|q_j|$ 時 $Q(x)$ 與 $q_r$ 同號，故與 $s\cdot n!$ 異號而無解，至多貢獻有限個有界 $x$（從而有界個 $n$，僅依賴 $(P, s)$）；若同號，同乘 $\operatorname{sgn}(s) \in \{\pm 1\}$ 即化為 $s > 0, q_r > 0$；
   - 若壓低多項式為純單項式（Definition 2.1），Erdős–Selfridge 定理保證全體 $n \ge 1$ 至多 2 解；否則經線性代換 $y = r q_r x + q_{r-1}$ 單射映射至 $|s' n! - a y^r| \le C_0 y^{r-2}$（$s', a \in \N, C_0 = C_0(P) > 0, y \in \N$，當 $N$ 超過僅依賴 $(P,s)$ 的有限門檻時 $y > 0$）。

2. **$(mr+1)$-tuple 分割、互斥長區間與模 $r$ 鴿籠**：  
   設 $[N, 2N)$ 中所有可容許整數嚴格遞增排列為 $N \le n_1 < n_2 < \dots < n_R < 2N$。在 $m = 4$ 下塊大小為 $4r + 1$。寫帶餘除法 $R = Q(4r+1) + r_0$（$0 \le r_0 \le 4r$），捨去末尾 $r_0 \le 4r$ 個元素後，將前 $Q(4r+1)$ 個元素切成 $Q$ 個互不相交的連續塊
   \[
   B_t := \big(n_{t(4r+1)+1},\, n_{t(4r+1)+2},\, \dots,\, n_{(t+1)(4r+1)}\big), \qquad 0 \le t \le Q - 1.
   \]
   - **寬塊（直徑 $> \mathcal{M}$）**：設 $B_t$ 滿足 $n_{(t+1)(4r+1)} - n_{t(4r+1)+1} > \mathcal{M}$，對應實半開區間 $I_t := [n_{t(4r+1)+1},\, n_{(t+1)(4r+1)}) \subset [N, 2N)$。因為對 $t < t'$ 有 $n_{(t+1)(4r+1)} < n_{t'(4r+1)+1}$，這類區間 $I_t$ **兩兩互不相交**，且每個長度 $|I_t| \ge \mathcal{M} + 1 > \mathcal{M}$。由 Lebesgue 測度可加性：
     \[
     (\#\{\text{寬塊 } t\}) \cdot (\mathcal{M} + 1) \le \sum_{t\text{ 寬}} |I_t| \le |[N, 2N - 1]| = N - 1 < N \implies \#\{\text{寬塊}\} < \frac{N}{\mathcal{M}},
     \]
     每個寬塊含 $4r + 1$ 個元素，故寬塊總貢獻 $< (4r+1)\frac{N}{\mathcal{M}}$。
   - **窄塊（直徑 $\le \mathcal{M}$）**：對每個直徑 $\le \mathcal{M}$ 的塊 $B_t$，其包含 $4r + 1 = m r + 1$ 個嚴格遞增整數，按模 $r$ 的 $r$ 個同餘類 $\{0, 1, \dots, r-1\}$ 分類。由鴿籠原理（若每類至多 $m = 4$ 個，總數 $\le 4r < 4r + 1$，矛盾），必存在某個同餘類含有至少 $m + 1 = 5$ 個元素 $n^{(4)} < n^{(3)} < n^{(2)} < n^{(1)} < n$。
     - 令 $\beta_i := n - n^{(i)}$（$1 \le i \le 4$）：因同餘模 $r$，故 $r \mid \beta_i$；因 $n^{(4)} < \dots < n$ 嚴格遞增，故 $r \le \beta_1 < \beta_2 < \beta_3 < \beta_4 = n - n^{(4)} \le n_{(t+1)(4r+1)} - n_{t(4r+1)+1} \le \mathcal{M}$。
     - **不同窄塊產生的見證頂點 $n$ 兩兩相異**：因 $n \in B_t$ 且不同塊 $B_t$ 互不相交，窄塊到五元組頂點 $(n; \beta_1, \dots, \beta_4)$ 的映射是**單射**！
     - 位移組 $(\beta_1, \dots, \beta_4)$ 的可能選取數為 $\binom{\lfloor \mathcal{M}/r \rfloor}{4} < \frac{\mathcal{M}^4}{24 r^4} \le \mathcal{M}^4$。

3. **短區間覆蓋數 $\le K_0 + 2 = 102$ 與 $\mathcal{M} = \lfloor N^{1/6}\rfloor \asymp N^{1/6}$ 的顯式常數**：
   - 短區間長度為 $L_I := \lfloor N / K_0 \rfloor = \lfloor N / 100 \rfloor$。當 **$N \ge 5{,}000$** 時，$L_I \ge \frac{N}{100} - \frac{99}{100}$，計算 $\frac{N}{L_I} \le \frac{100 N}{N - 99} = 100 + \frac{9900}{N - 99} \le 100 + \frac{9900}{4901} < 102.02$（直接檢查 $5000 \le N \le 5099$ 時 $L_I = 50$，$\lceil 5099/50\rceil = 102$；而 $N = 4999$ 時 $L_I = 49, \lceil 4999/49\rceil = 103$，故 $N \ge 5000$ 是 $\le 102$ 的精確門檻；論文寫的 $N \ge 2 K_0^2 = 20{,}000$ 更給出 $\lceil N/L_I \rceil \le 101 \le K_0 + 2 = 102$）。每個起點 $\mathcal{N}_u := N + u L_I$（$0 \le u < \lceil N/L_I \rceil \le 102$）皆滿足 $\mathcal{N}_u \in [N, 2N)$，聯集完整覆蓋 $[N, 2N)$。
   - **$\frac{N}{\mathcal{M}} < 2 N^{5/6}$ 對所有 $N \ge 1$ 無條件成立**：對**任意正整數 $N \ge 1$**，令 $\mathcal{M} = \lfloor N^{1/6}\rfloor \ge 1$，則 $N^{1/6} < \mathcal{M} + 1 \le 2\mathcal{M}$，故 $\mathcal{M} > \frac{1}{2} N^{1/6}$，從而 $\frac{N}{\mathcal{M}} < 2 N^{5/6}$！
   - 因此，對所有 $N \ge N_0(P, s)$（其中 $N_0(P, s)$ 由 §5.2 顯式給出且僅依賴 $(P, s)$），由 Proposition 2.2 得：
     \[
     R \le 4r + (4r+1)\frac{N}{\mathcal{M}} + (4r+1)\mathcal{M}^4 \cdot 102 \cdot \frac{600 N}{\mathcal{M}^5} \le \big(4r + 2(4r+1)(1 + 61{,}200)\big) N^{5/6} < 122{,}406\,(4r+1)\, N^{5/6}.
     \]
   - 對有限區間 $1 \le N < N_0(P, s)$，$[N, 2N)$ 中總整數個數為 $N \le N_0(P, s)^{1/6} N^{5/6}$。因此對**所有正整數 $N \ge 1$**（Theorem 1.1 的全稱量化範圍），取
     \[
     C(P, s) := C_{\text{sign-exc}}(P, s) + 2\max\!\Big(122{,}406\,(4r+1),\; N_0(P, s)^{1/6}\Big)
     \]
     （其中因子 $2$ 來自 $x > 0$ 與 $x < 0$ 兩分支相加，$C_{\text{sign-exc}}(P,s)$ 為 $x=0$ 或異號分支的有界有限解個數 $\le O_{P,s}(1)$），**完全只依賴 $(P, s)$ 而與 $N$ 無關**！

### 5.5 三項特別注意事項核驗（✅ 已完整驗證）

1. **Lemma 2.3 中 $x^{o(1)}$ 的實際量級與顯式併入**：  
   由 §5.1(9)，Lemma 2.3 中被記為 $x^{o(1)}$ 的精確因子不超過 $\frac{3C_0}{a}(\frac{r}{2})^{r-1}(2N)^{\mathcal{M}}$，其對數為
   \[
   \mathcal{M}\log(2N) + \log\!\left(\frac{3C_0}{a}\left(\frac{r}{2}\right)^{r-1}\right) \le N^{1/6}\log(2N) + O_{r,a,C_0}(1) = O(N^\theta \log N).
   \]
   相對主階 $\log x(n_0) \ge \frac{1}{r}(N\log N - N) + O_{r,s,a}(1) \asymp_r N\log N$，其比值為 $O_r(N^{-5/6})$（甚至遠小於 Padé 係數界 $\log u \asymp N^{5/6}\log N$ 的次主誤差比 $O_r(N^{-1/6})$！）。在 §5.2 的 $\Delta_{\log\rho}$ 中我們已將 $N^{1/6}\log(2N)$ 連同 $N^{5/6}\log(8rN)$ 全部顯式併入損失項，驗證其在 $N \ge 10^{57}$（Brocard）起完全被主正增益項 $\frac{4047}{39700 r} N\log N$ 壓過。
2. **$D$ 依賴於 $\mathcal{N}$ 但完全不依賴 $n_0$（邏輯非循環性）**：  
   檢查因果依賴鏈：
   - 先固定外部參數 $(r, s, a, C_0, N)$、短區間左端點 $\mathcal{N} \in [N, 2N)$ 與位移組 $(\beta_1, \dots, \beta_4)$；
   - Proposition 2.4 的 $c, C, u, U, w, W$ 與式 `(2.6)`
     \[
     D = 1 + \left\lfloor \frac{\log\!\big(b c w ((\mathcal{N} + \lfloor N/K_0\rfloor)!)^{1/r}\big)}{\log(W/C)} \right\rfloor
     \]
     中的每一個符號（$b, c, w, W, C, \mathcal{N}, N, K_0, r$）**在選取 $n_0$ 之前已完全確定為單一固定正整數**（例如在 $N = 10^{15}, \mathcal{N} = 1.3\times 10^{15}, r=2,s=1,a=1$ 時，`verify_asymptotics_m4.py` 算出精確整數 $D = 627{,}485{,}380{,}114{,}558 < N$）；
   - 用此固定 $D$ 調用 Lemma 3.2 構造出**同一組**初始多項式 $P_0, \dots, P_4 \in \Z[x]$ 與非零行列式多項式 $\widetilde{\Delta}_S(x) \in \Z[x] \setminus \{0\}$；
   - **在此之後**，才在短區間 $[\mathcal{N}, \mathcal{N}+\lfloor N/100\rfloor) \cap [N, 2N)$ 的 $> \frac{600 N}{\mathcal{M}^5}$ 個可容許整數 $n$ 中，選取使 $\ord_{x=1/n}\widetilde{\Delta}_S(x)$ 最小的那個 $n_0$；
   - 最後在 Prop 2.2 證明中，因為任意這樣的 $n_0$ 皆滿足 $n_0 < \mathcal{N} + \lfloor N/100\rfloor = M_1$（正整數階乘單調遞增：$n_0! \le M_1!$），故預先用 $M_1!$ 定義的同一個 $D$ 自動對事後選出的 $n_0$ 滿足 $(W/C)^D \ge b c w (M_1!)^{1/r} \ge b c w (n_0!)^{1/r} > 2 c w x(n_0)$！整條邏輯鏈嚴格單向無環。
3. **根重數和 $\le \deg\widetilde{\Delta}_S$ 的單射性前提**：  
   令 $\mathcal{A} \subseteq [\mathcal{N}, \mathcal{N}+\lfloor N/100\rfloor) \cap [N, 2N)$ 為可容許頂點集合，假設 $|\mathcal{A}| > \frac{A_0 N}{\mathcal{M}^{m+1}}$。映射 $\iota : \N \to \Q \subset \C$，$\iota(n) := 1/n$ 在正整數上嚴格遞減，故為**單射**：不同的 $n \neq n' \in \mathcal{A}$ 對應**兩兩相異**的有理點 $\alpha_n = 1/n \neq 1/n' = \alpha_{n'}$。對非零多項式 $\widetilde{\Delta}_S \in \Z[x] \setminus \{0\}$（Lemma 4.2），每個 $n \in \mathcal{A}$ 貢獻因子 $(x - 1/n)^{\ord_{x=1/n}\widetilde{\Delta}_S}$；因為這些線性因子在 $\Q[x]$ 中兩兩互質，其乘積整除 $\widetilde{\Delta}_S(x)$，比較次數得
   \[
   |\mathcal{A}| \cdot \min_{n \in \mathcal{A}} \ord_{x=1/n} \widetilde{\Delta}_S(x) \le \sum_{n \in \mathcal{A}} \ord_{x=1/n} \widetilde{\Delta}_S(x) \le \deg \widetilde{\Delta}_S \le (m+2)D,
   \]
   故必存在 $n_0 \in \mathcal{A}$ 使 $a = \ord_{x=1/n_0}\widetilde{\Delta}_S(x) \le \frac{(m+2)D}{|\mathcal{A}|} < \frac{(m+2)D}{A_0 N / \mathcal{M}^{m+1}}$。

---

## §6. Lean 4 + Mathlib（`v4.36.0`）形式化可行性評估

本儲存庫目前包含兩套 Lean 4 配置：根目錄的 `Brocard.lean`（純 Lean 4 核心、零外部依賴、零 `sorry`，已完成加權盒計數、參數表算術與支撐集限制線性型矛盾鏈），以及 `pade-lean/`（綁定 `leanprover/lean4:v4.36.0` 與 `mathlib4 @ v4.36.0`）。以下基於 **Mathlib4 `v4.36.0` 真實基礎設施現況**對 §1–§5 逐項評估形式化難度，並核實任務提示中的預期。

### 6.1 逐項難度評級與 Mathlib 基礎設施盤點

| 審核章節 | 內容摘要 | 字面（複分析）路線難度 | 代數重構路線難度 | Mathlib4 (`v4.36.0`) 既有基礎設施 | Mathlib4 (`v4.36.0`) 缺失基礎設施與瓶頸 |
| :--- | :--- | :---: | :---: | :--- | :--- |
| **§1** | Lemma 4.1：$\omega_0, \dots, \omega_m$ 在 $\C(x)$ 上線性獨立 | **高** | **中**（採 §1.5 `PowerSeries ℚ` 微分代數版） | `Mathlib.RingTheory.PowerSeries.Basic`、`PowerSeries.Derivative`、`Mathlib.Algebra.Polynomial.Roots`（`rootMultiplicity`）、`RatFunc` | **字面路線缺**：沿路徑之解析芽延拓（analytic continuation along paths）、多值分數冪單值化迴路同倫定理。<br>**§1.5 代數路線僅需自建**：$\Q[[x]]$ 中二項式級數 $(1-jx)^{-1/r}$ 滿足 $\omega' = A\omega$（約 120 行）與有理函數對數導數在 $x_0$ 處的極點留數等於 `orderOfVanishing`（約 150 行）。 |
| **§2.1** | Lemma 4.2：支撐集子行列式 $\widetilde{\Delta}_S \not\equiv 0$ | **高** | **中**（採 §2.1 附註形式 Wronskian 版） | `Mathlib.LinearAlgebra.Matrix.Determinant`、`LinearIndependent`（體 $\Q(x)$ 上極小相依列提取）、`Mathlib.Analysis.Analytic.IsolatedZeros`（實／複圓盤孤立零點恆等定理） | **字面路線缺**：複圓盤高階全純線性常微分方程 Cauchy 存在唯一性定理（Mathlib 的 Picard–Lindelöf 在 Banach 空間實時間區間 $t \in \R$ 上，未包裝複圓盤全純解空間維數 $= \mu$；即便只證 Taylor 單射性 $\dim \le \mu$，仍需在複圓盤上串接 `AnalyticOnNhd` 分數冪主枝全純性）。<br>**形式 Wronskian 路線僅需自建**：微分體 $\Q((x))$ 上 $W(u z_1,\dots,u z_q) = u^q W(z_1,\dots,z_q)$ 對 $q$ 歸納引理（約 180 行，零複分析！）。 |
| **§2.2** | Lemma 4.3：$P_i^{[k]}$ 歸納性質與 Cramer + $J$-歸納升秩至 $q$ | **中** | **中**（本身已是純多項式微分代數） | `Matrix.mul_adjugate` / `adjugate_mul`（Cramer 餘因子恆等式）、`Polynomial.derivative`、`Polynomial.rootMultiplicity` / 高階導數消失性質、`Matrix.rank` | 無底層缺口！唯一工程量在於管理雙指標遞推多項式族 $M_{J,t,\ell}, Q_{J,t,j} \in \Z[x]$ 的邊界指標（`Fin` vs `ℕ` 補零函數 `ℕ → ℤ[X]`）以及將 $\omega_{i_s}$ 線性獨立（作為模組假設或由 §1.5 輸入）轉為 $\Z[x]$ 矩陣左逆 $L B = I_q$（約 300–450 行）。 |
| **§3.1 & §3.2** | Lemma 5.1(1)(2)：Nagata 整性 $r^k P_i^{\langle k \rangle} \in \Z[x]$ 與 $1/n_0$ 分母整除 $r^k n_0^{D+k\mathcal{M}}$ | **中** | **中** | `Nat.Prime.multiplicity_factorial`（Legendre 公式）、`Nat.multinomial`（多項式係數整數性）、`Polynomial.iterate_derivative`、有理係數廣義二項式 `Ring.choose` | 需自建多因子乘積的高階導數多項 Leibniz 公式（對 `Finset.pi` 或弱組合求和，或改用對因子個數 $\beta_i - 1$ 的逐步二項 Leibniz 歸納——**重要技巧**：用二項 Leibniz 對 $\beta_i - 1$ 逐個乘入 $(1-jx)^{-1/r}$，完全不需在 Lean 中形式化 $m$-元多項式係數求和，可把代碼量從 ~600 行砍半至 ~250 行！）。 |
| **§3.3** | Lemma 5.1(3)：遷移矩陣 $c_{k,\ell}(x) \in \Z[x]$、$\det M(\alpha) = \prod \ell! \neq 0$ 與秩 $q$ 轉移 | **中（偏低）** | **中（偏低）** | `Matrix.det_of_lowerTriangular`（三角矩陣行列式等於對角線乘積）、`Nat.factorial_pos`、線性映射／矩陣左乘可逆陣保秩 | 需定義形式微分算子環或直接對多項式序列 $f \mapsto (\mathcal{L}_i^\ell f)_{\ell \ge 0}$ 用遞推關係證 $P_i^{[k]} = \sum_{\ell=0}^k \ell!\, c_{k,\ell} P_i^{\langle \ell \rangle}$（不需抽象算子代數，直接對函數序列雙重歸納僅約 150–200 行！）。 |
| **§3.4 & §3.5** | Lemma 5.1(4) 與 Prop 2.4(4)：$|P_i^{\langle k \rangle}(1/n_0)|$ 與 $|R^{\langle k_j \rangle}(1/n_0)|$ 實分析上界 | **中** | **中** | `tsum_geometric_of_lt_one` / 有限等比級數求和、`Nat.sum_range_choose`（$\sum_k \binom{v}{k} = 2^v$）、實冪函數單調性 | 實／有理數類型轉換（`ℕ → ℤ → ℚ → ℝ`）與無窮級數逐項求導（若在 $\R$ 上對收斂冪級數 $R(x)$ 求 $k_j$ 階導數，需調用 `HasFPowerSeriesOnBall` 高階導數 API；或將 $R^{\langle k_j \rangle}(1/n_0)$ 直接改用有限截斷 Taylor 餘項表達）。 |
| **§4** | Lemma 3.1（$b_\ell$ 分母與上界）及 Lemma 3.2 分析收尾（$p_{0,v} \in \Z$, $D_0 = 13$） | **低～中** | **低～中** | 模算術 `ZMod.unitOfCoprime`（直接對應我們在 §4.1 給出的 6 行 $ru \equiv 1 \pmod{p^e}$ 證明！）、`Nat.choose`、`PowerSeries.coeff_mul` | 幾乎無缺口！§4.1 新寫的 $ru \equiv 1 \pmod{p^e} \implies \prod(tr+1) \equiv r^k k!\binom{u+k-1}{k} \equiv 0 \pmod{p^e}$ 證明避開了 Kummer 進位定理，在 Lean 中只需 `ZMod (p ^ e)` 可逆元與 `Nat.factorial_mul_ascFactorial`（約 150–200 行）；$32(D+1)^2 \le 2^D$（$D \ge 13$）用 `decide` + 單步歸納不到 20 行。 |
| **§5** | 顯式 Stirling 對數界、Lemma 2.3 單位根分解、Prop 2.1 鴿籠與顯式 $N_0$ | **中** | **中** | `Mathlib.Analysis.SpecialFunctions.Stirling`（已具備 Stirling 公式與對數階乘上下界！）、`Complex.norm_exp` / 三角不等式、`Fintype.exists_lt_card_fiber_of_mul_lt_card`（模 $r$ 鴿籠） | 無理論缺口，主要為實數不等式鏈（`linarith` / `nlinarith` / `positivity` / `gcongr`）的算術工程量（約 400–600 行）。 |

### 6.2 對任務提示預期之核實結論

任務提示預期：
> 「Nagata 整性（§3.1）、遷移矩陣（§3.3）、Lemma 4.3 的代數歸納大概是『中』。monodromy（§1）和 ODE 解空間維數（§2.1）在 Mathlib 中很可能缺基礎設施，屬『高』。請核實這些預期，不要照抄。」

**核實結果**：
1. **預期在「照字面複分析證明形式化」下完全準確**：
   - §3.1（Nagata 整性）、§3.3（遷移矩陣，實際為「中偏低」）、§2.2（Lemma 4.3 代數歸納）確實均為**中**；
   - 若照 `paper_draft.tex` 的複分析路徑延拓證 §1、照全純線性 ODE 解空間維數 + 複變恆等定理證 §2.1，Mathlib4 (`v4.36.0`) 確實缺乏多值解析延拓／單值化 API 與複平面高階線性 ODE 解空間維數定理，兩者皆屬**高**。
2. **重要突破——透過代數重構可將 §1 與 §2.1 雙雙從「高」降為「中」**：
   - 論文中 $\omega_0, \dots, \omega_m$ 的線性獨立（Lemma 4.1）與 $\widetilde{\Delta}_S \not\equiv 0$（Lemma 4.2）**最終輸出的結論純粹是一個整係數多項式性質**（$\widetilde{\Delta}_S \in \Z[x] \setminus \{0\}$ 與 Lemma 4.3 中的 $\Z[x]$ 多項式恆等式），複分析只是中間跳板！
   - 若改採本報告 **§1.5 的 $\Q[[x]]$ 對數導數極小支撐歸納法** + **§2.1 附註的 $\Q((x))$ 形式 Wronskian 歸納法**，整條 Lemma 4.1 $\to$ Lemma 4.2 $\to$ Lemma 4.3 $\to$ Lemma 5.1(1)–(3) 非零秩鏈條**連一個複數 $\C$ 或一個開圓盤都不需要**，100% 在 `Polynomial ℚ`、`RatFunc ℚ`、`PowerSeries ℚ`、`LaurentSeries ℚ` 內完成，難度全部降為**中**！

### 6.3 推薦下一步最值得優先形式化的 1–2 項

1. **第一優先（投資報酬率最高、立即可開工）：§3.3 遷移矩陣 $c_{k,\ell}(x)$ + §2.2 Lemma 4.3 的代數升秩鏈（將 $\omega_i$ 線性獨立先抽為乾淨的輸入假設 `h_indep`）**
   - **理由**：這兩步是連接「已形式化的初始 Padé 構造／支撐集線性代數矛盾鏈（`Brocard.lean` / `SupportRestricted.lean`）」與「微分算子非零性」的純代數核心橋樑，在 Mathlib4 中零基礎設施缺口（只需 `Polynomial ℤ`、`Matrix.adjugate`、`Matrix.det_of_lowerTriangular`），預計合計 450–600 行即可零 `sorry` 完成，並將未形式化缺口精確壓縮到單一介面假設 `h_indep`。
2. **第二優先（攻克全文最核心算術引理）：§4.1 + §3.1 Nagata 整性 $r^k P_i^{\langle k \rangle}(x) \in \Z[x]$**
   - **理由**：這是本次審核前原稿唯一大幅依賴 `verbatim from BPZ` 的算術核心。採用本報告 §4.1 的 6 行 `ZMod (p ^ e)` 二項分母證明，搭配「對因子個數 $\beta_i - 1$ 作逐步二項 Leibniz 歸納（取代直接展開多元多項式求和）」的證明架構，在 Mathlib4 中預計 350–450 行即可完整形式化 $r^k P_i^{\langle k \rangle} \in \Z[x]$ 與分母界 $r^k n_0^{D+k\mathcal{M}}$。完成此兩項後，再補上約 450 行的 `PowerSeries ℚ` 版 §1.5 + 形式 Wronskian 版 §2.1，即可將整個 Siegel–Nagata 非零秩定理鏈從頭到尾在 Lean 4 中完全形式化！
