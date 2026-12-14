# 平移視窗寬窄元組排斥方法之結構下界障礙與 $r = 2$ Kummer 冪次坍縮分析

本技術筆記針對多項式—階乘丟番圖方程 $s \cdot n! = P(x)$（特別是 Brocard–Ramanujan 方程 $n! + 1 = x^2$ 對應之 $r = 2, d = 2$ 情形）中基於二進區間平移視窗 $M = \lfloor N^\theta \rfloor$ 的寬窄 $(k+1)$-元組排斥方法，給出嚴格的方法類別定義、無條件下界障礙定理與 $r = 2$ 時 Kummer 單項式坍縮的具體代數機制。本文所有核心不等式、Erdős–Turán 模拋物線 Sidon 集構造與 $r = 2$ 形式冪級數線性相關反例均已在 Lean 4（Mathlib `v4.36.0`）模組 `PadeLean/RepulsionBarriers.lean` 中完成零 `sorry` 端到端形式化驗證。

## 1. 方法類別的精確定義：平移視窗 $M = \lfloor N^\theta \rfloor$ 寬窄元組排斥論證

設 $r \ge 2$ 為首項次數（或 Tschirnhaus 消去後的主冪次），$N \ge 1$ 為二進尺度參數，$A \subseteq [N, 2N) \cap \mathbb{N}$ 為待估計的容許解指標集。在固定模 $r$ 同餘類（或按模 $r$ 分成至多 $r$ 個子集 $A_c = \{n \in A : n \equiv c \pmod r\}$）並固定平移重數 $k \ge 1$ 與視窗參數 $M > 0$（通常取 $M = \lfloor c_0 N^\theta \rfloor$，$0 < \theta < 1$）後，**平移視窗寬窄 $(k+1)$-元組排斥論證**由以下兩個結構部件組成：

1. **序列區塊之寬窄分解（Wide/Narrow Block Decomposition）**：
   將同餘子集 $A_c$ 的元素按嚴格遞增順序排列為 $n_1 < n_2 < \dots < n_{|A_c|}$，並按長度 $k + 1$ 切分為不相交連續區塊
   $$B_u := \bigl(n_{u(k+1)+1},\, n_{u(k+1)+2},\, \dots,\, n_{(u+1)(k+1)}\bigr), \qquad 0 \le u < \Bigl\lfloor \frac{|A_c|}{k+1} \Bigr\rfloor,$$
   外加至多 $k$ 個尾端餘項（在 `Prop21EndToEnd.lean` 等實作中亦可先在長度 $(k r + 1)$ 區塊內用鴿籠原理抽取同餘 $(k+1)$-子元組，其漸近包絡完全相同）。對每個區塊 $B_u$，以其最大元 $n_{\mathrm{top}}(u) = n_{(u+1)(k+1)}$ 為錨點，定義後向平移向量
   $$\boldsymbol{\beta}(u) = (\beta_1, \dots, \beta_k) \in \mathbb{N}^k, \qquad \beta_i := n_{(u+1)(k+1)} - n_{(u+1)(k+1)-i} \quad (1 \le \beta_1 < \beta_2 < \dots < \beta_k).$$
   據此將所有區塊劃分為兩類：
   - **寬區塊（Wide blocks）**：最大跨度 $\beta_k > M$。由於相異寬區塊對應的區間 $[n_{u(k+1)+1},\, n_{(u+1)(k+1)}]$ 互不相交且各自長度超過 $M$，而所有元素皆位於長度為 $N$ 的二進區間 $[N, 2N)$ 內，寬區塊總數 $W_{\mathrm{wide}}$ 滿足確定性幾何上界
     $$W_{\mathrm{wide}} \cdot (M + 1) \le N \implies W_{\mathrm{wide}} \le \frac{N}{M}.$$
   - **窄區塊（Narrow blocks）**：所有平移分量皆落入視窗 $1 \le \beta_1 < \dots < \beta_k \le M$（特別地 $\boldsymbol{\beta}(u) \in [1, M]^k$）。不同窄區塊具有互異的最大錨點 $n_{\mathrm{top}}(u) \in A_c$，且對每個 $1 \le i \le k$ 均有 $n_{\mathrm{top}}(u) - \beta_i \in A_c$。

2. **局部平移纖維排斥上界（Per-Shift Fiber Repulsion Bound）**：
   對任意正整數平移向量 $\boldsymbol{\beta} = (\beta_1, \dots, \beta_k) \in \mathbb{N}^k$（其中 $\beta_1 \ge 1$），定義 $A$ 在平移 $\boldsymbol{\beta}$ 下的局部平移纖維為
   $$\mathcal{F}_{\boldsymbol{\beta}}(A) := \bigl\{n \in A : \forall i \in \{1, \dots, k\},\ n - \beta_i \in A\bigr\}, \qquad T_{\boldsymbol{\beta}}(A) := \bigl|\mathcal{F}_{\boldsymbol{\beta}}(A)\bigr|.$$
   若某個丟番圖逼近或微分代數機制（例如單中心有理點 $z_0 = 1/n_0$ 上針對階乘商級數 $\omega_{\beta_i}(z) = \prod_{j=1}^{\beta_i - 1}(1 - jz)^{-1/r}$ 的 Padé／Jet-Padé 逼近系統與 Wronskian 非奇異子矩陣估計）對視窗 $[1, M]^k$ 內的每個合格平移向量給出一致排斥上界
   $$\max_{\boldsymbol{\beta} \in [1, M]^k,\, \beta_1 \ge 1} T_{\boldsymbol{\beta}}(A_c) \le R_{\max},$$
   則對所有可能平移向量求和（粗糙上界 $\#[1, M]^k = M^k$，嚴格遞增子集上界 $\binom{M}{k} \le \frac{M^k}{k!}$）後，得到總數上界泛函
   $$|A| \le r k + r(k + 1)\Bigl(\frac{N}{M} + M^k R_{\max}\Bigr).$$

凡僅透過「固定模 $r$ 同餘類條件」與「視窗 $[1, M]^k$ 內逐平移纖維上界 $T_{\boldsymbol{\beta}}(A_c) \le R_{\max}$ 對 $\boldsymbol{\beta}$ 獨立求和」來控制 $|A|$ 的論證，即屬於本筆記所稱之**平移視窗寬窄元組排斥方法類別**。倉庫中目前已形式化之主計數上界——包含 `paper_draft.tex` 定理 1.1 中 $r \ge 2$ 之 $O_{P,s}(N^{5/6})$〔狀態：Lean 端到端，`PadeLean.theorem_1_1_main`〕，以及 `paper_jet_kummer.tex` 中 $r \ge 4$ 之 $O_{P,s}(N^{4/5})$（定理 1.1，`PadeLean.poly_factorial_r_ge_4_bound_4_5`）、稀疏缺項 $d \ge 3$ 之 $O_{P,s}(N^{3/4})$（定理 1.2(i)，`PadeLean.sparse_poly_factorial_d_ge_3_bound_3_4`）與稀疏缺項 $d \ge 7$ 之 $O_{P,s}(N^{2/3})$（定理 1.2(ii)，`PadeLean.sparse_poly_factorial_d_ge_7_bound_2_3`）〔以上皆為 Lean 端到端主計數定理〕，連同 `JetEndToEnd.lean` 中未納入精簡版論文之 $r = 3$ 條件化約 $O_{P,s}(N^{401/500})$〔狀態：Lean 有條件（顯式排斥假設 `hrep3`）〕——均運作於此寬窄計數骨架之上。

## 2. $N^{1/2 - o(1)}$ 下界障礙定理與 Nagata 視窗上限證明

本節從兩個互補層面證明上述方法類別存在不可逾越的結構下界：第一，只要單一平移纖維容許至少一個元組（$R_{\max} \ge 1$），寬窄求和泛函在代數上恆不低於 $N^{k/(k+1)} \ge N^{1/2}$；第二，即便完全不計多項式求值誤差、假設在**一切**視窗尺度下均達到最強非空排斥 $T_{\boldsymbol{\beta}}(S) \le 1$，區間 $[N, 2N)$ 的單一模 $r$ 同餘類內仍真實存在基數為 $\Omega_r(N^{1/2})$ 的顯式容許集；第三，在實際單中心 Padé／Wronskian 逼近中，由於兩點核零點重數的存在與 Nagata 微分算子 $T(z)^a$ 的分母膨脹，$R_{\max}$ 甚至無法降至 $O(1)$，而是被迫滿足 $R_{\max} \gg M$，從而將視窗進一步鎖定於 $\theta \le \frac{1}{k+2}$（對應上界 $\ge N^{2/3}$，非稀疏 $d = 2$ 下 $\ge N^{4/5}$）。

### 2.1 機制 A：寬窄元組和泛函的代數下界

**定理 2.1（對應 Lean 定理 `PadeLean.wide_narrow_sum_ge_rpow` 與 `PadeLean.wide_narrow_sum_ge_sqrt`，狀態：結構／障礙引理（Lean 4））**
設 $k, N \in \mathbb{N}$ 滿足 $k \ge 1, N \ge 1$，且實數 $M > 0, R_{\max} \ge 1$。則對任意視窗選擇 $M$，均有
$$\frac{N}{M} + M^k R_{\max} \ge N^{\frac{k}{k+1}} \ge N^{1/2}.$$

**證明**：
令臨界平衡尺度為 $M_0 := N^{\frac{1}{k+1}} > 0$。分兩種情形討論：
1. 若 $M \ge M_0$：由於 $R_{\max} \ge 1$ 且 $\frac{N}{M} > 0$，窄區塊項單獨給出
   $$\frac{N}{M} + M^k R_{\max} \ge M^k \ge M_0^k = \bigl(N^{\frac{1}{k+1}}\bigr)^k = N^{\frac{k}{k+1}}.$$
2. 若 $0 < M < M_0$：由於 $M^k R_{\max} > 0$，寬區塊項單獨給出
   $$\frac{N}{M} + M^k R_{\max} \ge \frac{N}{M_0} = N^{1 - \frac{1}{k+1}} = N^{\frac{k}{k+1}}.$$

又當 $k \ge 1$ 時，有 $2k \ge k + 1$，故指數滿足 $\frac{k}{k+1} \ge \frac{1}{2}$。因底數 $N \ge 1$，由實冪函數對指數的單調性即得 $N^{\frac{k}{k+1}} \ge N^{1/2}$。證畢。

若保留嚴格遞增平移組合數因子 $\binom{M}{k} \le \frac{M^k}{k!}$，泛函 $\frac{N}{M} + \frac{M^k}{k!} R_{\max}$（$R_{\max} \ge 1$）在最優點 $M_* = (k! N)^{1/(k+1)}$ 處達到最小值 $(1 + k^{-1})(k!)^{-1/(k+1)} N^{k/(k+1)}$。即便允許元組階數 $k = k(N)$ 隨 $N \to \infty$ 緩慢增長，對固定 $k$ 恆有下界 $\Omega_k(N^{k/(k+1)}) \ge \Omega_k(N^{1/2})$；即使忽略 $k$ 增長帶來的組合常數爆炸（如前項係數 $(k r + 1)$ 與 Padé 矩陣維數依賴常數），單是寬項 $\frac{N}{M}$ 與最窄對偶界在組合層面亦無法突破 $N^{1/2 - o(1)}$，如下節顯式集合構造所證實。

### 2.2 機制 B：Erdős–Turán (1941) 模拋物線 Sidon 顯式見證集

為排除「藉由精細組合分桶或同時跨越多個視窗尺度即可從 $T_{\boldsymbol{\beta}}(A) \le 1$ 推出 $o(N^{1/2})$」的可能性，我們採用 Erdős 與 Turán（1941）的經典模拋物線 Sidon 集構造，將其嵌入區間 $[N, 2N)$ 內的單一模 $r$ 同餘類。

對任意正整數 $p, j \in \mathbb{N}$，定義映射
$$f_p(j) := 2 p j + (j^2 \bmod p),$$
其中 $j^2 \bmod p \in \{0, 1, \dots, p - 1\}$ 為標準歐幾里得餘數。對給定尺度 $N$、模數 $r \ge 1$ 與奇質數 $p > 2$，定義有限整數集
$$S_{N,r,p} := \bigl\{N + r \cdot f_p(j) : 0 \le j < p\bigr\}.$$

**定理 2.2（Sidon 正差唯一性與全域排斥，對應 `PadeLean.erdosTuranFn_diff_inj`、`PadeLean.erdosTuranSidonSet_shift_fiber_card_le_one`、`PadeLean.shift_repulsion_sqrt_lower_barrier`，狀態：結構／障礙引理（Lean 4））**
1. **嚴格單調性與落點同餘性**：對任意 $p \ge 1, r \ge 1$，$f_p$ 在 $\mathbb{N}$ 上嚴格遞增，故 $|S_{N,r,p}| = p$，且每個 $n \in S_{N,r,p}$ 均滿足 $n \equiv N \pmod r$。若進一步有 $2 r p^2 \le N$，則對所有 $0 \le j < p$ 均有 $f_p(j) \le 2p(p-1) + (p-1) < 2p^2$，從而 $S_{N,r,p} \subseteq [N, 2N)$。
2. **正差唯一性（Sidon 性質）**：設 $p > 2$ 為奇質數。若 $0 \le i_1 < j_1 < p$ 且 $0 \le i_2 < j_2 < p$ 滿足
   $$f_p(j_1) - f_p(i_1) = f_p(j_2) - f_p(i_2),$$
   則必有 $i_1 = i_2$ 且 $j_1 = j_2$。
3. **無視窗限制的全域平移排斥 $\le 1$**：對任意 $N \ge 1, r \ge 1$、奇質數 $p > 2$、**任意**元組重數 $k \ge 1$ 及**任意**平移向量 $\boldsymbol{\beta} = (\beta_1, \dots, \beta_k) \in \mathbb{N}^k$（僅需 $\beta_1 \ge 1$，完全不限制 $\beta_i$ 的上界 $M$），恆有
   $$T_{\boldsymbol{\beta}}(S_{N,r,p}) = \#\bigl\{n \in S_{N,r,p} : \forall i \in \{1, \dots, k\},\ n - \beta_i \in S_{N,r,p}\bigr\} \le 1.$$
4. **漸近 $\Omega_r(N^{1/2})$ 下界見證集**：對任意 $r \ge 1$ 及任意 $N \ge 72 r$，存在子集 $S \subseteq [N, 2N)$ 落在單一同餘類 $N \bmod r$ 中，對一切 $k \ge 1$ 與一切滿足 $\beta_1 \ge 1$ 的平移向量 $\boldsymbol{\beta}$ 均滿足 $T_{\boldsymbol{\beta}}(S) \le 1$，且其基數滿足顯式下界
   $$|S| \ge \frac{1}{4\sqrt{2r}}\, N^{1/2}.$$

**證明**：
先證 (2)。將等式 $f_p(j_1) - f_p(i_1) = f_p(j_2) - f_p(i_2)$ 在 $\mathbb{Z}$ 中展開並移項得
$$2p\bigl((j_1 - i_1) - (j_2 - i_2)\bigr) = \bigl((j_2^2 \bmod p) - (i_2^2 \bmod p)\bigr) - \bigl((j_1^2 \bmod p) - (i_1^2 \bmod p)\bigr).$$
因每個餘數項皆位於 $[0, p - 1]$，上式右端嚴格落在開區間 $(-2p, 2p)$ 內；而左端為 $2p$ 的整數倍，故必有 $(j_1 - i_1) - (j_2 - i_2) = 0$。記共同步長為 $d := j_1 - i_1 = j_2 - i_2$，由 $0 \le i_1 < j_1 < p$ 知 $1 \le d < p$，且 $j_1 = i_1 + d,\, j_2 = i_2 + d$。將左端為零代回得餘數差相等：
$$(j_1^2 \bmod p) - (i_1^2 \bmod p) = (j_2^2 \bmod p) - (i_2^2 \bmod p),$$
故模 $p$ 同餘式 $(j_1^2 - i_1^2) - (j_2^2 - i_2^2) \equiv 0 \pmod p$ 成立。代入 $j_1 = i_1 + d$ 與 $j_2 = i_2 + d$，多項式恆等變形直接消去二次項：
$$(i_1 + d)^2 - i_1^2 - \bigl((i_2 + d)^2 - i_2^2\bigr) = (2 i_1 d + d^2) - (2 i_2 d + d^2) = 2 d (i_1 - i_2).$$
因此 $p \mid 2 d (i_1 - i_2)$。因 $p > 2$ 為奇質數且 $1 \le d < p$，故 $p \nmid 2$ 且 $p \nmid d$；由質數整除性質（歐幾里得引理）得 $p \mid |i_1 - i_2|$。但 $0 \le i_1, i_2 < p$ 蘊含 $|i_1 - i_2| < p$，故 $|i_1 - i_2| = 0$，即 $i_1 = i_2$，從而 $j_1 = i_1 + d = i_2 + d = j_2$。

次證 (3)。設 $n_1, n_2 \in \mathcal{F}_{\boldsymbol{\beta}}(S_{N,r,p})$。僅取第一個分量 $\beta_1 \ge 1$，即有 $n_1, n_2 \in S_{N,r,p}$ 且 $n_1 - \beta_1, n_2 - \beta_1 \in S_{N,r,p}$（注意因 $N \ge 1$，$S_{N,r,p}$ 的所有元素均 $\ge N \ge 1$，故自然數截斷減法不會退化為 $0$，必有 $\beta_1 < n_1, n_2$）。寫 $n_t = N + r f_p(j_t)$ 與 $n_t - \beta_1 = N + r f_p(i_t)$（$t \in \{1, 2\}$），由 $\beta_1 \ge 1$ 及 $f_p$ 的嚴格單調性知 $0 \le i_t < j_t < p$，且
$$r\bigl(f_p(j_1) - f_p(i_1)\bigr) = \beta_1 = r\bigl(f_p(j_2) - f_p(i_2)\bigr).$$
消去 $r \ge 1$ 後套用 (2) 即得 $j_1 = j_2$，故 $n_1 = n_2$，證得 $|\mathcal{F}_{\boldsymbol{\beta}}(S_{N,r,p})| \le 1$。

最後證 (4)。令 $q := \lfloor N / (2r) \rfloor$，$s := \lfloor \sqrt{q} \rfloor$，$m := \lfloor s / 2 \rfloor$。當 $N \ge 72 r$ 時，$q \ge 36$，$s \ge 6$，$m \ge 3$。對 $m \ge 3$ 應用 Bertrand 假設（Mathlib `Nat.exists_prime_lt_and_le_two_mul`），存在質數 $p$ 滿足 $m < p \le 2m \le s$。因 $p \ge m + 1 \ge 4 > 2$，$p$ 為奇質數；且 $2 r p^2 \le 2 r s^2 \le 2 r q \le N$，故 $S := S_{N,r,p} \subseteq [N, 2N)$。另一方面，由 $2p \ge 2(m+1) \ge s + 1$ 知 $4p^2 \ge (s+1)^2 \ge q + 1$，結合 $N < 2r(q + 1)$ 得 $N \le 8 r p^2 \le 32 r p^2$，兩邊開方即得 $|S| = p \ge \frac{1}{4\sqrt{2r}} N^{1/2}$。證畢。

### 2.3 為何單中心 Padé／Wronskian 論證無法先驗取 $R_{\max} = 0$，以及 Nagata 分母視窗鎖定

定理 2.1 與定理 2.2 表明：在寬窄框架內，若要獲得 $o(N^{1/2})$ 上界，唯一邏輯途徑是在某個視窗 $M \gg N^{1/2 + \varepsilon}$ 內對所有（或幾乎所有）平移向量證明**嚴格空纖維** $R_{\max} = 0$（或對二元對偶平移證明 $|A - A| \cap [1, M]$ 幾乎處處為空）。然而，單中心 Padé／Jet-Padé Wronskian 排斥架構受制於以下三重障礙，不僅無法取 $R_{\max} = 0$，甚至連 $R_{\max} = O(1)$ 都無法在寬視窗下達成：

1. **單點無排斥性（$R_{\max} \ge 1$ 為單中心論證之固有底線）**：
   單中心排斥論證的第一步是在非空纖維 $\mathcal{F}_{\boldsymbol{\beta}}(A_c)$ 中選取一個展開中心 $n_0 \in \mathcal{F}_{\boldsymbol{\beta}}(A_c)$（對應有理求值點 $z_0 = 1/n_0$），利用 $n_0$ 處有理逼近矩陣的非奇異性與另一個相異解點 $n_1 \in \mathcal{F}_{\boldsymbol{\beta}}(A_c) \setminus \{n_0\}$（或同一纖維內多個解點提供的交叉代數約束）構造非零整數並比較上下界。當 $|\mathcal{F}_{\boldsymbol{\beta}}(A_c)| = 1$ 時，纖維僅含中心點自身，不存在跨點逼近矛盾（若在單點 $n_0$ 處僅憑自身階乘商關係即可導出矛盾，則該論證實為無需任何平移對的單解高度超越性下界，已超出多點排斥方法範疇）。

2. **兩點 Padé 核零點重數銳度（線性代數維數計算，狀態：僅紙面）**：
   即便考慮單一中心 $\alpha = 1/n_0$ 上的 Wronskian 多項式 $\widetilde{\Delta}(z)$，亦不能先驗假設其在給定有理點 $z = 1/n_0$ 處不為零（即不能假設零點重數 $a(n_0) := \operatorname{ord}_{1/n_0}\widetilde{\Delta} = 0$）。事實上，在總消零階為 $(q + \varepsilon_0) D$ 的 Padé 線性系統中，若額外要求逼近形式在固定有理點 $z = 1/n_0$ 處具有高階消失，線性代數維數計算顯示在 Padé 核內可構造非零多項式組，使得對應 Wronskian 在 $z = 1/n_0$ 的零點重數達到 $\operatorname{ord}_{1/n_0}\widetilde{\Delta} \ge \varepsilon_0 D - 1 \ge 1$。因此，單中心方法無法針對單一指定點保證低階求值非奇異，而必須在纖維 $\mathcal{F}_{\boldsymbol{\beta}}(A_c)$ 的所有點上對全局次數界 $\sum_{n \in \mathcal{F}_{\boldsymbol{\beta}}(A_c)} \operatorname{ord}_{1/n}\widetilde{\Delta} \le \deg \widetilde{\Delta} \le C_{\deg} D$ 施用鴿籠原理，選取重數滿足
   $$a(n_0) \le \frac{C_{\deg} D}{\bigl|\mathcal{F}_{\boldsymbol{\beta}}(A_c)\bigr|}$$
   的低重數中心 $n_0$（參見 `AsymptoticClosure.lean` 之 `prop24_exists_low_multiplicity_point`）。

3. **Nagata 微分算子 $T(z)^a$ 分母膨脹將視窗鎖死於 $\theta \le \frac{1}{k+2}$**：
   為在重數為 $a = a(n_0)$ 的中心 $z_0 = 1/n_0$ 處提取 $q \times q$ 滿秩子矩陣（參見 `DetNonzero.lean` 之 `lemma51_full_rank_submatrix`），必須對原始 Padé 行向量作用最高達 $u \le a + q - 1$ 階的 Nagata 微分算子 $\mathcal{D}^{\langle u \rangle} = \frac{T(z)^u}{u!}\frac{d^u}{dz^u}$，其中清除對數導數極點的多項式
   $$T(z) = r \prod_{j=1}^M (1 - jz) \in \mathbb{Z}[z]$$
   次數恰好為 $\deg T = M$。每增加一階微分 $u \mapsto u + 1$，在有理點 $z_0 = 1/n_0$ 處求值的公分母即乘入一個因子 $n_0^M$，致使第 $u$ 階求值的整數化公分母達到 $Z \asymp r^{u} n_0^{D + u M} \asymp N^{D + a M + O(M)}$（參見 `NagataIntegrality.lean` 之 `prop24_common_denom_Z`）。在高度—餘項不等式 $1/Z \le \text{誤差上界}$ 中，主逼近增益僅為 $N^{-\ell_0 D}$（其中 $\ell_0 > 0$ 為固定常數）；若要避免分母膨脹因子 $N^{a M}$ 抵消主增益，必須要求 $a M \le c_0 D$（$c_0 > 0$ 為小於 $\ell_0$ 的正常數）。結合鴿籠估計 $a \le C_{\deg} D / R_{\max}$，此條件迫使排斥閾值滿足線性下界
   $$R_{\max} \ge \frac{C_{\deg}}{c_0}\, M.$$

將此 Nagata 耦合約束 $R_{\max} \ge c_1 M$（正規化後對應 $R_{\max} \ge M$）代回寬窄求和泛函，立即將指數底線從 $N^{1/2}$ 推高至 $N^{2/3}$（非稀疏 $d = 2$ 下更推高至 $N^{4/5}$）：

**定理 2.3（Nagata 微分分母視窗上限，對應 `PadeLean.nagata_coupled_wide_narrow_ge_rpow`、`PadeLean.nagata_coupled_wide_narrow_ge_two_thirds`、`PadeLean.nagata_window_ceiling_ge_two_thirds`、`PadeLean.nagata_window_ceiling_d2_ge_four_fifths`，狀態：結構／障礙引理（Lean 4））**
1. 對任意 $k \in \mathbb{N}$、$N \ge 1$ 及實數 $M > 0, R_{\max} \ge M$，恆有
   $$\frac{N}{M} + M^k R_{\max} \ge N^{\frac{k+1}{k+2}},$$
   且當 $k \ge 1$ 時，$\frac{N}{M} + M^k R_{\max} \ge N^{2/3}$。
2. 等價地，若視窗指數 $\theta \in \mathbb{R}$ 受平衡條件 $M^{k+2} \ll N$ 限制而滿足 $\theta \le \frac{1}{k+2}$，則：
   - 對任意 $k \ge 1$，有 $1 - \theta \ge \frac{2}{3} > \frac{1}{2}$；
   - 對任意 $k \ge 3$（非稀疏 $d = 2$ 多項式情形下，$k \in \{1, 2\}$ 均無法滿足 Padé 逼近間隙條件 $\chi < 1$，故至少需取 $k = 3$），有 $1 - \theta \ge \frac{4}{5}$。

## 3. $r = 2$ 時 Kummer 冪次坍縮的具體例子

在 `JetKummerBreakthrough.lean` 與 `paper_jet_kummer.tex` 中，突破單線性基 $\{1, \omega_{\beta_1}, \dots, \omega_{\beta_k}\}$ 效率瓶頸的關鍵代數工具是引入高次多變數 Kummer 單項式
$$\Phi_{\mathbf{e}}(z) := \prod_{i=1}^k \omega_{\beta_i}(z)^{e_i} \in \mathbb{Q}[[z]], \qquad \omega_{\beta}(z) := \prod_{j=1}^{\beta - 1} (1 - jz)^{-1/r}$$
（在 Lean 程式碼中以 $B_i = \beta_i - 1 \ge 1$ 索引，記作 `kummerSeries r B e`，其中 `omegaSeries r B` 為 $\prod_{j=1}^B (1 - jX)^{-1/r}$）。定理 `PadeLean.kummer_monomial_lin_indep`（狀態：Lean 端到端）證明：對任意互異正平移與滿足 $0 \le e_i \le r - 1$ 的指數組，單項式族 $\{\Phi_{\mathbf{e}}(z)\}$ 在 $\mathbb{Q}[z]$ 上線性無關。此局部單值群（monodromy）條件 $e_i < r$ 並非技術贅設，而是精確的充要邊界：當 $r = 2$（恰為經典 Brocard 方程 $n! + 1 = x^2$ 之次數）時，任何含 $e_i \ge 2$ 的高次冪均發生有理多項式坍縮。

### 3.1 基本平方坍縮恆等式與奇偶方體投影

當 $r = 2$ 時，每個單因子級數 `factorSeries 2 j` $= (1 - jz)^{-1/2}$ 在 `PowerSeries ℚ` 中滿足精確恆等式 $(1 - jz)\bigl((1 - jz)^{-1/2}\bigr)^2 = 1$（`PowerSeriesBridge.lean` 之 `denomFactor_mul_factorSeries_pow`）。對 $1 \le j \le \beta - 1$ 連乘即得：

**定理 3.1（$r = 2$ Kummer 平方多項式恆等式與奇偶坍縮，對應 `PadeLean.r2_kummer_square_poly_relation` 與 `PadeLean.r2_kummerSeries_parity_collapse`，狀態：結構／障礙引理（Lean 4））**
1. 對任意平移整數 $\beta \ge 2$（令 $B = \beta - 1 \ge 1$，定義清除多項式 $f_\beta(z) := \prod_{j=1}^{\beta - 1} (1 - jz) \in \mathbb{Q}[z]$），在形式冪級數環 $\mathbb{Q}[[z]]$ 中恆有
   $$f_\beta(z)\, \omega_\beta(z)^2 = 1.$$
2. 對任意 $k \ge 1$、任意平移組 $\boldsymbol{\beta} = (\beta_1, \dots, \beta_k)$（$B_i = \beta_i - 1$）及任意指數向量 $\mathbf{e} = (e_1, \dots, e_k) \in \mathbb{N}^k$，定義非零多項式（常數項為 $1$）
   $$P_{\mathbf{e}}(z) := \prod_{i=1}^k f_{\beta_i}(z)^{\lfloor e_i / 2 \rfloor} \in \mathbb{Q}[z] \setminus \{0\},$$
   則恆有
   $$P_{\mathbf{e}}(z)\, \Phi_{\mathbf{e}}(z) = \Phi_{\mathbf{e} \bmod 2}(z), \qquad \mathbf{e} \bmod 2 := (e_1 \bmod 2, \dots, e_k \bmod 2) \in \{0, 1\}^k.$$
   因此，對固定 $k$ 個平移，不論總次數上限 $L$ 取多大，所有 Kummer 單項式在有理函數體 $\mathbb{Q}(z)$ 上張成的線性空間恆落入無平方奇偶方體子空間
   $$\mathcal{V}_{k}^{(r=2)} := \operatorname{span}_{\mathbb{Q}(z)}\Bigl\{\prod_{i \in I} \omega_{\beta_i}(z) : I \subseteq \{1, \dots, k\}\Bigr\}, \qquad \dim_{\mathbb{Q}(z)} \mathcal{V}_{k}^{(r=2)} = 2^k.$$
   特別地，任意超過 $2^k$ 個單項式的族在 $\mathbb{Q}[z]$ 上必然線性相關（對應 `PadeLean.r2_kummer_lin_dep_of_card_gt_two_pow`）。

### 3.2 具體例子一：單平移 $k = 1$（$\beta_1 = 2$ 與 $\beta_1 = 4$ 模曲線 $X_0(24)$ 二次域閉包）

取單平移 $k = 1$：
- **最小平移 $\beta_1 = 2$（$B_1 = 1$）**：此時 $\omega_2(z) = (1 - z)^{-1/2}$，$f_2(z) = 1 - z$。二階冪集合 $\{1, \omega_2(z), \omega_2(z)^2\}$ 在 $r \ge 3$ 時由 `single_shift_kummer_power_lin_indep` 保證 $\mathbb{Q}[z]$-線性無關，但在 $r = 2$ 時直接滿足非平凡三項多項式零關係
  $$(-1) \cdot 1 + 0 \cdot \omega_2(z) + (1 - z) \cdot \omega_2(z)^2 = 0 \in \mathbb{Q}[[z]].$$
  此反例在 Lean 中已形式化為 `PadeLean.r2_k1_three_monomials_lin_dep`（狀態：結構／障礙引理（Lean 4））。更一般地，對任意 $m \ge 1$，$(1 - z)^m \omega_2(z)^{2m} = 1$ 且 $(1 - z)^m \omega_2(z)^{2m+1} = \omega_2(z)$，整個單平移冪塔 $\{1, \omega_2, \omega_2^2, \dots, \omega_2^L\}$ 在 $\mathbb{Q}(z)$ 上的秩恆為 $2$。
- **偶平移 $\beta_1 = 4$（$B_1 = 3$）**：此時 $\omega_4(z) = \bigl((1 - z)(1 - 2z)(1 - 3z)\bigr)^{-1/2}$，$f_4(z) = (1 - z)(1 - 2z)(1 - 3z)$ 為三次無平方多項式，滿足
  $$f_4(z)\, \omega_4(z)^2 - 1 = 0.$$
  代數曲線 $y^2 = f_4(z)$ 為光滑射影虧格 $1$ 橢圓曲線，雙有理等價於導體 $24$ 的模曲線 $X_0(24)$（LMFDB 標號 `24a1`）。儘管虧格由 $\beta_1 = 2$ 時的有理曲線 $g = 0$ 上升為 $g = 1$，使單一逼近對 $(1, \omega_4)$ 的 Padé 多項式係數高度呈現線性 $4$-撓／Pell 型行為（狀態：僅紙面筆記；有限代數 Pell 恆等式見 `Brocard.elliptic_X0_24_four_torsion_pell_id`），其在函數體 $\mathbb{Q}(z)(\omega_4)$ 中的擴張次數仍僅為 $[\mathbb{Q}(z)(\omega_4) : \mathbb{Q}(z)] = 2$。因此對所有 $L \ge 2$，$\{1, \omega_4, \dots, \omega_4^L\}$ 仍坍縮於二維空間 $\mathbb{Q}(z) \oplus \mathbb{Q}(z)\omega_4$，無法像 $r \ge L + 1$ 的高葉數 Kummer 覆蓋那樣提供 $L + 1$ 個線性無關分支來放大有效消失階。

### 3.3 具體例子二：三平移 $k = 3$ 二次與三次多變數 Jet-Padé（$\boldsymbol{\beta} = (2, 4, 6)$）

取三組具體偶平移 $\boldsymbol{\beta} = (\beta_1, \beta_2, \beta_3) = (2, 4, 6)$（對應 Lean 參數 $B = (1, 3, 5)$），記
$$f_2(z) = 1 - z, \qquad f_4(z) = \prod_{j=1}^3 (1 - jz), \qquad f_6(z) = \prod_{j=1}^5 (1 - jz).$$

1. **二次多變數 Jet-Padé（$L = 2$，$10$ 個單項式坍縮為秩 $7$）**：
   二次總次數指數集 $\mathcal{E}_{3,2} = \{\mathbf{e} \in \mathbb{N}^3 : e_1 + e_2 + e_3 \le 2\}$（即 `JetKummerBreakthrough.lean` 中之 `quadraticJet10Exponents`）共有 $\binom{3+2}{2} = 10$ 個單項式：
   - 零次層（$1$ 項）：$1$；
   - 一次層（$3$ 項）：$\omega_2,\, \omega_4,\, \omega_6$；
   - 二次頂層（$6$ 項）：三個純平方項 $\omega_2^2,\, \omega_4^2,\, \omega_6^2$ 與三個混合乘積項 $\omega_2\omega_4,\, \omega_2\omega_6,\, \omega_4\omega_6$。

   當 $r \ge 3$ 時，定理 `PadeLean.quadratic_jet_10_monomials_lin_indep_r_ge_3`（狀態：Lean 端到端）證明這 $10$ 個級數在 $\mathbb{Q}[z]$ 上線性無關，頂層 $6$ 個獨立二次單項式在輔助多項式構造中提供關鍵的高消零階槓桿，從而在 $d = 2, r \ge 3$ 下將指數降至 $O_{P,s}(N^{401/500})$〔狀態：Lean 有條件（`hrep3`）〕（突破 $N^{5/6}$）。

   然而當 $r = 2$ 時，三個純平方項同時在 $\mathbb{Q}[z]$ 上坍縮回常數項 $1$：
   $$f_2(z)\omega_2(z)^2 - 1 = 0, \qquad f_4(z)\omega_4(z)^2 - 1 = 0, \qquad f_6(z)\omega_6(z)^2 - 1 = 0.$$
   這在 $10$ 個基底向量間直接產生 $3$ 個線性無關的 $\mathbb{Q}[z]$-零關係（因此對應的 $10 \times 10$ Wronskian 多項式恆等於零，$\widetilde{\Delta}(z) \equiv 0$）。在 Lean 模組 `PadeLean/RepulsionBarriers.lean` 中，引理 `PadeLean.r2_quadratic_jet_10_monomials_lin_dep`（狀態：結構／障礙引理（Lean 4），亦於 `paper_jet_kummer.tex` Remark 1.3 引用）對任意滿足 $B_i \ge 1$ 的三元組 $B : \operatorname{Fin} 3 \to \mathbb{N}$ 嚴格證明了 `quadratic_jet_10_monomials_lin_indep_r_ge_3` 在 $r = 2$ 時的否定命題：存在非全零多項式組 $U : \operatorname{Fin} 10 \to \mathbb{Q}[X]$ 使得
   $$\sum_{s \in \operatorname{Fin} 10} U_s(X)\, \Phi_{\mathrm{quadraticJet10Exponents}(s)}(X) = 0.$$
   剔除三個純平方冗餘項後，$\mathcal{E}_{3,2}$ 僅剩 $7$ 個無平方單項式 $\{1, \omega_2, \omega_4, \omega_6, \omega_2\omega_4, \omega_2\omega_6, \omega_4\omega_6\}$，頂層自由單項式數由 $6$ 減半至 $3$。

2. **三次多變數 Jet-Padé（$L = 3$，$20$ 個單項式坍縮為秩 $8$）**：
   三次總次數指數集 $\mathcal{E}_{3,3} = \{\mathbf{e} \in \mathbb{N}^3 : e_1 + e_2 + e_3 \le 3\}$ 共有 $\binom{3+3}{3} = 20$ 個單項式（在 $r \ge 4$ 時全部 $\mathbb{Q}[z]$-線性無關，頂層 $|\mathbf{e}| = 3$ 含 $10$ 個自由單項式，支撐 $r \ge 4$ 之 $O_{P,s}(N^{4/5})$ 界〔狀態：Lean 端到端，`PadeLean.poly_factorial_r_ge_4_bound_4_5`〕）。當 $r = 2$ 時，除前述 $3$ 個純平方關係外，頂層 $10$ 個三次單項式中有 $9$ 個含偶次因子或三次因子而坍縮至低階項：
   - 三個純立方項坍縮至一次層：$f_2(z)\omega_2^3 - \omega_2 = 0$，$f_4(z)\omega_4^3 - \omega_4 = 0$，$f_6(z)\omega_6^3 - \omega_6 = 0$；
   - 六個平方乘一次項亦坍縮至一次層：$f_i(z)\omega_i^2\omega_j - \omega_j = 0$（$i \ne j \in \{2, 4, 6\}$）。

   整個 $20$ 元集 $\mathcal{E}_{3,3}$ 經有理多項式縮併後恰好飽和於維數 $2^3 = 8$ 的無平方方體基底 $\{1, \omega_2, \omega_4, \omega_6, \omega_2\omega_4, \omega_2\omega_6, \omega_4\omega_6, \omega_2\omega_4\omega_6\}$（此線性相關性亦直接由 `PadeLean.r2_kummer_lin_dep_of_card_gt_two_pow` 在 $2^3 = 8 < 20$ 下給出），產生 $20 - 8 = 12$ 個獨立 $\mathbb{Q}[z]$-零關係，頂層（$|\mathbf{e}| = 3$）自由維數由 $10$ 劇降至 $1$（僅剩唯一三線性乘積 $\omega_2\omega_4\omega_6$）。

3. **對 Siegel–Minkowski 視窗指數 $\theta_{\mathrm{Mink}}$ 的定量影響**：
   在多變數 Jet-Padé 與無平方多線性 Padé 系統中（對照 `paper_jet_kummer.tex` 定理 1.1），要在虧格間隙 $d = 2$ 下透過逐層三角消去（triangular tier elimination）獲得正的對數無關餘項斜率並壓低有效比值 $\chi < d - 1 = 1$，頂層自由單項式數 $M_{\mathrm{top}}$ 決定了可在同一次數預算 $D$ 下額外施加的消失階增益 $\varepsilon_0$：
   - 當 $r \ge 3, k = 3, L = 2$ 時，$10$ 個獨立單項式中頂層佔 $6$ 項，提供充足自由度使最優權重下達到 $\theta = \frac{99}{500} > \frac{1}{6}$（條件化約見 `JetEndToEnd.lean` 之 `hrep3`）；當 $r \ge 4, k = 3, L = 3$ 時，$20$ 個獨立單項式中頂層佔 $10$ 項，使 $\theta$ 無條件達到 Nagata 視窗天花板 $\frac{1}{5} = 0.20$（`paper_jet_kummer.tex` 定理 1.1，`PadeLean.poly_factorial_r_ge_4_bound_4_5`）。
   - 反之，當 $r = 2, k = 3$ 時，有效基底被鎖定在最多 $2^3 = 8$ 個無平方單項式內（$L = 2$ 時秩為 $7$，頂層僅 $3$ 項；$L \ge 3$ 時秩封頂於 $8$，三階頂層僅 $1$ 項）。在 $d = 2$ 的分層消去約束下，每消去一層含 $\omega_{\beta_i}$ 的分支需消耗一次多變數 Leibniz–Nagata 偏微分與對應的高度代價，而僅餘 $3$ 個二次無平方項與 $1$ 個三次無平方項所提供的消失階比值 $\varepsilon_0$ 不足以在 $k = 3$ 下補償三層消去的係數高度增長，致使所得有效 Minkowski 視窗指數 $\theta_{\mathrm{Mink}}$ 跌落至嚴格小於 $\frac{1}{6}$（即不如 $k = 4, L = 1$ 線性 $5$ 單項式系統 $\{1, \omega_{\beta_1}, \omega_{\beta_2}, \omega_{\beta_3}, \omega_{\beta_4}\}$ 在 `Theorem11Main.lean` 中已端到端證明的 $\theta = \frac{1}{6}$、上界 $O_{P,s}(N^{5/6})$）。若在 $r = 2$ 下欲僅靠無平方多線性基 $\{0,1\}^k$ 推進近次方指數，必須將平移個數 $k$ 大幅增加以擴大 $2^k$ 維方體空間的集中層（大 $k$ 多線性漸近計算〔狀態：僅紙面筆記，未納入精簡版 `paper_jet_kummer.tex`；參數算術見 `Theorems12To15.lean`〕，且對 $d = 2$ 仍受制於第 2 節證明的寬窄／Nagata 結構下界）。

## 4. `PadeLean/RepulsionBarriers.lean` 形式化定理對照表

下表彙整本次在 `pade-lean/PadeLean/RepulsionBarriers.lean` 中完成形式化之主要定理、數學內容與三級狀態標籤（所有定理均通過 `#print axioms` 審計，僅依賴標準公理子集 `[propext, Classical.choice, Quot.sound]`，且經 `set_option pp.numericTypes true` 核驗所有有理指數均為 `ℝ` 型別）：

| Lean 4 定理名稱 | 對應數學命題摘要 | 驗證狀態 |
| :--- | :--- | :--- |
| `PadeLean.wide_narrow_sum_ge_rpow` | 對 $k \ge 1, N \ge 1, M > 0, R_{\max} \ge 1$，$\frac{N}{M} + M^k R_{\max} \ge N^{k/(k+1)}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.wide_narrow_sum_ge_sqrt` | 對 $k \ge 1, N \ge 1, M > 0, R_{\max} \ge 1$，$\frac{N}{M} + M^k R_{\max} \ge N^{1/2}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.nagata_coupled_wide_narrow_ge_rpow` | 當 $R_{\max} \ge M > 0$ 時，$\frac{N}{M} + M^k R_{\max} \ge N^{(k+1)/(k+2)}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.nagata_coupled_wide_narrow_ge_two_thirds` | 對 $k \ge 1, N \ge 1, R_{\max} \ge M > 0$，$\frac{N}{M} + M^k R_{\max} \ge N^{2/3}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.erdosTuranFn_strictMono` | $p \ge 1$ 時，$f_p(j) = 2pj + (j^2 \bmod p)$ 在 $\mathbb{N}$ 上嚴格遞增 | 結構／障礙引理（Lean 4） |
| `PadeLean.erdosTuranSidonSet_card` | $r \ge 1, p \ge 1$ 時，$|S_{N,r,p}| = p$ | 結構／障礙引理（Lean 4） |
| `PadeLean.erdosTuranSidonSet_subset_Ico` | $2 r p^2 \le N$ 時，$S_{N,r,p} \subseteq [N, 2N)$（且 `erdosTuranSidonSet_mod_eq` 證 $n \equiv N \pmod r$） | 結構／障礙引理（Lean 4） |
| `PadeLean.erdosTuranFn_diff_inj` | 奇質數 $p > 2$ 時，$0 \le i < j < p$ 上的正差 $f_p(j) - f_p(i)$ 唯一決定 $(i, j)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.erdosTuranSidonSet_shift_fiber_card_le_one` | 對一切 $k \ge 1$ 及一切 $\beta_0 \ge 1$ 的平移組（無視窗上限），$T_{\boldsymbol{\beta}}(S_{N,r,p}) \le 1$ | 結構／障礙引理（Lean 4） |
| `PadeLean.shift_repulsion_sqrt_lower_barrier` | 對 $r \ge 1, N \ge 72r$，存在單一同餘類 $S \subseteq [N, 2N)$ 滿足全域 $T_{\boldsymbol{\beta}}(S) \le 1$ 且 $|S| \ge \frac{1}{4\sqrt{2r}} N^{1/2}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.nagata_window_ceiling_ge_two_thirds` | 對 $k \ge 1$ 及 $\theta \le \frac{1}{k+2}$，有 $1 - \theta \ge \frac{2}{3}$ 且 $1 - \theta > \frac{1}{2}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.nagata_window_ceiling_d2_ge_four_fifths` | 對 $k \ge 3$ 及 $\theta \le \frac{1}{k+2}$，有 $1 - \theta \ge \frac{4}{5}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.r2_kummer_square_poly_relation` | 對 $\beta \ge 2$，$\bigl(\prod_{j=1}^{\beta-1}(1 - jX)\bigr) \cdot \text{kummerSeries } 2\ ![\beta - 1]\ ![2] = 1$ | 結構／障礙引理（Lean 4） |
| `PadeLean.r2_kummerSeries_parity_collapse` | $r = 2$ 時任意多變數 Kummer 單項式經非零多項式乘積坍縮至 $\mathbf{e} \bmod 2 \in \{0,1\}^k$ | 結構／障礙引理（Lean 4） |
| `PadeLean.r2_kummer_lin_dep_of_card_gt_two_pow` | $r = 2$ 時任意 $q > 2^k$ 個 $k$-平移 Kummer 單項式必在 $\mathbb{Q}[X]$ 上線性相關 | 結構／障礙引理（Lean 4） |
| `PadeLean.r2_k1_three_monomials_lin_dep` | $r = 2, k = 1, B \ge 1$ 時，$\{1, \omega_B, \omega_B^2\}$ 在 $\mathbb{Q}[X]$ 上線性相關 | 結構／障礙引理（Lean 4） |
| `PadeLean.r2_quadratic_jet_10_monomials_lin_dep` | $r = 2, k = 3$ 時，$10$ 個二次 Jet-Padé 單項式對任意正平移均在 $\mathbb{Q}[X]$ 上線性相關 | 結構／障礙引理（Lean 4） |

## 5. 廣義 Pell 排斥路線之 $k = 0$ 單位冪次坍縮與耦合 $S$-單位超立方體最大割下界

除第 1 至 3 節分析的微分代數 Padé／Kummer 路線外，針對經典 Brocard 方程 $n! + 1 = x^2$（$r = 2$）尚有一條直接利用階乘具體算術形狀的代數數論路線：設 $n - \beta \ge 4$ 與 $n$ 同時為解，$y^2 = (n - \beta)! + 1$，$x^2 = n! + 1$，記降階乘積 $\Pi_\beta(n) := \prod_{j=0}^{\beta - 1}(n - j)$，則 $(x, y)$ 滿足廣義 Pell 方程
$$x^2 - \Pi_\beta(n)\, y^2 = 1 - \Pi_\beta(n)$$
（對應 `PadeLean.brocard_pair_pell_eq`，狀態：結構／障礙引理（Lean 4））。在固定偶數小平移 $\beta \in \{2, 4\}$ 時，$\Pi_2(n) = n(n - 1)$ 與 $\Pi_4(n) = n(n-1)(n-2)(n-3)$ 屬於有理多項式 Richaud–Degert／模曲線 $X_0(24)$ $4$-撓族，其基本單位調節子僅具對數高度 $\log\varepsilon_{\Pi_\beta(n)} = \Theta(\beta\log n)$，迫使單位冪次 $k \asymp \frac{n\log n}{\beta\log n} = \Theta(n)$ 落入巨型線性區間，進而可結合大素因子線性化同餘產生矛盾（參見 `Brocard.richaud_degert_gap2_unit_id`、`Brocard.richaud_degert_gap4_unit_id`）。

本節總結將此廣義 Pell 路線推廣至增長平移視窗 $\beta \le N^\theta$（$0 < \theta < 1$）及 $s$-元組解簇 $(n_0 < n_1 < \dots < n_{s-1})$ 時所遭遇的三重結構障礙，並給出其代數與組合核心在 `PadeLean/PellBetaBarriers.lean` 中的「結構／障礙引理」形式化對照（完整數值實驗見 `post56_research/pell_beta_growth/REPORT_pell_beta_growth.md`、`probe_pell_beta_growth.py` 與 `probe_triple_pell.py`）。

### 5.1 超橢圓非撓性、$k = 0$ 單位冪次坍縮與主軌道 GCD 分裂充要定理

1. **超橢圓非撓性與 $k = 0$ 坍縮〔狀態：僅紙面，`probe_pell_beta_growth.py` 驗證〕**：
   由 Erdős–Selfridge（1975）定理，$\beta \ge 2$ 時 $\Pi_\beta(n)$ 絕非完全平方數。對偶數 $\beta = 2g \ge 6$，超橢圓曲線 $Y^2 = \Pi_{2g}(X)$ 虧格為 $g - 1 \ge 2$，無窮遠除子類 $[(\infty_+) - (\infty_-)]$ 不再為撓點（在 $\mathbb{F}_p((X^{-1}))$ 中對 $13 \le p \le 59$ 取最小多項式 Pell 次數之 $\operatorname{lcm}$，由 $\beta = 2, 4$ 的 $1, 2$ 躍升至 $\beta = 6, 8, 10, 12$ 的 $1{,}260,\; 65{,}520,\; 1.59 \times 10^{12},\; 2.82 \times 10^{16}$）。在整數特化下，對 $\beta \ge 5$（自 $n \ge 10$ 起）及大 $n$ 之 $\beta = 3$（雙生質數端點見證 $n = 3{,}559$，$\log\varepsilon = 30{,}973.70 > 2\log y = 25{,}524.26$），基本單位調節子 $\log\varepsilon_{\Pi_\beta(n)} \asymp \sqrt{\Pi_{\mathrm{sf}}(n)} / h$ 超越階乘對數高度 $2\log y = \log((n - \beta)!)$。一旦 $\log\varepsilon_{\Pi_\beta(n)} > 2\log y + \log 4$，Nagell 基本種子界 $\sqrt{(U_1 + 1)/2}$ 直接覆蓋 $y$，迫使 Pell 單位冪次坍縮為 **$k = 0$**：單位群 $\mathbb{Z}[\sqrt{\Pi_\beta(n)}]^\times$ 在非主種子上退化為恆等作用。同時，區間 $(n - \beta, n]$ 內的質數 $p = (n - \beta) + k_p$ 經 Wilson 定理給出的同餘式 $(k_p - 1)!(y^2 - 1) \equiv (-1)^{k_p} \pmod p$ 與上端變數 $x$ 完全解耦，退化為單點解 $(n - \beta)! + 1 = y^2$ 的二次剩餘篩法問題（已形式化為 `PadeLean.brocard_window_prime_wilson_qr_decoupling`〔狀態：結構／障礙引理（Lean 4）〕）。

2. **互質四分拆、主軌道充要定理與罕見寬間距質數排除引理〔狀態：結構／障礙引理（Lean 4），`PadeLean/PellBetaBarriers.lean`〕**：
   令 $x = 2A + 1$，$y = 2a + 1$。由 $A(A + 1) = \Pi_\beta(n)\,a(a + 1)$ 及互質分裂引理（`PadeLean.brocard_pair_gcd_splitting`），存在正整數 $d_1 d_2 = \Pi_\beta(n)$（$\gcd(d_1, d_2) = 1$）與**兩兩互質**的四元組 $(u_1, u_2, v_1, v_2)$ 使得
   $$A = d_1 u_1 u_2, \quad A + 1 = d_2 v_1 v_2, \quad a = u_1 v_1, \quad a + 1 = u_2 v_2,$$
   且二次型因子 $\delta_1 := d_1 u_2^2 - d_2 v_1^2$、$\delta_2 := d_2 v_2^2 - d_1 u_1^2$ 滿足 $\delta_1 \ge 1,\; \delta_2 \ge 1,\; \delta_1 \delta_2 = \Pi_\beta(n) - 1$ 與精確乘積守恆不等式 $(\Pi_\beta(n) - 1) a(a + 1) < (A + 1)^2$（`PadeLean.cramer_delta_identities`、`PadeLean.cramer_delta_pos_and_conservation`）。
   - **主軌道充要判準（`PadeLean.principal_orbit_iff_delta_min_eq_one_of_even`）**：當 $2 \mid \Pi_\beta(n)$（涵蓋一切 $\beta \ge 2$ 及偶數 $n$ 之 $\beta = 1$）時，$(x, y)$ 落於主種子 $(\mp 1, 1)$ 的範數 $+1$ 單位軌道**當且僅當** $\delta_1 = 1 \lor \delta_2 = 1$（任意奇偶性下必有 $\delta_1 \in \{1, 2\} \lor \delta_2 \in \{1, 2\}$，見 `PadeLean.delta_dvd_two_of_principal_orbit`）。
   - **寬間距 $\beta \ge \lceil n/2 \rceil$ 無條件質數 $\Pi_\beta(n) - 1$ 排除定理（`PadeLean.wide_gap_brocard_pair_prime_pim1_impossible`）**：對一切滿足 $4 \le n - \beta$ 且 $n \le 2\beta$ 的指標對，恆有 $9\bigl((n - \beta)! + 1\bigr) < 4\Pi_\beta(n)$（`PadeLean.wide_gap_nine_factorial_lt_four_fallingProd`），故無條件強制 $\delta_1 \ge 2$ 且 $\delta_2 \ge 2$（`PadeLean.wide_gap_brocard_pair_min_delta_gt_one`）；特別地，只要 $\Pi_\beta(n) - 1$ 為質數，$(n - \beta, n)$ 即無條件不可能同時為 Brocard 解。然而在窄視窗 $\beta = \lfloor N^\theta \rfloor$（$0 < \theta < 1$）下，$\Pi_\beta(n) - 1$ 為質數或半質數的密度按 Bateman–Horn／Selberg 篩法尺度 $O\bigl(\frac{(\log\beta)(\log\log N)}{\beta\log N}\bigr) = O(N^{-\theta}\log\log N) \to 0$ 衰減〔狀態：僅紙面〕，無法單獨覆蓋正密度平移對。

### 5.2 $s$-元組解簇之 $2^s$ 維互質分拆與超立方體最大割 $\mu(s) > 1/4$ 指數障礙

將成對四分拆推廣至 $s \ge 2$ 個靠近的假設解 $4 \le n_0 < n_1 < \dots < n_{s-1}$（其中 $y_r = 2 a_r + 1$，$a_r(a_r + 1) = n_r! / 4$）：對基底階乘素數集 $\{p \le n_0\}$，按每個質數整除 $a_r$（記為位元 $0$）或 $a_r + 1$（記為位元 $1$），將 $n_0! / 4$ 唯一分解為超立方體 $\{0, 1\}^s$ 上 $2^s$ 個兩兩互質的正整數因子 $w_{\mathbf{b}}$（$\mathbf{b} \in \{0, 1\}^s$）。例如唯一已知的 Brown 三元組 $(4, 5, 7)$（$s = 3, n_0 = 4$）對應八分拆 $w_{011} = 2,\; w_{111} = 3$，其餘六項 $w_{ijk} = 1$。

1. **三解赤道六邊形 $C_6$ 躍遷（$\frac{1}{2} \to \frac{1}{3}$）與一般 $s$-立方體最大割極小極大比 $\mu(s) > \frac{1}{4}$**：
   對任意一對指標 $0 \le i < j < s$，耦合 Cramer 消去與第 5.1 節雙邊下界無條件給出兩條有效 Kunrui Yu（2007）$p$-進位對數線性形式，分別覆蓋超立方體切集 $H_{ij}^{(10)} = \{\mathbf{b} \in \{0,1\}^s : b_i = 1, b_j = 0\}$ 與 $H_{ij}^{(01)} = \{\mathbf{b} \in \{0,1\}^s : b_i = 0, b_j = 1\}$（注意全零頂點 $0^s$ 與全一頂點 $1^s$ 從不進入任何成對切集！）。記每個頂點素數塊的對數權重為 $L_{\mathbf{b}} \ge 0$，$L_{\mathrm{tot}} = \sum_{\mathbf{b} \in \{0,1\}^s} L_{\mathbf{b}}$：
   - 當 $s = 2$ 時，$2$ 個有效切集 $\{10\}, \{01\}$ 互不相交，最壞分佈給出最小權重比 $\mu(2) = \frac{1}{2}$。
   - 當 **$s = 3$** 時，剔除兩極 $\{000, 111\}$ 後的 $6$ 個赤道頂點組成六邊形環 $C_6$（`100 - 101 - 001 - 011 - 010 - 110 - 100`），$6$ 個有效切集恰為 $C_6$ 的 $6$ 條邊！因每頂點恰屬於 $2$ 條邊，$6$ 條邊權重總和為 $2(L_{\mathrm{tot}} - L_{000} - L_{111}) \le 2 L_{\mathrm{tot}}$，故必有一條邊的權重 $\le \frac{1}{3} L_{\mathrm{tot}}$（對應 `PadeLean.equatorial_six_cycle_third_bound`，狀態：結構／障礙引理（Lean 4）），且此上界由 $C_6$ 最大獨立集 $\{100, 001, 010\}$ 均分權重 $1/3$ 精確達到（由此對 Stewart–Tijdeman–Yu 常數 $2 \to 3$ 的啟發式／解析推估屬於**僅紙面筆記，未經外部超越數論專家核查，不納入正式投稿論文**）。
   - 對**任意 $s \ge 2$**，由座標置換對稱性，將總權重均勻集中於中間 Hamming 層 $|\mathbf{b}| = \lfloor s/2 \rfloor$ 時，全部 $s(s - 1)$ 個有序成對切集具有完全相同的權重比
     $$\mu(s) \;=\; \frac{\lfloor s / 2 \rfloor\,\lceil s / 2 \rceil}{s(s - 1)} \;>\; \frac{1}{4}$$
     （對應 `PadeLean.hypercube_max_cut_gt_quarter`，狀態：結構／障礙引理（Lean 4）；例如 $\mu(2) = \frac{1}{2},\; \mu(3) = \mu(4) = \frac{1}{3},\; \mu(5) = \mu(6) = \frac{3}{10},\; \lim_{s \to \infty} \mu(s) = \frac{1}{4}$）。這在組合上嚴格證明：**即便假設存在任意大常數個數 $s$ 的密集 Brocard 解簇，成對與多元耦合 $S$-單位方程所能壓縮的素因子基底比例亦永遠被超立方體最大割密度鎖死在 $> \frac{1}{4}\pi(n_0)$ 之上**（在 $n = 10^{15}$ 時，Yu $p$-進位上界 $\ln(\mathrm{RHS})$ 僅由 $s = 2$ 的 $1.65 \times 10^{14}$ 降至 $s = 3$ 的 $1.10 \times 10^{14}$ 並在 $s \to \infty$ 處飽和於地板值 $8.24 \times 10^{13}$，仍遠高於目標精度 $37.36$）；而在阿基米德多項式型 Lang–Waldschmidt 條件框架下，成對乘積守恆律對臨界常數 $1/2 \to 1$ 的紙面推估對 $s \ge 3$ 亦不再進一步增長〔**僅紙面筆記，未經外部專家核查，不納入正式投稿論文**；超立方體 $\{-1, +1\}^s$ 超平面非零引理保證任何非零實係數座標線性組合至少在 $2^{s-1}$ 個頂點上非零，見 `PadeLean.signHypercube_hyperplane_nonzero_card_ge`，狀態：結構／障礙引理（Lean 4）〕。

| 障礙維度 | 微分代數 Padé／Kummer 路線（第 1–3 節） | 廣義 Pell／耦合 $S$-單位路線（本節） |
| :--- | :--- | :--- |
| **$r = 2$ 代數退化機制** | $\omega_\beta(z)^2 = f_\beta(z)^{-1}$ 使高次 Kummer 單項式坍縮至維數 $2^k$ 的奇偶方體（定理 3.1，結構／障礙引理） | $\beta \ge 5$（及大 $n$ 之 $\beta = 3$）超橢圓非撓性使 $\log\varepsilon_\Pi > 2\log y$，Pell 單位冪次坍縮為 $k = 0$（僅紙面） |
| **視窗／基底維數天花板** | Nagata 分母膨脹強制 $R_{\max} \gg M$，鎖定 $\theta \le \frac{1}{k+2}$、上界 $\ge N^{2/3}$（$d=2$ 時 $\ge N^{4/5}$）（定理 2.3，結構／障礙引理） | $s$-元組 $2^s$ 維互質分拆受制於超立方體最大割 $\mu(s) = \frac{\lfloor s/2\rfloor\lceil s/2\rceil}{s(s-1)} > \frac{1}{4}$，無法消去 $\exp(\ge \frac{1}{4}\pi(n_0))$ 指數牆（結構／障礙引理＋僅紙面） |
| **正面突破邊界** | $r \ge 4 \implies O_{P,s}(N^{4/5})$；稀疏 $d \ge 3 \implies O_{P,s}(N^{3/4})$、$d \ge 7 \implies O_{P,s}(N^{2/3})$（Lean 端到端主計數定理） | 罕見寬間距 $n \le 2\beta$ 且 $\Pi_\beta(n)-1$ 為質數排除引理（結構／障礙引理，對漸近計數幾無增益）；對數型常數估計屬未核查僅紙面筆記 |

### 5.3 `PadeLean/PellBetaBarriers.lean` 形式化定理對照表

下表彙整在 `pade-lean/PadeLean/PellBetaBarriers.lean` 中完成形式化之核心定理（零 `sorry`、零自訂公理，全部僅依賴 `[propext, Classical.choice, Quot.sound]`，實數有理常數均經 `set_option pp.numericTypes true` 核驗為 `ℝ` 型別）：

| Lean 4 定理名稱 | 對應數學命題摘要 | 驗證狀態 |
| :--- | :--- | :--- |
| `PadeLean.fallingProd_mul_factorial` | $\beta \le n$ 時，$\Pi_\beta(n)\,(n - \beta)! = n!$ | 結構／障礙引理（Lean 4） |
| `PadeLean.fallingProd_sub_one_coprime_factorial` | $1 \le \beta \le n$ 時，$\gcd(\Pi_\beta(n) - 1,\, \beta!) = 1$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_pair_pell_eq` | Brocard 解對 $(n - \beta, n)$ 滿足廣義 Pell 方程 $x^2 - \Pi_\beta(n) y^2 = 1 - \Pi_\beta(n)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_pair_gcd_splitting` | 任意 $4 \le n - \beta$ 解對誘導互質分裂 $d_1 d_2 = \Pi_\beta(n)$ 與兩兩互質四元組 $(u_1, u_2, v_1, v_2)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.cramer_delta_identities` | $\delta_1 \delta_2 = d_1 d_2 - 1$ 及四條 Cramer 恆等式與 $d_2 v_1^2 = \delta_1(u_1 v_1) + u_2 v_1$ | 結構／障礙引理（Lean 4） |
| `PadeLean.cramer_delta_pos_and_conservation` | $\delta_1 \ge 1,\; \delta_2 \ge 1$、雙邊下界 $a < \Pi v_1^2,\; a < \Pi u_2^2$ 與乘積守恆律 $(\Pi - 1)a(a+1) < (A+1)^2$ | 結構／障礙引理（Lean 4） |
| `PadeLean.delta_dvd_two_of_principal_orbit` | 任意奇偶性下，主範數 $+1$ 軌道強制 $\delta_1 \in \{1, 2\} \lor \delta_2 \in \{1, 2\}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.principal_orbit_iff_delta_min_eq_one_of_even` | $2 \mid d_1 d_2$（涵蓋一切 $\beta \ge 2$）時，落於主 Pell 軌道 $\iff \delta_1 = 1 \lor \delta_2 = 1$ | 結構／障礙引理（Lean 4） |
| `PadeLean.wide_gap_nine_factorial_lt_four_fallingProd` | $4 \le n - \beta$ 且 $n \le 2\beta$ 時，$9\bigl((n - \beta)! + 1\bigr) < 4\Pi_\beta(n)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.wide_gap_brocard_pair_min_delta_gt_one` | 寬間距 $4 \le n - \beta,\; n \le 2\beta$ 下無條件有 $\delta_1 \ge 2$ 且 $\delta_2 \ge 2$（主軌道全空） | 結構／障礙引理（Lean 4） |
| `PadeLean.wide_gap_brocard_pair_prime_pim1_impossible` | 寬間距 $4 \le n - \beta,\; n \le 2\beta$ 且 $\Pi_\beta(n) - 1$ 為質數時，$(n - \beta, n)$ 無條件不可能同時為解 | 結構／障礙引理（Lean 4） |
| `PadeLean.equatorial_six_cycle_third_bound` | 三解八分拆赤道六邊形 $C_6$ 上至少一組有效成對權重和 $\le \frac{1}{3} L_{\mathrm{tot}}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.hypercube_max_cut_gt_quarter` | 對一切 $s \ge 2$，中間 Hamming 層見證比滿足 $\frac{\lfloor s/2\rfloor(s - \lfloor s/2\rfloor)}{s(s - 1)} > \frac{1}{4}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_triple_eight_way_splitting` | 任意三解 $(n - \beta_2, n - \beta_1, n)$（$4 \le n - \beta_2$）誘導 $\{0,1\}^3$ 上兩兩互質八分拆 $w_{ijk}$ 及頂對赤道定位 | 結構／障礙引理（Lean 4） |
| `PadeLean.brown_triple_4_5_7_eight_way_witness` | Brown 三元組 $(4, 5, 7)$ 八路互質分拆 $(w_{011}=2, w_{111}=3)$ 與三組 Cramer 因子對 $((1,4),(1,41),(11,19))$ 機器驗證 | 結構／障礙引理（Lean 4） |
| `PadeLean.hypercube_ordered_cut_sum_le` | 任意 $s$ 與非負權重 $L$ 在全部 $s(s - 1)$ 組有序切集上的總權重和 $\le \lfloor s/2\rfloor\lceil s/2\rceil \sum_{\mathbf{b}} L_{\mathbf{b}}$（由恆等式 `hypercube_ordered_cut_sum_eq` 導出） | 結構／障礙引理（Lean 4） |
| `PadeLean.exists_hypercube_ordered_cut_le_minimax` | 對一切 $s \ge 2$ 及任意非負權重 $L$，必存在有序成對切集 $H_{i,j}$（$i \ne j$）滿足 $\sum_{\mathbf{b} \in H_{i,j}} L_{\mathbf{b}} \le \frac{\lfloor s/2\rfloor\lceil s/2\rceil}{s(s - 1)} L_{\mathrm{tot}}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.exists_weight_all_hypercube_ordered_cuts_eq_minimax` | 對一切 $s \ge 2$，中間 Hamming 層均勻分佈在全部 $s(s - 1)$ 組有序切集上同時精確達到等號 $\frac{\lfloor s/2\rfloor\lceil s/2\rceil}{s(s - 1)} L_{\mathrm{tot}}$（極小極大緊界） | 結構／障礙引理（Lean 4） |
| `PadeLean.signHypercube_affine_hyperplane_nonzero_card_ge` | 對一切 $s \ge 1$、非零實係數向量 $\mathbf{c} \ne 0$ 及任意常數 $c_0 \in \mathbb{R}$，仿射形式 $\sum_r c_r v_r + c_0$ 在 $\{-1, +1\}^s$ 上至少有 $2^{s-1}$ 個非零頂點 | 結構／障礙引理（Lean 4） |
| `PadeLean.signHypercube_hyperplane_nonzero_card_ge` | 對一切 $s \ge 1$ 及非零實係數向量 $\mathbf{c} \ne 0$，線性組合 $\sum_r c_r v_r$ 在 $\{-1, +1\}^s$ 上至少有 $2^{s-1}$ 個非零頂點（布林形式見 `boolHypercube_hyperplane_nonzero_card_ge`） | 結構／障礙引理（Lean 4） |
| `PadeLean.signHypercube_pair_diff_nonzero_card_eq` | 對一切 $s \ge 2$ 及相異座標 $i_0 \ne j_0$，成對差向量 $e_{i_0} - e_{j_0}$ 在 $\{-1, +1\}^s$ 上恰有 $2^{s-1}$ 個非零頂點（證實 $2^{s-1}$ 為緊界） | 結構／障礙引理（Lean 4） |
| `PadeLean.coprime_hypercube_splitting` | 對一切 $s \in \mathbb{N}$、正整數 $M \ge 1$ 與 $s$ 組互質分解 $M \mid A_r B_r$，$M$ 分裂為 $\{0,1\}^s$ 上 $2^s$ 個兩兩互質正因子 $w_{\mathbf{b}}$ 且各半立方體乘積整除 $A_r$ 與 $B_r$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_s_tuple_hypercube_splitting` | 對一切 $s$ 個 Brocard 解 $(n_r)! + 1 = x_r^2$（$4 \le n_{r_0} \le n_r$），誘導 $(n_{r_0})!/4$ 之 $2^s$ 路兩兩互質分拆，且所有有序切集乘積整除 $\gcd(A_i + 1, A_j)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_s_tuple_cut_log_and_prime_minimax` | 端到端連結 $s \ge 2$ 解簇 $2^s$ 分拆與超立方體極小極大定理：必存在有序成對切集乘積同時壓縮對數高度 $\log W \le \mu(s)\log((n_{r_0})!/4)$ 與相異質因數個數 $\omega(W) \le \mu(s)\omega((n_{r_0})!/4)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.wilson_shifted_factorial_zmod` | 對一切質數 $p$ 與 $1 \le k \le p$，在 `ZMod p` 中證明 $(k - 1)!\,(p - k)! = (-1)^k$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_window_prime_wilson_qr_decoupling` | 視窗質數 Wilson-QR 解耦定理：$(p - k)! + 1 = y^2$ 強制 $(k - 1)!(y^2 - 1) = (-1)^k$ 與 `IsSquare (((k - 1)! + (-1)^k) * (k - 1)!)`（與上端 $x$ 完全解耦） | 結構／障礙引理（Lean 4） |
| `PadeLean.wilson_prime_of_brocard_pred_prime` | 邊界 Wilson 質數鎖定：質數 $p$ 滿足 $(p - 1)! + 1 = y^2$ 時必有 $p^2 \mid (p - 1)! + 1$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_beta6_internal_five_point_qr` | $\beta = 6$ 內部五點 $\{n-4,\dots,n\}$ 精確二次剩餘篩 $\{2, 2, 42, 138, 30\}$（含 $k = 6$ 處 Brown 解精確例外 $n = 11$） | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_pair_beta1_not_square` | $\beta = 1$ 非平方阻礙：$n \ge 5$ 且 $(n - 1, n)$ 同時為解時，$n$ 不可能為完全平方數 | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_beta1_unit_prime_factor_le` | $\beta = 1$ 次數不足素因子上界：對任意質數 $p \mid n$ 與非平凡範數 $+1$ 單位 $U_1^2 - n V_1^2 = 1$（$U_1 \ge 2$），必有 $p \le U_1 + 1$ | 結構／障礙引理（Lean 4） |
