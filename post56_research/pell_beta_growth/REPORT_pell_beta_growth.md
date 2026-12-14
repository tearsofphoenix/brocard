# 廣義 Pell 結構、增長平移 $\beta \le N^\theta$ 與多元解簇耦合排斥之完整實驗與形式化報告

**日期：** 2026-12-14  
**可重現驗證套件：**
- `post56_research/pell_beta_growth/probe_pell_beta_growth.py`（成對廣義 Pell、Bateman–Horn 密度與耦合 $S$-單位審計；純 Python 3 標準函式庫，輸出 `pell_beta_growth_results.json`，執行時間 `10.64` 秒，`ALL_VERIFIED_PASS`）
- `post56_research/pell_beta_growth/probe_triple_pell.py`（三解與 $s$-元組解簇八分拆、赤道 $C_6$ 與超立方體最大割極小極大實驗；純 Python 3 標準函式庫，輸出 `triple_pell_results.json`，執行時間 `28.01` 秒，`ALL_VERIFIED_PASS`）
- `pade-lean/PadeLean/PellBetaBarriers.lean`（Lean 4.36.0 / Mathlib 無條件端到端形式化模組，零 `sorry`，通過標準三公理審計）

## 執行摘要與核心治理結論

> **定位與治理邊界聲明（必讀）**：
> 1. **本報告為負面結果／障礙分析筆記，未產生任何優於 $O(N^{5/6})$ 的 Brocard 新計數上界。** 配套模組 `pade-lean/PadeLean/PellBetaBarriers.lean` 屬於**「結構／障礙引理」**檔位（包含代數恆等式、極罕見的寬間距 $\beta \ge n/2$ 且 $\Pi_\beta(n)-1$ 為質數排除引理、以及純超立方體組合不等式），不屬於端到端計數上界定理。
> 2. **僅紙面常數推導警示**：文中第 3.2 節「條件 Lang–Waldschmidt 臨界常數翻倍（$1/2 \to 1$）」與第 4.2 節「Stewart–Tijdeman–Yu 最大素因子常數由 $2$ 推進至 $3$」均屬**僅紙面推導（未經外部超越數論專家核查，亦未在 Lean 中形式化對數線性型下界）**，嚴禁直接寫入正式投稿論文或作為已核驗定理引用。

針對 Brocard–Ramanujan 丟番圖方程 $n! + 1 = x^2$（$n \ge 4,\; x \gt 0$）中一對相距 $\beta$（$1 \le \beta \le n - 4$）的假設解
$$x^2 = n! + 1, \qquad y^2 = (n - \beta)! + 1, \qquad \Pi_\beta(n) := \frac{n!}{(n - \beta)!} = \prod_{j=0}^{\beta - 1} (n - j),$$
消去 $(n - \beta)!$ 後必滿足廣義 Pell 方程〔狀態：Lean 端到端，`PadeLean.brocard_pair_pell_eq`〕
$$x^2 - \Pi_\beta(n)\, y^2 = 1 - \Pi_\beta(n).$$

（**背景與既有進度歸屬**：Epstein 與 Glickman（2020）已計算驗證 $n \le 10^{15}$ 內僅有 Brown 解 $n \in \{4, 5, 7\}$；Overholt（1993）與 Luca（2002）證明在弱 $abc$ 猜想下解集有限〔狀態：Lean 有條件（顯式假設 `PadeLean.ABC`，見 `PadeLean.overholt_abc_brocard_finite`）〕，Baker（2004）討論顯式 $abc$ 形式；無條件二進區間計數方面，倉庫已將 Bui–Pratt–Zaharescu（2023）之 $O(N^{33/34})$ 改進為 $O(N^{5/6})$〔狀態：Lean 端到端，`PadeLean.corollary_1_2_brocard`〕，並在 `BARRIERS.md` 中利用 Erdős–Turán（1941）模拋物線 Sidon 集證明純平移視窗排斥框架具有 $\Omega(N^{1/2})$ 結構下界〔狀態：Lean 端到端，`PadeLean.shift_repulsion_sqrt_lower_barrier`〕。方程整體的無條件有限性仍為未決公開問題。）

本報告完整呈現從 $\beta = 1, 2$ 出發向增長平移 $\beta \le N^\theta$（$0 \lt \theta \lt 1$）以及三解／$s$-元組解簇推廣之數值實驗、解析證明與 Lean 4 端到端形式化結果：

1. **為何 Richaud–Degert 基本單位排斥無法直接沿用至 $\beta \le N^\theta$（三重結構障礙）〔狀態：僅紙面，`probe_pell_beta_growth.py` 全檢驗〕**：
   - **障礙一（超橢圓非撓性與 $k = 0$ 單位冪次坍縮）**：由 Erdős–Selfridge（1975）定理，$\beta \ge 2$ 時連續整數乘積 $\Pi_\beta(n)$ 絕非完全平方數。對偶數 $\beta = 2g$，曲線 $Y^2 = \Pi_{2g}(x)$ 之虧格為 $g - 1$；僅 $\beta \in \{2, 4\}$（虧格 $0, 1$）具有多項式 Pell 單位（在 $\mathbb{F}_p((x^{-1}))$ 中對 $13 \le p \le 59$ 取最小多項式 Pell 次數之最小公倍數，由 $\beta = 2, 4$ 時的 $1, 2$ 暴增至 $\beta = 6, 8, 10, 12$ 時的 $1{,}260,\; 65{,}520,\; 1.59 \times 10^{12},\; 2.82 \times 10^{16}$）。對 $\beta \in \{3\} \cup [5, N^\theta]$，無平方核半根號 $\sqrt{\Pi_{\mathrm{sf}}(n)}$ 超越階乘對數尺度 $2\log y = \log((n-\beta)!)$（$\beta = 3$ 在雙生質數端點 $n = 3{,}559$ 處出現精確見證 $\log\varepsilon = 30{,}973.70 \gt 2\log y = 25{,}524.26$；$\beta \ge 5$ 自 $n \ge 10$ 起即成立；$N = 10^4, \beta = 128$ 時 $\log_{10}\sqrt{\Pi_{\mathrm{sf}}} = 146.97 \gg \log_{10}(2\log y) = 4.91$）。一旦 $\log\varepsilon_\Pi \gt 2\log y + \log 4$，Nagell 基本種子界 $\sqrt{(U_1 + 1)/2}$ 直接吞沒 $y$，迫使單位冪次 **$k = 0$**，單位群 $\mathbb{Z}[\sqrt{\Pi}]^\times$ 在非主種子上退化為恆等作用。
   - **障礙二（假設高次多項式單位下之 Nagell 種子溢位）**：即便假設 $\beta \ge 6$ 存在次數 $d_U \ge \beta/2 \ge 3$ 的多項式單位 $U_1(n) \asymp n^{d_U}$，Nagell 種子界亦膨脹至 $Y_0 \lesssim n^{d_U / 2} \ge n^{3/2} \gg n \ge p$（對一切 $p \mid \Pi_\beta(n)$），徹底破壞模 $p$ 區間夾擠不等式 $\beta(Y_0 + 1) \lt p$。
   - **障礙三（區間 $(n - \beta, n]$ 素數之單點解耦與篩法奇偶障礙）**：對區間 $(m, n]$（$m = n - \beta$）內任意質數 $p = m + k_p$（$1 \le k_p \le \beta$），Wilson 定理直接固定 $y^2 \equiv 1 - \frac{(-1)^{k_p - 1}}{(k_p - 1)!} \pmod p$。此條件雖在數值上極具殺傷力（$N = 10^4, \beta = 128$ 時存活率僅 $0.03\%$），但在代數上**與 $x$ 完全解耦**，退化為針對單點解 $m! + 1 = y^2$ 的二次剩餘大篩法問題，受制於非多項式階乘剩餘與 $O(N^{1/2})$ 平方根／奇偶性障礙。

2. **主軌道 GCD 分裂充要定理、寬間距質數排除定理與方向一（$\Pi_\beta(n) - 1$ 排除密度）**：
   - **定理 2.1（主軌道 GCD 分裂充要判準與強化門檻）〔代數充要定理狀態：Lean 端到端，`PadeLean.principal_orbit_iff_delta_min_eq_one_of_even`；調節子對數形式：僅紙面〕**：將 $A = \frac{x-1}{2}, a = \frac{y-1}{2}$ 寫為互質 GCD 分裂 $A = d_1 u_1 u_2,\; A+1 = d_2 v_1 v_2$（$d_1 d_2 = \Pi,\; \gcd(d_1, d_2) = 1$）與 $\delta_1 = d_1 u_2^2 - d_2 v_1^2 \ge 1,\; \delta_2 = d_2 v_2^2 - d_1 u_1^2 \ge 1$（$\delta_1 \delta_2 = \Pi - 1$）。當 $2 \mid \Pi$（一切 $\beta \ge 2$ 及偶數 $n$ 之 $\beta = 1$）時，$(x, y)$ 落於主種子 $(1, 1)$ 的範數 $+1$ 軌道**當且僅當** $\min(\delta_1, \delta_2) = 1$（任意奇偶性下為 $\min(\delta_1, \delta_2) \in \{1, 2\}$，見 `PadeLean.delta_dvd_two_of_principal_orbit`）。在 $\min(\delta_1, \delta_2) = 1$ 主軌道上僅需 **$\log\varepsilon_\Pi \gt \log y + \log 3$**（$\beta = 3$ 早於 $n = 10$ 即觸發）即可清空整條主軌道。
   - **定理 2.2（寬間距 $n \le 2\beta$ 無條件主軌道與質數 $\Pi_\beta(n) - 1$ 排除定理）〔狀態：Lean 端到端，`PadeLean.wide_gap_brocard_pair_min_delta_gt_one` 與 `PadeLean.wide_gap_brocard_pair_prime_pim1_impossible`〕**：對所有滿足 $4 \le n - \beta$ 且 $n \le 2\beta$（即 $\lceil n/2 \rceil \le \beta \le n - 4$）的指標對，恆有 $9((n - \beta)! + 1) \lt 4\Pi_\beta(n)$（`PadeLean.wide_gap_nine_factorial_lt_four_fallingProd`），從而無條件強制 $\delta_1 \ge 2$ 且 $\delta_2 \ge 2$，**無條件排除一切滿足 $\Pi_\beta(n) - 1$ 為質數的寬間距解對 $(n - \beta, n)$**。
   - **定量排除密度〔狀態：僅紙面〕**：因 $\gcd(\Pi_\beta(n) - 1, \beta!) = 1$（〔狀態：Lean 端到端，`PadeLean.fallingProd_sub_one_coprime_factorial`〕），Bateman–Horn（1962）奇異級數 $\mathfrak{S}(\Pi_\beta - 1) \asymp \log\beta$，質數密度服從 $\frac{\mathfrak{S}(\Pi_\beta - 1)}{\beta \log N}$；小 $\beta \in \{3, 5, 6\}$ 下合併半質數局部互反篩排除率達 $33.6\%\text{–}42.0\%$，但當 $\beta = \lfloor N^\theta \rfloor$（$\theta \gt 0$）增長時按 $O(N^{-\theta}\log\log N) \to 0$ 衰減。

3. **方向三與多元擴展（耦合 $S$-單位方程、三解赤道 $C_6$ 躍遷與 $s$-立方體最大割障礙）**：
   - **定理 3.1（Cramer 消去、乘積守恆律與四路互質分拆）〔狀態：Lean 端到端，`PadeLean.brocard_pair_gcd_splitting`、`PadeLean.cramer_delta_identities`、`PadeLean.cramer_delta_pos_and_conservation`〕**：對任意 $4 \le n - \beta$ 解對，$(u_1, u_2, v_1, v_2)$ 兩兩互質，且精確恆等式 $d_2 v_1^2 = \delta_1 a + u_2 v_1 \gt \delta_1 a$ 給出雙邊高度下界 $a \lt \Pi v_1^2,\; a \lt \Pi u_2^2$ 與乘積守恆不等式 $(\Pi - 1)a(a + 1) \lt (A + 1)^2$。
   - **命題 3.2（條件 Lang–Waldschmidt 臨界常數翻倍 $\frac{1}{2} \to 1$ 與顯式截斷點 $N_{\mathrm{LW, pair}}$）〔狀態：僅紙面（未經外部專家核查，不納入正式論文）〕**：對一切 $\beta = o(n / \log n)$，紙面推導顯示乘積守恆律可將單點多項式型 Lang–Waldschmidt 臨界常數由 $C_{\mathrm{LW}}^{\mathrm{crit}} = \frac{1}{2}$ 提升至 $C_{\mathrm{LW}}^{\mathrm{crit, pair}} = 1$（$C_{\mathrm{LW}} = 0.50, \theta = 0.50$ 時 $N_{\mathrm{LW, pair}} = 535$）；此處涉及猜想性對數線性型常數，僅留作內部探索紀錄。
   - **引理 4.1 & 4.2（三解赤道六邊形 $C_6$ 三分之一界與 $s$-元組超立方體最大割 $> \frac{1}{4}$ 下界）〔純組合不等式狀態：結構／障礙引理（Lean 4 形式化，`PadeLean.equatorial_six_cycle_third_bound`、`PadeLean.hypercube_max_cut_gt_quarter`）；Stewart–Tijdeman–Yu 常數 $2 \to 3$ 推論：僅紙面（未經外部專家核查，不納入正式論文）〕**：對三解簇 $(n - \beta_2, n - \beta_1, n)$（八分拆 $w_{ijk}$），剔除兩極 $\{000, 111\}$ 後的 $6$ 組切集構成赤道六邊形環 $C_6$，必有一組權重 $\le \frac{1}{3} L_{\mathrm{tot}}$（紙面代入 Kunrui Yu $p$-進線性型對應常數 $2 \to 3$，未經外部專家核查）；而對任意 $s \ge 2$ 解簇，中間 Hamming 層見證強制極小極大權重比滿足 $\mu(s) = \frac{\lfloor s/2 \rfloor\lceil s/2 \rceil}{s(s - 1)} \gt \frac{1}{4}$，證明多解簇無法無限壓縮指數障礙。

## 1. $\beta = 1$ 次數不足無解定理與超橢圓非撓性相變

### 1.1 $\beta = 1$（$x^2 - n y^2 = 1 - n$）的局部篩選與次數不足無解定理

**命題 1.1（$\beta = 1$ 局部阻礙與次數不足無解定理）〔狀態：僅紙面，`probe_pell_beta_growth.py` Section 3 驗證〕**  
設 $n \ge 5$ 且 $(n - 1, n)$ 同時滿足 $(n-1)! + 1 = y^2$ 與 $n! + 1 = x^2$（$x, y \gt 0$）。
1. **平方與相鄰 Wilson 質數鎖定**：$n$ 不能為完全平方數；若 $n = p$ 為質數或 $n + 1 = p$ 為質數，則由 Wilson 定理必有 $p^2 \mid (p - 1)! + 1$，即 $p$ 必須為 **Wilson 質數**（已知 $\le 2 \times 10^{13}$ 的三個 Wilson 質數 $5, 13, 563$ 中僅 $p = 5$ 給出 Brown 解對 $(4, 5)$）。在 $9 \le n \le 2000$ 的 $1{,}992$ 個整數中，上述三項初等條件直接排除 $630$ 個（$31.63\%$）。
2. **次數不足無解定理**：記 $\varepsilon_n = U_1 + V_1\sqrt{n}$（$U_1^2 - n V_1^2 = 1$）為 $\mathbb{Z}[\sqrt{n}]$ 之基本範數 $+1$ 單位。對任意奇質數 $p \mid n$，恆等式 $(U_1 - 1)(U_1 + 1) = n V_1^2$ 強制
   $$P^+(n) \;\le\; U_1 + 1 \;=\; \sqrt{n V_1^2 + 1} + 1 \;=\; \sqrt{n}\,V_1 + O(1).$$
   若限制 $V_1 = O(1)$，則一切素因子滿足 $p \le O(\sqrt{n})$，嚴格低於阿基米德偏移尺度 $\Theta(n / \log n)$；若要求存在大素因子 $p \gg n / \log n$，則必有 $V_1 \gg \sqrt{n} / \log n$，致使乘入 $V_1$ 後的同餘偏移量 $V_1(n - 2k) \gg n^{3/2} / (\log n)^2 \gg p$，兩端均無法完成模 $p$ 區間夾擠。

### 1.2 偶數 $\beta = 2g$ 超橢圓連分數測試與 $\beta \ge 3$ 的 $k = 0$ 相變

對偶數 $\beta = 2g \in \{2, 4, 6, 8, 10, 12\}$，表 1.1 列出 $\sqrt{\Pi_\beta(x)}$ 在 $\mathbb{F}_p((x^{-1}))$（$13 \le p \le 59$）中達到常數餘項 $P_p(x)^2 - \Pi_\beta(x) Q_p(x)^2 \in \mathbb{F}_p^\times$ 的最小多項式次數 $\deg P_{\min, p}$ 及其跨質數最小公倍數：

| 偶平移 $\beta$ | 虧格 $g - 1$ | $p=13$ | $p=17$ | $p=19$ | $p=23$ | $p=29$ | $p=31$ | $\operatorname{lcm}_{13 \le p \le 59}(\deg P_{\min, p})$ |
|---:|---:|---:|---:|---:|---:|---:|---:|---:|
| $2$ | $0$ | $1$ | $1$ | $1$ | $1$ | $1$ | $1$ | **$1$** |
| $4$ | $1$ | $2$ | $2$ | $2$ | $2$ | $2$ | $2$ | **$2$** |
| $6$ | $2$ | $5$ | $4$ | $6$ | $6$ | $5$ | $9$ | **$1{,}260$** |
| $8$ | $3$ | $8$ | $10$ | $8$ | $14$ | $14$ | $20$ | **$65{,}520$** |
| $10$ | $4$ | $11$ | $7$ | $35$ | $33$ | $46$ | $26$ | **$1{,}589{,}281{,}834{,}140$** |
| $12$ | $5$ | $6$ | $34$ | $44$ | $32$ | $142$ | $106$ | **$28{,}228{,}770{,}732{,}439{,}200$** |

無窮遠除子類 $[(\infty_+) - (\infty_-)] \in J(C_{2g})(\mathbb{Q})$ 在 $\beta \ge 6$（虧格 $\ge 2$）時為無限階非撓點，使數值基本單位調節子 $\log\varepsilon_{\Pi_\beta(n)}$ 按 $\sqrt{\Pi_{\mathrm{sf}}(n)} / h$ 超越 $2\log y = \log((n - \beta)!)$：
- **$\beta = 3$**：主軌道排除門檻 $\log\varepsilon \gt \log y + \log 3$ 早於 **$n = 10$** 即成立（$\log\varepsilon_{\Pi_3(10)} = 5.7746 \gt 5.3612$）；完整 Nagell $k = 0$ 門檻 $\log\varepsilon \gt 2\log y$ 在雙生質數端點 **$n = 3{,}559$** 處精確跨越（連分數週期 $L = 26{,}282$，$\log\varepsilon = 30{,}973.70 \gt 2\log y = 25{,}524.26$）。
- **$\beta \ge 5$**：自 $n \ge 10$ 起即滿足 $\log\varepsilon \gt 2\log y$（例如 $n = 25, \beta = 6$ 時 $L = 52$，$\log\varepsilon = 98.326 \gt 2\log y = 39.340$）。

## 2. 主軌道 GCD 分裂充要定理與方向一：$\Pi_\beta(n) - 1$ 質數／半質數排除密度

### 2.1 主軌道充要定理與寬間距無條件排除定理（已於 Lean 4 端到端形式化）

設 $n - \beta \ge 4$，$x^2 = n! + 1$，$y^2 = (n - \beta)! + 1$，令 $A = \frac{x - 1}{2},\; a = \frac{y - 1}{2}$。由 `PadeLean.brocard_pair_gcd_splitting`〔狀態：Lean 端到端〕，存在互質因子 $d_1 d_2 = \Pi_\beta(n)$ 與**兩兩互質**的四元組 $(u_1, u_2, v_1, v_2)$ 滿足 $A = d_1 u_1 u_2,\; A + 1 = d_2 v_1 v_2,\; a = u_1 v_1,\; a + 1 = u_2 v_2$。定義
$$\delta_1 := d_1 u_2^2 - d_2 v_1^2, \qquad \delta_2 := d_2 v_2^2 - d_1 u_1^2,$$
則由 `PadeLean.cramer_delta_identities` 與 `PadeLean.cramer_delta_pos_and_conservation`〔狀態：Lean 端到端〕恆有 $\delta_1 \ge 1,\; \delta_2 \ge 1,\; \delta_1 \delta_2 = \Pi_\beta(n) - 1$，以及
$$\delta_1 u_1 = d_2 v_1 - u_2, \quad \delta_1 v_2 = d_1 u_2 - v_1, \quad \delta_2 u_2 = d_2 v_2 + u_1, \quad \delta_2 v_1 = d_1 u_1 + v_2.$$

**定理 2.1（主軌道充要條件與 $\frac{1}{3}\varepsilon_\Pi$ 強化門檻）〔代數充要部分：Lean 端到端，`PadeLean.principal_orbit_iff_delta_min_eq_one_of_even`；對數門檻表示：僅紙面〕**
1. 對一切偶數 $d_1 d_2$（涵蓋所有 $\beta \ge 2$ 及偶數 $n$ 的 $\beta = 1$），存在範數 $+1$ 整數解 $(U, V)$（$V \ge 1,\; U^2 - \Pi V^2 = 1$）使得 $(x, y) = (\Pi V \mp U,\, U \mp V)$ **當且僅當** $\delta_1 = 1 \lor \delta_2 = 1$（任意奇偶性下必有 $\delta_1 \in \{1, 2\} \lor \delta_2 \in \{1, 2\}$，見 `PadeLean.delta_dvd_two_of_principal_orbit`）。
2. 當 $\min(\delta_1, \delta_2) = 1$ 且 $\Pi \ge 9$ 時，$y \ge U_1 - V_1 \gt \frac{1}{3}\varepsilon_\Pi$，故只要 $\log\varepsilon_\Pi \ge \log y + \log 3$（或有理平方形式 $9 y^2 \lt 4 \Pi$），主軌道分支即無解。

**定理 2.2（寬間距 $n \le 2\beta$ 無條件排除定理）〔狀態：Lean 端到端，`PadeLean.wide_gap_brocard_pair_min_delta_gt_one` 與 `PadeLean.wide_gap_brocard_pair_prime_pim1_impossible`〕**  
對一切滿足 $\beta \le n,\; 4 \le n - \beta$ 且 $n \le 2\beta$（等價於 $\lceil n/2 \rceil \le \beta \le n - 4$）的自然數 $n, \beta$，無條件成立
$$9\bigl((n - \beta)! + 1\bigr) \;\lt\; 4\,\Pi_\beta(n),$$
因此一切寬間距解對均無條件滿足 $\delta_1 \ge 2$ 且 $\delta_2 \ge 2$；特別地，**若 $\Pi_\beta(n) - 1$ 為質數，則 $(n - \beta)$ 與 $n$ 無條件不可能同時滿足 Brocard 方程**。

### 2.2 $\Pi_\beta(n) - 1$ 質數與半質數密度普查（Bateman–Horn 與局部互反篩）

由 `PadeLean.fallingProd_sub_one_coprime_factorial`〔狀態：Lean 端到端〕，對一切 $1 \le \beta \le n$ 恆有 $\gcd(\Pi_\beta(n) - 1, \beta!) = 1$。在 Bateman–Horn（1962）公式中，$p \le \beta$ 貢獻 Mertens 放大因子 $\prod_{p \le \beta}\frac{p}{p - 1} \sim e^\gamma \log\beta$，表 2.1 與表 2.2 彙整 $N = 10{,}000$（$2{,}500$ 點）與 $100 \le n \lt 350$（$250$ 點）之實測數據〔狀態：僅紙面〕：

| 平移量 $\beta$ | $\theta = \frac{\log\beta}{\log 10^4}$ | 奇異級數 $\mathfrak{S}(\Pi_\beta - 1)$ | 實測質數個數（$/ 2{,}500$） | 實測質數比例 | Bateman–Horn 理論預測個數（比例） |
|---:|---:|---:|---:|---:|---:|
| $2$ | $0.075$ | $3.515$ | $481$ | $19.24\%$ | $471.18$（$18.85\%$） |
| $3$ | $0.119$ | $3.456$ | $268$ | $10.72\%$ | $308.87$（$12.35\%$） |
| $5$ | $0.175$ | $3.939$ | $210$ | $8.40\%$ | $211.19$（$8.45\%$） |
| $6$ | $0.195$ | $6.237$ | $286$ | $11.44\%$ | $278.67$（$11.15\%$） |
| $8$ | $0.226$ | $4.974$ | $192$ | $7.68\%$ | $166.68$（$6.67\%$） |
| $12$ | $0.270$ | $7.206$ | $167$ | $6.68\%$ | $160.98$（$6.44\%$） |
| $16$ | $0.301$ | $7.073$ | $132$ | $5.28\%$ | $118.52$（$4.74\%$） |
| $32$ | $0.376$ | $7.658$ | $68$ | $2.72\%$ | $64.16$（$2.57\%$） |
| $64$ | $0.452$ | $8.638$ | $30$ | $1.20\%$ | $36.19$（$1.45\%$） |

| 平移量 $\beta$ | $\Omega = 1$（質數，$100\%$ 排除） | $\Omega = 2$（半質數總數） | 半質數非主分裂局部無解數（排除率） | $\Omega \ge 3$ 非主分裂局部無解數 | 主軌道清空後總排除數（比例） |
|---:|---:|---:|---:|---:|---:|
| $3$ | $47$ | $109$ | $35 / 109$（**$32.1\%$**） | $7 / 94$ | **$89 / 250$（$35.60\%$）** |
| $5$ | $38$ | $84$ | $35 / 84$（**$41.7\%$**） | $11 / 128$ | **$84 / 250$（$33.60\%$）** |
| $6$ | $46$ | $97$ | $51 / 97$（**$52.6\%$**） | $8 / 107$ | **$105 / 250$（$42.00\%$）** |

## 3. 方向三：成對耦合 $S$-單位方程 $d_1 u_2^2 - d_2 v_1^2 = \delta_1$ 之對數線性形式理論

### 3.1 四路不交素數分拆、Cramer 對消與乘積守恆律

令 $m := n - \beta \ge 4$。兩兩互質分解 $u_1 v_1 u_2 v_2 = a(a + 1) = m! / 4$ 將 $\{p \le m\}$ 分割為四個不交素數子集 $S_{u_1} \sqcup S_{u_2} \sqcup S_{v_1} \sqcup S_{v_2}$。

**定理 3.1（Cramer 對消、雙邊下界與乘積守恆律）〔整數代數不等式狀態：Lean 端到端，`PadeLean.cramer_delta_pos_and_conservation`；對數形式展開：僅紙面〕**  
令 $t_1 := \frac{\delta_1}{d_2 v_1^2}$，$t_2 := \frac{\delta_2}{d_2 v_2^2} \in (0, 1)$，$\Lambda_1 := \log\frac{d_1 u_2^2}{d_2 v_1^2} = \log(1 + t_1) \gt 0$，$\Lambda_2 := \log\frac{d_2 v_2^2}{d_1 u_1^2} = -\log(1 - t_2) \gt 0$。則：
1. $d_2 v_1^2 = \delta_1 a + u_2 v_1 \gt \delta_1 a \implies 0 \lt \Lambda_1 \lt t_1 \lt \frac{1}{a}$，且 $a \lt \Pi v_1^2,\; a \lt \Pi u_2^2$；
2. 乘積守恆不等式 $(\Pi - 1) a(a + 1) \lt (A + 1)^2 \implies t_1 \cdot t_2 = \frac{\Pi - 1}{(A + 1)^2} \lt \frac{1}{a(a + 1)}$；
3. 當 $t_2 \le \frac{1}{2}$ 時 $(-\log|\Lambda_1|) + (-\log|\Lambda_2|) \gt \log(m!/4) - \log(2\log 2)$；當 $t_2 \gt \frac{1}{2}$ 時單一形式 $-\log|\Lambda_1| \gt \log(m!/4) - \log 2$。

### 3.2 條件 Lang–Waldschmidt 臨界常數翻倍與無條件 Matveev／Yu／Laurent 審計〔僅紙面，未經專家核查〕

> **注意**：本小節關於猜想常數翻倍之推導屬**僅紙面**探索筆記（未在 Lean 形式化，亦未經外部數論專家審核），不寫入正式論文。

在 $\alpha = 0$ 多項式型 Lang–Waldschmidt 猜想 $-\log|\Lambda| \le C_{\mathrm{LW}}(\log B)\sum \log A_j$ 下，單點臨界常數為 $C_{\mathrm{LW}}^{\mathrm{crit}} = \frac{1}{2}$，紙面代入耦合乘積守恆律對 $\beta = o(n / \log n)$ 給出 $C_{\mathrm{LW}}^{\mathrm{crit, pair}} = 1$〔狀態：僅紙面，未經外部專家核查〕：

| 參數 $C_{\mathrm{LW}}$（單點於 $\ge 0.50$ 全數失效） | $\theta = 0.25$（$\beta \le n^{1/4}$） | $\theta = 0.50$（$\beta \le n^{1/2}$） | $\theta = 0.75$（$\beta \le n^{3/4}$） | 是否全數低於 $10^{15}$ 計算邊界？ |
|---:|---:|---:|---:|:---|
| **$0.50$** | **$34$** | **$535$** | **$2{,}205{,}984$** | 是 |
| **$0.60$** | **$119$** | **$1{,}877$** | **$20{,}980{,}874$** | 是 |
| **$0.75$** | **$903$** | **$24{,}599$** | **$1{,}134{,}958{,}426$** | 是 |
| **$0.85$** | **$45{,}155$** | **$607{,}453$** | **$65{,}738{,}948{,}355$** | 是（$\ll 10^{15}$） |

## 4. 三解與 $s$-元組解簇：赤道六邊形 $C_6$ 躍遷與超立方體最大割下界

為檢驗「三個或 $s$ 個靠近的解 $(n - \beta_{s-1}, \dots, n - \beta_1, n)$ 聯立多條廣義 Pell 方程能否消去非主種子或進一步壓縮對數線性形式維度」，`probe_triple_pell.py` 對三解八分拆與一般 $s$-立方體執行了完整代數與數值實驗：

### 4.1 三解八路互質分拆、非主種子交集與雙視窗 Wilson-QR 篩

設 $4 \le n_0 \lt n_1 \lt n_2$（$n_1 = n_2 - \beta_1,\; n_0 = n_2 - \beta_2$）同時為解，記 $y_r = 2 a_r + 1$。基底乘積 $a_0(a_0 + 1) = n_0! / 4$ 按每質數整除 $a_r$（位元 $0$）或 $a_r + 1$（位元 $1$）唯一分裂為 $\{0, 1\}^3$ 上 $8$ 個兩兩互質的正整數因子 $w_{ijk}$（$i, j, k \in \{0, 1\}$）：
- **Brown 三元組 $(4, 5, 7)$ 見證**：$n_0 = 4$，$\Pi_A = 5,\; \Pi_B = 42,\; \Pi_{AB} = 210$；$4!/4 = 6$ 分裂為 $w_{011} = 2,\; w_{111} = 3$，其餘六項 $w_{ijk} = 1$；三組 Cramer 因子對分別為 $(\delta_{A,1}, \delta_{A,2}) = (1, 4)$、$(\delta_{B,1}, \delta_{B,2}) = (1, 41)$、$(\delta_{AB,1}, \delta_{AB,2}) = (11, 19)$。
- **非主種子交集存活率（$100 \le n \lt 300$，$200$ 點）〔狀態：僅紙面〕**：因 $8$ 個區塊變數減去 $3$ 條連續差方程仍保留 $5$ 個代數自由度，三組廣義 Pell 方程聯立並不會在代數上強制非主種子為空；但在局部模 $8$ 與 Jacobi 二次互反交集下，存活率由單對的 $\sim 62\%$ 大幅壓低至 **$22.50\%$**（$(\beta_1, \beta_2) = (3, 6)$ 與 $(6, 11)$，排除 $77.50\%$）、$27.00\%$（$(3, 8)$）、$28.50\%$（$(5, 8)$）與 $27.50\%$（$(5, 11)$）。
- **增長間距三元組 $(n - 2b, n - b, n)$ 雙視窗 Wilson-QR 存活率（$N = 10^4$）〔狀態：僅紙面〕**：頂端區間 $(n - b, n]$ 內的每個質數同時約束下端兩解（存活機率 $1/4$），使成對 $(n - b, n)$ 對比三元組 $(n - 2b, n - b, n)$ 的存活率加速衰減：$b = 4$ 時 $75.25\% \to 50.03\%$，$b = 8$ 時 $59.65\% \to 27.65\%$，$b = 16$ 時 $37.45\% \to 7.50\%$，$b = 32$ 時 $14.00\% \to 0.49\%$，$b = 64$ 時 $1.87\% \to 0.00\%$。

### 4.2 赤道六邊形 $C_6$ 三分之一躍遷（$C_1^{\ast}(3) = 3$）與 $s$-立方體最大割地板（$> \frac{1}{4}$）

對一般 $s \ge 2$ 解簇 $(n_0 \lt n_1 \lt \dots \lt n_{s-1})$，每對指標 $0 \le i \lt j \lt s$ 的兩條有效 Kunrui Yu $p$-進位對數線性形式分別覆蓋超立方體單向切集 $H_{ij}^{(10)} = \{\mathbf{b} \in \{0,1\}^s : b_i = 1, b_j = 0\}$ 與 $H_{ij}^{(01)} = \{\mathbf{b} \in \{0,1\}^s : b_i = 0, b_j = 1\}$。

**引理 4.1（三解赤道六邊形 $C_6$ 三分之一組合界與紙面 $C_1^{\ast}(3) = 3$ 估算）〔純組合不等式：結構／障礙引理（Lean 4 形式化，`PadeLean.equatorial_six_cycle_third_bound`）；Stewart–Tijdeman–Yu 常數 $2 \to 3$ 推論：僅紙面，未經外部專家核查，不納入正式論文〕**  
當 $s = 3$ 時，兩極頂點 $000$ 與 $111$ 不屬於任何有效切集，其餘 $6$ 個赤道頂點在 $6$ 組有效成對切集下構成六邊形環 $C_6$：
$$(100, 101),\; (101, 001),\; (001, 011),\; (011, 010),\; (010, 110),\; (110, 100).$$
對任意非負權重 $L_{000}, \dots, L_{111} \ge 0$（總和 $L_{\mathrm{tot}}$），這 $6$ 條邊權重之和為 $2(L_{\mathrm{tot}} - L_{000} - L_{111}) \le 2 L_{\mathrm{tot}}$，故必有一組切集權重 $\le \frac{1}{3} L_{\mathrm{tot}}$（Lean 僅形式化至此組合不等式）。若在紙面上進一步將此切集代入 Kunrui Yu $p$-進位對數線性形式估計，對 $\beta_2 \le n^\theta$（$\theta \lt 1$）的三解組給出啟發式常數估算 $P^+(z_0^2 - 1) \ge (3 - o(1))\,\log\log z_0\,\frac{\log_3 z_0}{\log_4 z_0}$**〔警示：此經典常數改進宣稱屬僅紙面推導，未在 Lean 形式化 Yu 定理，寫入任何正式論文前須經超越數論專家級核查〕**。

**定理 4.2（$s$-立方體最大割極小極大定理與 $> \frac{1}{4}$ 維數下界）〔完整雙向極小極大緊界與 $> 1/4$ 不等式狀態：Lean 端到端，`PadeLean.exists_hypercube_ordered_cut_le_minimax`、`PadeLean.exists_weight_all_hypercube_ordered_cuts_eq_minimax` 與 `PadeLean.hypercube_max_cut_gt_quarter`；Yu 指數縮放數值表：僅紙面〕**  
對任意解簇規模 $s \ge 2$，$s(s - 1)$ 個有效切集上的極小極大權重比由均勻分佈於中間 Hamming 層 $|\mathbf{b}| = \lfloor s / 2 \rfloor$ 精確達到：
$$\mu(s) \;:=\; \max_{L \ge 0,\, \sum L_{\mathbf{b}} = 1}\;\min_{0 \le i \lt j \lt s,\; c \in \{10, 01\}} \sum_{\mathbf{b} \in H_{ij}^{(c)}} L_{\mathbf{b}} \;=\; \frac{\lfloor s / 2 \rfloor\,\lceil s / 2 \rceil}{s(s - 1)} \;\gt\; \frac{1}{4}, \qquad C_1^{\ast}(s) = \frac{1}{\mu(s)} \;\lt\; 4.$$

表 4.1 與表 4.2 列出 `probe_triple_pell.py` 驗證之精確極小極大比 $\mu(s)$、最大素因子常數 $C_1^{\ast}(s)$ 以及 Kunrui Yu $p$-進位對數線性形式上界 $\ln(\mathrm{RHS})$ 的隨 $s$ 飽和行為：

| 解簇規模 $s$ | 超立方體區塊數 $2^s$ | 有效 $p$-進位形式數 $s(s-1)$ | 精確極小極大比 $\mu(s)$ | 小數值 $\mu(s)$ | Stewart–Tijdeman–Yu 常數 $C_1^{\ast}(s)$ |
|---:|---:|---:|---:|---:|---:|
| $2$（成對） | $4$ | $2$ | $1 / 2$ | $0.500000$ | **$2.0000$** |
| **$3$（三元組）** | **$8$** | **$6$** | **$2 / 6 = 1 / 3$** | **$0.333333$** | **$3.0000$** |
| $4$ | $16$ | $12$ | $4 / 12 = 1 / 3$ | $0.333333$ | $3.0000$ |
| $5$ | $32$ | $20$ | $6 / 20 = 3 / 10$ | $0.300000$ | $3.3333$ |
| $6$ | $64$ | $30$ | $9 / 30 = 3 / 10$ | $0.300000$ | $3.3333$ |
| $8$ | $256$ | $56$ | $16 / 56 = 2 / 7$ | $0.285714$ | $3.5000$ |
| $10$ | $1{,}024$ | $90$ | $25 / 90 = 5 / 18$ | $0.277778$ | $3.6000$ |
| $20$ | $1{,}048{,}576$ | $380$ | $100 / 380 = 5 / 19$ | $0.263158$ | $3.8000$ |
| $s \to \infty$ 極限地板 | $\infty$ | $\infty$ | **$> 1 / 4$** | **$> 0.250000$** | **$< 4.0000$** |

| 尺度 $n$ | 目標 $\ln(-\ln|\Lambda|)$ | $s = 2$（$\mu = 1/2$）Yu $\ln(\mathrm{RHS})$ | $s = 3$（$\mu = 1/3$）Yu $\ln(\mathrm{RHS})$ | $s \to \infty$ 最大割地板（$1/4$）Yu $\ln(\mathrm{RHS})$ |
|---:|---:|---:|---:|---:|
| $10^4$ | $10.60$ | $5{,}868.8$ | **$3{,}927.2$**（$0.6692\times$） | $2{,}963.8$（$0.5050\times$） |
| $10^6$ | $15.67$ | $393{,}349.0$ | **$262{,}260.2$**（$0.6667\times$） | $196{,}711.8$（$0.5001\times$） |
| $10^{15}$ | $37.36$ | $1.649 \times 10^{14}$ | **$1.099 \times 10^{14}$**（$0.6667\times$） | **$8.243 \times 10^{13}$**（$0.5000\times$） |

## 5. `PadeLean/PellBetaBarriers.lean` 結構／障礙引理對照表（非計數上界定理）

以下代數恆等式、罕見寬間距排除引理（要求 $\beta \ge n/2$ **且** $\Pi_\beta(n)-1$ 為質數，對漸近計數上界幾無增益）與超立方體純組合引理已在 `pade-lean/PadeLean/PellBetaBarriers.lean` 中完成 Lean 4.36.0 機器驗證（零 `sorry`、零自訂公理，僅依賴 `[propext, Classical.choice, Quot.sound]`）。在倉庫 `README.md` 中，本模組獨立歸入**「結構／障礙引理」**檔位，與「Lean 端到端計數上界定理」明確區隔：

| Lean 4 定理名稱 | 對應數學命題摘要 | 驗證狀態 |
| :--- | :--- | :--- |
| `PadeLean.fallingProd_mul_factorial` | $\beta \le n$ 時，$\Pi_\beta(n)\,(n - \beta)! = n!$ | 結構／障礙引理（Lean 4） |
| `PadeLean.fallingProd_sub_one_coprime_factorial` | $1 \le \beta \le n$ 時，$\gcd(\Pi_\beta(n) - 1,\, \beta!) = 1$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_pair_pell_eq` | 解對 $(n - \beta, n)$ 滿足廣義 Pell 方程 $x^2 - \Pi_\beta(n) y^2 = 1 - \Pi_\beta(n)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_pair_gcd_splitting` | 任意 $4 \le n - \beta$ 解對誘導互質分裂 $d_1 d_2 = \Pi_\beta(n)$ 與兩兩互質四元組 $(u_1, u_2, v_1, v_2)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.cramer_delta_identities` | $\delta_1 \delta_2 = d_1 d_2 - 1$、四條 Cramer 恆等式與消去式 $d_2 v_1^2 = \delta_1(u_1 v_1) + u_2 v_1$ | 結構／障礙引理（Lean 4） |
| `PadeLean.cramer_delta_pos_and_conservation` | $\delta_1, \delta_2 \ge 1$、雙邊下界 $a \lt \Pi v_1^2,\; a \lt \Pi u_2^2$ 與乘積守恆律 $(\Pi - 1)a(a+1) \lt (A+1)^2$ | 結構／障礙引理（Lean 4） |
| `PadeLean.delta_dvd_two_of_principal_orbit` | 任意奇偶性下，主範數 $+1$ 軌道強制 $\delta_1 \in \{1, 2\} \lor \delta_2 \in \{1, 2\}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.principal_orbit_iff_delta_min_eq_one_of_even` | $2 \mid d_1 d_2$ 時，落於主 Pell 軌道 $\iff \delta_1 = 1 \lor \delta_2 = 1$ | 結構／障礙引理（Lean 4） |
| `PadeLean.wide_gap_nine_factorial_lt_four_fallingProd` | $4 \le n - \beta$ 且 $n \le 2\beta$ 時，$9\bigl((n - \beta)! + 1\bigr) \lt 4\Pi_\beta(n)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.wide_gap_brocard_pair_min_delta_gt_one` | 寬間距 $4 \le n - \beta,\; n \le 2\beta$ 下無條件有 $\delta_1 \ge 2$ 且 $\delta_2 \ge 2$ | 結構／障礙引理（Lean 4） |
| `PadeLean.wide_gap_brocard_pair_prime_pim1_impossible` | 寬間距 $4 \le n - \beta,\; n \le 2\beta$ 且 $\Pi_\beta(n) - 1$ 為質數時，$(n - \beta, n)$ 無條件無解 | 結構／障礙引理（Lean 4） |
| `PadeLean.equatorial_six_cycle_third_bound` | 三解八分拆赤道 $C_6$ 上至少一組有效成對權重和 $\le \frac{1}{3} L_{\mathrm{tot}}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.hypercube_max_cut_gt_quarter` | 對一切 $s \ge 2$，中間 Hamming 層見證比滿足 $\frac{\lfloor s/2\rfloor(s - \lfloor s/2\rfloor)}{s(s - 1)} \gt \frac{1}{4}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_triple_eight_way_splitting` | 任意三解 $(n - \beta_2, n - \beta_1, n)$（$4 \le n - \beta_2$）誘導 $\{0,1\}^3$ 兩兩互質八分拆 $w_{ijk}$ 及頂對赤道邊定位 | 結構／障礙引理（Lean 4） |
| `PadeLean.brown_triple_4_5_7_eight_way_witness` | Brown 三元組 $(4, 5, 7)$ 八路互質分拆 $(w_{011}=2, w_{111}=3)$ 與 Cramer 因子對 $((1,4),(1,41),(11,19))$ 機器驗證 | 結構／障礙引理（Lean 4） |
| `PadeLean.hypercube_ordered_cut_sum_le` | 任意 $s$ 與非負權重 $L$ 在全部 $s(s - 1)$ 組有序切集上的總權重和 $\le \lfloor s/2\rfloor\lceil s/2\rceil \sum_{\mathbf{b}} L_{\mathbf{b}}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.exists_hypercube_ordered_cut_le_minimax` | 對一切 $s \ge 2$ 及非負權重 $L$，必存在有序切集 $H_{i,j}$（$i \ne j$）權重 $\le \frac{\lfloor s/2\rfloor\lceil s/2\rceil}{s(s - 1)} L_{\mathrm{tot}}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.exists_weight_all_hypercube_ordered_cuts_eq_minimax` | 對一切 $s \ge 2$，中間 Hamming 層分佈在全部 $s(s - 1)$ 組有序切集上同時達到精確等號 $\frac{\lfloor s/2\rfloor\lceil s/2\rceil}{s(s - 1)} L_{\mathrm{tot}}$ | 結構／障礙引理（Lean 4） |
| `PadeLean.signHypercube_affine_hyperplane_nonzero_card_ge` | 對一切 $s \ge 1$、$\mathbf{c} \ne 0$ 及 $c_0 \in \mathbb{R}$，仿射超平面形式 $\sum_r c_r v_r + c_0$ 在 $\{-1, +1\}^s$ 上至少有 $2^{s-1}$ 個非零頂點 | 結構／障礙引理（Lean 4） |
| `PadeLean.signHypercube_hyperplane_nonzero_card_ge` | 對一切 $s \ge 1$ 及非零實係數 $\mathbf{c} \ne 0$，座標線性組合 $\sum_r c_r v_r$ 在 $\{-1, +1\}^s$ 上至少有 $2^{s-1}$ 個非零頂點（布林形式見 `boolHypercube_hyperplane_nonzero_card_ge`） | 結構／障礙引理（Lean 4） |
| `PadeLean.signHypercube_pair_diff_nonzero_card_eq` | 對一切 $s \ge 2$ 及 $i_0 \ne j_0$，成對差向量 $e_{i_0} - e_{j_0}$ 在 $\{-1, +1\}^s$ 上恰有 $2^{s-1}$ 個非零頂點（緊界達到） | 結構／障礙引理（Lean 4） |
| `PadeLean.coprime_hypercube_splitting` | 對一切 $s \in \mathbb{N}$、$M \ge 1$ 與 $s$ 組互質分解 $M \mid A_r B_r$，$M$ 誘導 $\{0,1\}^s$ 上 $2^s$ 路兩兩互質正因子分拆 | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_s_tuple_hypercube_splitting` | 對一切 $s$ 個 Brocard 解（$4 \le n_{r_0} \le n_r$），誘導 $(n_{r_0})!/4$ 之 $2^s$ 路兩兩互質分拆且所有有序切集乘積整除 $\gcd(A_i + 1, A_j)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_s_tuple_cut_log_and_prime_minimax` | 端到端連結 $s \ge 2$ 解簇分拆與極小極大定理：同時存在有序切集壓縮對數高度 $\log W \le \mu(s)\log((n_{r_0})!/4)$ 與質因數計數 $\omega(W) \le \mu(s)\omega((n_{r_0})!/4)$ | 結構／障礙引理（Lean 4） |
| `PadeLean.wilson_shifted_factorial_zmod` | 對一切質數 $p$ 與 $1 \le k \le p$，在 `ZMod p` 中證明 $(k - 1)!\,(p - k)! = (-1)^k$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_window_prime_wilson_qr_decoupling` | 視窗質數 Wilson-QR 解耦定理：$(p - k)! + 1 = y^2$ 強制 $(k - 1)!(y^2 - 1) = (-1)^k$ 與 `IsSquare (((k - 1)! + (-1)^k) * (k - 1)!)`（與上端 $x$ 完全解耦） | 結構／障礙引理（Lean 4） |
| `PadeLean.wilson_prime_of_brocard_pred_prime` | 邊界 Wilson 質數鎖定：質數 $p$ 滿足 $(p - 1)! + 1 = y^2$ 時必有 $p^2 \mid (p - 1)! + 1$ | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_beta6_internal_five_point_qr` | $\beta = 6$ 內部五點 $\{n-4,\dots,n\}$ 精確二次剩餘篩 $\{2, 2, 42, 138, 30\}$（含 $k = 6$ 處 Brown 解精確例外 $n = 11$） | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_pair_beta1_not_square` | $\beta = 1$ 非平方阻礙：$n \ge 5$ 且 $(n - 1, n)$ 同時為解時，$n$ 不可能為完全平方數 | 結構／障礙引理（Lean 4） |
| `PadeLean.brocard_beta1_unit_prime_factor_le` | $\beta = 1$ 次數不足素因子上界：對任意質數 $p \mid n$ 與非平凡範數 $+1$ 單位 $U_1^2 - n V_1^2 = 1$（$U_1 \ge 2$），必有 $p \le U_1 + 1$ | 結構／障礙引理（Lean 4） |

## 6. 固定小偶平移 $\beta = 6$ 直至 $n \le 10^7$ 之局部互反與視窗篩選極限（`probe_beta6_1e7.py`）

針對固定偶平移 $\beta = 6$（第一個虧格 $g - 1 = 2$ 之非撓超橢圓層），腳本 `post56_research/pell_beta_growth/probe_beta6_1e7.py`（輸出 `beta6_1e7_results.json`，`ALL_VERIFIED_PASS`）對全區間 $10 \le n \le 10^7$（共 $9{,}999{,}991$ 個連續整數）及分層樣本執行了精確局部篩選測試〔狀態：僅紙面〕：

1. **全區間 $10 \le n \le 10^7$ 視窗與邊界 Wilson-QR 排除定律**：
   結合兩端邊界 Wilson 質數 $\bmod\,p^2$ 條件（$p = n - 5$ 或 $p = n + 1$ 為質數時強制 $p^2 \mid (p - 1)! + 1$，在 $p \le 10^7 + 1$ 內無任何候選對存活）與內部五點二次剩餘條件（$p \in \{n - 4, n - 3, n - 2, n - 1, n\}$ 分別要求 $\left(\frac{2}{p}\right), \left(\frac{2}{p}\right), \left(\frac{42}{p}\right), \left(\frac{138}{p}\right), \left(\frac{30}{p}\right) \ne -1$），在全區間 $9{,}999{,}991$ 個整數中單憑區間 $[n - 5, n + 1]$ 內的質數即精確排除 **$2{,}707{,}007$ 點（$27.0701\%$）**，並隨尺度按質數定理 $O(1 / \log n)$ 緩慢對數衰減：
   - $[10, 99]$：$72.22\%$（$65 / 90$）；$[10^2, 10^3 - 1]$：$56.33\%$（$507 / 900$）；$[10^3, 10^4 - 1]$：$44.91\%$（$4{,}042 / 9{,}000$）；
   - $[10^4, 10^5 - 1]$：$36.44\%$（$32{,}798 / 90{,}000$）；$[10^5, 10^6 - 1]$：$30.74\%$（$276{,}623 / 900{,}000$）；$[10^6, 10^7]$：$26.59\%$（$2{,}392{,}972 / 9{,}000{,}001$）。

2. **$\Pi_6(n) - 1$ 質數與半質數模 $8$ 加 Jacobi 互反篩之跨數量級極限**：
   因 $16 \mid 6! \mid \Pi_6(n)$，任何合法非主因子對 $\delta_1 \delta_2 = \Pi_6(n) - 1$ 除奇素數塊 Jacobi 條件外，更須滿足精確 $2$-進位鎖定 $d_2 \equiv \delta_2 \pmod 8$（當 $16 \mid d_1$）或 $d_1 \equiv \delta_1 \pmod 8$（當 $16 \mid d_2$）：
   - 在 $64$ 位元內完整精確分解區間 $[10, 3700]$（$3{,}691$ 點，零未分解餘因子）上：質數佔 $14.034\%$（$518$ 點，$100\%$ 排除），半質數佔 $34.706\%$（$1{,}281$ 點）且其中 **$737 / 1281 = 57.533\%$** 被模 $8$ 與 Jacobi 互反律排除（另有 $185$ 個 $\Omega \ge 3$ 合數被排除），單靠 Pell 局部條件排除 $39.014\%$，與視窗 Wilson-QR 聯集後**純內稟局部排除率達 $69.900\%$（$2{,}580 / 3{,}691$）**。
   - 在高尺度分層視窗（每層 $1{,}000$ 點）中，**已認證半質數內部的條件互反排除率跨四個數量級穩定維持在 $53\%\text{–}64\%$**（$[9001, 10^4]$ 為 $58.38\%$，$[99001, 10^5]$ 為 $53.33\%$，$[999001, 10^6]$ 為 $55.40\%$，$[9999001, 10^7]$ 為 **$64.35\%$**〔$74 / 115$〕），而總體內稟排除下界隨質數／半質數密度按 $O(\log\log n / \log n)$ 平滑下降（$10^4$ 處 $\ge 59.5\%$，$10^5$ 處 $\ge 47.1\%$，$10^6$ 處 $\ge 40.2\%$，$10^7$ 處 $\ge 33.7\%$）。

3. **外部大質數成對聯合階乘二次剩餘衰減 $(1/4)^K$**：
   對大於 $10^7$ 的前 $K$ 個輔助質數 $q_1 = 10{,}000{,}019, \dots$ 同時檢驗 $(n - 6)! + 1$ 與 $n! + 1$ 之二次剩餘性，單點存活數按 $(1/2)^K$ 衰減（$K = 13$ 時仍餘 $1{,}236$ 點，$K = 16$ 時餘 $164$ 點），而成對聯合存活數精確按 **$(1/4)^K$** 平方加速衰減，僅需 **$K = 13$** 個輔助質數即在整個 $[10, 10^7]$ 區間達到 **`0` 存活點**。

## 7. 一鍵重現指令（倉庫根目錄執行）

```bash
python3 post56_research/pell_beta_growth/probe_pell_beta_growth.py
python3 post56_research/pell_beta_growth/probe_triple_pell.py
python3 post56_research/pell_beta_growth/probe_beta6_1e7.py
bash verify_all.sh
```

## 參考文獻

1. A. Baker, *Experiments on the $abc$-conjecture*, Publ. Math. Debrecen **65** (2004), 253–260.
2. P. T. Bateman and R. A. Horn, *A heuristic asymptotic formula concerning the distribution of prime numbers*, Math. Comp. **16** (1962), 363–367.
3. H. M. Bui, K. Pratt, and A. Zaharescu, *Power savings for counting solutions to polynomial-factorial equations*, Adv. Math. **422** (2023), 109021.
4. A. Epstein and J. Glickman, *C++ Brocard verification to $10^{15}$*, GitHub repository `jhg023/brocard`, 2020.
5. P. Erdős and J. L. Selfridge, *The product of consecutive integers is never a power*, Illinois J. Math. **19** (1975), 292–301.
6. P. Erdős and P. Turán, *On a problem of Sidon in additive number theory, and on some related problems*, J. London Math. Soc. **16** (1941), 212–215.
7. M. Laurent, *Linear forms in two logarithms and interpolation determinants, II*, Acta Arith. **133** (2008), 325–348.
8. F. Luca, *The Diophantine equation $P(x) = n!$ and a result of M. Overholt*, Glas. Mat. Ser. III **37(57)** (2002), 269–273.
9. E. M. Matveev, *An explicit lower bound for a homogeneous rational linear form in the logarithms of algebraic numbers, II*, Izv. Math. **64** (2000), 1217–1269.
10. T. Nagell, *Introduction to Number Theory*, John Wiley & Sons, New York, 1951.
11. M. Overholt, *The Diophantine equation $n! + 1 = m^2$*, Bull. London Math. Soc. **25** (1993), 104.
12. C. L. Stewart and R. Tijdeman, *On the greatest prime factor of $(n! + 1)$* / $S$-unit bounds, Acta Arith. (1976) & K. Yu (2007).
13. M. Waldschmidt, *Open Diophantine problems*, Mosc. Math. J. **4** (2004), 245–305.
14. K. Yu, *$p$-adic logarithmic forms and group varieties, III*, Forum Math. **19** (2007), 187–280.
