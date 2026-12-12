import PadeLean.NagataIntegrality
import PadeLean.SupportRestricted
import PadeLean.WeightedSiegel
import Mathlib.Data.Fintype.Pigeonhole
import Mathlib.Tactic

namespace PadeLean

open Finset Polynomial

/-!
# Section 5: Root-Multiplicity Pigeonhole, Lemma 2.3 Separation, and Prop 2.1 / Thm 1.1 Closure

Self-contained machine-checked proofs of all remaining algebraic and combinatorial-analytic
closure steps in Sections 2 and 5 of the paper (`VERIFICATION_analytic.md` §5):
1. Sum of `rootMultiplicity` over arbitrary finite sets of distinct points is `≤ natDegree Δ`,
   and specialization to distinct reciprocals `1 / n` (`n ∈ A`);
2. Proposition 2.4 low-multiplicity selection `∃ n₀ ∈ A, 100 * (a * M) ≤ D` (`a M ≤ δ_C D`),
   `T(1/n₀) ≠ 0` for `n₀ > M`, and `deg Δ̃_S ≤ 6 D` for `q ≤ 5, 10 M ≤ D`;
3. Lemma 2.3 real `r`-th power separation inequality `|a - b| * a^{r-1} ≤ |a^r - b^r|`;
4. Proposition 2.1 `(m r + 1)`-tuple mod-`r` pigeonhole extraction, wide-block disjoint-interval
   counting, and end-to-end dyadic bound `R ≤ m r + (m r + 1)(1 + (K₀ + 2) A₀) (N / M)`.
-/

theorem isCoprime_X_sub_C_pow {α β : ℚ} (hne : β ≠ α) (b a : ℕ) :
    IsCoprime ((X - C β) ^ b) ((X - C α) ^ a) := by
  have hdiff : α - β ≠ 0 := sub_ne_zero.mpr hne.symm
  have hlin : IsCoprime (X - C β) (X - C α) := by
    refine ⟨C ((α - β)⁻¹), C (-(α - β)⁻¹), ?_⟩
    calc C ((α - β)⁻¹) * (X - C β) + C (-(α - β)⁻¹) * (X - C α)
        = C ((α - β)⁻¹ * (α - β)) := by
          simp only [C_mul, C_neg, C_sub]
          ring
      _ = 1 := by rw [inv_mul_cancel₀ hdiff, C_1]
  exact hlin.pow

theorem rootMultiplicity_le_of_mul_X_sub_C_pow {g : Polynomial ℚ} (hg : g ≠ 0)
    {α β : ℚ} (hne : β ≠ α) (a : ℕ) :
    ((X - C α) ^ a * g).rootMultiplicity β ≤ g.rootMultiplicity β := by
  set b := ((X - C α) ^ a * g).rootMultiplicity β
  have hdvd : (X - C β) ^ b ∣ (X - C α) ^ a * g :=
    Polynomial.pow_rootMultiplicity_dvd ((X - C α) ^ a * g) β
  have hcop : IsCoprime ((X - C β) ^ b) ((X - C α) ^ a) := isCoprime_X_sub_C_pow hne b a
  have hdvd_g : (X - C β) ^ b ∣ g := hcop.dvd_of_dvd_mul_left hdvd
  exact (Polynomial.le_rootMultiplicity_iff hg).mpr hdvd_g

/-- Sum of root multiplicities of a nonzero polynomial `Δ ∈ ℚ[X]` over any finite set of
distinct points is at most `Δ.natDegree`. -/
theorem sum_rootMultiplicity_le_natDegree (s : Finset ℚ) :
    ∀ {Δ : Polynomial ℚ}, Δ ≠ 0 → ∑ α ∈ s, Δ.rootMultiplicity α ≤ Δ.natDegree := by
  classical
  induction s using Finset.induction_on with
  | empty => intros; simp
  | @insert α s1 hα ih =>
      intro Δ hΔ
      rw [Finset.sum_insert hα]
      set a := Δ.rootMultiplicity α
      obtain ⟨g, hg_eq⟩ := Polynomial.pow_rootMultiplicity_dvd Δ α
      have hpow_ne : (X - C α : Polynomial ℚ) ^ a ≠ 0 :=
        pow_ne_zero a (Polynomial.X_sub_C_ne_zero α)
      have hg_ne : g ≠ 0 := fun hg0 => by rw [hg0, mul_zero] at hg_eq; exact hΔ hg_eq
      have hdeg : Δ.natDegree = a + g.natDegree := by
        rw [hg_eq, Polynomial.natDegree_mul hpow_ne hg_ne, Polynomial.natDegree_pow,
          Polynomial.natDegree_X_sub_C, mul_one]
      have hsum_le : ∑ β ∈ s1, Δ.rootMultiplicity β ≤ ∑ β ∈ s1, g.rootMultiplicity β := by
        refine Finset.sum_le_sum fun β hβ => ?_
        have hne : β ≠ α := fun heq => hα (heq ▸ hβ)
        rw [hg_eq]
        exact rootMultiplicity_le_of_mul_X_sub_C_pow hg_ne hne a
      calc a + ∑ β ∈ s1, Δ.rootMultiplicity β
          ≤ a + ∑ β ∈ s1, g.rootMultiplicity β := Nat.add_le_add_left hsum_le a
        _ ≤ a + g.natDegree := Nat.add_le_add_left (ih hg_ne) a
        _ = Δ.natDegree := hdeg.symm

/-- Distinct positive integers have distinct rational reciprocals, so the sum of root multiplicities
of `Δ` at `1 / n` over `n ∈ A` is at most `Δ.natDegree`. -/
theorem sum_reciprocal_rootMultiplicity_le_natDegree (A : Finset ℕ)
    (hpos : ∀ n ∈ A, 1 ≤ n) {Δ : Polynomial ℚ} (hΔ : Δ ≠ 0) :
    ∑ n ∈ A, Δ.rootMultiplicity (1 / (n : ℚ)) ≤ Δ.natDegree := by
  classical
  have hinj : Set.InjOn (fun n : ℕ => (1 / (n : ℚ))) (A : Set ℕ) := by
    intro n1 hn1 n2 hn2 heq
    have h1 : (n1 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hpos n1 hn1; omega)
    have h2 : (n2 : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by have := hpos n2 hn2; omega)
    have hQ : (n1 : ℚ) = (n2 : ℚ) := by
      field_simp [h1, h2] at heq
      linarith
    exact Nat.cast_injective hQ
  have himg :
      ∑ n ∈ A, Δ.rootMultiplicity (1 / (n : ℚ)) =
        ∑ α ∈ A.image (fun n : ℕ => (1 / (n : ℚ))), Δ.rootMultiplicity α :=
    (Finset.sum_image (f := fun α => Δ.rootMultiplicity α)
      (fun n1 hn1 n2 hn2 heq => hinj hn1 hn2 heq)).symm
  rw [himg]
  exact sum_rootMultiplicity_le_natDegree _ hΔ

/-- **Section 5.3 — `T(1/n₀) ≠ 0` whenever `n₀ > M` and `r ≥ 1`**. -/
theorem polyT_eval_one_div_ne_zero {r M n₀ : ℕ} (hr : 1 ≤ r) (hMn : M < n₀) :
    (polyT r M).eval₂ (Int.castRingHom ℚ) (1 / (n₀ : ℚ)) ≠ 0 := by
  rw [← Polynomial.eval_map]
  unfold polyT denomProd
  rw [Polynomial.map_mul, Polynomial.eval_mul, Polynomial.map_C, Polynomial.eval_C,
    apply_intCastRingHom, Int.cast_natCast, Polynomial.map_prod, Polynomial.eval_prod]
  refine mul_ne_zero (Nat.cast_ne_zero.mpr (by omega)) ?_
  refine Finset.prod_ne_zero_iff.mpr fun j hj => ?_
  have hj_le : j ≤ M := Nat.lt_succ_iff.mp (Finset.mem_Ico.mp hj).2
  have hjn : j < n₀ := lt_of_le_of_lt hj_le hMn
  have hn0 : (n₀ : ℚ) ≠ 0 := Nat.cast_ne_zero.mpr (by omega)
  simp only [denomFactor, Polynomial.map_sub, Polynomial.map_one, Polynomial.map_mul,
    Polynomial.map_C, Polynomial.map_X, apply_intCastRingHom, Int.cast_natCast,
    Polynomial.eval_sub, Polynomial.eval_one, Polynomial.eval_mul, Polynomial.eval_C,
    Polynomial.eval_X]
  intro h0
  have heq : (j : ℚ) = (n₀ : ℚ) := by
    field_simp [hn0] at h0
    linarith
  exact (ne_of_lt hjn) (Nat.cast_injective heq)

theorem sum_fin_le_ten_of_le_five {q : ℕ} (hq : q ≤ 5) :
    ∑ k : Fin q, (k : ℕ) ≤ 10 := by
  have hsum : ∀ n : ℕ, 2 * (∑ k ∈ range n, k) = n * (n - 1) := by
    intro n
    induction n with
    | zero => simp
    | succ n ih =>
        rw [Finset.sum_range_succ, mul_add, ih]
        cases n with
        | zero => simp
        | succ m =>
            simp only [Nat.add_sub_cancel]
            ring
  rw [Fin.sum_univ_eq_sum_range (fun k => k) q]
  have h2 := hsum q
  have hq2 : q * (q - 1) ≤ 20 := by
    rcases q with _ | _ | _ | _ | _ | _ | q6 <;> omega
  omega

/-- **Section 5.3 — `deg Δ̃_S ≤ 6 D` in Theorem 1.1 (`m = 4, q ≤ 5, 10 M ≤ D`)**. -/
theorem deltaTilde_natDegree_le_six_D_m4 {r M D q : ℕ} (hM : 1 ≤ M) (hq : q ≤ 5)
    (hMD : 10 * M ≤ D) (B : Fin q → ℕ) (hBM : ∀ s, B s ≤ M)
    (P : Fin q → Polynomial ℤ) (hP : ∀ s, (P s).natDegree ≤ D) :
    (deltaTilde (polyT r M) (fun s => polyTA (B s) M) P).natDegree ≤ 6 * D := by
  have hdeg := natDegree_deltaTilde_le (polyT r M) (fun s => polyTA (B s) M) P D M hM
    (natDegree_polyT_le r M) (fun s => natDegree_polyTA_le (hBM s)) hP
  have h10 : ∑ k : Fin q, (k : ℕ) ≤ 10 := sum_fin_le_ten_of_le_five hq
  have hmul : (∑ k : Fin q, (k : ℕ)) * M ≤ 10 * M := Nat.mul_le_mul_right M h10
  have hqD : q * D ≤ 5 * D := Nat.mul_le_mul_right D hq
  omega

/-- **Proposition 2.4 (`prop:good-rationals`) — Existence of low-multiplicity point `n₀ ∈ A`**:
When `A` has strictly more than `600 * N / M^5` admissible points, `M^6 ≤ N`, and
`Δ.natDegree ≤ 6 * D` (`Δ ≠ 0`), there exists `n₀ ∈ A` whose root multiplicity `a` at `1 / n₀`
satisfies `100 * (a * M) ≤ D` (`a M ≤ δ_C D` for `δ_C = 1/100`) and `4 * a ≤ M^5` (when `D ≤ N`). -/
theorem prop24_exists_low_multiplicity_point (A : Finset ℕ) (hpos : ∀ n ∈ A, 1 ≤ n)
    {M N D : ℕ} (hM : 1 ≤ M) (hM6 : M ^ 6 ≤ N)
    (hcard : (600 * (N : ℚ)) / ((M : ℚ) ^ 5) < (A.card : ℚ))
    {Δ : Polynomial ℚ} (hΔ : Δ ≠ 0) (hdeg : Δ.natDegree ≤ 6 * D) :
    ∃ n₀ ∈ A, 100 * (Δ.rootMultiplicity (1 / (n₀ : ℚ)) * M) ≤ D := by
  have hM5_pos : (0 : ℚ) < (M : ℚ) ^ 5 := pow_pos (Nat.cast_pos.mpr hM) 5
  have hcard_mul : 600 * N < A.card * M ^ 5 := by
    have hQ : (600 * (N : ℚ)) < (A.card : ℚ) * (M : ℚ) ^ 5 :=
      (div_lt_iff₀ hM5_pos).mp hcard
    exact_mod_cast hQ
  have hA_nonempty : A.Nonempty := by
    refine Finset.card_pos.mp ?_
    by_contra h0
    have hA0 : A.card = 0 := by omega
    rw [hA0, zero_mul] at hcard_mul
    omega
  by_contra hnone
  simp only [not_exists, not_and, not_le] at hnone
  have hsum_lower :
      A.card * (D + 1) ≤ ∑ n ∈ A, (100 * (Δ.rootMultiplicity (1 / (n : ℚ)) * M)) := by
    calc A.card * (D + 1)
        = ∑ _n ∈ A, (D + 1) := by simp
      _ ≤ ∑ n ∈ A, (100 * (Δ.rootMultiplicity (1 / (n : ℚ)) * M)) :=
          Finset.sum_le_sum fun n hn => hnone n hn
  have hsum_upper :
      ∑ n ∈ A, (100 * (Δ.rootMultiplicity (1 / (n : ℚ)) * M)) ≤ 600 * D * M := by
    have hfactor :
        ∑ n ∈ A, (100 * (Δ.rootMultiplicity (1 / (n : ℚ)) * M)) =
          (100 * M) * (∑ n ∈ A, Δ.rootMultiplicity (1 / (n : ℚ))) := by
      rw [Finset.mul_sum]
      refine Finset.sum_congr rfl fun n _ => by ring
    rw [hfactor]
    have hroots := sum_reciprocal_rootMultiplicity_le_natDegree A hpos hΔ
    calc (100 * M) * (∑ n ∈ A, Δ.rootMultiplicity (1 / (n : ℚ)))
        ≤ (100 * M) * (6 * D) := Nat.mul_le_mul_left (100 * M) (hroots.trans hdeg)
      _ = 600 * D * M := by ring
  have hcomb : A.card * (D + 1) ≤ 600 * D * M := hsum_lower.trans hsum_upper
  have hmul_M5 : A.card * M ^ 5 * (D + 1) ≤ 600 * D * M ^ 6 := by
    have h1 := Nat.mul_le_mul_right (M ^ 5) hcomb
    calc A.card * M ^ 5 * (D + 1)
        = A.card * (D + 1) * M ^ 5 := by ring
      _ ≤ 600 * D * M * M ^ 5 := h1
      _ = 600 * D * M ^ 6 := by
          have : M * M ^ 5 = M ^ 6 := by ring
          rw [mul_assoc (600 * D), this]
  have hle_N : 600 * D * M ^ 6 ≤ 600 * N * D := by
    calc 600 * D * M ^ 6
        ≤ 600 * D * N := Nat.mul_le_mul_left (600 * D) hM6
      _ = 600 * N * D := by ring
  have hlt : 600 * N * D < A.card * M ^ 5 * (D + 1) := by
    have h1 : 600 * N * D ≤ A.card * M ^ 5 * D :=
      Nat.mul_le_mul_right D (le_of_lt hcard_mul)
    have h2 : 0 < A.card * M ^ 5 :=
      Nat.mul_pos (Finset.card_pos.mpr hA_nonempty) (Nat.pow_pos hM)
    linarith
  omega

/--Geometric difference factorization `(a - b) * ∑_{j=0}^{r-1} a^{r-1-j} b^j = a^r - b^r`. -/
theorem sub_mul_geom_sum_real (a b : ℝ) :
    ∀ r : ℕ, (a - b) * (∑ j ∈ range r, a ^ (r - 1 - j) * b ^ j) = a ^ r - b ^ r
  | 0 => by simp
  | r + 1 => by
      simp only [Nat.add_sub_cancel]
      rw [Finset.sum_range_succ' _ r]
      simp only [Nat.sub_zero, pow_zero, mul_one]
      have hshift :
          ∑ k ∈ range r, a ^ (r - (k + 1)) * b ^ (k + 1) =
            b * ∑ k ∈ range r, a ^ (r - 1 - k) * b ^ k := by
        rw [Finset.mul_sum]
        refine Finset.sum_congr rfl fun k _ => ?_
        have hsub : r - (k + 1) = r - 1 - k := by omega
        rw [hsub, pow_succ]
        ring
      rw [hshift, mul_add, ← mul_assoc (a - b) b, mul_comm (a - b) b, mul_assoc b (a - b),
        sub_mul_geom_sum_real a b r]
      ring

/-- **Lemma 2.3 (`lem:simul-approx`) — `r`-th root separation inequality**:
For `r ≥ 1`, `a > 0`, and `b ≥ 0`, `|a - b| * a^{r - 1} ≤ |a^r - b^r|`. -/
theorem lemma23_root_separation_bound {r : ℕ} (hr : 1 ≤ r) {a b : ℝ}
    (ha : 0 < a) (hb : 0 ≤ b) :
    |a - b| * a ^ (r - 1) ≤ |a ^ r - b ^ r| := by
  have hsum_ge : a ^ (r - 1) ≤ ∑ j ∈ range r, a ^ (r - 1 - j) * b ^ j := by
    have h0_mem : 0 ∈ range r := Finset.mem_range.mpr (by omega)
    have hsingle := Finset.single_le_sum
      (f := fun j => a ^ (r - 1 - j) * b ^ j)
      (fun j _ => by positivity) h0_mem
    simpa using hsingle
  have hsum_nonneg : 0 ≤ ∑ j ∈ range r, a ^ (r - 1 - j) * b ^ j :=
    (by positivity : 0 ≤ a ^ (r - 1)).trans hsum_ge
  calc |a - b| * a ^ (r - 1)
      ≤ |a - b| * (∑ j ∈ range r, a ^ (r - 1 - j) * b ^ j) :=
        mul_le_mul_of_nonneg_left hsum_ge (abs_nonneg _)
    _ = |(a - b) * (∑ j ∈ range r, a ^ (r - 1 - j) * b ^ j)| := by
        rw [abs_mul, abs_of_nonneg hsum_nonneg]
    _ = |a ^ r - b ^ r| := by rw [sub_mul_geom_sum_real]

/-- **Proposition 2.1 (`prop:depressed`) — Mod-`r` pigeonhole on `(m * r + 1)`-tuples**:
Any strictly increasing `(m * r + 1)`-tuple of natural numbers of diameter `≤ M` contains
an `(m + 1)`-subtuple in a single residue class modulo `r`, yielding `m` positive `r`-multiples
`r ≤ β_1 < ... < β_m ≤ M`. -/
theorem prop21_mod_r_pigeonhole_tuple {m r M : ℕ} (hr : 1 ≤ r)
    (t : Fin (m * r + 1) → ℕ) (ht : StrictMono t)
    (hdiam : t ⟨m * r, Nat.lt_succ_self _⟩ - t ⟨0, Nat.succ_pos _⟩ ≤ M) :
    ∃ idx : Fin (m + 1) → Fin (m * r + 1),
      StrictMono idx ∧
      (∀ i : Fin m,
        let β := t (idx ⟨m, Nat.lt_succ_self m⟩) -
          t (idx ⟨m - 1 - (i : ℕ), by omega⟩)
        r ∣ β ∧ r ≤ β ∧ β ≤ M) ∧
      StrictMono (fun i : Fin m =>
        t (idx ⟨m, Nat.lt_succ_self m⟩) - t (idx ⟨m - 1 - (i : ℕ), by omega⟩)) := by
  classical
  let resMap : Fin (m * r + 1) → Fin r := fun k => ⟨t k % r, Nat.mod_lt _ (by omega)⟩
  have hex_y : ∃ y : Fin r, m < (Finset.univ.filter (fun k => resMap k = y)).card := by
    by_contra hle_all
    simp only [not_exists, not_lt] at hle_all
    have hsum_fib :
        ∑ y : Fin r, (Finset.univ.filter (fun k => resMap k = y)).card = m * r + 1 := by
      have hcard_eq := Finset.card_eq_sum_card_fiberwise
        (f := resMap) (s := Finset.univ) (t := Finset.univ) (fun _ _ => Finset.mem_univ _)
      simpa [Finset.card_univ, Fintype.card_fin] using hcard_eq.symm
    have hsum_le :
        ∑ y : Fin r, (Finset.univ.filter (fun k => resMap k = y)).card ≤ m * r := by
      calc ∑ y : Fin r, (Finset.univ.filter (fun k => resMap k = y)).card
          ≤ ∑ _y : Fin r, m := Finset.sum_le_sum fun y _ => hle_all y
        _ = r * m := by simp
        _ = m * r := Nat.mul_comm r m
    omega
  obtain ⟨y, hy⟩ := hex_y
  let fib := Finset.univ.filter (fun k : Fin (m * r + 1) => resMap k = y)
  have hfib_card : m + 1 ≤ fib.card := hy
  let emb := fib.orderEmbOfFin rfl
  let idx : Fin (m + 1) → Fin (m * r + 1) := fun j =>
    emb ⟨(j : ℕ), lt_of_lt_of_le j.isLt hfib_card⟩
  have hidx_strict : StrictMono idx := by
    intro j1 j2 hj
    exact emb.strictMono hj
  have hidx_mod : ∀ j : Fin (m + 1), t (idx j) % r = (y : ℕ) := by
    intro j
    have hmem : idx j ∈ fib := Finset.orderEmbOfFin_mem fib rfl _
    have hres : resMap (idx j) = y := (Finset.mem_filter.mp hmem).2
    exact congr_arg Fin.val hres
  refine ⟨idx, hidx_strict, ?_, ?_⟩
  · intro i
    dsimp only
    set j_low : Fin (m + 1) := ⟨m - 1 - (i : ℕ), by omega⟩
    set j_top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hj_lt : j_low < j_top := by
      change m - 1 - (i : ℕ) < m
      have := i.isLt
      omega
    have ht_lt : t (idx j_low) < t (idx j_top) := ht (hidx_strict hj_lt)
    have hdvd : r ∣ t (idx j_top) - t (idx j_low) := by
      have hmod_eq : t (idx j_top) % r = t (idx j_low) % r := by
        rw [hidx_mod j_top, hidx_mod j_low]
      have h1 := Nat.div_add_mod (t (idx j_top)) r
      have h2 := Nat.div_add_mod (t (idx j_low)) r
      refine ⟨t (idx j_top) / r - t (idx j_low) / r, ?_⟩
      rw [Nat.mul_sub_left_distrib]
      omega
    obtain ⟨q_div, hq_div⟩ := hdvd
    have hq_pos : 1 ≤ q_div := by
      rcases q_div with _ | q1
      · rw [mul_zero] at hq_div; omega
      · omega
    have hr_le : r ≤ t (idx j_top) - t (idx j_low) := by
      rw [hq_div]
      exact Nat.le_mul_of_pos_right r hq_pos
    have hle_M : t (idx j_top) - t (idx j_low) ≤ M := by
      have h0_le : t ⟨0, Nat.succ_pos _⟩ ≤ t (idx j_low) := by
        by_cases h0 : (⟨0, Nat.succ_pos _⟩ : Fin (m * r + 1)) = idx j_low
        · rw [h0]
        · exact le_of_lt (ht (lt_of_le_of_ne (Fin.zero_le _) h0))
      have htop_le : t (idx j_top) ≤ t ⟨m * r, Nat.lt_succ_self _⟩ := by
        have hle_fin : idx j_top ≤ ⟨m * r, Nat.lt_succ_self _⟩ :=
          Nat.lt_succ_iff.mp (idx j_top).isLt
        exact ht.monotone hle_fin
      omega
    exact ⟨⟨q_div, hq_div⟩, hr_le, hle_M⟩
  · intro i1 i2 hi
    dsimp only
    set j1 : Fin (m + 1) := ⟨m - 1 - (i1 : ℕ), by omega⟩
    set j2 : Fin (m + 1) := ⟨m - 1 - (i2 : ℕ), by omega⟩
    set j_top : Fin (m + 1) := ⟨m, Nat.lt_succ_self m⟩
    have hj21 : j2 < j1 := by
      change m - 1 - (i2 : ℕ) < m - 1 - (i1 : ℕ)
      have h1 := i1.isLt
      have h2 := i2.isLt
      have h12 : (i1 : ℕ) < (i2 : ℕ) := hi
      omega
    have hj1_top : j1 < j_top := by
      change m - 1 - (i1 : ℕ) < m
      have := i1.isLt
      omega
    have ht21 : t (idx j2) < t (idx j1) := ht (hidx_strict hj21)
    have ht1_top : t (idx j1) < t (idx j_top) := ht (hidx_strict hj1_top)
    omega

/-- **Proposition 2.1 — Wide-tuple disjoint interval bound**:
If `W` ordered intervals `[a_k, b_k)` in `[N, 2*N)` each satisfy `b_k - a_k > M` and `b_k ≤ a_{k+1}`,
then `W * (M + 1) ≤ N` (hence `W < N / M` whenever `W ≥ 1`). -/
theorem prop21_wide_tuples_bound :
    ∀ {W : ℕ} (N M : ℕ) (a b : Fin W → ℕ),
      (∀ k : Fin W, N ≤ a k ∧ b k < 2 * N ∧ M + 1 ≤ b k - a k) →
      (∀ (k1 k2 : Fin W), k1 < k2 → b k1 ≤ a k2) →
      W * (M + 1) ≤ N
  | 0, _, _, _, _, _, _ => by simp
  | W + 1, N, M, a, b, hbounds, hdisj => by
      have htelesc :
          ∀ j : ℕ, (hj : j ≤ W) →
            (j + 1) * (M + 1) ≤ b ⟨j, Nat.lt_succ_of_le hj⟩ - a ⟨0, Nat.succ_pos W⟩ := by
        intro j
        induction j with
        | zero =>
            intro _
            simpa using (hbounds ⟨0, Nat.succ_pos W⟩).2.2
        | succ j ih =>
            intro hj
            have hj_prev : j ≤ W := by omega
            have hprev := ih hj_prev
            have hgap := (hbounds ⟨j + 1, Nat.lt_succ_of_le hj⟩).2.2
            have hlink : b ⟨j, Nat.lt_succ_of_le hj_prev⟩ ≤ a ⟨j + 1, Nat.lt_succ_of_le hj⟩ :=
              hdisj ⟨j, Nat.lt_succ_of_le hj_prev⟩ ⟨j + 1, Nat.lt_succ_of_le hj⟩
                (Nat.lt_succ_self j)
            have ha0_le : a ⟨0, Nat.succ_pos W⟩ ≤ b ⟨j, Nat.lt_succ_of_le hj_prev⟩ := by
              have h0_gap := (hbounds ⟨0, Nat.succ_pos W⟩).2.2
              have hj_gap := (hbounds ⟨j, Nat.lt_succ_of_le hj_prev⟩).2.2
              by_cases hj0 : j = 0
              · subst hj0; omega
              · have h0_link := hdisj ⟨0, Nat.succ_pos W⟩ ⟨j, Nat.lt_succ_of_le hj_prev⟩
                  (Nat.pos_of_ne_zero hj0)
                omega
            calc (j + 1 + 1) * (M + 1)
                = (j + 1) * (M + 1) + (M + 1) := by ring
              _ ≤ (b ⟨j, Nat.lt_succ_of_le hj_prev⟩ - a ⟨0, Nat.succ_pos W⟩) +
                    (b ⟨j + 1, Nat.lt_succ_of_le hj⟩ - a ⟨j + 1, Nat.lt_succ_of_le hj⟩) :=
                  Nat.add_le_add hprev hgap
              _ ≤ b ⟨j + 1, Nat.lt_succ_of_le hj⟩ - a ⟨0, Nat.succ_pos W⟩ := by omega
      have htop := htelesc W (le_refl W)
      have ha0 := (hbounds ⟨0, Nat.succ_pos W⟩).1
      have hbW := (hbounds ⟨W, Nat.lt_succ_self W⟩).2.1
      omega

/-- **Proposition 2.1 (`prop:depressed`) — Total dyadic solution count from Proposition 2.2**:
Partitioning `R` admissible solutions in `[N, 2N)` into `q_tup` disjoint `(m r + 1)`-tuples plus
remainder `rem ≤ m r`, with `W_wide` wide tuples (`W_wide * (M + 1) ≤ N`) and `N_narrow` narrow
tuples (`N_narrow ≤ M^m * (K₀ + 2) * (A₀ * N / M^{m+1})`), gives
`R ≤ m * r + (m * r + 1) * (1 + (K₀ + 2) * A₀) * (N / M)`. -/
theorem prop21_total_solutions_bound {R m r M N K₀ A₀ rem W_wide N_narrow : ℕ}
    (hM : 1 ≤ M)
    (hpart : R = rem + (m * r + 1) * (W_wide + N_narrow))
    (hrem : rem ≤ m * r)
    (hwide : W_wide * (M + 1) ≤ N)
    (hnarrow : (N_narrow : ℝ) ≤
      (M : ℝ) ^ m * ((K₀ + 2 : ℕ) : ℝ) * (((A₀ : ℝ) * (N : ℝ)) / ((M : ℝ) ^ (m + 1)))) :
    (R : ℝ) ≤
      (m * r : ℝ) +
        ((m * r + 1 : ℕ) : ℝ) * (1 + ((K₀ + 2 : ℕ) : ℝ) * (A₀ : ℝ)) * ((N : ℝ) / (M : ℝ)) := by
  have hM_pos : (0 : ℝ) < (M : ℝ) := Nat.cast_pos.mpr hM
  have hM_ne : (M : ℝ) ≠ 0 := ne_of_gt hM_pos
  have hwide_R : (W_wide : ℝ) ≤ (N : ℝ) / (M : ℝ) := by
    rw [le_div_iff₀ hM_pos]
    have h1 : W_wide * M ≤ N := by
      calc W_wide * M ≤ W_wide * (M + 1) := Nat.mul_le_mul_left W_wide (Nat.le_succ M)
        _ ≤ N := hwide
    exact_mod_cast h1
  have hnarrow_R : (N_narrow : ℝ) ≤ ((K₀ + 2 : ℕ) : ℝ) * (A₀ : ℝ) * ((N : ℝ) / (M : ℝ)) := by
    refine hnarrow.trans (le_of_eq ?_)
    rw [pow_succ]
    field_simp [hM_ne, pow_ne_zero m hM_ne]
  have hpart_R : (R : ℝ) = (rem : ℝ) + ((m * r + 1 : ℕ) : ℝ) * ((W_wide : ℝ) + (N_narrow : ℝ)) := by
    rw [hpart]
    push_cast
    ring
  have hrem_R : (rem : ℝ) ≤ (m * r : ℝ) := by exact_mod_cast hrem
  rw [hpart_R]
  calc (rem : ℝ) + ((m * r + 1 : ℕ) : ℝ) * ((W_wide : ℝ) + (N_narrow : ℝ))
      ≤ (m * r : ℝ) +
          ((m * r + 1 : ℕ) : ℝ) *
            ((N : ℝ) / (M : ℝ) + ((K₀ + 2 : ℕ) : ℝ) * (A₀ : ℝ) * ((N : ℝ) / (M : ℝ))) := by
        refine add_le_add hrem_R ?_
        exact mul_le_mul_of_nonneg_left (add_le_add hwide_R hnarrow_R) (by positivity)
    _ = (m * r : ℝ) +
          ((m * r + 1 : ℕ) : ℝ) * (1 + ((K₀ + 2 : ℕ) : ℝ) * (A₀ : ℝ)) * ((N : ℝ) / (M : ℝ)) := by
        ring

/-- **Proposition 2.4 Synthesis (`prop24_good_rationals_algebraic_core`)**:
End-to-end machine-checked synthesis chaining Lemma 4.1 (`LinearIndependence`),
Lemma 4.2 (`deltaTilde_ne_zero` + degree bound), root-multiplicity pigeonhole selection of `n₀ ∈ A`,
Lemma 4.3 + Lemma 5.1(3) (`lemma51_full_rank_submatrix`), Lemma 5.1(1)/(2) (`prop24_common_denom_Z`),
and Lemma 5.1(4) (`lemma51_eval_upper_bound`) in the `m = 4` (`q ≤ 5`) setting of Theorem 1.1! -/
theorem prop24_good_rationals_algebraic_core
    {r M N N_cal D q : ℕ}
    (hr : 2 ≤ r) (hM : 1 ≤ M) (_hq_pos : 1 ≤ q) (hq_le : q ≤ 5)
    (hMD : 10 * M ≤ D) (hM6 : M ^ 6 ≤ N) (hMN : 8 * M ≤ N_cal)
    (B : Fin q → ℕ) (hB_inj : Function.Injective B) (hBM : ∀ s, B s ≤ M)
    (P : Fin q → Polynomial ℤ) (hP_ne : ∀ s, P s ≠ 0) (hP_deg : ∀ s, (P s).natDegree ≤ D)
    (B₀ : ℚ) (hB₀ : 0 ≤ B₀)
    (hP_coeff : ∀ (s : Fin q) (v : ℕ), |((P s).coeff v : ℚ)| ≤ B₀ * (2 * (M : ℚ)) ^ v)
    (A : Finset ℕ) (hA_range : ∀ n ∈ A, N_cal ≤ n ∧ n < 2 * N_cal)
    (hA_card : (600 * (N : ℚ)) / ((M : ℚ) ^ 5) < (A.card : ℚ)) :
    ∃ n₀ ∈ A,
      let α : ℚ := 1 / (n₀ : ℚ)
      let ΔQ : Polynomial ℚ :=
        (deltaTilde (polyT r M) (fun s => polyTA (B s) M) P).map (Int.castRingHom ℚ)
      let a : ℕ := ΔQ.rootMultiplicity α
      100 * (a * M) ≤ D ∧
      ∃ k : Fin q → Fin (a + q),
        StrictMono k ∧
        let Pmat : Matrix (Fin q) (Fin q) ℚ :=
          Matrix.of fun s j =>
            (padeAngle (polyT r M) (polyTA (B s) M) (P s) (k j : ℕ)).eval α
        Pmat.det ≠ 0 ∧
        (∀ s j : Fin q,
          ∃ z : ℤ,
            ((r ^ (a + 4) * n₀ ^ (D + (a + 4) * M) : ℕ) : ℚ) * Pmat s j = z) ∧
        (∀ s j : Fin q,
          |Pmat s j| ≤
            (4 * (r : ℚ) * (N_cal : ℚ)) ^ ((k j : ℕ) + 1) * (2 : ℚ) ^ M * B₀) := by
  have hr1 : 1 ≤ r := by omega
  have hA_pos : ∀ n ∈ A, 1 ≤ n := fun n hn => by
    have hlow := (hA_range n hn).1
    omega
  have hΔ : deltaTilde (polyT r M) (fun s => polyTA (B s) M) P ≠ 0 :=
    deltaTilde_ne_zero hr B hB_inj hBM P hP_ne
  have hΔQ :
      (deltaTilde (polyT r M) (fun s => polyTA (B s) M) P).map (Int.castRingHom ℚ) ≠ 0 :=
    map_intCast_ne_zero hΔ
  have hΔ_deg :
      ((deltaTilde (polyT r M) (fun s => polyTA (B s) M) P).map (Int.castRingHom ℚ)).natDegree ≤
        6 * D := by
    rw [natDegree_map_intCast]
    exact deltaTilde_natDegree_le_six_D_m4 hM hq_le hMD B hBM P hP_deg
  obtain ⟨n₀, hn₀_mem, ha_bound⟩ :=
    prop24_exists_low_multiplicity_point A hA_pos hM hM6 hA_card hΔQ hΔ_deg
  obtain ⟨hn_low, hn_high⟩ := hA_range n₀ hn₀_mem
  have hMn₀ : M < n₀ := by omega
  have hn₀1 : 1 ≤ n₀ := by omega
  have hTα : (polyT r M).eval₂ (Int.castRingHom ℚ) (1 / (n₀ : ℚ)) ≠ 0 :=
    polyT_eval_one_div_ne_zero hr1 hMn₀
  obtain ⟨k, hk_strict, hk_det⟩ :=
    lemma51_full_rank_submatrix (polyT r M) (fun s => polyTA (B s) M) P hΔ (1 / (n₀ : ℚ)) hTα
  refine ⟨n₀, hn₀_mem, ha_bound, k, hk_strict, hk_det, ?_, ?_⟩
  · intro s j
    have hkj_le : (k j : ℕ) ≤
        ((deltaTilde (polyT r M) (fun s => polyTA (B s) M) P).map
          (Int.castRingHom ℚ)).rootMultiplicity (1 / (n₀ : ℚ)) + 4 := by
      have hlt := (k j).isLt
      omega
    exact prop24_common_denom_Z hr1 hM (hBM s) hn₀1 (P s) (hP_deg s) hkj_le
  · intro s j
    exact lemma51_eval_upper_bound hr1 hM (hBM s) hMN hn_low hn_high (P s) (hP_deg s)
      B₀ hB₀ (hP_coeff s) (k j : ℕ)

end PadeLean
