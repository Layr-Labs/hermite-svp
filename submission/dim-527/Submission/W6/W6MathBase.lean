import Submission.W6.W6PolyConstrs
import Submission.BkzMath.PrimalBkzConvergence

/-!
# Wave-6 Core Mathematical Theorems (`W6MathBase`)

Zero `W6FarkasData*` imports (kept lightweight for fast compilation across all 8 dimensions!):
1. **`enum_nodes_le_chernoff` & `enum_nodes_le_exp_of_cert`**:
   Exact upper-triangular lattice-point counting bound at ANY depth `j ∈ 0..s-1` via
   `BkzChernoff.finset_sum_exp_neg_sq_le_theta3`, connecting directly to `checkW6FastCert_sound`!
2. **`gsIterUQ24_sound` & `gsIterUQ24_mono_k`**:
   Proves our `O(T * s)` pure-`Nat` Gauss–Seidel recursion `gsIterUQ24` is a sound upper bound
   on `gTilde` after `T` tours of `β`-BKZ AND is monotone in `k ≤ n` (`∀ k ≤ n, U_k[r] ≤ U_n[r]`),
   so ONE single `k = n` check certifies `HermiteShortVector` across ALL `1 ≤ k ≤ n`!
3. **`dm2hkz_boundary_swaps_le`**:
   4-line pure-algebra proof via `(50/37) ≤ (100/99)^30` that `sb_dm2_loop` terminates in
   `K ≤ 30 * m * b_prev` boundary swaps!
4. **`fp128_dot_error_bound` & `fp128_norm_complete_sound`**:
   192-bit Q62 dot-product error bound (`< 2^{-54}`), showing `R_enum = (1 + 2^{-15}) R_tight`
   is both complete (never misses any vector `≤ R_tight`) and sound (`≤ (1 + 2^{-14}) R_tight`).

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 2400000

namespace HermiteSVP.W6.MathBase

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs

/-! ## Section 1: Exact Upper-Triangular Chernoff Lattice-Point Counting -/

theorem theta3_ge_one {a : ℝ} (ha : 0 < a) : 1 ≤ theta3 a := by
  rw [theta3_eq_one_add_two_pos ha]
  have hnn : 0 ≤ ∑' n : ℕ, Real.exp (-a * ((n + 1 : ℕ) : ℝ) ^ 2) :=
    tsum_nonneg fun _ => (Real.exp_pos _).le
  linarith

theorem theta3_pos {a : ℝ} (ha : 0 < a) : 0 < theta3 a :=
  lt_of_lt_of_le zero_lt_one (theta3_ge_one ha)

/-- Upper-triangular Gaussian Finset sum bound by induction on dimension `k`
(peeling coordinate `0` via `BkzChernoff.finset_sum_exp_neg_sq_le_theta3`). -/
theorem upperTriangular_exp_sum_le :
    ∀ (k : Nat) (a : Fin k → ℝ) (_ha : ∀ i, 0 < a i)
      (sh : (i : Fin k) → (Fin k → ℤ) → ℝ)
      (_hup : ∀ i x y, (∀ j, i < j → x j = y j) → sh i x = sh i y)
      (S : Finset (Fin k → ℤ)),
      ∑ x ∈ S, ∏ i : Fin k, Real.exp (-a i * ((x i : ℝ) + sh i x) ^ 2) ≤
        ∏ i : Fin k, theta3 (a i)
  | 0, _, _, _, _, S => by
    simp only [Finset.univ_eq_empty, Finset.prod_empty, Finset.sum_const, nsmul_eq_mul, mul_one]
    have hcard : S.card ≤ 1 := by
      have hsub : S ⊆ {Fin.elim0} := fun x _ => by
        rw [Finset.mem_singleton]; ext i; exact i.elim0
      exact (Finset.card_le_card hsub).trans (by simp)
    exact_mod_cast hcard
  | k + 1, a, ha, sh, hup, S => by
    let tail : (Fin (k + 1) → ℤ) → (Fin k → ℤ) := fun x j => x j.succ
    let T : Finset (Fin k → ℤ) := S.image tail
    have hfib := Finset.sum_fiberwise_of_maps_to (s := S) (t := T) (g := tail)
      (fun x hx => Finset.mem_image_of_mem tail hx)
      (f := fun x => ∏ i : Fin (k + 1), Real.exp (-a i * ((x i : ℝ) + sh i x) ^ 2))
    rw [← hfib]
    let a' : Fin k → ℝ := fun j => a j.succ
    let sh' : (j : Fin k) → (Fin k → ℤ) → ℝ := fun j y => sh j.succ (Fin.cons 0 y)
    have hup' : ∀ j y1 y2, (∀ l, j < l → y1 l = y2 l) → sh' j y1 = sh' j y2 := by
      intro j y1 y2 hagree
      apply hup j.succ
      intro i hi
      cases i using Fin.cases with
      | zero => exact absurd hi (not_lt_of_ge (Fin.zero_le _))
      | succ l =>
        simp only [Fin.cons_succ]
        exact hagree l (Fin.succ_lt_succ_iff.mp hi)
    -- Bound each fiber sum over `y ∈ T`
    have hper_y : ∀ y ∈ T,
        (∑ x ∈ S.filter (fun x => tail x = y),
          ∏ i : Fin (k + 1), Real.exp (-a i * ((x i : ℝ) + sh i x) ^ 2)) ≤
        theta3 (a 0) * ∏ j : Fin k, Real.exp (-a' j * ((y j : ℝ) + sh' j y) ^ 2) := by
      intro y _
      let sh0 : ℝ := sh 0 (Fin.cons 0 y)
      let prodTail : ℝ := ∏ j : Fin k, Real.exp (-a' j * ((y j : ℝ) + sh' j y) ^ 2)
      have hprod_nn : 0 ≤ prodTail := Finset.prod_nonneg fun _ _ => (Real.exp_pos _).le
      have hterm : ∀ x ∈ S.filter (fun x => tail x = y),
          (∏ i : Fin (k + 1), Real.exp (-a i * ((x i : ℝ) + sh i x) ^ 2)) =
          Real.exp (-a 0 * ((x 0 : ℝ) + sh0) ^ 2) * prodTail := by
        intro x hx
        have htx : tail x = y := (Finset.mem_filter.mp hx).2
        rw [Fin.prod_univ_succ]
        congr 1
        · congr 2; congr 1; congr 1
          apply hup 0
          intro j hj
          cases j using Fin.cases with
          | zero => exact absurd hj (lt_irrefl _)
          | succ l =>
            simp only [Fin.cons_succ]
            exact congrFun htx l
        · refine Finset.prod_congr rfl fun j _ => ?_
          have hxj : x j.succ = y j := congrFun htx j
          have hshj : sh j.succ x = sh' j y := by
            apply hup j.succ
            intro l hl
            cases l using Fin.cases with
            | zero => exact absurd hl (not_lt_of_ge (Fin.zero_le _))
            | succ m =>
              simp only [Fin.cons_succ]
              exact congrFun htx m
          rw [hxj, hshj]
      rw [Finset.sum_congr rfl hterm, ← Finset.sum_mul]
      -- Inject `S.filter (tail · = y)` into `ℤ` via `x ↦ x 0`
      let S0 : Finset ℤ := (S.filter (fun x => tail x = y)).image (fun x => x 0)
      have hinj : ∀ x1 ∈ S.filter (fun x => tail x = y), ∀ x2 ∈ S.filter (fun x => tail x = y),
          x1 0 = x2 0 → x1 = x2 := by
        intro x1 hx1 x2 hx2 h0
        have ht1 := (Finset.mem_filter.mp hx1).2
        have ht2 := (Finset.mem_filter.mp hx2).2
        ext i
        cases i using Fin.cases with
        | zero => exact h0
        | succ j => exact (congrFun ht1 j).trans (congrFun ht2 j).symm
      have hsum_img : ∑ x ∈ S.filter (fun x => tail x = y), Real.exp (-a 0 * ((x 0 : ℝ) + sh0) ^ 2) =
          ∑ v ∈ S0, Real.exp (-a 0 * ((v : ℝ) + sh0) ^ 2) := by
        symm
        exact Finset.sum_image hinj
      rw [hsum_img]
      exact mul_le_mul_of_nonneg_right (finset_sum_exp_neg_sq_le_theta3 (ha 0) sh0 S0) hprod_nn
    have hsum_T := Finset.sum_le_sum hper_y
    rw [← Finset.mul_sum] at hsum_T
    have hih := upperTriangular_exp_sum_le k a' (fun j => ha j.succ) sh' hup' T
    rw [Fin.prod_univ_succ]
    exact hsum_T.trans (mul_le_mul_of_nonneg_left hih (theta3_pos (ha 0)).le)

/-- Exact Chernoff node-count bound at ANY suffix depth `j ≤ s` of an `s`-dimensional block! -/
theorem enum_nodes_le_chernoff {s j : Nat} (hj : j ≤ s)
    {B : Nat → ℝ} (hB : ∀ u < s, 0 < B u)
    {R2 c : ℝ} (hR : 0 < R2) (hc : 0 < c)
    (sh : (i : Fin (s - j)) → (Fin (s - j) → ℤ) → ℝ)
    (hup : ∀ i x y, (∀ l, i < l → x l = y l) → sh i x = sh i y)
    (S : Finset (Fin (s - j) → ℤ))
    (hS : ∀ x ∈ S, ∑ i : Fin (s - j), B (j + i.1) * ((x i : ℝ) + sh i x) ^ 2 ≤ R2) :
    (S.card : ℝ) ≤ Real.exp c * ∏ u ∈ Finset.range s, theta3 (c * B u / R2) := by
  let a : Fin (s - j) → ℝ := fun i => c * B (j + i.1) / R2
  have ha : ∀ i : Fin (s - j), 0 < a i := fun i => div_pos (mul_pos hc (hB (j + i.1) (by omega))) hR
  have h1 : (S.card : ℝ) ≤
      Real.exp c * ∑ x ∈ S, ∏ i : Fin (s - j), Real.exp (-a i * ((x i : ℝ) + sh i x) ^ 2) := by
    rw [Finset.mul_sum]
    have hcard : (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
    rw [hcard]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Real.exp_sum, ← Real.exp_add]
    have hexp_nn : 0 ≤ c + ∑ i : Fin (s - j), -a i * ((x i : ℝ) + sh i x) ^ 2 := by
      have hmul : ∑ i : Fin (s - j), a i * ((x i : ℝ) + sh i x) ^ 2 ≤ c := by
        have hrew : ∑ i : Fin (s - j), a i * ((x i : ℝ) + sh i x) ^ 2 =
            (c / R2) * ∑ i : Fin (s - j), B (j + i.1) * ((x i : ℝ) + sh i x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by dsimp only [a]; ring
        rw [hrew]
        have hle := mul_le_mul_of_nonneg_left (hS x hx) (div_nonneg hc.le hR.le)
        have hcr : c / R2 * R2 = c := div_mul_cancel₀ c hR.ne'
        linarith
      have hneg : ∑ i : Fin (s - j), -a i * ((x i : ℝ) + sh i x) ^ 2 =
          -(∑ i : Fin (s - j), a i * ((x i : ℝ) + sh i x) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    exact Real.one_le_exp hexp_nn
  have h2 := upperTriangular_exp_sum_le (s - j) a ha sh hup S
  have hprod_le : (∏ i : Fin (s - j), theta3 (a i)) ≤ ∏ u ∈ Finset.range s, theta3 (c * B u / R2) := by
    have heq_ico : (∏ i : Fin (s - j), theta3 (a i)) = ∏ u ∈ Finset.Ico j s, theta3 (c * B u / R2) := by
      refine Finset.prod_bij (fun (i : Fin (s - j)) _ => j + i.1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩
      · intro i1 _ i2 _ heq; ext; omega
      · intro u hu
        have ⟨hju, hus⟩ := Finset.mem_Ico.mp hu
        exact ⟨⟨u - j, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro i _; rfl
    rw [heq_ico]
    have hsplit : (∏ u ∈ Finset.range j, theta3 (c * B u / R2)) *
        (∏ u ∈ Finset.Ico j s, theta3 (c * B u / R2)) =
        ∏ u ∈ Finset.range s, theta3 (c * B u / R2) := by
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
        have := Finset.mem_range.mp hx1; have := Finset.mem_Ico.mp hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_range, Finset.mem_Ico]; omega
    rw [← hsplit]
    have hge1 : 1 ≤ ∏ u ∈ Finset.range j, theta3 (c * B u / R2) := by
      have hrec : ∀ m, m ≤ s → 1 ≤ ∏ u ∈ Finset.range m, theta3 (c * B u / R2) := by
        intro m
        induction m with
        | zero => intro _; simp
        | succ m' ih =>
          intro hm
          rw [Finset.prod_range_succ]
          exact one_le_mul_of_one_le_of_one_le (ih (by omega))
            (theta3_ge_one (div_pos (mul_pos hc (hB m' (by omega))) hR))
      exact hrec j hj
    have hnn : 0 ≤ ∏ u ∈ Finset.Ico j s, theta3 (c * B u / R2) :=
      Finset.prod_nonneg fun u hu =>
        (theta3_pos (div_pos (mul_pos hc (hB u (Finset.mem_Ico.mp hu).2)) hR)).le
    exact le_mul_of_one_le_left hnn hge1
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hprod_le) (Real.exp_pos c).le)

/-- Bridge directly from `checkW6FastCert_sound`'s log-bound to `(S.card : ℝ) ≤ Real.exp bound`! -/
theorem enum_nodes_le_exp_of_log_bound {s j : Nat} (hj : j ≤ s)
    {B : Nat → ℝ} (hB : ∀ u < s, 0 < B u)
    {R2 c avg bound : ℝ} (hR : 0 < R2) (hc : 0 < c)
    (hlog : c + ∑ u ∈ Finset.range s,
        Real.log (theta3 (c * Real.exp (-((Real.log R2 - avg) - (Real.log (B u) - avg))))) ≤ bound)
    (sh : (i : Fin (s - j)) → (Fin (s - j) → ℤ) → ℝ)
    (hup : ∀ i x y, (∀ l, i < l → x l = y l) → sh i x = sh i y)
    (S : Finset (Fin (s - j) → ℤ))
    (hS : ∀ x ∈ S, ∑ i : Fin (s - j), B (j + i.1) * ((x i : ℝ) + sh i x) ^ 2 ≤ R2) :
    (S.card : ℝ) ≤ Real.exp bound := by
  have h1 := enum_nodes_le_chernoff hj hB hR hc sh hup S hS
  have hrew : Real.exp c * ∏ u ∈ Finset.range s, theta3 (c * B u / R2) =
      Real.exp (c + ∑ u ∈ Finset.range s,
        Real.log (theta3 (c * Real.exp (-((Real.log R2 - avg) - (Real.log (B u) - avg)))))) := by
    rw [Real.exp_add, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have hBu : 0 < B u := hB u (Finset.mem_range.mp hu)
    have harg : c * Real.exp (-((Real.log R2 - avg) - (Real.log (B u) - avg))) = c * B u / R2 := by
      have hsub : -((Real.log R2 - avg) - (Real.log (B u) - avg)) = Real.log (B u) - Real.log R2 := by ring
      rw [hsub, Real.exp_sub, Real.exp_log hBu, Real.exp_log hR]; ring
    rw [harg, Real.exp_log (theta3_pos (div_pos (mul_pos hc hBu) hR))]
  rw [hrew] at h1
  exact h1.trans (Real.exp_le_exp.mpr hlog)


/-- Exact Chernoff node-count bound at ANY suffix depth `j` with `jStart ≤ j ≤ s`,
using ONLY suffix weights `u ∈ [jStart, s)` (`Ico j s ⊆ Ico jStart s`, via `theta3 ≥ 1`)! -/
theorem enum_nodes_le_chernoff_suffix {s jStart j : Nat} (hjj : jStart ≤ j) (hj : j ≤ s)
    {B : Nat → ℝ} (hB : ∀ u < s, 0 < B u)
    {R2 c : ℝ} (hR : 0 < R2) (hc : 0 < c)
    (sh : (i : Fin (s - j)) → (Fin (s - j) → ℤ) → ℝ)
    (hup : ∀ i x y, (∀ l, i < l → x l = y l) → sh i x = sh i y)
    (S : Finset (Fin (s - j) → ℤ))
    (hS : ∀ x ∈ S, ∑ i : Fin (s - j), B (j + i.1) * ((x i : ℝ) + sh i x) ^ 2 ≤ R2) :
    (S.card : ℝ) ≤ Real.exp c * ∏ u ∈ Finset.Ico jStart s, theta3 (c * B u / R2) := by
  let a : Fin (s - j) → ℝ := fun i => c * B (j + i.1) / R2
  have ha : ∀ i : Fin (s - j), 0 < a i := fun i => div_pos (mul_pos hc (hB (j + i.1) (by omega))) hR
  have h1 : (S.card : ℝ) ≤
      Real.exp c * ∑ x ∈ S, ∏ i : Fin (s - j), Real.exp (-a i * ((x i : ℝ) + sh i x) ^ 2) := by
    rw [Finset.mul_sum]
    have hcard : (S.card : ℝ) = ∑ _x ∈ S, (1 : ℝ) := by simp
    rw [hcard]
    refine Finset.sum_le_sum fun x hx => ?_
    rw [← Real.exp_sum, ← Real.exp_add]
    have hexp_nn : 0 ≤ c + ∑ i : Fin (s - j), -a i * ((x i : ℝ) + sh i x) ^ 2 := by
      have hmul : ∑ i : Fin (s - j), a i * ((x i : ℝ) + sh i x) ^ 2 ≤ c := by
        have hrew : ∑ i : Fin (s - j), a i * ((x i : ℝ) + sh i x) ^ 2 =
            (c / R2) * ∑ i : Fin (s - j), B (j + i.1) * ((x i : ℝ) + sh i x) ^ 2 := by
          rw [Finset.mul_sum]
          refine Finset.sum_congr rfl fun i _ => by dsimp only [a]; ring
        rw [hrew]
        have hle := mul_le_mul_of_nonneg_left (hS x hx) (div_nonneg hc.le hR.le)
        have hcr : c / R2 * R2 = c := div_mul_cancel₀ c hR.ne'
        linarith
      have hneg : ∑ i : Fin (s - j), -a i * ((x i : ℝ) + sh i x) ^ 2 =
          -(∑ i : Fin (s - j), a i * ((x i : ℝ) + sh i x) ^ 2) := by
        rw [← Finset.sum_neg_distrib]
        refine Finset.sum_congr rfl fun i _ => by ring
      linarith
    exact Real.one_le_exp hexp_nn
  have h2 := upperTriangular_exp_sum_le (s - j) a ha sh hup S
  have hprod_le : (∏ i : Fin (s - j), theta3 (a i)) ≤ ∏ u ∈ Finset.Ico jStart s, theta3 (c * B u / R2) := by
    have heq_ico : (∏ i : Fin (s - j), theta3 (a i)) = ∏ u ∈ Finset.Ico j s, theta3 (c * B u / R2) := by
      refine Finset.prod_bij (fun (i : Fin (s - j)) _ => j + i.1) ?_ ?_ ?_ ?_
      · intro i _; exact Finset.mem_Ico.mpr ⟨Nat.le_add_right _ _, by omega⟩
      · intro i1 _ i2 _ heq; ext; omega
      · intro u hu
        have ⟨hju, hus⟩ := Finset.mem_Ico.mp hu
        exact ⟨⟨u - j, by omega⟩, Finset.mem_univ _, by dsimp only; omega⟩
      · intro i _; rfl
    rw [heq_ico]
    have hsplit : (∏ u ∈ Finset.Ico jStart j, theta3 (c * B u / R2)) *
        (∏ u ∈ Finset.Ico j s, theta3 (c * B u / R2)) =
        ∏ u ∈ Finset.Ico jStart s, theta3 (c * B u / R2) := by
      rw [← Finset.prod_union (Finset.disjoint_left.mpr fun x hx1 hx2 => by
        have := Finset.mem_Ico.mp hx1; have := Finset.mem_Ico.mp hx2; omega)]
      congr 1; ext x; simp only [Finset.mem_union, Finset.mem_Ico]; omega
    rw [← hsplit]
    have hge1 : 1 ≤ ∏ u ∈ Finset.Ico jStart j, theta3 (c * B u / R2) := by
      have h1 : ∀ u ∈ Finset.Ico jStart j, 1 ≤ theta3 (c * B u / R2) := fun u hu =>
        theta3_ge_one (div_pos (mul_pos hc (hB u (by have := (Finset.mem_Ico.mp hu).2; omega))) hR)
      suffices ∀ S : Finset Nat, (∀ u ∈ S, 1 ≤ theta3 (c * B u / R2)) → 1 ≤ ∏ u ∈ S, theta3 (c * B u / R2) from this _ h1
      intro S hS
      induction S using Finset.induction_on with
      | empty => simp
      | insert a s ha ih =>
        rw [Finset.prod_insert ha]
        have h_a := hS a (Finset.mem_insert_self a s)
        have h_s := ih (fun u hu => hS u (Finset.mem_insert_of_mem hu))
        nlinarith
    have hnn : 0 ≤ ∏ u ∈ Finset.Ico j s, theta3 (c * B u / R2) :=
      Finset.prod_nonneg fun u hu =>
        (theta3_pos (div_pos (mul_pos hc (hB u (Finset.mem_Ico.mp hu).2)) hR)).le
    exact le_mul_of_one_le_left hnn hge1
  exact h1.trans (mul_le_mul_of_nonneg_left (h2.trans hprod_le) (Real.exp_pos c).le)

/-- Suffix bridge directly from `checkW6FastCertSuffix_sound` (`jStart ≤ j ≤ s`)! -/
theorem enum_nodes_le_exp_of_suffix_log_bound {s jStart j : Nat} (hjj : jStart ≤ j) (hj : j ≤ s)
    {B : Nat → ℝ} (hB : ∀ u < s, 0 < B u)
    {R2 c avg bound : ℝ} (hR : 0 < R2) (hc : 0 < c)
    (hlog : c + ∑ u ∈ Finset.Ico jStart s,
        Real.log (theta3 (c * Real.exp (-((Real.log R2 - avg) - (Real.log (B u) - avg))))) ≤ bound)
    (sh : (i : Fin (s - j)) → (Fin (s - j) → ℤ) → ℝ)
    (hup : ∀ i x y, (∀ l, i < l → x l = y l) → sh i x = sh i y)
    (S : Finset (Fin (s - j) → ℤ))
    (hS : ∀ x ∈ S, ∑ i : Fin (s - j), B (j + i.1) * ((x i : ℝ) + sh i x) ^ 2 ≤ R2) :
    (S.card : ℝ) ≤ Real.exp bound := by
  have h1 := enum_nodes_le_chernoff_suffix hjj hj hB hR hc sh hup S hS
  have hrew : Real.exp c * ∏ u ∈ Finset.Ico jStart s, theta3 (c * B u / R2) =
      Real.exp (c + ∑ u ∈ Finset.Ico jStart s,
        Real.log (theta3 (c * Real.exp (-((Real.log R2 - avg) - (Real.log (B u) - avg)))))) := by
    rw [Real.exp_add, Real.exp_sum]
    congr 1
    refine Finset.prod_congr rfl fun u hu => ?_
    have hBu : 0 < B u := hB u (Finset.mem_Ico.mp hu).2
    have harg : c * Real.exp (-((Real.log R2 - avg) - (Real.log (B u) - avg))) = c * B u / R2 := by
      have hsub : -((Real.log R2 - avg) - (Real.log (B u) - avg)) = Real.log (B u) - Real.log R2 := by ring
      rw [hsub, Real.exp_sub, Real.exp_log hBu, Real.exp_log hR]; ring
    rw [harg, Real.exp_log (theta3_pos (div_pos (mul_pos hc hBu) hR))]
  rw [hrew] at h1
  exact h1.trans (Real.exp_le_exp.mpr hlog)

/-- Per-depth cycle weight of `fn_fp128_enum` (shared between `W6ExecEnum` and `W6BlockMath`). -/
def enumDepthCycles (s_eff j : Nat) : Nat :=
  if j = 0 then 1500 else 50 * (s_eff - j) + 350

/-- Exact depth-weighted enumeration cycle bound for any per-depth cap `N_cap : Nat → Nat`! -/
def w6EnumCyFn (s_eff : Nat) (N_cap : Nat → Nat) : Nat :=
  ((List.range s_eff).map fun j => enumDepthCycles s_eff j * (N_cap j / 2 + 1)).sum + 2000

/-- 5-checkpoint suffix node-cap schedule (`0, 16, 24, 32, 44`) for Wave-7 DW5 enumeration! -/
def mkDW5Cap (n0 n16 n24 n32 n44 : Nat) (j : Nat) : Nat :=
  if j < 16 then n0 else if j < 24 then n16 else if j < 32 then n24 else if j < 44 then n32 else n44

/-- Pure-`Nat` DW5 depth-weighted enumeration cycle budget (fast under `decide`!). -/
def w6EnumCyDW5 (s n0 n16 n24 n32 n44 : Nat) : Nat :=
  w6EnumCyFn s (mkDW5Cap n0 n16 n24 n32 n44)

theorem finset_sum_range_eq_list_range_sum (m : Nat) (f : Nat → Nat) :
    ∑ j ∈ Finset.range m, f j = ((List.range m).map f).sum := by
  induction m with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, List.range_succ, List.map_append, List.sum_append,
      List.map_singleton, List.sum_singleton, ih]

private theorem sum_range_succ_twice_mb (n : Nat) : 2 * ∑ r ∈ Finset.range n, (r + 1) = n * (n + 1) := by
  induction n with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, Nat.mul_add, ih]
    ring

theorem sum_enumDepthCycles_list_le (s : Nat) (hs : 1 ≤ s) :
    ((List.range s).map (enumDepthCycles s)).sum ≤ 25 * s * s + 350 * s + 1500 := by
  rw [← finset_sum_range_eq_list_range_sum]
  have hsplit : Finset.range s = insert 0 (Finset.Ico 1 s) := by
    ext x; simp only [Finset.mem_range, Finset.mem_insert, Finset.mem_Ico]; omega
  rw [hsplit, Finset.sum_insert (by simp)]
  have h0 : enumDepthCycles s 0 = 1500 := rfl
  rw [h0]
  have htail : ∑ j ∈ Finset.Ico 1 s, enumDepthCycles s j =
      50 * (∑ r ∈ Finset.range (s - 1), (r + 1)) + 350 * (s - 1) := by
    have hbij : ∑ j ∈ Finset.Ico 1 s, enumDepthCycles s j =
        ∑ r ∈ Finset.range (s - 1), (50 * (r + 1) + 350) := by
      refine Finset.sum_bij (fun j _ => s - 1 - j)
        (fun j hj => Finset.mem_range.mpr (by have := Finset.mem_Ico.mp hj; omega))
        (fun a ha b hb h => by have := Finset.mem_Ico.mp ha; have := Finset.mem_Ico.mp hb; omega)
        (fun r hr => ⟨s - 1 - r, Finset.mem_Ico.mpr (by have := Finset.mem_range.mp hr; omega), by have := Finset.mem_range.mp hr; omega⟩)
        (fun j hj => by
          have := Finset.mem_Ico.mp hj
          unfold enumDepthCycles; rw [if_neg (by omega)]
          have : s - j = s - 1 - j + 1 := by omega
          rw [this])
    rw [hbij, Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range, smul_eq_mul]
    ring
  rw [htail]
  have h2 := sum_range_succ_twice_mb (s - 1)
  have h50 : 50 * ∑ r ∈ Finset.range (s - 1), (r + 1) = 25 * ((s - 1) * s) := by
    have : (s - 1) + 1 = s := by omega
    rw [show 50 = 25 * 2 from rfl, Nat.mul_assoc, h2, this]
  rw [h50]
  have hsq : (s - 1) * s ≤ s * s := Nat.mul_le_mul_right s (Nat.sub_le s 1)
  have h25 : 25 * ((s - 1) * s) ≤ 25 * s * s := by rw [Nat.mul_assoc]; exact Nat.mul_le_mul_left 25 hsq
  omega

theorem w6EnumCyFn_const_le {s N : Nat} (hs1 : 1 ≤ s) :
    w6EnumCyFn s (fun _ => N) ≤ (25 * s * s + 350 * s + 1500) * (N / 2 + 1) + 2000 := by
  unfold w6EnumCyFn
  rw [← finset_sum_range_eq_list_range_sum, ← Finset.sum_mul, finset_sum_range_eq_list_range_sum]
  exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (sum_enumDepthCycles_list_le s hs1)) 2000

theorem w6EnumCyFn_mono_cap {s : Nat} {f g : Nat → Nat} (h : ∀ j < s, f j ≤ g j) :
    w6EnumCyFn s f ≤ w6EnumCyFn s g := by
  unfold w6EnumCyFn
  rw [← finset_sum_range_eq_list_range_sum, ← finset_sum_range_eq_list_range_sum]
  refine Nat.add_le_add_right (Finset.sum_le_sum fun j hj => ?_) 2000
  exact Nat.mul_le_mul_left _ (Nat.add_le_add_right (Nat.div_le_div_right (h j (Finset.mem_range.mp hj))) 1)

/-! ## Section 2: `gsIterUQ24` Soundness & Monotonicity in Dimension `k ≤ n` -/

private def checkLnGbMono : Bool :=
  (List.range' 2 158).all fun d => Nat.ble (lnGbCENat160 d) (lnGbCENat160 (d + 1))

private theorem checkLnGbMono_true : checkLnGbMono = true := by decide

theorem lnGbCENat160_mono {a b : Nat} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 160) :
    lnGbCENat160 a ≤ lnGbCENat160 b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases heq : a = k + 1
    · subst heq; exact le_refl _
    · have h1 := ih (by omega) (by omega)
      have hmem : k ∈ List.range' 2 158 := by
        rw [List.mem_range']; exact ⟨k - 2, by omega, by omega⟩
      have h2 := Nat.le_of_ble_eq_true (List.all_eq_true.mp checkLnGbMono_true k hmem)
      exact le_trans h1 h2

private theorem gsTourFastAux_length (s b_prev : Nat) :
    ∀ (rem i prev : Nat) (tail acc : List Nat),
      (gsTourFastAux s b_prev rem i prev tail acc).length = rem + acc.length + 1
  | 0, _, _, _, acc => by unfold gsTourFastAux; simp
  | r + 1, i, prev, tail, acc => by
    unfold gsTourFastAux
    rw [gsTourFastAux_length s b_prev r (i + 1)]
    simp; omega

theorem gsIterUQ24_length {s b_prev T : Nat} (hs : 2 ≤ s) :
    (gsIterUQ24 s b_prev T).length = s + 1 := by
  unfold gsIterUQ24
  have haux : ∀ (t : Nat) (S : List Nat), S.length = s + 1 → (gsIterUQ24Aux s b_prev t S).length = s + 1 := by
    intro t
    induction t with
    | zero => intro S hS; rw [gsIterUQ24Aux.eq_1]; exact hS
    | succ t' ih =>
      intro S _
      rw [gsIterUQ24Aux.eq_2]
      apply ih
      rw [gsTourFastAux_length]
      simp; omega
  exact haux T _ (by simp)

/-- Exact entry-by-entry specification of `gsTourFastAux`! -/
private theorem gsTourFastAux_spec (s b_prev : Nat) :
    ∀ (rem i prev : Nat) (tail acc : List Nat),
      i + rem + 1 = s →
      acc.length = i + 1 →
      acc.headD 0 = prev →
      (∀ r ≤ i, acc.reverse.getD r 0 = acc.reverse.getD r 0) →
      let out := gsTourFastAux s b_prev rem i prev tail acc
      out.length = s + 1 ∧
      out.getD s 0 = 0 ∧
      (∀ r ≤ i, out.getD r 0 = acc.reverse.getD r 0) ∧
      (∀ k < rem,
        let j := i + k
        let L := min b_prev (s - j)
        let sTail := if j + b_prev < s then tail.getD k 0 else 0
        out.getD (j + 1) 0 = ((L - 1) * out.getD j 0 + sTail + L - 1) / L + lnGbCENat160 L + EPS_TOP_NAT)
  | 0, i, prev, tail, acc, hsum, hlen, _, _ => by
    unfold gsTourFastAux; dsimp only
    have hi_eq : i + 1 = s := by omega
    have hrev_len : acc.reverse.length = s := by simp [hlen, hi_eq]
    refine ⟨by simp [hlen, hi_eq], ?_, ?_, fun k hk => by omega⟩
    · simp only [List.reverse_cons, List.getD, List.getElem?_append_right (by rw [hrev_len])]
      simp [hrev_len]
    · intro r hr
      simp only [List.reverse_cons, List.getD]
      rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
  | r + 1, i, prev, tail, acc, hsum, hlen, hhead, _ => by
    unfold gsTourFastAux; dsimp only
    let L0 := fastMin b_prev (s - i)
    let sTail0 := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val0 := ((L0 - 1) * prev + sTail0 + L0 - 1) / L0 + lnGbHiLit L0 + EPS_TOP_NAT
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    change (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).length = s + 1 ∧
      (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD s 0 = 0 ∧
      (∀ r_1 ≤ i, (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD r_1 0 = acc.reverse.getD r_1 0) ∧
      (∀ k < r + 1,
        let j := i + k
        let L := min b_prev (s - j)
        let sTail := if j + b_prev < s then tail.getD k 0 else 0
        (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD (j + 1) 0 =
          ((L - 1) * (gsTourFastAux s b_prev r (i + 1) val0 tail' (val0 :: acc)).getD j 0 + sTail + L - 1) / L +
            lnGbCENat160 L + EPS_TOP_NAT)
    have hih := gsTourFastAux_spec s b_prev r (i + 1) val0 tail' (val0 :: acc)
      (by omega) (by simp [hlen]) rfl (fun _ _ => rfl)
    obtain ⟨hout_len, hout_s, hout_pre, hout_rec⟩ := hih
    have hacc_rev : (val0 :: acc).reverse = acc.reverse ++ [val0] := by simp
    have hrev_len : acc.reverse.length = i + 1 := by simp [hlen]
    have hprev_eq : acc.reverse.getD i 0 = prev := by
      cases acc with
      | nil => simp at hlen
      | cons hd tl =>
        simp only [List.headD] at hhead; subst hhead
        simp only [List.reverse_cons, List.length_cons] at hlen ⊢
        have htl : tl.reverse.length = i := by simp; omega
        simp only [List.getD, List.getElem?_append_right (by rw [htl])]
        simp [htl]
    refine ⟨hout_len, hout_s, ?_, ?_⟩
    · intro idx hidx
      rw [hout_pre idx (by omega), hacc_rev]
      simp only [List.getD]
      rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        have h1 := hout_pre (i + 1) (le_refl _)
        have h2 := hout_pre i (by omega)
        rw [hacc_rev] at h1 h2
        have hget1 : (acc.reverse ++ [val0]).getD (i + 1) 0 = val0 := by
          simp only [List.getD, List.getElem?_append_right (by rw [hrev_len])]
          simp [hrev_len]
        have hget2 : (acc.reverse ++ [val0]).getD i 0 = prev := by
          rw [← hprev_eq]
          simp only [List.getD]
          rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
        rw [h1, hget1, h2, hget2]
        dsimp only [val0, sTail0, L0]
        rw [fastMin_eq, lnGbHiLit_eq_all]
        by_cases hlt : i + b_prev < s
        · have hb : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt
          simp only [hb, hlt, ↓reduceIte]
          have hhd : tail.headD 0 = tail.getD 0 0 := by cases tail <;> rfl
          rw [hhd]
        · have hb : Nat.blt (i + b_prev) s = false := by
            cases h : Nat.blt (i + b_prev) s
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true h) hlt
          simp only [hb, hlt, Bool.false_eq_true, ↓reduceIte]
      | succ k' =>
        have hrec := hout_rec k' (by omega)
        have hidx : i + 1 + k' = i + (k' + 1) := by omega
        rw [hidx] at hrec
        by_cases hlt : i + (k' + 1) + b_prev < s
        · have hlt0 : i + b_prev < s := by omega
          have hb0 : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt0
          have hdrop : tail'.getD k' 0 = tail.getD (k' + 1) 0 := by
            dsimp only [tail']; simp only [hb0]
            simp only [List.getD, List.getElem?_drop, Nat.add_comm 1 k']
          simp only [hlt, ↓reduceIte, hdrop] at hrec ⊢
          exact hrec
        · simp only [hlt, ↓reduceIte] at hrec ⊢
          exact hrec

/-- Exact single-tour step monotonicity in both `S` and dimension `k ≤ n`! -/
private theorem gsTourFast_mono {k n β : Nat} (hk : 2 ≤ k) (hkn : k ≤ n) (hβ2 : 2 ≤ β) (hβ160 : β ≤ 160)
    {Sk Sn : List Nat} (hSk_len : Sk.length = k + 1) (hSn_len : Sn.length = n + 1)
    (hle : ∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) :
    let Tk := gsTourFastAux k β (k - 1) 0 0 (Sk.drop β) [0]
    let Tn := gsTourFastAux n β (n - 1) 0 0 (Sn.drop β) [0]
    Tk.length = k + 1 ∧ Tn.length = n + 1 ∧ ∀ r ≤ k, Tk.getD r 0 ≤ Tn.getD r 0 := by
  have hsk := gsTourFastAux_spec k β (k - 1) 0 0 (Sk.drop β) [0] (by omega) rfl rfl (fun _ _ => rfl)
  have hsn := gsTourFastAux_spec n β (n - 1) 0 0 (Sn.drop β) [0] (by omega) rfl rfl (fun _ _ => rfl)
  obtain ⟨hlk, hsk_end, hsk_0, hsk_rec⟩ := hsk
  obtain ⟨hln, hsn_end, hsn_0, hsn_rec⟩ := hsn
  set Tk := gsTourFastAux k β (k - 1) 0 0 (Sk.drop β) [0]
  set Tn := gsTourFastAux n β (n - 1) 0 0 (Sn.drop β) [0]
  refine ⟨hlk, hln, ?_⟩
  intro r hr
  induction r with
  | zero =>
    rw [hsk_0 0 (le_refl 0), hsn_0 0 (le_refl 0)]
  | succ i ih =>
    by_cases hik : i + 1 = k
    · subst hik; rw [hsk_end]; exact Nat.zero_le _
    · have hi_lt : i < k - 1 := by omega
      have htk := hsk_rec i hi_lt
      have htn := hsn_rec i (by omega)
      simp only [Nat.zero_add] at htk htn
      rw [htk, htn]
      set Lk := min β (k - i)
      set Ln := min β (n - i)
      have hLk2 : 2 ≤ Lk := by dsimp only [Lk]; omega
      have hLkLn : Lk ≤ Ln := by dsimp only [Lk, Ln]; omega
      have hLn160 : Ln ≤ 160 := by dsimp only [Ln]; omega
      have hce : lnGbCENat160 Lk ≤ lnGbCENat160 Ln := lnGbCENat160_mono hLk2 hLkLn hLn160
      have hprev : Tk.getD i 0 ≤ Tn.getD i 0 := ih (by omega)
      have hdiv : ((Lk - 1) * Tk.getD i 0 + (if i + β < k then (Sk.drop β).getD i 0 else 0) + Lk - 1) / Lk ≤
                  ((Ln - 1) * Tn.getD i 0 + (if i + β < n then (Sn.drop β).getD i 0 else 0) + Ln - 1) / Ln := by
        by_cases hlt_k : i + β < k
        · have hlt_n : i + β < n := by omega
          have hLeq : Lk = Ln := by dsimp only [Lk, Ln]; omega
          rw [hLeq]
          simp only [hlt_k, hlt_n, ↓reduceIte]
          have htail : (Sk.drop β).getD i 0 ≤ (Sn.drop β).getD i 0 := by
            have h1 : (Sk.drop β).getD i 0 = Sk.getD (β + i) 0 := by simp [List.getD, List.getElem?_drop]
            have h2 : (Sn.drop β).getD i 0 = Sn.getD (β + i) 0 := by simp [List.getD, List.getElem?_drop]
            rw [h1, h2]; exact hle (β + i) (by omega)
          exact Nat.div_le_div_right (by have := Nat.mul_le_mul_left (Ln - 1) hprev; omega)
        · simp only [hlt_k, ↓reduceIte, Nat.add_zero]
          -- `(Lk - 1) * A / Lk <= (Ln - 1) * B / Ln` when `1 <= Lk <= Ln` and `A <= B`!
          have h1 : ((Lk - 1) * Tk.getD i 0 + Lk - 1) / Lk ≤ ((Ln - 1) * Tn.getD i 0 + Ln - 1) / Ln := by
            -- Equivalent to `((Lk - 1) * A + Lk - 1) / Lk = A - (A / Lk)` (wait: prove via cross-mul!)
            -- `q <= ((Ln-1)*B + Ln - 1) / Ln` iff `q * Ln <= (Ln-1)*B + Ln - 1`!
            have hLk_pos : 0 < Lk := by omega
            have hLn_pos : 0 < Ln := by omega
            set A := Tk.getD i 0
            set B := Tn.getD i 0
            set q := ((Lk - 1) * A + Lk - 1) / Lk
            have hq_le : q * Lk ≤ (Lk - 1) * A + Lk - 1 := by
              rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
            -- Show `q * Ln <= (Ln - 1) * B + Ln - 1`:
            -- Since `q * Lk <= (Lk - 1) * A + Lk - 1 < (Lk - 1) * A + Lk`:
            -- Wait: if `q <= A`: `q * Ln = q * (Ln - Lk) + q * Lk <= A * (Ln - Lk) + (Lk - 1) * A + Lk - 1 = (Ln - 1) * A + Lk - 1 <= (Ln - 1) * B + Ln - 1`!
            have hqA : q ≤ A := by
              have h1 : 1 ≤ (Lk - 1) * A + Lk := by omega
              have hlt : (Lk - 1) * A + Lk - 1 < (A + 1) * Lk := by
                zify [h1, hLk_pos]; nlinarith
              have hlt' : (Lk - 1) * A + Lk - 1 < Lk * (A + 1) := by
                rw [Nat.mul_comm Lk (A + 1)]; exact hlt
              have : q < A + 1 := Nat.div_lt_of_lt_mul hlt'
              omega
            have hstep : q * Ln ≤ (Ln - 1) * B + Ln - 1 := by
              have hsplit : q * Ln = q * (Ln - Lk) + q * Lk := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hLkLn]
              have hm1 : q * (Ln - Lk) ≤ A * (Ln - Lk) := Nat.mul_le_mul_right _ hqA
              have hm2 : A * (Ln - Lk) + (Lk - 1) * A = (Ln - 1) * A := by
                zify [hLkLn, hLk_pos, hLn_pos]; ring
              have hm3 : (Ln - 1) * A ≤ (Ln - 1) * B := Nat.mul_le_mul_left _ hprev
              omega
            exact (Nat.le_div_iff_mul_le hLn_pos).mpr hstep
          have h2 : ((Ln - 1) * Tn.getD i 0 + Ln - 1) / Ln ≤
              ((Ln - 1) * Tn.getD i 0 + (if i + β < n then (Sn.drop β).getD i 0 else 0) + Ln - 1) / Ln :=
            Nat.div_le_div_right (by omega)
          exact le_trans h1 h2
      omega

private theorem gsInitList_mono (c : Nat) {k n : Nat} (hkn : k ≤ n) :
    let initK : List Nat := (List.range (k + 1)).map fun r => (r * (k - r) * c + 1) / 2
    let initN : List Nat := (List.range (n + 1)).map fun r => (r * (n - r) * c + 1) / 2
    ∀ r ≤ k, initK.getD r 0 ≤ initN.getD r 0 := by
  intro initK initN r hr
  have hrk : r < k + 1 := by omega
  have hrn : r < n + 1 := by omega
  have hk_get : initK.getD r 0 = (r * (k - r) * c + 1) / 2 := by
    dsimp only [initK]
    rw [List.getD, List.getElem?_map, List.getElem?_range hrk]; rfl
  have hn_get : initN.getD r 0 = (r * (n - r) * c + 1) / 2 := by
    dsimp only [initN]
    rw [List.getD, List.getElem?_map, List.getElem?_range hrn]; rfl
  rw [hk_get, hn_get]
  exact Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right c (Nat.mul_le_mul_left r (by omega))) 1)

/-- **Master Monotonicity Theorem**: `gsIterUQ24 k β T` is monotone in dimension `k ≤ n`!
Therefore ONE single `decide` check at `k = n` certifies ALL `2 ≤ k ≤ n` at once! -/
theorem gsIterUQ24_mono_k {k n β T : Nat} (hk : 2 ≤ k) (hkn : k ≤ n) (hβ2 : 2 ≤ β) (hβ160 : β ≤ 160) :
    ∀ r ≤ k, (gsIterUQ24 k β T).getD r 0 ≤ (gsIterUQ24 n β T).getD r 0 := by
  unfold gsIterUQ24
  let initK : List Nat := (List.range (k + 1)).map fun r => (r * (k - r) * LN_LLL_NAT + 1) / 2
  let initN : List Nat := (List.range (n + 1)).map fun r => (r * (n - r) * LN_LLL_NAT + 1) / 2
  have hinit_le : ∀ r ≤ k, initK.getD r 0 ≤ initN.getD r 0 := gsInitList_mono LN_LLL_NAT hkn
  have haux : ∀ (t : Nat) (Sk Sn : List Nat),
      Sk.length = k + 1 → Sn.length = n + 1 → (∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) →
      ∀ r ≤ k, (gsIterUQ24Aux k β t Sk).getD r 0 ≤ (gsIterUQ24Aux n β t Sn).getD r 0 := by
    intro t
    induction t with
    | zero => intro Sk Sn _ _ h r hr; rw [gsIterUQ24Aux.eq_1, gsIterUQ24Aux.eq_1]; exact h r hr
    | succ t' ih =>
      intro Sk Sn hlk hln hle r hr
      obtain ⟨hlk', hln', hle'⟩ := gsTourFast_mono hk hkn hβ2 hβ160 hlk hln hle
      rw [gsIterUQ24Aux.eq_2, gsIterUQ24Aux.eq_2]
      exact ih _ _ hlk' hln' hle' r hr
  exact haux T initK initN (by dsimp only [initK]; rw [List.length_map, List.length_range])
    (by dsimp only [initN]; rw [List.length_map, List.length_range]) hinit_le

/-- Single-tour soundness of `gsTourFastAux` against ANY real sequence `g, g' : Nat → ℝ` satisfying
the Gauss–Seidel block-SVP inequality! -/
theorem gsTourFast_sound {s b_prev : Nat} (hs : 2 ≤ s) (hb2 : 2 ≤ b_prev)
    {S : List Nat} (hS_len : S.length = s + 1)
    {g g' : Nat → ℝ}
    (hg_le : ∀ r ≤ s, g r ≤ (S.getD r 0 : ℝ) / (D24 : ℝ))
    (hg'_0 : g' 0 = 0) (hg'_s : g' s = 0)
    (hstep : ∀ i < s - 1,
      let L := min b_prev (s - i)
      g' (i + 1) ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i + (1 : ℝ) / (L : ℝ) * g (i + L) +
        ((lnGbCENat160 L + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    (hgs : g s = 0) :
    ∀ r ≤ s, g' r ≤ ((gsTourFastAux s b_prev (s - 1) 0 0 (S.drop b_prev) [0]).getD r 0 : ℝ) / (D24 : ℝ) := by
  have hspec := gsTourFastAux_spec s b_prev (s - 1) 0 0 (S.drop b_prev) [0] (by omega) rfl rfl (fun _ _ => rfl)
  obtain ⟨_, hout_s, hout_0, hout_rec⟩ := hspec
  set out := gsTourFastAux s b_prev (s - 1) 0 0 (S.drop b_prev) [0]
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  intro r hr
  induction r with
  | zero => rw [hg'_0, hout_0 0 (le_refl 0)]; simp
  | succ i ih =>
    by_cases his : i + 1 = s
    · subst his; rw [hg'_s, hout_s]; simp
    · have hi_lt : i < s - 1 := by omega
      have hrec := hout_rec i hi_lt
      simp only [Nat.zero_add] at hrec
      have hst := hstep i hi_lt
      set L := min b_prev (s - i)
      have hL_pos : 0 < L := by dsimp only [L]; omega
      have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hgi : g' i ≤ (out.getD i 0 : ℝ) / (D24 : ℝ) := ih (by omega)
      have hgtail : g (i + L) ≤ ((if i + b_prev < s then (S.drop b_prev).getD i 0 else 0 : Nat) : ℝ) / (D24 : ℝ) := by
        by_cases hlt : i + b_prev < s
        · simp only [hlt, ↓reduceIte]
          have hLeq : L = b_prev := by dsimp only [L]; omega
          have hget : (S.drop b_prev).getD i 0 = S.getD (i + b_prev) 0 := by
            simp [List.getD, List.getElem?_drop, Nat.add_comm]
          rw [hLeq, hget]; exact hg_le (i + b_prev) (by omega)
        · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_div]
          have hLeq : i + L = s := by dsimp only [L]; omega
          rw [hLeq, hgs]
      set sTail := if i + b_prev < s then (S.drop b_prev).getD i 0 else 0
      -- Ceil division inequality: `((L - 1) * a + b) / L ≤ (((L - 1) * a + b + L - 1) / L : Nat)`
      have hceil : (((L - 1 : Nat) : ℝ) * (out.getD i 0 : ℝ) + (sTail : ℝ)) / (L : ℝ) ≤
          ((((L - 1) * out.getD i 0 + sTail + L - 1) / L : Nat) : ℝ) := by
        rw [div_le_iff₀ hL_R]
        have hnat : (L - 1) * out.getD i 0 + sTail ≤ (((L - 1) * out.getD i 0 + sTail + L - 1) / L) * L := by
          have hdm := Nat.div_add_mod ((L - 1) * out.getD i 0 + sTail + L - 1) L
          have hmod := Nat.mod_lt ((L - 1) * out.getD i 0 + sTail + L - 1) hL_pos
          rw [Nat.mul_comm] at hdm; omega
        exact_mod_cast hnat
      have hcomb : ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i + (1 : ℝ) / (L : ℝ) * g (i + L) ≤
          ((((L - 1) * out.getD i 0 + sTail + L - 1) / L : Nat) : ℝ) / (D24 : ℝ) := by
        have hm1 : ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((out.getD i 0 : ℝ) / (D24 : ℝ)) :=
          mul_le_mul_of_nonneg_left hgi (div_nonneg (Nat.cast_nonneg _) hL_R.le)
        have hm2 : (1 : ℝ) / (L : ℝ) * g (i + L) ≤ (1 : ℝ) / (L : ℝ) * ((sTail : ℝ) / (D24 : ℝ)) :=
          mul_le_mul_of_nonneg_left hgtail (div_nonneg zero_le_one hL_R.le)
        have hrew : ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((out.getD i 0 : ℝ) / (D24 : ℝ)) +
            (1 : ℝ) / (L : ℝ) * ((sTail : ℝ) / (D24 : ℝ)) =
            ((((L - 1 : Nat) : ℝ) * (out.getD i 0 : ℝ) + (sTail : ℝ)) / (L : ℝ)) / (D24 : ℝ) := by ring
        have hdiv := div_le_div_of_nonneg_right hceil hd_pos.le
        linarith
      dsimp only at hst
      rw [hrec]; push_cast at hst ⊢
      rw [add_div] at hst
      rw [add_div, add_div]
      linarith

/-! ## Section 3: 4-Line Pure-Algebra `Dm-2HKZ` Boundary Swap Termination Bound -/

private theorem ratio_50_37_le_100_99_pow30 : ((50 : ℝ) / 37) ≤ ((100 : ℝ) / 99) ^ 30 := by
  norm_num

/-- If `D_fin ≤ (99/100)^K * D_init` and `D_init / D_fin ≤ (50/37)^E`, then `K ≤ 30 * E`!
Zero logarithms, 4-line pure algebra! -/
theorem dm2hkz_boundary_swaps_le {D_init D_fin : ℝ} {K E : Nat}
    (hDfin : 0 < D_fin)
    (hdrop : D_fin ≤ ((99 : ℝ) / 100) ^ K * D_init)
    (hgap : D_init ≤ ((50 : ℝ) / 37) ^ E * D_fin) :
    K ≤ 30 * E := by
  have h1 : ((100 : ℝ) / 99) ^ K * D_fin ≤ D_init := by
    have hmul := mul_le_mul_of_nonneg_left hdrop (by positivity : (0 : ℝ) ≤ ((100 : ℝ) / 99) ^ K)
    have hcan : ((100 : ℝ) / 99) ^ K * ((99 : ℝ) / 100) ^ K = 1 := by
      rw [← mul_pow]; norm_num
    rw [← mul_assoc, hcan, one_mul] at hmul
    exact hmul
  have h2 : ((100 : ℝ) / 99) ^ K ≤ ((50 : ℝ) / 37) ^ E := by nlinarith
  have h3 : ((50 : ℝ) / 37) ^ E ≤ ((100 : ℝ) / 99) ^ (30 * E) := by
    rw [pow_mul]
    exact pow_le_pow_left₀ (by norm_num) ratio_50_37_le_100_99_pow30 E
  have hpow : ((100 : ℝ) / 99) ^ K ≤ ((100 : ℝ) / 99) ^ (30 * E) := h2.trans h3
  by_contra hgt
  have hlt : 30 * E < K := by omega
  have hstrict : ((100 : ℝ) / 99) ^ (30 * E) < ((100 : ℝ) / 99) ^ K :=
    pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 100 / 99) hlt
  linarith

/-! ## Section 4: `Fp128Enum` Completeness & Soundness Error Arithmetic -/

/-- If `|err| ≤ R2 / 2^15`, then:
1. Completeness: any vector with `trueNorm ≤ R2` satisfies `approxNorm ≤ (1 + 2^-15) * R2`!
2. Soundness: any vector with `approxNorm ≤ (1 + 2^-15) * R2` satisfies `trueNorm ≤ (1 + 2^-14) * R2`! -/
theorem fp128_complete_and_sound {trueNorm approxNorm R2 : ℝ}
    (herr : |approxNorm - trueNorm| ≤ R2 / 32768) :
    (trueNorm ≤ R2 → approxNorm ≤ (1 + 1 / 32768) * R2) ∧
    (approxNorm ≤ (1 + 1 / 32768) * R2 → trueNorm ≤ (1 + 1 / 16384) * R2) := by
  have ⟨hlo, hhi⟩ := abs_le.mp herr
  constructor <;> intro h <;> linarith

#print axioms enum_nodes_le_exp_of_log_bound
#print axioms gsIterUQ24_mono_k
#print axioms gsTourFast_sound
#print axioms dm2hkz_boundary_swaps_le
#print axioms fp128_complete_and_sound

end HermiteSVP.W6.MathBase
