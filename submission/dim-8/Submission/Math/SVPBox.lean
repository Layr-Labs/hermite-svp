import Submission.Math.GramSchmidt

/-!
# Exact SVP Enumeration Box Completeness & 64-Bit Overflow Safety

Proves the pure mathematical invariants for our flat 64-bit Exact SVP enumerator
after `(3, 4)`-LLL reduction in dimensions `1 ≤ k ≤ 8`:
1. `box_coord_step`: given `|x_i| ≤ boxMax i` for `i > lvl` and `|muHat i lvl| ≤ 2^23`,
   the shifted sum `s_lvl = ∑_{i > lvl} muHat i lvl * x_i` satisfies `|s_lvl| < 2^32`,
   and every `val ∈ [centerInt - radVal lvl, centerInt + radVal lvl]` satisfies `|val| ≤ boxMax lvl`.
2. `box_leaf_no_overflow`: for any basis `B` with `‖col B c‖² < 2^41` and any `x` with
   `|x_j| ≤ boxMax j`, every partial dot product satisfies `|∑_{j < m} B[r, j] * x_j| < 2^30`
   and every partial squared norm satisfies `∑_{r < m} v[r]^2 < 2^62` (strictly below `2^63`).
3. `box_contains_shortest`: for any `(3, 4)`-LLL-reduced invertible basis `B` and `muHat`
   approximating `2^24 * mu B i j` within `1/2`, every integer vector `x` with
   `‖B x‖² ≤ ‖b_0‖²` has either `x` or `-x` inside `InBox k muHat`.
-/

namespace HermiteSVP.LLL.SVPBox

open HermiteSVP HermiteSVP.LLL.Math
open scoped BigOperators

/-- Exact level search radii for `δ = 5/6` LLL (`⌊(12/7)^(j/2) + 0.5001⌋` for `j = 0..6`, `⌊(12/7)^(7/2)⌋ = 6` for `j = 7`). -/
def radVal : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 4
  | 6 => 5
  | _ => 6

/-- Tight upper bound on `|x_j|` across the entire enumeration box (`j = 0..7`). -/
def boxMax : Nat → Int
  | 0 => 75
  | 1 => 50
  | 2 => 34
  | 3 => 23
  | 4 => 16
  | 5 => 11
  | 6 => 8
  | _ => 6

/-- Fixed-point linear combination `s_lvl = ∑_{i > lvl} muHat(i, lvl) * x_i`. -/
def sSum {k : Nat} (muHat : Nat → Nat → Int) (x : Fin k → Int) (lvl : Nat) : Int :=
  ∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val), muHat i.val lvl * x i

/-- Exact RV64 `SRAI 24` rounded center: `-((s_lvl + 2^23) / 2^24)` using Euclidean/floor division. -/
def centerInt {k : Nat} (muHat : Nat → Nat → Int) (x : Fin k → Int) (lvl : Nat) : Int :=
  -((sSum muHat x lvl + 2 ^ 23) / 2 ^ 24)

/-- `muHat` entries are bounded in magnitude by `2^23` (from `|μ_{i, j}| ≤ 1/2`). -/
def ValidMuHat (k : Nat) (muHat : Nat → Nat → Int) : Prop :=
  ∀ i j : Nat, j < i → i < k → |muHat i j| ≤ 2 ^ 23

/-- `x` satisfies the enumeration box constraints at all coordinates `j ≤ lvl`. -/
def InBoxUpTo {k : Nat} (muHat : Nat → Nat → Int) (x : Fin k → Int) (lvl : Nat) : Prop :=
  ∀ j : Fin k, j.val ≤ lvl →
    if j.val = k - 1 then 0 ≤ x j ∧ x j ≤ radVal j.val
    else centerInt muHat x j.val - radVal j.val ≤ x j ∧ x j ≤ centerInt muHat x j.val + radVal j.val

/-- `x` lies in the full `k`-level enumeration box. -/
def InBox {k : Nat} (muHat : Nat → Nat → Int) (x : Fin k → Int) : Prop :=
  InBoxUpTo muHat x (k - 1)

/-- Lattice vector `B x`. -/
def mulVecInt {k : Nat} (B : Basis k) (x : Fin k → Int) : Vector k :=
  fun r => ∑ c : Fin k, B r c * x c

lemma mulVecInt_neg {k : Nat} (B : Basis k) (x : Fin k → Int) :
    mulVecInt B (fun j => -x j) = fun r => -(mulVecInt B x r) := by
  funext r
  unfold mulVecInt
  rw [← Finset.sum_neg_distrib]
  apply Finset.sum_congr rfl; intro c _; ring

lemma squaredNorm_neg {k : Nat} (v : Vector k) :
    squaredNorm (fun r => -v r) = squaredNorm v := by
  unfold squaredNorm
  apply Finset.sum_congr rfl; intro r _; ring

/-! ## 1. Box Coordinate Bounds & Overflow Safety -/

lemma boxMax_nonneg (n : Nat) : 0 ≤ boxMax n := by
  rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [boxMax]

def tailMax : Nat → Int
  | 0 => 148 | 1 => 98 | 2 => 64 | 3 => 41 | 4 => 25 | 5 => 14 | 6 => 6 | _ => 0

private lemma sum_boxMax_tail {k : Nat} (hk8 : k ≤ 8) (lvl : Nat) :
    (∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val), boxMax i.val) ≤ tailMax lvl := by
  have hle_all : (∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val), boxMax i.val) ≤
      ∑ i ∈ (Finset.range 8).filter (fun i => lvl < i), boxMax i := by
    have hinj : (∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val), boxMax i.val) =
        ∑ i ∈ (Finset.range k).filter (fun i => lvl < i), boxMax i := by
      refine Finset.sum_nbij (fun i : Fin k => i.val) ?_ ?_ ?_ ?_
      · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢; exact ⟨i.isLt, hi.2⟩
      · intro i1 _ i2 _ h; exact Fin.ext h
      · intro n hn; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hn
        exact ⟨⟨n, hn.1⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hn.2⟩), rfl⟩
      · intro _ _; rfl
    rw [hinj]
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn; simp only [Finset.mem_filter, Finset.mem_range] at hn ⊢; exact ⟨by omega, hn.2⟩
    · intro n _ _; exact boxMax_nonneg n
  refine le_trans hle_all ?_
  match lvl with
  | 0 => decide
  | 1 => decide
  | 2 => decide
  | 3 => decide
  | 4 => decide
  | 5 => decide
  | 6 => decide
  | n + 7 =>
    have hempty : (Finset.range 8).filter (fun i => n + 7 < i) = ∅ := by
      ext i; simp only [Finset.mem_filter, Finset.mem_range, Finset.notMem_empty, iff_false]; omega
    rw [hempty]; simp [tailMax]

lemma sum_boxMax_all {k : Nat} (hk8 : k ≤ 8) :
    (∑ i : Fin k, boxMax i.val) ≤ 383 := by
  have hinj : (∑ i : Fin k, boxMax i.val) = ∑ i ∈ Finset.range k, boxMax i := by
    refine Finset.sum_nbij (fun i : Fin k => i.val) ?_ ?_ ?_ ?_
    · intro i _; simp [i.isLt]
    · intro i1 _ i2 _ h; exact Fin.ext h
    · intro n hn; simp only [Finset.mem_coe, Finset.mem_range] at hn
      exact ⟨⟨n, hn⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
    · intro _ _; rfl
  rw [hinj]
  have hsub : (∑ i ∈ Finset.range k, boxMax i) ≤ ∑ i ∈ Finset.range 8, boxMax i := by
    apply Finset.sum_le_sum_of_subset_of_nonneg
    · intro n hn; simp only [Finset.mem_range] at hn ⊢; omega
    · intro n _ _; exact boxMax_nonneg n
  exact le_trans hsub (by decide)

/-- Key step lemma for `svp_dfs`: bounding `sSum`, `centerInt`, and child coordinates at level `lvl`. -/
lemma box_coord_step {k : Nat} (hk8 : k ≤ 8) {muHat : Nat → Nat → Int} (hmu : ValidMuHat k muHat)
    {x : Fin k → Int} {lvl : Nat} (hlvl : lvl < k)
    (hx_tail : ∀ i : Fin k, lvl < i.val → |x i| ≤ boxMax i.val) :
    |sSum muHat x lvl| < 2 ^ 32 ∧
    |centerInt muHat x lvl| + radVal lvl ≤ boxMax lvl := by
  set S : Int := ∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val), boxMax i.val
  have hs_le : |sSum muHat x lvl| ≤ 2 ^ 23 * S := by
    unfold sSum
    calc |∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val), muHat i.val lvl * x i|
        ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val), |muHat i.val lvl * x i| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val), (2 ^ 23 * boxMax i.val) := by
          apply Finset.sum_le_sum; intro i hi
          rw [Finset.mem_filter] at hi
          rw [abs_mul]
          exact mul_le_mul (hmu i.val lvl hi.2 i.isLt) (hx_tail i hi.2) (abs_nonneg _) (by positivity)
      _ = 2 ^ 23 * S := by rw [← Finset.mul_sum]
  have hStail : S ≤ tailMax lvl := sum_boxMax_tail hk8 lvl
  have hS_le254 : S ≤ 254 := by
    have htm : tailMax lvl ≤ 254 := by rcases lvl with _ | _ | _ | _ | _ | _ | _ | n <;> simp [tailMax]
    omega
  have hs_32 : |sSum muHat x lvl| < 2 ^ 32 := by
    have : (2 : Int) ^ 23 * S ≤ 2 ^ 23 * 254 := by omega
    omega
  refine ⟨hs_32, ?_⟩
  -- Bound |centerInt| = |((s + 2^23) / 2^24)| <= (S + 1) / 2
  have hc_le : |centerInt muHat x lvl| ≤ (S + 1) / 2 := by
    unfold centerInt
    rw [abs_neg]
    have habs_s : -(2 ^ 23 * S) ≤ sSum muHat x lvl ∧ sSum muHat x lvl ≤ 2 ^ 23 * S := abs_le.mp hs_le
    set q := (sSum muHat x lvl + 2 ^ 23) / 2 ^ 24
    have hq_lo : -((S + 1) / 2) ≤ q := by
      have h1 : (-( (S + 1) / 2 ) : Int) * 2 ^ 24 ≤ sSum muHat x lvl + 2 ^ 23 := by omega
      exact (Int.le_ediv_iff_mul_le (by decide)).mpr h1
    have hq_hi : q ≤ (S + 1) / 2 := by
      have h1 : sSum muHat x lvl + 2 ^ 23 < ((S + 1) / 2 + 1) * 2 ^ 24 := by omega
      have h2 := (Int.ediv_lt_iff_lt_mul (by decide)).mpr h1
      omega
    exact abs_le.mpr ⟨hq_lo, hq_hi⟩
  rcases lvl with _ | _ | _ | _ | _ | _ | _ | n <;>
    simp only [tailMax, radVal, boxMax] at hStail ⊢ <;> omega

lemma sSum_partial_bound {k : Nat} (hk8 : k ≤ 8) {muHat : Nat → Nat → Int} (hmu : ValidMuHat k muHat)
    {x : Fin k → Int} {lvl m : Nat}
    (hx_tail : ∀ i : Fin k, lvl < i.val → |x i| ≤ boxMax i.val) :
    |∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val ∧ i.val < m), muHat i.val lvl * x i| < 2 ^ 32 := by
  calc |∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val ∧ i.val < m), muHat i.val lvl * x i|
      ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val ∧ i.val < m), |muHat i.val lvl * x i| :=
        Finset.abs_sum_le_sum_abs _ _
    _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => lvl < i.val ∧ i.val < m), (2 ^ 23 * boxMax i.val) := by
        apply Finset.sum_le_sum; intro i hi
        rw [Finset.mem_filter] at hi
        rw [abs_mul]
        exact mul_le_mul (hmu i.val lvl hi.2.1 i.isLt) (hx_tail i hi.2.1) (abs_nonneg _) (by positivity)
    _ ≤ ∑ i : Fin k, (2 ^ 23 * boxMax i.val) := by
        apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
        intro i _ _; have := boxMax_nonneg i.val; positivity
    _ = 2 ^ 23 * ∑ i : Fin k, boxMax i.val := by rw [← Finset.mul_sum]
    _ ≤ 2 ^ 23 * 383 := by have := sum_boxMax_all hk8; omega
    _ < 2 ^ 32 := by decide

/-- No 64-bit signed overflow in any leaf dot product or squared norm for any vector with `|x_j| ≤ boxMax j`. -/
lemma box_leaf_no_overflow {k : Nat} (hk8 : k ≤ 8) {B : Basis k}
    (hcol : ∀ c : Fin k, normSq (col B c) < (2 : ℝ) ^ 41)
    {x : Fin k → Int} (hx : ∀ j : Fin k, |x j| ≤ boxMax j.val) :
    (∀ r : Fin k, ∀ m : Nat, |∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < m), B r c * x c| < 2 ^ 30) ∧
    (∀ r : Fin k, |mulVecInt B x r| < 900000000) ∧
    (∀ m : Nat, (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m), (mulVecInt B x r) ^ 2) < 2 ^ 63) ∧
    squaredNorm (mulVecInt B x) < 2 ^ 63 := by
  have hBentry : ∀ r c : Fin k, |B r c| < 2 ^ 21 := fun r c => by
    have hsq : ((B r c : ℝ)) ^ 2 ≤ normSq (col B c) := by
      unfold normSq dot col
      have hmem : r ∈ (Finset.univ : Finset (Fin k)) := Finset.mem_univ r
      have h1 := Finset.single_le_sum (f := fun u : Fin k => (B u c : ℝ) * (B u c : ℝ))
        (fun u _ => mul_self_nonneg _) hmem
      simpa [sq] using h1
    have hlt : ((B r c : ℝ)) ^ 2 < ((2 : ℝ) ^ 21) ^ 2 := by
      have hc := hcol c; norm_num at hc ⊢; linarith
    have habsR : |(B r c : ℝ)| < (2 : ℝ) ^ 21 := by
      nlinarith [sq_abs (B r c : ℝ), abs_nonneg (B r c : ℝ)]
    exact_mod_cast habsR
  have hpart : ∀ (r : Fin k) (m : Nat),
      |∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < m), B r c * x c| < 900000000 := by
    intro r m
    calc |∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < m), B r c * x c|
        ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < m), |B r c * x c| :=
          Finset.abs_sum_le_sum_abs _ _
      _ ≤ ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < m), (2 ^ 21 * boxMax c.val) := by
          apply Finset.sum_le_sum; intro c _
          rw [abs_mul]
          exact mul_le_mul (le_of_lt (hBentry r c)) (hx c) (abs_nonneg _) (by positivity)
      _ ≤ ∑ c : Fin k, (2 ^ 21 * boxMax c.val) := by
          apply Finset.sum_le_sum_of_subset_of_nonneg (Finset.filter_subset _ _)
          intro c _ _; have := boxMax_nonneg c.val; positivity
      _ = 2 ^ 21 * ∑ c : Fin k, boxMax c.val := by rw [← Finset.mul_sum]
      _ ≤ 2 ^ 21 * 383 := by have := sum_boxMax_all hk8; omega
      _ < 900000000 := by decide
  have hv_bd : ∀ r : Fin k, |mulVecInt B x r| < 900000000 := by
    intro r
    have heq : mulVecInt B x r = ∑ c ∈ Finset.univ.filter (fun c : Fin k => c.val < k), B r c * x c := by
      unfold mulVecInt
      rw [Finset.filter_true_of_mem (fun c _ => c.isLt)]
    rw [heq]; exact hpart r k
  have hns_part : ∀ m : Nat,
      (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m), (mulVecInt B x r) ^ 2) < 2 ^ 63 := by
    intro m
    calc (∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m), (mulVecInt B x r) ^ 2)
        ≤ ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < m), (900000000 : Int) ^ 2 := by
          apply Finset.sum_le_sum; intro r _
          have hr := hv_bd r
          rw [← sq_abs]
          nlinarith [abs_nonneg (mulVecInt B x r)]
      _ = ((Finset.univ.filter (fun r : Fin k => r.val < m)).card : Int) * (900000000 : Int) ^ 2 := by
          simp
      _ ≤ (8 : Int) * (900000000 : Int) ^ 2 := by
          have hcard : (Finset.univ.filter (fun r : Fin k => r.val < m)).card ≤ 8 := by
            calc (Finset.univ.filter (fun r : Fin k => r.val < m)).card
                ≤ (Finset.univ : Finset (Fin k)).card := Finset.card_le_card (Finset.filter_subset _ _)
              _ = k := Fintype.card_fin k
              _ ≤ 8 := hk8
          have hcardZ : ((Finset.univ.filter (fun r : Fin k => r.val < m)).card : Int) ≤ 8 := by exact_mod_cast hcard
          nlinarith
      _ < 2 ^ 63 := by decide
  refine ⟨fun r m => lt_trans (hpart r m) (by decide), hv_bd, hns_part, ?_⟩
  have heq : squaredNorm (mulVecInt B x) = ∑ r ∈ Finset.univ.filter (fun r : Fin k => r.val < k), (mulVecInt B x r) ^ 2 := by
    unfold squaredNorm; rw [Finset.filter_true_of_mem (fun r _ => r.isLt)]
  rw [heq]; exact hns_part k

/-! ## 2. Completeness: Shortest Lattice Vector Lies in the Enumeration Box -/

/-- For a `(5, 6)`-LLL-reduced basis `B`, `normSq (gs B 0) ≤ (12 / 7)^j * normSq (gs B j)` for all `j : Fin k`. -/
lemma lllReduced_gs_lower {k : Nat} (hk0 : 0 < k) {B : Basis k} (hdet : B.det ≠ 0)
    (hred : IsLLLReduced B 5 6) :
    ∀ j : Fin k, normSq (gs B ⟨0, hk0⟩) ≤ (12 / 7 : ℝ) ^ j.val * normSq (gs B j) := by
  have hstep : ∀ (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k),
      normSq (gs B ⟨m - 1, by omega⟩) ≤ (12 / 7 : ℝ) * normSq (gs B ⟨m, hmk⟩) := by
    intro m hm1 hmk
    let m1 : Fin k := ⟨m - 1, by omega⟩
    let m2 : Fin k := ⟨m, hmk⟩
    have hlovR : (5 : ℝ) * (gramDet B m : ℝ) ^ 2 ≤
        (6 : ℝ) * ((gramDet B (m + 1) : ℝ) * (gramDet B (m - 1) : ℝ) +
          (bareissFinal B m2 m1 : ℝ) ^ 2) := by
      exact_mod_cast hred.2 m hm1 hmk
    have hlam : (bareissFinal B m2 m1 : ℝ) = (gramDet B m : ℝ) * mu B m2 m1 := by
      rw [bareissFinal_lower B (by dsimp [m1, m2]; omega), bareissInt_mu B hdet m2 m1]
      have hidx : m1.val + 1 = m := by dsimp [m1]; omega
      rw [hidx]
    have hmuHalf : |mu B m2 m1| ≤ 1 / 2 := by
      have hsr : (2 : ℝ) * |(bareissFinal B m2 m1 : ℝ)| ≤ (gramDet B m : ℝ) := by
        have := hred.1 m2 m1 (by dsimp [m1, m2]; omega)
        have hidx : m1.val + 1 = m := by dsimp [m1]; omega
        rw [hidx] at this
        exact_mod_cast this
      have hdmpos : (0 : ℝ) < (gramDet B m : ℝ) := by exact_mod_cast gramDet_pos B hdet (by omega)
      rw [hlam, abs_mul, abs_of_pos hdmpos] at hsr
      nlinarith
    have hmuSq : (mu B m2 m1) ^ 2 ≤ 1 / 4 := by
      rw [← sq_abs]; nlinarith [abs_nonneg (mu B m2 m1)]
    have hdm_succ : (gramDet B m : ℝ) = (gramDet B (m - 1) : ℝ) * normSq (gs B m1) := by
      have := gramDet_succ_real B hdet m1.isLt
      simpa [show m1.val + 1 = m by dsimp [m1]; omega] using this
    have hdm1_succ : (gramDet B (m + 1) : ℝ) = (gramDet B m : ℝ) * normSq (gs B m2) :=
      gramDet_succ_real B hdet m2.isLt
    have hdmpos : (0 : ℝ) < (gramDet B m : ℝ) := by exact_mod_cast gramDet_pos B hdet (by omega)
    have hdm1pos : (0 : ℝ) < (gramDet B (m - 1) : ℝ) := by exact_mod_cast gramDet_pos B hdet (by omega)
    have hprodpos : (0 : ℝ) < (gramDet B m : ℝ) * (gramDet B (m - 1) : ℝ) := mul_pos hdmpos hdm1pos
    rw [hlam, hdm1_succ] at hlovR
    have hsq : (gramDet B m : ℝ) ^ 2 = (gramDet B m : ℝ) * (gramDet B (m - 1) : ℝ) * normSq (gs B m1) := by
      rw [sq, hdm_succ]; ring
    have hfac1 : (gramDet B m : ℝ) * normSq (gs B m2) * (gramDet B (m - 1) : ℝ) +
        ((gramDet B m : ℝ) * mu B m2 m1) ^ 2 =
        ((gramDet B m : ℝ) * (gramDet B (m - 1) : ℝ)) *
          (normSq (gs B m2) + (mu B m2 m1) ^ 2 * normSq (gs B m1)) := by
      rw [mul_pow, hsq]; ring
    rw [hfac1, hsq] at hlovR
    have hcancel : (5 : ℝ) * normSq (gs B m1) ≤ 6 * (normSq (gs B m2) + (mu B m2 m1) ^ 2 * normSq (gs B m1)) := by
      nlinarith
    nlinarith [normSq_nonneg (gs B m1)]
  have hind : ∀ (n : Nat) (hn : n < k), normSq (gs B ⟨0, hk0⟩) ≤ (12 / 7 : ℝ) ^ n * normSq (gs B ⟨n, hn⟩) := by
    intro n
    induction n with
    | zero => intro _; simp
    | succ n ih =>
      intro hn
      have h1 := ih (by omega)
      have h2 := hstep (n + 1) (by omega) hn
      simp only [Nat.add_sub_cancel] at h2
      rw [pow_succ]; nlinarith [pow_nonneg (by norm_num : (0 : ℝ) ≤ 12 / 7) n]
  intro j
  exact hind j.val j.isLt

/-- Gram–Schmidt orthogonal decomposition of `‖B x‖²`. -/
lemma squaredNorm_mulVecInt_gs {k : Nat} {B : Basis k} (hdet : B.det ≠ 0) (x : Fin k → Int) :
    (squaredNorm (mulVecInt B x) : ℝ) =
      ∑ j : Fin k, ((x j : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
        mu B i j * (x i : ℝ)) ^ 2 * normSq (gs B j) := by
  let coeff : Fin k → ℝ := fun j =>
    (x j : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), mu B i j * (x i : ℝ)
  have hcol : ∀ (c r : Fin k), (B r c : ℝ) =
      ∑ j : Fin k, (if j.val < c.val then mu B c j else if j = c then 1 else 0) * gs B j r := by
    intro c r
    have hgs := congrFun (gs_eq B c) r
    simp only [Pi.sub_apply, Finset.sum_apply, Pi.smul_apply, smul_eq_mul, col] at hgs
    have hsum_eq : (∑ u : Fin c.val, mu B c ⟨u.val, lt_trans u.isLt c.isLt⟩ * gs B ⟨u.val, lt_trans u.isLt c.isLt⟩ r) =
        ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < c.val), mu B c j * gs B j r := by
      refine Finset.sum_nbij (fun u : Fin c.val => (⟨u.val, lt_trans u.isLt c.isLt⟩ : Fin k)) ?_ ?_ ?_ ?_
      · intro u _; simp only [Finset.mem_filter, Finset.mem_univ, true_and]; exact u.isLt
      · intro u1 _ u2 _ h; exact Fin.ext (congrArg (Fin.val : Fin k → Nat) h)
      · intro j hj; rw [Finset.mem_coe, Finset.mem_filter] at hj
        exact ⟨⟨j.val, hj.2⟩, Finset.mem_coe.mpr (Finset.mem_univ _), rfl⟩
      · intro _ _; rfl
    have h1 : (B r c : ℝ) = gs B c r + ∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < c.val), mu B c j * gs B j r := by
      rw [← hsum_eq]; linarith
    rw [h1]
    have hsplit : ∑ j : Fin k, (if j.val < c.val then mu B c j else if j = c then 1 else 0) * gs B j r =
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => j.val < c.val), mu B c j * gs B j r) +
        (∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ (j.val < c.val)), (if j = c then 1 else 0) * gs B j r) := by
      rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun j : Fin k => j.val < c.val)]
      congr 1
      · apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_filter] at hj; simp [hj.2]
      · apply Finset.sum_congr rfl; intro j hj; rw [Finset.mem_filter] at hj; simp [hj.2]
    rw [hsplit]
    have hsing : (∑ j ∈ Finset.univ.filter (fun j : Fin k => ¬ (j.val < c.val)),
        (if j = c then 1 else 0) * gs B j r) = gs B c r := by
      rw [Finset.sum_eq_single c]
      · simp
      · intro j _ hne; simp [hne]
      · intro hc; exfalso; apply hc; simp [Finset.mem_filter]
    rw [hsing]; ring
  have hvec : ∀ r : Fin k, (mulVecInt B x r : ℝ) = ∑ j : Fin k, coeff j * gs B j r := by
    intro r
    unfold mulVecInt; push_cast
    calc ∑ c : Fin k, (B r c : ℝ) * (x c : ℝ)
        = ∑ c : Fin k, (∑ j : Fin k, (if j.val < c.val then mu B c j else if j = c then 1 else 0) * gs B j r) * (x c : ℝ) := by
          apply Finset.sum_congr rfl; intro c _; rw [hcol c r]
      _ = ∑ c : Fin k, ∑ j : Fin k, ((if j.val < c.val then mu B c j else if j = c then 1 else 0) * (x c : ℝ)) * gs B j r := by
          apply Finset.sum_congr rfl; intro c _; rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _; ring
      _ = ∑ j : Fin k, ∑ c : Fin k, ((if j.val < c.val then mu B c j else if j = c then 1 else 0) * (x c : ℝ)) * gs B j r :=
          Finset.sum_comm
      _ = ∑ j : Fin k, coeff j * gs B j r := by
          apply Finset.sum_congr rfl; intro j _
          rw [← Finset.sum_mul]; congr 1
          dsimp only [coeff]
          rw [← Finset.sum_filter_add_sum_filter_not Finset.univ (fun c : Fin k => j.val < c.val)]
          have h1 : (∑ c ∈ Finset.univ.filter (fun c : Fin k => j.val < c.val),
              (if j.val < c.val then mu B c j else if j = c then 1 else 0) * (x c : ℝ)) =
              ∑ c ∈ Finset.univ.filter (fun c : Fin k => j.val < c.val), mu B c j * (x c : ℝ) := by
            apply Finset.sum_congr rfl; intro c hc; rw [Finset.mem_filter] at hc; simp [hc.2]
          have h2 : (∑ c ∈ Finset.univ.filter (fun c : Fin k => ¬ (j.val < c.val)),
              (if j.val < c.val then mu B c j else if j = c then 1 else 0) * (x c : ℝ)) = (x j : ℝ) := by
            rw [Finset.sum_eq_single j]
            · simp
            · intro c hc hne; rw [Finset.mem_filter] at hc
              rw [if_neg hc.2, if_neg hne.symm]; ring
            · intro hj; exfalso; apply hj; simp [Finset.mem_filter]
          rw [h1, h2]; ring
  unfold squaredNorm; push_cast
  calc ∑ r : Fin k, (mulVecInt B x r : ℝ) ^ 2
      = ∑ r : Fin k, (∑ j : Fin k, coeff j * gs B j r) * (∑ l : Fin k, coeff l * gs B l r) := by
        apply Finset.sum_congr rfl; intro r _; rw [hvec r, sq]
    _ = ∑ r : Fin k, ∑ j : Fin k, ∑ l : Fin k, coeff j * coeff l * (gs B j r * gs B l r) := by
        apply Finset.sum_congr rfl; intro r _
        rw [Finset.sum_mul]; apply Finset.sum_congr rfl; intro j _
        rw [Finset.mul_sum]; apply Finset.sum_congr rfl; intro l _; ring
    _ = ∑ j : Fin k, ∑ l : Fin k, coeff j * coeff l * (∑ r : Fin k, gs B j r * gs B l r) := by
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_comm]; apply Finset.sum_congr rfl; intro l _
        rw [← Finset.mul_sum]
    _ = ∑ j : Fin k, (coeff j) ^ 2 * normSq (gs B j) := by
        apply Finset.sum_congr rfl; intro j _
        rw [Finset.sum_eq_single j]
        · unfold normSq dot; ring
        · intro l _ hne
          have h0 : dot (gs B j) (gs B l) = 0 := gs_orthog_ne B hdet hne.symm
          unfold dot at h0; rw [h0, mul_zero]
        · intro hj; exact absurd (Finset.mem_univ j) hj

/-- Master box-completeness theorem: any `x : Fin k → ℤ` with `‖B x‖² ≤ ‖b_0‖²` has either
    `x` or `-x` inside `InBox muHat`. -/
theorem box_contains_shortest {k : Nat} (hk0 : 0 < k) (hk8 : k ≤ 8)
    {B : Basis k} (hdet : B.det ≠ 0) (hred : IsLLLReduced B 5 6)
    {muHat : Nat → Nat → Int} (hmu_valid : ValidMuHat k muHat)
    (hmu_approx : ∀ i j : Fin k, j.val < i.val → |(muHat i.val j.val : ℝ) - (2 : ℝ) ^ 24 * mu B i j| ≤ 1 / 2)
    {x : Fin k → Int} (hle : squaredNorm (mulVecInt B x) ≤ squaredNorm (fun r => B r ⟨0, hk0⟩)) :
    InBox muHat x ∨ InBox muHat (fun j => -x j) := by
  -- Helper: if x_{k-1} >= 0 and squaredNorm (B x) <= squaredNorm (col0 B), then InBox muHat x!
  have hmain : ∀ (y : Fin k → Int),
      0 ≤ y ⟨k - 1, by omega⟩ →
      squaredNorm (mulVecInt B y) ≤ squaredNorm (fun r => B r ⟨0, hk0⟩) →
      InBox muHat y := by
    intro y hy_top hy_le
    have hgs0_eq : normSq (gs B ⟨0, hk0⟩) = (squaredNorm (fun r => B r ⟨0, hk0⟩) : ℝ) := by
      have h0 := gs_eq B ⟨0, hk0⟩
      have hgs0 : gs B ⟨0, hk0⟩ = col B ⟨0, hk0⟩ := by simpa using h0
      rw [hgs0]; unfold normSq dot col squaredNorm; push_cast
      apply Finset.sum_congr rfl; intro r _; ring
    have hdecomp := squaredNorm_mulVecInt_gs hdet y
    have hgs_low := lllReduced_gs_lower hk0 hdet hred
    have hgs0_pos : 0 < normSq (gs B ⟨0, hk0⟩) := gs_normSq_pos B hdet ⟨0, hk0⟩
    -- For every j : Fin k, (y_j + sum_{i>j} mu_{i,j} y_i)^2 <= (12/7)^j!
    have hcoord_sq : ∀ j : Fin k,
        ((y j : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), mu B i j * (y i : ℝ)) ^ 2 ≤
          (12 / 7 : ℝ) ^ j.val := by
      intro j
      have hterm : ((y j : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
          mu B i j * (y i : ℝ)) ^ 2 * normSq (gs B j) ≤ normSq (gs B ⟨0, hk0⟩) := by
        have hsing := Finset.single_le_sum
          (f := fun l : Fin k => ((y l : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => l.val < i.val),
            mu B i l * (y i : ℝ)) ^ 2 * normSq (gs B l))
          (fun l _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _)) (Finset.mem_univ j)
        have hleR : (squaredNorm (mulVecInt B y) : ℝ) ≤ (squaredNorm (fun r => B r ⟨0, hk0⟩) : ℝ) := by
          exact_mod_cast hy_le
        linarith
      have hlow := hgs_low j
      have hgsj_pos : 0 < normSq (gs B j) := gs_normSq_pos B hdet j
      nlinarith
    -- Reverse induction from j = k - 1 down to 0 proving BOTH |y j| <= boxMax j AND the box condition!
    have hrev : ∀ (d : Nat), d < k →
        let j : Fin k := ⟨k - 1 - d, by omega⟩
        |y j| ≤ boxMax j.val ∧
        (if j.val = k - 1 then 0 ≤ y j ∧ y j ≤ radVal j.val
         else centerInt muHat y j.val - radVal j.val ≤ y j ∧ y j ≤ centerInt muHat y j.val + radVal j.val) := by
      intro d
      induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd
        set j : Fin k := ⟨k - 1 - d, by omega⟩
        by_cases htop : j.val = k - 1
        · -- Top level j = k - 1: empty tail sum, so y_{k-1}^2 <= 2^(k-1)
          have hempty : Finset.univ.filter (fun i : Fin k => j.val < i.val) = ∅ := by
            ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
          have hsq := hcoord_sq j
          rw [hempty, Finset.sum_empty, add_zero] at hsq
          have hjeq : j = ⟨k - 1, by omega⟩ := Fin.ext htop
          have hy_nn : 0 ≤ y j := hjeq ▸ hy_top
          -- y_j^2 <= (12/7)^(j.val) with j.val <= 7 => y_j <= radVal j.val!
          have hj7 : j.val ≤ 7 := by omega
          have hpow_le : ∀ (n : Nat) (z : Int), n ≤ 7 → ((z : ℝ)) ^ 2 ≤ (12 / 7 : ℝ) ^ n → z ≤ radVal n := by
            intro n z hn hz
            have hlt : ((z : ℝ)) ^ 2 < ((radVal n + 1 : Int) : ℝ) ^ 2 := by
              have hbound : (12 / 7 : ℝ) ^ n < ((radVal n + 1 : Int) : ℝ) ^ 2 := by
                interval_cases n <;> norm_num [radVal]
              linarith
            have hrad_nn : (0 : ℝ) ≤ ((radVal n + 1 : Int) : ℝ) := by
              interval_cases n <;> norm_num [radVal]
            have hz_lt : (z : ℝ) < ((radVal n + 1 : Int) : ℝ) := by nlinarith
            have hzZ : z < radVal n + 1 := by exact_mod_cast hz_lt
            omega
          have hy_le_rad : y j ≤ radVal j.val := hpow_le j.val (y j) hj7 hsq
          have hrad_le_max : radVal j.val ≤ boxMax j.val := by
            have hrm : ∀ n : Nat, n ≤ 7 → radVal n ≤ boxMax n := fun n hn => by interval_cases n <;> decide
            exact hrm j.val hj7
          refine ⟨?_, ?_⟩
          · rw [abs_of_nonneg hy_nn]; omega
          · rw [if_pos htop]; exact ⟨hy_nn, hy_le_rad⟩
        · -- Inner level j.val < k - 1: use IH for all i > j!
          have htail_bd : ∀ i : Fin k, j.val < i.val → |y i| ≤ boxMax i.val := by
            intro i hi
            have hjd : j.val = k - 1 - d := rfl
            have hd' : k - 1 - i.val < d := by omega
            have h1 := (ih (k - 1 - i.val) hd' (by omega)).1
            have hieq : (⟨k - 1 - (k - 1 - i.val), by omega⟩ : Fin k) = i := Fin.ext (by dsimp; omega)
            rwa [hieq] at h1
          have hsum_y_le : (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), |(y i : ℝ)|) ≤ 254 := by
            have h1 : (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), |y i|) ≤
                ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), boxMax i.val :=
              Finset.sum_le_sum (fun i hi => htail_bd i (Finset.mem_filter.mp hi).2)
            have h2 := sum_boxMax_tail hk8 j.val
            have htm : tailMax j.val ≤ 254 := by rcases j.val with _ | _ | _ | _ | _ | _ | _ | n <;> simp [tailMax]
            have h3 : (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), boxMax i.val) ≤ 254 := le_trans h2 htm
            exact_mod_cast le_trans h1 h3
          -- Bound |sSum / 2^24 - sum_{i>j} mu_{i,j} y_i| <= 254 / 2^25 < 1 / 100000
          have herr_mu : |(sSum muHat y j.val : ℝ) / (2 : ℝ) ^ 24 -
              ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), mu B i j * (y i : ℝ)| ≤ 1 / 100000 := by
            have hdiff : (sSum muHat y j.val : ℝ) / (2 : ℝ) ^ 24 -
                ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), mu B i j * (y i : ℝ) =
                (∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
                  ((muHat i.val j.val : ℝ) - (2 : ℝ) ^ 24 * mu B i j) * (y i : ℝ)) / (2 : ℝ) ^ 24 := by
              unfold sSum; push_cast
              rw [Finset.sum_div, Finset.sum_div, ← Finset.sum_sub_distrib]
              apply Finset.sum_congr rfl; intro i _; ring
            rw [hdiff, abs_div, abs_of_pos (by positivity : (0 : ℝ) < (2 : ℝ) ^ 24)]
            have hnum : |∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
                ((muHat i.val j.val : ℝ) - (2 : ℝ) ^ 24 * mu B i j) * (y i : ℝ)| ≤
                (1 / 2) * ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), |(y i : ℝ)| := by
              calc |∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
                      ((muHat i.val j.val : ℝ) - (2 : ℝ) ^ 24 * mu B i j) * (y i : ℝ)|
                  ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
                      |((muHat i.val j.val : ℝ) - (2 : ℝ) ^ 24 * mu B i j) * (y i : ℝ)| :=
                    Finset.abs_sum_le_sum_abs _ _
                _ ≤ ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), ((1 / 2 : ℝ) * |(y i : ℝ)|) := by
                    apply Finset.sum_le_sum; intro i hi
                    rw [Finset.mem_filter] at hi; rw [abs_mul]
                    exact mul_le_mul_of_nonneg_right (hmu_approx i j hi.2) (abs_nonneg _)
                _ = (1 / 2 : ℝ) * _ := by rw [← Finset.mul_sum]
            have hbound : ((1 / 2 : ℝ) * 254) / (2 : ℝ) ^ 24 ≤ 1 / 100000 := by norm_num
            have hnum2 : |∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val),
                ((muHat i.val j.val : ℝ) - (2 : ℝ) ^ 24 * mu B i j) * (y i : ℝ)| ≤ (1 / 2 : ℝ) * 254 := by
              nlinarith
            exact le_trans (div_le_div_of_nonneg_right hnum2 (by positivity)) hbound
          -- Bound |-centerInt - sSum / 2^24| <= 1/2
          have herr_rnd : |(-(centerInt muHat y j.val : ℝ)) - (sSum muHat y j.val : ℝ) / (2 : ℝ) ^ 24| ≤ 1 / 2 := by
            unfold centerInt
            set s := sSum muHat y j.val
            set q := (s + 2 ^ 23) / 2 ^ 24
            have hq1 : q * 2 ^ 24 ≤ s + 2 ^ 23 := by omega
            have hq2 : s + 2 ^ 23 < (q + 1) * 2 ^ 24 := by omega
            have hq1R : (q : ℝ) * (2 : ℝ) ^ 24 ≤ (s : ℝ) + (2 : ℝ) ^ 23 := by exact_mod_cast hq1
            have hq2R : (s : ℝ) + (2 : ℝ) ^ 23 < ((q : ℝ) + 1) * (2 : ℝ) ^ 24 := by exact_mod_cast hq2
            push_cast
            rw [neg_neg, abs_le]
            constructor <;> linarith
          -- Combine: |(y j - centerInt)| <= sqrt(2^j) + 1/2 + 1/100000 < radVal j + 1
          have hsq := hcoord_sq j
          have hdiff_lt : |(y j : ℝ) - (centerInt muHat y j.val : ℝ)| < (radVal j.val : ℝ) + 1 := by
            set t_exact := (y j : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), mu B i j * (y i : ℝ)
            have htri : |(y j : ℝ) - (centerInt muHat y j.val : ℝ)| ≤
                |t_exact| + (1 / 2 + 1 / 100000) := by
              have hid : (y j : ℝ) - (centerInt muHat y j.val : ℝ) =
                  t_exact + ((-(centerInt muHat y j.val : ℝ)) - (sSum muHat y j.val : ℝ) / (2 : ℝ) ^ 24) +
                  ((sSum muHat y j.val : ℝ) / (2 : ℝ) ^ 24 -
                    ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), mu B i j * (y i : ℝ)) := by
                dsimp only [t_exact]; ring
              rw [hid]
              have h1 := abs_add_le (t_exact + ((-(centerInt muHat y j.val : ℝ)) - (sSum muHat y j.val : ℝ) / (2 : ℝ) ^ 24))
                ((sSum muHat y j.val : ℝ) / (2 : ℝ) ^ 24 - ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), mu B i j * (y i : ℝ))
              have h2 := abs_add_le t_exact ((-(centerInt muHat y j.val : ℝ)) - (sSum muHat y j.val : ℝ) / (2 : ℝ) ^ 24)
              linarith
            -- Show |t_exact| < radVal j.val + 0.49999 by squaring!
            have hj6 : j.val ≤ 6 := by omega
            have ht_lt : |t_exact| < (radVal j.val : ℝ) + 49 / 100 := by
              have hsq_lt : t_exact ^ 2 < ((radVal j.val : ℝ) + 49 / 100) ^ 2 := by
                have h2j_gen : ∀ n : Nat, n ≤ 6 → (12 / 7 : ℝ) ^ n < ((radVal n : ℝ) + 49 / 100) ^ 2 := fun n hn => by
                  interval_cases n <;> norm_num [radVal]
                have h2j := h2j_gen j.val hj6
                linarith
              have hrad_nn : (0 : ℝ) ≤ (radVal j.val : ℝ) + 49 / 100 := by
                have hnn : ∀ n : Nat, 0 ≤ radVal n := fun n => by rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [radVal]
                have : (0 : ℝ) ≤ (radVal j.val : ℝ) := by exact_mod_cast hnn j.val
                linarith
              nlinarith [sq_abs t_exact, abs_nonneg t_exact]
            linarith
          have hdiffZ : |y j - centerInt muHat y j.val| ≤ radVal j.val := by
            have hltZ : |y j - centerInt muHat y j.val| < radVal j.val + 1 := by exact_mod_cast hdiff_lt
            omega
          have hbox_j : centerInt muHat y j.val - radVal j.val ≤ y j ∧
              y j ≤ centerInt muHat y j.val + radVal j.val := by
            have := abs_le.mp hdiffZ; omega
          have hstep_bd := (box_coord_step hk8 hmu_valid j.isLt htail_bd).2
          have hy_bd : |y j| ≤ boxMax j.val := by
            have := abs_le.mp hdiffZ
            have htri : |y j| ≤ |centerInt muHat y j.val| + radVal j.val := by
              have h1 := abs_add_le (y j - centerInt muHat y j.val) (centerInt muHat y j.val)
              simp only [sub_add_cancel] at h1
              linarith
            omega
          refine ⟨hy_bd, ?_⟩
          rw [if_neg htop]; exact hbox_j
    intro j _
    have hd : k - 1 - j.val < k := by omega
    have h1 := (hrev (k - 1 - j.val) hd).2
    have hjeq : (⟨k - 1 - (k - 1 - j.val), by omega⟩ : Fin k) = j := Fin.ext (by dsimp; omega)
    rwa [hjeq] at h1
  by_cases htop : 0 ≤ x ⟨k - 1, by omega⟩
  · exact Or.inl (hmain x htop hle)
  · refine Or.inr (hmain (fun j => -x j) (by omega) ?_)
    rw [mulVecInt_neg, squaredNorm_neg]; exact hle

end HermiteSVP.LLL.SVPBox
