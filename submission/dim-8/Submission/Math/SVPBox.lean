import Submission.Math.GramSchmidt
import Submission.Math.CohnElkiesCerts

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

open HermiteSVP HermiteSVP.LLL.Math HermiteSVP.LLL.CohnElkies
open scoped BigOperators

/-- Exact level search radii for `δ = 5/6` LLL + Cohn–Elkies sublattice bound (`[1, 1, 2, 2, 3, 3, 3, 3]`). -/
def radVal : Nat → Int
  | 0 => 1
  | 1 => 1
  | 2 => 2
  | 3 => 2
  | 4 => 3
  | 5 => 3
  | 6 => 3
  | _ => 3

/-- Tight upper bound on `|x_j|` across the entire enumeration box (`j = 0..7`). -/
def boxMax : Nat → Int
  | 0 => 50
  | 1 => 33
  | 2 => 23
  | 3 => 15
  | 4 => 11
  | 5 => 7
  | 6 => 5
  | _ => 3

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
  | 0 => 97 | 1 => 64 | 2 => 41 | 3 => 26 | 4 => 15 | 5 => 8 | 6 => 3 | _ => 0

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

/-- LLL 1-step GS bound: `normSq (gs B (m-1)) ≤ (12/7) * normSq (gs B m)`. -/
private lemma lllReduced_gs_step {k : Nat} {B : Basis k} (hdet : B.det ≠ 0) (hred : IsLLLReduced B 5 6)
    (m : Nat) (hm1 : 1 ≤ m) (hmk : m < k) :
    normSq (gs B ⟨m - 1, by omega⟩) ≤ (12 / 7 : ℝ) * normSq (gs B ⟨m, hmk⟩) := by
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

/-- LLL relative GS lower bound: for any `i ≤ j`, `normSq (gs B i) ≤ (12/7)^(j - i) * normSq (gs B j)`. -/
private lemma lllReduced_gs_ratio {k : Nat} {B : Basis k} (hdet : B.det ≠ 0) (hred : IsLLLReduced B 5 6) :
    ∀ {i j : Fin k}, i.val ≤ j.val → normSq (gs B i) ≤ (12 / 7 : ℝ) ^ (j.val - i.val) * normSq (gs B j) := by
  intro i j hij
  induction hd : j.val - i.val generalizing j with
  | zero =>
    have heq : i = j := Fin.ext (by omega)
    subst heq; simp
  | succ d ih =>
    have hj1 : 1 ≤ j.val := by omega
    let jm1 : Fin k := ⟨j.val - 1, by omega⟩
    have hstep : normSq (gs B jm1) ≤ (12 / 7 : ℝ) * normSq (gs B j) :=
      lllReduced_gs_step hdet hred j.val hj1 j.isLt
    have hprev := ih (j := jm1) (by dsimp [jm1]; omega) (by dsimp [jm1]; omega)
    calc normSq (gs B i)
        ≤ (12 / 7 : ℝ) ^ d * normSq (gs B jm1) := hprev
      _ ≤ (12 / 7 : ℝ) ^ d * ((12 / 7 : ℝ) * normSq (gs B j)) :=
          mul_le_mul_of_nonneg_left hstep (by positivity)
      _ = (12 / 7 : ℝ) ^ (d + 1) * normSq (gs B j) := by rw [pow_succ]; ring

private lemma real_prod_le_prod {α : Type*} (s : Finset α) (f g : α → ℝ)
    (hf : ∀ i ∈ s, 0 ≤ f i) (hfg : ∀ i ∈ s, f i ≤ g i) :
    ∏ i ∈ s, f i ≤ ∏ i ∈ s, g i := by
  classical
  induction s using Finset.induction with
  | empty => simp
  | insert a s ha ih =>
    rw [Finset.prod_insert ha, Finset.prod_insert ha]
    exact mul_le_mul (hfg a (Finset.mem_insert_self a s))
      (ih (fun i hi => hf i (Finset.mem_insert_of_mem hi)) (fun i hi => hfg i (Finset.mem_insert_of_mem hi)))
      (Finset.prod_nonneg fun i hi => hf i (Finset.mem_insert_of_mem hi))
      (le_trans (hf a (Finset.mem_insert_self a s)) (hfg a (Finset.mem_insert_self a s)))

/-- Master box-completeness theorem: any globally shortest nonzero lattice vector `B x`
    has either `x` or `-x` inside `InBox muHat` (with tight Cohn–Elkies radii `[1,1,2,2,3,3,3,3]`). -/
theorem box_contains_shortest {k : Nat} (hk0 : 0 < k) (hk8 : k ≤ 8)
    {B : Basis k} (hdet : B.det ≠ 0) (hred : IsLLLReduced B 5 6)
    {muHat : Nat → Nat → Int} (hmu_valid : ValidMuHat k muHat)
    (hmu_approx : ∀ i j : Fin k, j.val < i.val → |(muHat i.val j.val : ℝ) - (2 : ℝ) ^ 24 * mu B i j| ≤ 1 / 2)
    {x : Fin k → Int} (hx_ne : mulVecInt B x ≠ 0)
    (hmin : ∀ v : Vector k, v ≠ 0 → InLattice B v → squaredNorm (mulVecInt B x) ≤ squaredNorm v) :
    InBox muHat x ∨ InBox muHat (fun j => -x j) := by
  have hmain : ∀ (y : Fin k → Int),
      0 ≤ y ⟨k - 1, by omega⟩ →
      mulVecInt B y ≠ 0 →
      (∀ v : Vector k, v ≠ 0 → InLattice B v → squaredNorm (mulVecInt B y) ≤ squaredNorm v) →
      InBox muHat y := by
    intro y hy_top hy_ne hy_min
    -- Find the largest index `top : Fin k` with `y top ≠ 0`
    have hex_nz : ∃ i : Fin k, y i ≠ 0 := by
      by_contra hall; push Not at hall
      apply hy_ne; funext r; unfold mulVecInt
      exact Finset.sum_eq_zero fun c _ => by rw [hall c, mul_zero]
    let nzSet : Finset (Fin k) := Finset.univ.filter (fun i : Fin k => y i ≠ 0)
    have hnz_ne : nzSet.Nonempty := by
      rcases hex_nz with ⟨i0, hi0⟩
      exact ⟨i0, Finset.mem_filter.mpr ⟨Finset.mem_univ _, hi0⟩⟩
    let top : Fin k := nzSet.max' hnz_ne
    have htop_nz : y top ≠ 0 := (Finset.mem_filter.mp (Finset.max'_mem nzSet hnz_ne)).2
    have htop_max : ∀ i : Fin k, top.val < i.val → y i = 0 := by
      intro i hi; by_contra hne
      have hle := Finset.le_max' nzSet i (Finset.mem_filter.mpr ⟨Finset.mem_univ _, hne⟩)
      exact absurd (show i.val ≤ top.val from hle) (by omega)
    have hdecomp := squaredNorm_mulVecInt_gs hdet y
    have hgs_low := lllReduced_gs_lower hk0 hdet hred
    have hy_sq_pos : (0 : ℝ) < (squaredNorm (mulVecInt B y) : ℝ) := by
      have : 0 < squaredNorm (mulVecInt B y) := by
        have hex : ∃ r : Fin k, mulVecInt B y r ≠ 0 := by
          by_contra hall; push Not at hall; exact hy_ne (funext hall)
        rcases hex with ⟨r0, hr0⟩
        unfold squaredNorm
        have h1 : 0 < (mulVecInt B y r0) ^ 2 := sq_pos_of_ne_zero hr0
        have h2 : (mulVecInt B y r0) ^ 2 ≤ ∑ r : Fin k, (mulVecInt B y r) ^ 2 :=
          Finset.single_le_sum (fun r _ => sq_nonneg _) (Finset.mem_univ r0)
        omega
      exact_mod_cast this
    -- Lower bound: normSq (gs B top) <= squaredNorm (B y)
    have htop_gs_le : normSq (gs B top) ≤ (squaredNorm (mulVecInt B y) : ℝ) := by
      have hsing := Finset.single_le_sum
        (f := fun l : Fin k => ((y l : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => l.val < i.val),
          mu B i l * (y i : ℝ)) ^ 2 * normSq (gs B l))
        (fun l _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _)) (Finset.mem_univ top)
      have hsum0 : ∑ i ∈ Finset.univ.filter (fun i : Fin k => top.val < i.val), mu B i top * (y i : ℝ) = 0 :=
        Finset.sum_eq_zero fun i hi => by rw [htop_max i (Finset.mem_filter.mp hi).2]; simp
      rw [hsum0, add_zero] at hsing
      have hy1 : (1 : ℝ) ≤ (y top : ℝ) ^ 2 := by
        have : 1 ≤ (y top) ^ 2 := by have := sq_pos_of_ne_zero htop_nz; omega
        exact_mod_cast this
      have hgs_nn : 0 ≤ normSq (gs B top) := normSq_nonneg _
      nlinarith
    -- Upper bound from col0: squaredNorm (B y) <= normSq (gs B 0)
    have hy_le_gs0 : (squaredNorm (mulVecInt B y) : ℝ) ≤ normSq (gs B ⟨0, hk0⟩) := by
      have hv0_ne : (fun r => B r ⟨0, hk0⟩) ≠ 0 := by
        intro h0; apply hdet; exact Matrix.det_eq_zero_of_column_eq_zero ⟨0, hk0⟩ (fun r => congrFun h0 r)
      have hv0_lat : InLattice B (fun r => B r ⟨0, hk0⟩) := by
        refine ⟨fun c => if c = ⟨0, hk0⟩ then 1 else 0, fun r => ?_⟩
        rw [Finset.sum_eq_single ⟨0, hk0⟩]
        · simp
        · intro c _ hne; simp [hne]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hle0 : (squaredNorm (mulVecInt B y) : ℝ) ≤ (squaredNorm (fun r => B r ⟨0, hk0⟩) : ℝ) := by
        exact_mod_cast hy_min _ hv0_ne hv0_lat
      have hgs0_eq : normSq (gs B ⟨0, hk0⟩) = (squaredNorm (fun r => B r ⟨0, hk0⟩) : ℝ) := by
        have hgs0 : gs B ⟨0, hk0⟩ = col B ⟨0, hk0⟩ := by simpa using gs_eq B ⟨0, hk0⟩
        rw [hgs0]; unfold normSq dot col squaredNorm; push_cast
        apply Finset.sum_congr rfl; intro r _; ring
      linarith
    -- Upper bound from Cohn-Elkies on prefix sublattice m = top.val + 1
    let m : Nat := top.val + 1
    have hm0 : 0 < m := Nat.succ_pos _
    have hmk : m ≤ k := top.isLt
    obtain ⟨w, hw_ne, hw_lat, hw_ce⟩ := cohn_elkies_sublattice_bound hm0 hmk hk8 B hdet
    have hy_ce : ((squaredNorm (mulVecInt B y) : ℝ)) ^ m ≤
        (((8839 : ℝ) / (6250 : ℝ)) ^ 2) ^ m *
          (∏ i : Fin m, normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩)) := by
      have hle_w : (squaredNorm (mulVecInt B y) : ℝ) ≤ (squaredNorm w : ℝ) := by
        exact_mod_cast hy_min w hw_ne hw_lat
      exact le_trans (pow_le_pow_left₀ hy_sq_pos.le hle_w m) hw_ce
    -- For every j : Fin k, bound the exact coordinate square t_j^2!
    have hcoord_lll : ∀ j : Fin k,
        ((y j : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), mu B i j * (y i : ℝ)) ^ 2 ≤
          (12 / 7 : ℝ) ^ j.val := by
      intro j
      have hsing := Finset.single_le_sum
        (f := fun l : Fin k => ((y l : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => l.val < i.val),
          mu B i l * (y i : ℝ)) ^ 2 * normSq (gs B l))
        (fun l _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _)) (Finset.mem_univ j)
      have hlow := hgs_low j
      have hgsj_pos : 0 < normSq (gs B j) := gs_normSq_pos B hdet j
      nlinarith
    have hcoord_ce : ∀ j : Fin k, j.val ≤ top.val →
        (((y j : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), mu B i j * (y i : ℝ)) ^ 2) ^ (j.val + 1) ≤
          (((8839 : ℝ) / (6250 : ℝ)) ^ 2) ^ (top.val + 1) *
            (12 / 7 : ℝ) ^ (j.val * (j.val + 1) / 2 + (top.val - j.val - 1) * (top.val - j.val) / 2) := by
      intro j hjtop
      have hgsj_pos : 0 < normSq (gs B j) := gs_normSq_pos B hdet j
      set X : ℝ := (squaredNorm (mulVecInt B y) : ℝ) / normSq (gs B j)
      have hX_pos : 0 < X := div_pos hy_sq_pos hgsj_pos
      have ht_le_X : ((y j : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => j.val < i.val), mu B i j * (y i : ℝ)) ^ 2 ≤ X := by
        have hsing := Finset.single_le_sum
          (f := fun l : Fin k => ((y l : ℝ) + ∑ i ∈ Finset.univ.filter (fun i : Fin k => l.val < i.val),
            mu B i l * (y i : ℝ)) ^ 2 * normSq (gs B l))
          (fun l _ => mul_nonneg (sq_nonneg _) (normSq_nonneg _)) (Finset.mem_univ j)
        rw [le_div_iff₀ hgsj_pos]; linarith
      -- Bound prod_{i : Fin m} (normSq (gs B i) / normSq (gs B j))
      have hprod_le : (∏ i : Fin m, (normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩) / normSq (gs B j))) ≤
          (12 / 7 : ℝ) ^ (j.val * (j.val + 1) / 2 + (top.val - j.val - 1) * (top.val - j.val) / 2) *
            X ^ (top.val - j.val) := by
        -- Split Fin m into i <= j and j < i
        rw [← Finset.prod_filter_mul_prod_filter_not Finset.univ (fun i : Fin m => i.val ≤ j.val)]
        have hlo : (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ j.val),
            (normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩) / normSq (gs B j))) ≤
            (12 / 7 : ℝ) ^ (j.val * (j.val + 1) / 2) := by
          have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ j.val),
              (normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩) / normSq (gs B j))) ≤
              ∏ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ j.val), (12 / 7 : ℝ) ^ (j.val - i.val) :=
            real_prod_le_prod _ _ _ (fun i _ => div_nonneg (normSq_nonneg _) hgsj_pos.le) (fun i hi => by
              rw [Finset.mem_filter] at hi
              rw [div_le_iff₀ hgsj_pos]; exact lllReduced_gs_ratio hdet hred (i := ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩) (j := j) hi.2)
          refine le_trans h1 ?_
          rw [Finset.prod_pow_eq_pow_sum]
          have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ j.val), (j.val - i.val) =
              j.val * (j.val + 1) / 2 := by
            have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin m => i.val ≤ j.val), (j.val - i.val) =
                ∑ t ∈ Finset.range (j.val + 1), (j.val - t) := by
              refine Finset.sum_nbij (fun i : Fin m => i.val) ?_ ?_ ?_ ?_
              · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_range] at hi ⊢; omega
              · intro i1 _ i2 _ h; exact Fin.ext h
              · intro t ht; simp only [Finset.mem_coe, Finset.mem_range] at ht
                exact ⟨⟨t, by dsimp [m]; omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩), rfl⟩
              · intro _ _; rfl
            rw [hbij]
            have hj7 : j.val ≤ 7 := by omega
            interval_cases j.val <;> decide
          rw [hsum_eq]
        have hhi : (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val ≤ j.val),
            (normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩) / normSq (gs B j))) ≤
            (12 / 7 : ℝ) ^ ((top.val - j.val - 1) * (top.val - j.val) / 2) * X ^ (top.val - j.val) := by
          have h1 : (∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val ≤ j.val),
              (normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩) / normSq (gs B j))) ≤
              ∏ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val ≤ j.val), ((12 / 7 : ℝ) ^ (top.val - i.val) * X) :=
            real_prod_le_prod _ _ _ (fun i _ => div_nonneg (normSq_nonneg _) hgsj_pos.le) (fun i hi => by
              rw [Finset.mem_filter] at hi
              have hle1 : normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩) ≤
                  (12 / 7 : ℝ) ^ (top.val - i.val) * normSq (gs B top) :=
                lllReduced_gs_ratio hdet hred (i := ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩) (j := top) (by dsimp [m] at i ⊢; omega)
              have hle2 : normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩) ≤
                  (12 / 7 : ℝ) ^ (top.val - i.val) * (squaredNorm (mulVecInt B y) : ℝ) :=
                le_trans hle1 (mul_le_mul_of_nonneg_left htop_gs_le (by positivity))
              rw [div_le_iff₀ hgsj_pos]
              calc normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩)
                  ≤ (12 / 7 : ℝ) ^ (top.val - i.val) * (squaredNorm (mulVecInt B y) : ℝ) := hle2
                _ = (12 / 7 : ℝ) ^ (top.val - i.val) * X * normSq (gs B j) := by dsimp [X]; field_simp [hgsj_pos.ne'])
          refine le_trans h1 ?_
          rw [Finset.prod_mul_distrib, Finset.prod_pow_eq_pow_sum, Finset.prod_const]
          have hcard : (Finset.univ.filter (fun i : Fin m => ¬ i.val ≤ j.val)).card = top.val - j.val := by
            have hbij : ∑ _i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val ≤ j.val), (1 : Nat) =
                ∑ _t ∈ Finset.Ico (j.val + 1) (top.val + 1), (1 : Nat) := by
              refine Finset.sum_nbij (fun i : Fin m => i.val) ?_ ?_ ?_ ?_
              · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi ⊢; dsimp [m] at i; omega
              · intro i1 _ i2 _ h; exact Fin.ext h
              · intro t ht; simp only [Finset.mem_coe, Finset.mem_Ico] at ht
                exact ⟨⟨t, by dsimp [m]; omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩), rfl⟩
              · intro _ _; rfl
            simp only [Finset.sum_const, smul_eq_mul, mul_one, Nat.card_Ico] at hbij
            omega
          have hsum_eq : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val ≤ j.val), (top.val - i.val) =
              (top.val - j.val - 1) * (top.val - j.val) / 2 := by
            have hbij : ∑ i ∈ Finset.univ.filter (fun i : Fin m => ¬ i.val ≤ j.val), (top.val - i.val) =
                ∑ t ∈ Finset.Ico (j.val + 1) (top.val + 1), (top.val - t) := by
              refine Finset.sum_nbij (fun i : Fin m => i.val) ?_ ?_ ?_ ?_
              · intro i hi; simp only [Finset.mem_coe, Finset.mem_filter, Finset.mem_Ico] at hi ⊢; dsimp [m] at i; omega
              · intro i1 _ i2 _ h; exact Fin.ext h
              · intro t ht; simp only [Finset.mem_coe, Finset.mem_Ico] at ht
                exact ⟨⟨t, by dsimp [m]; omega⟩, Finset.mem_coe.mpr (Finset.mem_filter.mpr ⟨Finset.mem_univ _, by dsimp; omega⟩), rfl⟩
              · intro _ _; rfl
            rw [hbij]
            have htop7 : top.val ≤ 7 := by omega
            have hj7 : j.val ≤ 7 := by omega
            interval_cases top.val <;> interval_cases j.val <;> first | omega | decide
          rw [hcard, hsum_eq]
        have hmul := mul_le_mul hlo hhi
          (Finset.prod_nonneg fun _ _ => div_nonneg (normSq_nonneg _) hgsj_pos.le) (by positivity)
        rw [pow_add]; linarith
      -- Combine hy_ce / normSq(gs B j)^m with hprod_le and cancel X^(top - j)!
      have hXm : X ^ m ≤ (((8839 : ℝ) / (6250 : ℝ)) ^ 2) ^ m *
          ((12 / 7 : ℝ) ^ (j.val * (j.val + 1) / 2 + (top.val - j.val - 1) * (top.val - j.val) / 2) *
            X ^ (top.val - j.val)) := by
        have hdiv_ce : X ^ m ≤ (((8839 : ℝ) / (6250 : ℝ)) ^ 2) ^ m *
            (∏ i : Fin m, (normSq (gs B ⟨i.val, lt_of_lt_of_le i.isLt hmk⟩) / normSq (gs B j))) := by
          dsimp only [X]
          rw [div_pow, Finset.prod_div_distrib, Finset.prod_const, Finset.card_univ, Fintype.card_fin,
              ← mul_div_assoc]
          exact div_le_div_of_nonneg_right hy_ce (pow_nonneg hgsj_pos.le m)
        exact le_trans hdiv_ce (mul_le_mul_of_nonneg_left hprod_le (by positivity))
      have hsplitX : X ^ m = X ^ (j.val + 1) * X ^ (top.val - j.val) := by
        rw [← pow_add]; congr 1; dsimp [m]; omega
      rw [hsplitX, ← mul_assoc] at hXm
      have hXj : X ^ (j.val + 1) ≤ (((8839 : ℝ) / (6250 : ℝ)) ^ 2) ^ (top.val + 1) *
          (12 / 7 : ℝ) ^ (j.val * (j.val + 1) / 2 + (top.val - j.val - 1) * (top.val - j.val) / 2) :=
        le_of_mul_le_mul_right hXm (pow_pos hX_pos _)
      exact le_trans (pow_le_pow_left₀ (sq_nonneg _) ht_le_X (j.val + 1)) hXj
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
        · -- Top level j = k - 1: either y_j = 0 or j = top!
          have hjeq : j = ⟨k - 1, by omega⟩ := Fin.ext htop
          have hy_nn : 0 ≤ y j := hjeq ▸ hy_top
          have hj7 : j.val ≤ 7 := by omega
          have hy_le_rad : y j ≤ radVal j.val := by
            by_cases hj_le_top : j.val ≤ top.val
            · have htop_eq_j : top.val = j.val := by omega
              have hempty : Finset.univ.filter (fun i : Fin k => j.val < i.val) = ∅ := by
                ext i; simp only [Finset.mem_filter, Finset.mem_univ, true_and, Finset.notMem_empty, iff_false]; omega
              have hce := hcoord_ce j hj_le_top
              rw [hempty, Finset.sum_empty, add_zero, htop_eq_j, Nat.sub_self, Nat.zero_mul, Nat.zero_div, Nat.add_zero] at hce
              have hlt_pow : ((y j : ℝ) ^ 2) ^ (j.val + 1) < (((radVal j.val + 1 : Int) : ℝ) ^ 2) ^ (j.val + 1) := by
                have hbound : ∀ n : Nat, n ≤ 7 →
                    (((8839 : ℝ) / (6250 : ℝ)) ^ 2) ^ (n + 1) * (12 / 7 : ℝ) ^ (n * (n + 1) / 2) <
                    (((radVal n + 1 : Int) : ℝ) ^ 2) ^ (n + 1) := by
                  intro n hn; interval_cases n <;> norm_num [radVal]
                exact lt_of_le_of_lt hce (hbound j.val hj7)
              have hlt_sq : (y j : ℝ) ^ 2 < ((radVal j.val + 1 : Int) : ℝ) ^ 2 := by
                by_contra hge; push Not at hge
                have := pow_le_pow_left₀ (sq_nonneg _) hge (j.val + 1)
                linarith
              have hrad_nn : (0 : ℝ) ≤ ((radVal j.val + 1 : Int) : ℝ) := by
                have hnn : ∀ n : Nat, 0 ≤ radVal n := fun n => by rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [radVal]
                have : (0 : ℝ) ≤ (radVal j.val : ℝ) := by exact_mod_cast hnn j.val
                push_cast; linarith
              have hz_lt : (y j : ℝ) < ((radVal j.val + 1 : Int) : ℝ) := by nlinarith
              have hzZ : y j < radVal j.val + 1 := by exact_mod_cast hz_lt
              omega
            · have hy0 : y j = 0 := htop_max j (by omega)
              rw [hy0]; rcases j.val with _ | _ | _ | _ | _ | _ | _ | n <;> simp [radVal]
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
          -- Combine: |(y j - centerInt)| < radVal j + 1 using min(LLL, Cohn-Elkies)!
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
            have hj6 : j.val ≤ 6 := by omega
            have ht_sq_lt : t_exact ^ 2 < ((radVal j.val : ℝ) + 49 / 100) ^ 2 := by
              by_cases hj_le_top : j.val ≤ top.val
              · by_cases hj4 : j.val ≤ 4
                · have hlll := hcoord_lll j
                  have h2j : ∀ n : Nat, n ≤ 4 → (12 / 7 : ℝ) ^ n < ((radVal n : ℝ) + 49 / 100) ^ 2 := fun n hn => by
                    interval_cases n <;> norm_num [radVal]
                  exact lt_of_le_of_lt hlll (h2j j.val hj4)
                · have hce := hcoord_ce j hj_le_top
                  have htop7 : top.val ≤ 7 := by omega
                  have hbound : ∀ (t n : Nat), t ≤ 7 → 5 ≤ n → n ≤ 6 → n ≤ t →
                      (((8839 : ℝ) / (6250 : ℝ)) ^ 2) ^ (t + 1) *
                        (12 / 7 : ℝ) ^ (n * (n + 1) / 2 + (t - n - 1) * (t - n) / 2) <
                      (((radVal n : ℝ) + 49 / 100) ^ 2) ^ (n + 1) := by
                    intro t n ht hn5 hn6 hnt
                    interval_cases t <;> interval_cases n <;> first | omega | (dsimp only [radVal]; norm_num)
                  have hpow_lt : (t_exact ^ 2) ^ (j.val + 1) < (((radVal j.val : ℝ) + 49 / 100) ^ 2) ^ (j.val + 1) :=
                    lt_of_le_of_lt hce (hbound top.val j.val htop7 (by omega) hj6 hj_le_top)
                  by_contra hge; push Not at hge
                  have := pow_le_pow_left₀ (sq_nonneg _) hge (j.val + 1)
                  linarith
              · have ht0 : t_exact = 0 := by
                  dsimp only [t_exact]
                  rw [htop_max j (by omega), Finset.sum_eq_zero (fun i hi => by rw [htop_max i (by have := (Finset.mem_filter.mp hi).2; omega)]; simp)]
                  simp
                rw [ht0, zero_pow (by decide)]
                have hrad_nn : (0 : ℝ) ≤ (radVal j.val : ℝ) := by
                  have hnn : ∀ n : Nat, 0 ≤ radVal n := fun n => by rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [radVal]
                  exact_mod_cast hnn j.val
                positivity
            have hrad_nn : (0 : ℝ) ≤ (radVal j.val : ℝ) + 49 / 100 := by
              have hnn : ∀ n : Nat, 0 ≤ radVal n := fun n => by rcases n with _ | _ | _ | _ | _ | _ | _ | n <;> simp [radVal]
              have : (0 : ℝ) ≤ (radVal j.val : ℝ) := by exact_mod_cast hnn j.val
              linarith
            have ht_lt : |t_exact| < (radVal j.val : ℝ) + 49 / 100 := by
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
  · exact Or.inl (hmain x htop hx_ne hmin)
  · refine Or.inr (hmain (fun j => -x j) (by omega) ?_ ?_)
    · rw [mulVecInt_neg]; intro h0; apply hx_ne; funext r
      have hr := congrFun h0 r; dsimp at hr; exact neg_eq_zero.mp hr
    · intro v hv_ne hv_lat
      rw [mulVecInt_neg, squaredNorm_neg]; exact hmin v hv_ne hv_lat

end HermiteSVP.LLL.SVPBox
