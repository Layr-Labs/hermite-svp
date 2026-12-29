import Submission.Tower.FullStep0SvpArith
import Submission.Tower.FullStep0Cap
import Submission.Step0.S8Svp28
import Submission.Step0.Step0DBKZMath

/-!
# Step 0 `alpha = 136/100` Certificates, `fpEnum` Accuracy & Raw SVP Block Steps (`FullStep0Block`)

Bridges `FullStep0Svp` + `FullStep0SvpArith` + `S8Svp28Sub` + `Step0DBKZMath` for Step 0:
1. Kernel-verified `UVec-DBKZ(16, T = 2)` at `alpha = 136/100` (`uvec16LogTable_136`) and
   Core-10 `aBound16_136` / `aBound28_136` profiles with fast memoized `fpEllipList` proof:
   - `cyEnBlock aBound16_136 16 ≤ 3 * 10 ^ 16`
   - `cyEnBlock aBound28_136 28 ≤ 102 * 10 ^ 21`
2. `step0_fpEnumArithOk_q16` (for `q ≤ 16`, where `aBound16_136 15 = 10046 < 10100`).
3. Relative-error certificates `step0_primal_rho_rel_bounds` & `step0_dual_rho_rel_bounds`
   (`η = 1/1001`, so `√((1+η)/(1-η)) ≤ 1001/1000`, matching `blichfeldt_16_eff_le` & `ce28_eff_le`!).
4. `step0_primal_x_bound` (`|x_t| < 2^21`, `primalPhi ≤ 2^65 ≪ 2^255`) and
   `step0_primalSvpRaw_block` / `step0_dualSvpRaw_block` wrapping `fpPrimalSvpRaw_spec` / `fpDualSvpRaw_spec`.

Zero `sorry`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxRecDepth 8192
set_option maxHeartbeats 1600000
set_option linter.constructorNameAsVariable false

namespace Submission.Tower

open scoped BigOperators
open HermiteSVP.AnthropicLattice HermiteSVP.AnthropicLattice.FPBridge
open HermiteSVP.Gen HermiteSVP.FP
open Submission.Step0 Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Verified `alpha = 136/100` Tables & Memoized `fpEllipTotal`
-- =====================================================================

/-- Certified `u_1` upper bounds (scaled by `10^12`) for `S8` inner `UVec-DBKZ(16, T = 2)` at `α = 136/100`. -/
def uvec16LogTable_136 : List Nat :=
  [ 613681674832, 652043023067, 690424658901, 728852837324
  , 767365411218, 806010462474, 844844256355, 883928937152
  , 923330232388, 963115327013, 1003350995955, 1044102034110
  ]

def uvec16LogBound_136 (n : Nat) : Nat :=
  (uvec16LogTable_136[n - 17]?).getD 0

def checkUVec16_136 (lo len : Nat) : Bool :=
  (List.range len).all fun i =>
    let n := lo + i
    evalPrunedDBKZ 16 2 LOG_A_136_UB LOG_H16_UB n == some (uvec16LogBound_136 n) &&
    evalPrunedDBKZDual 16 2 LOG_A_136_UB LOG_H16_UB n == some (uvec16LogBound_136 n)

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem cert_uvec16_136_all : checkUVec16_136 17 12 = true := by decide

theorem cert_uvec16_136_exact {n : Nat} (h1 : 17 ≤ n) (h2 : n ≤ 28) :
    evalPrunedDBKZ 16 2 LOG_A_136_UB LOG_H16_UB n = some (uvec16LogBound_136 n) ∧
    evalPrunedDBKZDual 16 2 LOG_A_136_UB LOG_H16_UB n = some (uvec16LogBound_136 n) := by
  have h := List.all_eq_true.mp cert_uvec16_136_all (n - 17) (List.mem_range.mpr (by omega))
  rw [show 17 + (n - 17) = n by omega] at h
  have h2' := Bool.and_eq_true_iff.mp h
  exact ⟨beq_iff_eq.mp h2'.1, beq_iff_eq.mp h2'.2⟩

/-- Core-10 enumeration profiles at `α = 136/100` (milli-units). -/
def aBound16_136List : List Nat :=
  [ 1001, 1168, 1362, 1588, 1852, 2160, 2518, 2937
  , 3425, 3994, 4658, 5432, 6334, 7387, 8615, 10046
  ]

def aBound28_136List : List Nat :=
  [ 1001, 1168, 1362, 1588, 1852, 2160, 2518, 2937, 3425, 3994
  , 2561, 2746, 2935, 3129, 3327, 3530, 3811, 4115, 4443, 4798
  , 5181, 5596, 6045, 6532, 7061, 7636, 8262, 8945
  ]

def aBound16_136 (j : Nat) : Nat := (aBound16_136List[j]?).getD 10046
def aBound28_136 (j : Nat) : Nat := (aBound28_136List[j]?).getD 8945

theorem aBound16_136_lt_10100 : ∀ j, aBound16_136 j < 10100 := by
  intro j; unfold aBound16_136
  by_cases hj : j < 16
  · have h := List.all_eq_true.mp (by decide : aBound16_136List.all (fun x => decide (x < 10100)) = true)
    have hlen : aBound16_136List.length = 16 := rfl
    rw [List.getElem?_eq_getElem (hlen ▸ hj)]
    exact of_decide_eq_true (h _ (List.getElem_mem _))
  · rw [List.getElem?_eq_none (by show 16 ≤ j; omega)]; decide

theorem aBound28_136_lt_9100 : ∀ j, aBound28_136 j < 9100 := by
  intro j; unfold aBound28_136
  by_cases hj : j < 28
  · have h := List.all_eq_true.mp (by decide : aBound28_136List.all (fun x => decide (x < 9100)) = true)
    have hlen : aBound28_136List.length = 28 := rfl
    rw [List.getElem?_eq_getElem (hlen ▸ hj)]
    exact of_decide_eq_true (h _ (List.getElem_mem _))
  · rw [List.getElem?_eq_none (by show 28 ≤ j; omega)]; decide

/-- Linear-time memoized version of `fpEllipCoeff` for fast kernel `decide`. -/
private def fpEllipList (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp : Nat) : Nat → List Nat
  | 0 => [fresh + tailUp + 5 * tryLeaf, natCdiv (2 * aBound 0 * tryLeaf) 1000]
  | j + 1 =>
    let prev := fpEllipList aBound fresh tryLeaf tryInt tryFail tailUp j
    let getPrev (t : Nat) : Nat :=
      if t < j + 2 then (prev[t]?).getD 0 + if t = 0 then tryInt else 0 else 0
    (List.range (j + 3)).map fun m =>
      let base :=
        if m = 0 then fresh + tailUp + 5 * tryFail
        else if m = 1 then natCdiv (2 * aBound (j + 1) * tryFail) 1000
        else 0
      let term0 := if m < j + 2 then getPrev m else 0
      let term1 :=
        if 1 ≤ m ∧ m - 1 < j + 2 then
          natCdiv (2 * aBound (j + 1) * wallisNum (m - 1) * getPrev (m - 1)) (1000 * wallisDen (m - 1))
        else 0
      base + term0 + term1

private theorem fpEllipList_spec (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp : Nat) :
    ∀ j, (fpEllipList aBound fresh tryLeaf tryInt tryFail tailUp j).length = j + 2 ∧
      ∀ m < j + 2, (fpEllipList aBound fresh tryLeaf tryInt tryFail tailUp j)[m]? =
        some (fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j m)
  | 0 => ⟨rfl, fun m hm => by
      match m with
      | 0 => rfl
      | 1 => rfl
      | m + 2 => omega⟩
  | j + 1 => by
    obtain ⟨hlen, hget⟩ := fpEllipList_spec aBound fresh tryLeaf tryInt tryFail tailUp j
    refine ⟨by unfold fpEllipList; rw [List.length_map, List.length_range], fun m hm => ?_⟩
    unfold fpEllipList
    rw [List.getElem?_eq_getElem (by rw [List.length_map, List.length_range]; exact hm),
        List.getElem_map, List.getElem_range]
    have hp : ∀ t, (if t < j + 2 then
          ((fpEllipList aBound fresh tryLeaf tryInt tryFail tailUp j)[t]?).getD 0 + (if t = 0 then tryInt else 0)
        else 0) =
        if t < j + 2 then fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j t + (if t = 0 then tryInt else 0) else 0 := by
      intro t; by_cases ht : t < j + 2
      · rw [ite_eq_left ht, ite_eq_left ht, hget t ht]; rfl
      · rw [ite_eq_right ht, ite_eq_right ht]
    congr 1
    dsimp only [fpEllipCoeff]
    rw [hp m, hp (m - 1)]
    congr 1
    · congr 1; by_cases hm' : m < j + 2
      · rw [ite_eq_left hm']
      · rw [ite_eq_right hm', ite_eq_right hm']
    · by_cases h1 : 1 ≤ m ∧ m - 1 < j + 2
      · rw [ite_eq_left h1, ite_eq_left h1, ite_eq_left h1.2]
      · rw [ite_eq_right h1, ite_eq_right h1]

private theorem fpEllipTotal_eq_sum (aBound : Nat → Nat) (fresh tryLeaf tryInt tryFail tailUp j : Nat) :
    fpEllipTotal aBound fresh tryLeaf tryInt tryFail tailUp j =
      (fpEllipList aBound fresh tryLeaf tryInt tryFail tailUp j).sum := by
  obtain ⟨hlen, hget⟩ := fpEllipList_spec aBound fresh tryLeaf tryInt tryFail tailUp j
  unfold fpEllipTotal
  set L := fpEllipList aBound fresh tryLeaf tryInt tryFail tailUp j
  rw [← Fin.sum_univ_eq_sum_range,
      ← List.sum_ofFn (f := fun i : Fin (j + 2) => fpEllipCoeff aBound fresh tryLeaf tryInt tryFail tailUp j i.val)]
  refine congrArg List.sum ?_
  have h1 : (List.ofFn fun i : Fin (j + 2) => L[i.val]'(by omega)) = L := by
    apply List.ext_getElem (by rw [List.length_ofFn, hlen])
    intro i h1 h2; rw [List.getElem_ofFn]
  rw [← h1]
  apply List.ext_getElem (by simp only [List.length_ofFn])
  intro i h1 h2
  rw [List.getElem_ofFn, List.getElem_ofFn]
  have hi : i < j + 2 := by rw [List.length_ofFn] at h1; exact h1
  have hg := hget i hi
  rw [List.getElem?_eq_getElem (by omega)] at hg
  exact (Option.some.inj hg).symm

/-- Linear-time `cyEnBlock` upper bound evaluator. -/
private def cyEnBlockFast (aBound : Nat → Nat) (q : Nat) : Nat :=
  cyEnInit q + (fpEllipList aBound (cyEnFresh q) (cyEnTryLeaf q) cyEnTryInt cyEnTryFailCost cyEnTailUp (q - 1)).sum + cyEnEpi

private theorem cyEnBlock_eq_fast (aBound : Nat → Nat) (q : Nat) :
    cyEnBlock aBound q = cyEnBlockFast aBound q := by
  unfold cyEnBlock cyEnBlockFast; rw [fpEllipTotal_eq_sum]

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
theorem cyEnBlock_16_136_le : cyEnBlock aBound16_136 16 ≤ 3 * 10 ^ 16 := by
  rw [cyEnBlock_eq_fast]; decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 2400000 in
theorem cyEnBlock_28_136_le : cyEnBlock aBound28_136 28 ≤ 102 * 10 ^ 21 := by
  rw [cyEnBlock_eq_fast]; decide

set_option maxRecDepth 65536 in
set_option maxHeartbeats 1200000 in
/-- Monotonicity of `fpEllipTotal` in `q` for `q ≤ 16` via fast kernel check. -/
theorem cyEnBlock_le_16_136_all :
    ∀ q, 2 ≤ q → q ≤ 16 → cyEnBlock aBound16_136 q ≤ 3 * 10 ^ 16 := by
  have hcheck : (List.range 15).all (fun i => decide (cyEnBlockFast aBound16_136 (i + 2) ≤ 3 * 10 ^ 16)) = true := by decide
  intro q hq2 hq16
  rw [cyEnBlock_eq_fast]
  have h := List.all_eq_true.mp hcheck (q - 2) (List.mem_range.mpr (by omega))
  rw [show q - 2 + 2 = q by omega] at h
  exact of_decide_eq_true h

set_option maxRecDepth 65536 in
set_option maxHeartbeats 4000000 in
theorem cyEnBlock_le_28_136_all :
    ∀ q, 17 ≤ q → q ≤ 28 → cyEnBlock aBound28_136 q ≤ 102 * 10 ^ 21 := by
  have hcheck : (List.range 12).all (fun i => decide (cyEnBlockFast aBound28_136 (i + 17) ≤ 102 * 10 ^ 21)) = true := by decide
  intro q hq17 hq28
  rw [cyEnBlock_eq_fast]
  have h := List.all_eq_true.mp hcheck (q - 17) (List.mem_range.mpr (by omega))
  rw [show q - 17 + 17 = q by omega] at h
  exact of_decide_eq_true h

-- =====================================================================
-- Section 2: `FPEnumArithOk` for `q ≤ 16` (`aBound16_136 < 10100`)
-- =====================================================================

private theorem fsb_11_pow_5_2_15 : (11 : ℝ) * (5 / 2 : ℝ) ^ 15 < (2 : ℝ) ^ 24 := by
  have hnat : 11 * 5 ^ 15 < 2 ^ 39 := by decide
  have hR : (11 : ℝ) * (5 : ℝ) ^ 15 < (2 : ℝ) ^ 39 := by exact_mod_cast hnat
  rw [div_pow, mul_div_assoc', div_lt_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 15)]
  calc (11 : ℝ) * (5 : ℝ) ^ 15 < (2 : ℝ) ^ 39 := hR
    _ = (2 : ℝ) ^ 24 * (2 : ℝ) ^ 15 := by rw [← pow_add]

private theorem fsb_tail_geom_16 {a q r : Nat} {MU : Nat → Nat → Int} {x : Nat → Int} {B : ℝ}
    (hr : r < q) (hB : 0 ≤ B)
    (hMU_le : ∀ i < q, ∀ j < i,
      (|MU (a + i) (a + j)| : ℝ) ≤ (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - j - 1) * (2 : ℝ) ^ 384)
    (hx_bd : ∀ t, r < t → t < q → (|x t| : ℝ) ≤ B * (5 / 2 : ℝ) ^ (q - 1 - t)) :
    (|fpSj MU a r q x| : ℝ) ≤ (B * (5 / 2 : ℝ) ^ (q - 1 - r) - B) * (2 : ℝ) ^ 384 := by
  have hgeom : ∀ m : Nat, ∑ s ∈ Finset.range m, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s * (5 / 2 : ℝ) ^ (m - 1 - s) ≤
      (5 / 2 : ℝ) ^ m - 1 := by
    intro m
    have h1 : ∀ n : Nat, ∑ s ∈ Finset.range n, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1) =
        (503 / 997 : ℝ) * (1 - (1503 / 2500 : ℝ) ^ n) := by
      intro n; induction n with
      | zero => simp only [Finset.range_zero, Finset.sum_empty, pow_zero, sub_self, mul_zero]
      | succ n ih =>
        rw [Finset.sum_range_succ, ih]
        have hterm : (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ n / (5 / 2 : ℝ) ^ (n + 1) =
            (503 / 2500 : ℝ) * (1503 / 2500 : ℝ) ^ n := by
          have : (1503 / 1000 : ℝ) ^ n / (5 / 2 : ℝ) ^ n = (1503 / 2500 : ℝ) ^ n := by
            rw [← div_pow]; congr 1; norm_num
          rw [pow_succ, ← div_div, show (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ n / (5 / 2 : ℝ) ^ n =
            (503 / 1000 : ℝ) * ((1503 / 1000 : ℝ) ^ n / (5 / 2 : ℝ) ^ n) by ring, this]; ring
        rw [hterm, pow_succ]; ring
    have hnn : (0 : ℝ) ≤ (1503 / 2500 : ℝ) ^ m := by positivity
    have h2 : ∑ s ∈ Finset.range m, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1) ≤ 1 - (1 : ℝ) / (5 / 2 : ℝ) ^ m := by
      by_cases hm0 : m = 0
      · subst hm0; simp only [Finset.range_zero, Finset.sum_empty, pow_zero, div_one, sub_self, le_rfl]
      · have : (503 / 997 : ℝ) * (1 - (1503 / 2500 : ℝ) ^ m) ≤ 1 - (1 / (5 / 2 : ℝ)) ^ m := by
          have hp : (1 / (5 / 2 : ℝ)) ^ m ≤ (1503 / 2500 : ℝ) ^ m := pow_le_pow_left₀ (by norm_num) (by norm_num) m
          have h503 : (503 / 997 : ℝ) ≤ 1 := by norm_num
          have hsub : 0 ≤ 1 - (1503 / 2500 : ℝ) ^ m := by
            have : (1503 / 2500 : ℝ) ^ m ≤ 1 := pow_le_one₀ (by norm_num) (by norm_num); linarith only [this]
          have h1' : (503 / 997 : ℝ) * (1 - (1503 / 2500 : ℝ) ^ m) ≤ 1 - (1503 / 2500 : ℝ) ^ m :=
            mul_le_of_le_one_left hsub h503
          linarith only [h1', hp]
        rw [h1 m]; simpa only [one_div_pow] using this
    have hpow_pos : (0 : ℝ) < (5 / 2 : ℝ) ^ m := by positivity
    have hmul := mul_le_mul_of_nonneg_right h2 hpow_pos.le
    have hlhs : (∑ s ∈ Finset.range m, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s / (5 / 2 : ℝ) ^ (s + 1)) * (5 / 2 : ℝ) ^ m =
        ∑ s ∈ Finset.range m, (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s * (5 / 2 : ℝ) ^ (m - 1 - s) := by
      rw [Finset.sum_mul]; refine Finset.sum_congr rfl fun s hs => ?_
      have hsm : s < m := Finset.mem_range.mp hs
      have hsplit : (5 / 2 : ℝ) ^ m = (5 / 2 : ℝ) ^ (s + 1) * (5 / 2 : ℝ) ^ (m - 1 - s) := by
        rw [← pow_add]; congr 1; omega
      rw [hsplit]; field_simp [(by positivity : (5 / 2 : ℝ) ^ (s + 1) ≠ 0)]
    have hrhs : (1 - (1 : ℝ) / (5 / 2 : ℝ) ^ m) * (5 / 2 : ℝ) ^ m = (5 / 2 : ℝ) ^ m - 1 := by
      field_simp [hpow_pos.ne']
    linarith only [hmul, hlhs, hrhs]
  unfold fpSj
  have hcast : |(∑ t ∈ Finset.Ico (r + 1) q, x t * MU (a + t) (a + r) : Int)| ≤
      ∑ t ∈ Finset.Ico (r + 1) q, |x t| * |MU (a + t) (a + r)| := by
    refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t _ => by rw [abs_mul])
  have hR : (|(∑ t ∈ Finset.Ico (r + 1) q, x t * MU (a + t) (a + r) : Int)| : ℝ) ≤
      ∑ t ∈ Finset.Ico (r + 1) q, (|x t| : ℝ) * (|MU (a + t) (a + r)| : ℝ) := by
    have := (Int.cast_le (R := ℝ)).mpr hcast
    simpa only [Int.cast_sum, Int.cast_mul, Int.cast_abs] using this
  have hsum : ∑ t ∈ Finset.Ico (r + 1) q, (|x t| : ℝ) * (|MU (a + t) (a + r)| : ℝ) ≤
      (B * (2 : ℝ) ^ 384) * ∑ s ∈ Finset.range (q - 1 - r),
        (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s * (5 / 2 : ℝ) ^ (q - 1 - r - 1 - s) := by
    calc _ ≤ ∑ t ∈ Finset.Ico (r + 1) q,
            (B * (5 / 2 : ℝ) ^ (q - 1 - t)) * ((503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (t - r - 1) * (2 : ℝ) ^ 384) :=
          Finset.sum_le_sum fun t ht => by
            have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
            exact mul_le_mul (hx_bd t (by omega) h2) (hMU_le t h2 r (by omega)) (by positivity) (by positivity)
      _ = (B * (2 : ℝ) ^ 384) * ∑ s ∈ Finset.range (q - 1 - r),
            (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ s * (5 / 2 : ℝ) ^ (q - 1 - r - 1 - s) := by
          rw [Finset.mul_sum]
          refine Finset.sum_bij (fun t _ => t - r - 1)
            (fun t ht => by have := Finset.mem_Ico.mp ht; exact Finset.mem_range.mpr (by omega))
            (fun t1 h1 t2 h2 he => by have := Finset.mem_Ico.mp h1; have := Finset.mem_Ico.mp h2; omega)
            (fun s hs => by have := Finset.mem_range.mp hs; exact ⟨r + 1 + s, Finset.mem_Ico.mpr ⟨by omega, by omega⟩, by omega⟩)
            (fun t ht => by
              have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
              rw [show q - 1 - r - 1 - (t - r - 1) = q - 1 - t by omega]; ring)
  calc _ ≤ (B * (2 : ℝ) ^ 384) * ((5 / 2 : ℝ) ^ (q - 1 - r) - 1) :=
        hR.trans (hsum.trans (mul_le_mul_of_nonneg_left (hgeom (q - 1 - r)) (by positivity)))
    _ = (B * (5 / 2 : ℝ) ^ (q - 1 - r) - B) * (2 : ℝ) ^ 384 := by ring

theorem fsb_u_abs_le_11 {D_r rem sj xr : Int}
    (hDr : (2 : ℝ) ^ 300 ≤ (D_r : ℝ)) (hrem_lt : (rem : ℝ) ≤ 103 * (D_r : ℝ))
    (hterm : fpTerm 384 D_r sj xr ≤ rem) :
    |(sj : ℝ) / (2 : ℝ) ^ 384 + (xr : ℝ)| ≤ 11 := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hDr_pos : (0 : ℝ) < (D_r : ℝ) := lt_of_lt_of_le (by positivity) hDr
  set u : Int := sj + xr * (2 : Int) ^ 384
  set u2 : Int := (u * u) / (2 : Int) ^ 384
  have h1 : (u2 : ℝ) * (D_r : ℝ) / (2 : ℝ) ^ 384 ≤ (rem : ℝ) + 1 := by
    have hdiv := Int.mul_ediv_add_emod (u2 * D_r) ((2 : Int) ^ 384)
    have hr := Int.emod_lt_of_pos (u2 * D_r) hP2_pos
    have ht : (fpTerm 384 D_r sj xr : ℝ) ≤ (rem : ℝ) := by exact_mod_cast hterm
    have hcast : (u2 : ℝ) * (D_r : ℝ) = (fpTerm 384 D_r sj xr : ℝ) * (2 : ℝ) ^ 384 +
        (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) := by
      unfold fpTerm
      have h' : u2 * D_r = (u2 * D_r) / (2 : Int) ^ 384 * (2 : Int) ^ 384 + (u2 * D_r) % (2 : Int) ^ 384 := by
        rw [mul_comm _ ((2 : Int) ^ 384)]; exact hdiv.symm
      have hR := congrArg (fun z : Int => (z : ℝ)) h'
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using hR
    have hrR : (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
      have : (((u2 * D_r) % (2 : Int) ^ 384 : Int) : ℝ) < (((2 : Int) ^ 384 : Int) : ℝ) := by exact_mod_cast hr
      simpa only [Int.cast_pow, Int.cast_ofNat] using this
    rw [div_le_iff₀ hP_pos]; linarith only [hcast, hrR, mul_le_mul_of_nonneg_right ht hP_pos.le]
  have h2 : ((u : ℝ) / (2 : ℝ) ^ 384) ^ 2 ≤ 121 := by
    have hdiv := Int.mul_ediv_add_emod (u * u) ((2 : Int) ^ 384)
    have hr := Int.emod_lt_of_pos (u * u) hP2_pos
    have hcast : (u : ℝ) * (u : ℝ) = (u2 : ℝ) * (2 : ℝ) ^ 384 +
        (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) := by
      have h' : u * u = u2 * (2 : Int) ^ 384 + (u * u) % (2 : Int) ^ 384 := by
        dsimp only [u2]; rw [mul_comm _ ((2 : Int) ^ 384)]; exact hdiv.symm
      have hR := congrArg (fun z : Int => (z : ℝ)) h'
      simpa only [Int.cast_mul, Int.cast_add, Int.cast_pow, Int.cast_ofNat] using hR
    have hrR : (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) < (2 : ℝ) ^ 384 := by
      have : (((u * u) % (2 : Int) ^ 384 : Int) : ℝ) < (((2 : Int) ^ 384 : Int) : ℝ) := by exact_mod_cast hr
      simpa only [Int.cast_pow, Int.cast_ofNat] using this
    have hu2_le : (u2 : ℝ) / (2 : ℝ) ^ 384 ≤ 104 := by
      have hmul : (u2 : ℝ) / (2 : ℝ) ^ 384 * (D_r : ℝ) ≤ 104 * (D_r : ℝ) := by
        have h1' : (u2 : ℝ) / (2 : ℝ) ^ 384 * (D_r : ℝ) = (u2 : ℝ) * (D_r : ℝ) / (2 : ℝ) ^ 384 := by ring
        have h1d : (1 : ℝ) ≤ (D_r : ℝ) := (one_le_pow₀ (by norm_num : (1 : ℝ) ≤ 2)).trans hDr
        linarith only [h1, h1', hrem_lt, h1d]
      exact le_of_mul_le_mul_right hmul hDr_pos
    have hP_ge1 : (1 : ℝ) ≤ (2 : ℝ) ^ 384 := one_le_pow₀ (by norm_num)
    have hsq_eq : ((u : ℝ) / (2 : ℝ) ^ 384) ^ 2 = ((u : ℝ) * (u : ℝ)) / ((2 : ℝ) ^ 384 * (2 : ℝ) ^ 384) := by
      rw [div_pow, sq, sq]
    rw [hsq_eq, div_le_iff₀ (mul_pos hP_pos hP_pos)]
    have h121 : (u2 : ℝ) * (2 : ℝ) ^ 384 + (2 : ℝ) ^ 384 ≤ 121 * ((2 : ℝ) ^ 384 * (2 : ℝ) ^ 384) := by
      have hu2' : (u2 : ℝ) ≤ 104 * (2 : ℝ) ^ 384 := (div_le_iff₀ hP_pos).mp hu2_le
      have hP_le : (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ 384 * (2 : ℝ) ^ 384 := le_mul_of_one_le_left hP_pos.le hP_ge1
      have hmul : (u2 : ℝ) * (2 : ℝ) ^ 384 ≤ 104 * ((2 : ℝ) ^ 384 * (2 : ℝ) ^ 384) := by
        have := mul_le_mul_of_nonneg_right hu2' hP_pos.le; linarith only [this]
      calc (u2 : ℝ) * (2 : ℝ) ^ 384 + (2 : ℝ) ^ 384
          ≤ 104 * ((2 : ℝ) ^ 384 * (2 : ℝ) ^ 384) + (2 : ℝ) ^ 384 * (2 : ℝ) ^ 384 := add_le_add hmul hP_le
        _ = 105 * ((2 : ℝ) ^ 384 * (2 : ℝ) ^ 384) := by ring
        _ ≤ 121 * ((2 : ℝ) ^ 384 * (2 : ℝ) ^ 384) := mul_le_mul_of_nonneg_right (by norm_num) (mul_nonneg hP_pos.le hP_pos.le)
    linarith only [hcast, hrR, h121]
  have heq : (sj : ℝ) / (2 : ℝ) ^ 384 + (xr : ℝ) = (u : ℝ) / (2 : ℝ) ^ 384 := by
    dsimp only [u]; push_cast; field_simp [hP_pos.ne']
  rw [heq]
  have hsq : |(u : ℝ) / (2 : ℝ) ^ 384| ^ 2 ≤ (11 : ℝ) ^ 2 := by rw [sq_abs]; linarith only [h2]
  nlinarith only [hsq, abs_nonneg ((u : ℝ) / (2 : ℝ) ^ 384)]

/-- Specialized `FPEnumArithOk` for `q ≤ 16` allowing `aBound r < 10100` (`aBound16_136 15 = 10046`). -/
theorem step0_fpEnumArithOk_q16 {MU : Nat → Nat → Int} {D : Nat → Int}
    {a q : Nat} {aBound : Nat → Nat}
    (hq1 : 1 ≤ q) (hq16 : q ≤ 16)
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hD_lb : ∀ r < q, (2 : ℝ) ^ 300 ≤ (D (a + r) : ℝ))
    (hD_ub : ∀ r < q, D (a + r) < (2 : Int) ^ 510)
    (hMU_le : ∀ i < q, ∀ j < i,
      (|MU (a + i) (a + j)| : ℝ) ≤ (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ (i - j - 1) * (2 : ℝ) ^ 384)
    (haBound_lt : ∀ r < q, aBound r < 10100)
    (hRtop_le : ∀ r < q,
      Real.sqrt (fpRTop 384 D a q / (D (a + r) : ℝ)) ≤ (aBound r : ℝ) / 1000) :
    FPEnumArithOk MU D a q aBound := by
  have hP_pos : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
  have hP2_pos : (0 : Int) < (2 : Int) ^ 384 := pow_pos (by decide) 384
  have hrem0_le_Rtop : (fpRem0 (D a) : ℝ) ≤ fpRTop 384 D a q := by
    unfold fpRTop fpPadRem
    have hnn : 0 ≤ ∑ j ∈ Finset.range q, fpDelta 384 (D (a + j)) :=
      Finset.sum_nonneg fun j hj => by
        unfold fpDelta; have hp : (0 : ℝ) < (D (a + j) : ℝ) := by exact_mod_cast hD_pos j (Finset.mem_range.mp hj)
        exact add_nonneg (div_nonneg hp.le hP_pos.le) zero_le_one
    linarith only [hnn]
  have hrem0_div : ∀ r < q, (fpRem0 (D a) : ℝ) ≤ 103 * (D (a + r) : ℝ) := fun r hr => by
    have hDr : (0 : ℝ) < (D (a + r) : ℝ) := by exact_mod_cast hD_pos r hr
    have ha : (aBound r : ℝ) / 1000 ≤ 101 / 10 := by
      have : (aBound r : ℝ) ≤ 10100 := by exact_mod_cast (haBound_lt r hr).le
      linarith only [this]
    have hsq := pow_le_pow_left₀ (Real.sqrt_nonneg _) ((hRtop_le r hr).trans ha) 2
    have hRtop_nn : 0 ≤ fpRTop 384 D a q := by
      have hDa : (0 : Int) ≤ D a := by have h0 := hD_pos 0 (by omega); rw [Nat.add_zero] at h0; exact h0.le
      have hrm : (0 : ℝ) ≤ (fpRem0 (D a) : ℝ) := by
        unfold fpRem0
        have : 0 ≤ (1001 * D a) / 1000 + 1 := by
          have := Int.ediv_nonneg (show 0 ≤ 1001 * D a by omega) (by decide : (0 : Int) ≤ 1000); omega
        exact_mod_cast this
      exact hrm.trans hrem0_le_Rtop
    rw [Real.sq_sqrt (div_nonneg hRtop_nn hDr.le)] at hsq
    have h103 : (101 / 10 : ℝ) ^ 2 ≤ 103 := by norm_num
    exact (div_le_iff₀ hDr).mp ((div_le_div_of_nonneg_right hrem0_le_Rtop hDr.le).trans (hsq.trans h103))
  have hrem0_lt : fpRem0 (D a) < (2 : Int) ^ 895 := by
    have hDa_p : (0 : Int) < D a := by simpa only [Nat.add_zero] using hD_pos 0 (by omega)
    have hDa_ub : (D a : ℝ) < (2 : ℝ) ^ 510 := by
      have h0 : D a < (2 : Int) ^ 510 := by simpa only [Nat.add_zero] using hD_ub 0 (by omega)
      have h0R : (D a : ℝ) < (((2 : Int) ^ 510 : Int) : ℝ) := Int.cast_lt.mpr h0
      rwa [Int.cast_pow, Int.cast_ofNat] at h0R
    have h1 := hrem0_div 0 (by omega); rw [Nat.add_zero] at h1
    have hR : (fpRem0 (D a) : ℝ) < (((2 : Int) ^ 895 : Int) : ℝ) := by
      rw [Int.cast_pow, Int.cast_ofNat]
      have h103 : (103 : ℝ) < (2 : ℝ) ^ 7 := by norm_num
      have hpow : (2 : ℝ) ^ 517 ≤ (2 : ℝ) ^ 895 := pow_le_pow_right₀ (by norm_num) (by decide)
      calc (fpRem0 (D a) : ℝ) ≤ 103 * (D a : ℝ) := h1
        _ < (2 : ℝ) ^ 7 * (2 : ℝ) ^ 510 := mul_lt_mul'' h103 hDa_ub (by norm_num) (by exact_mod_cast hDa_p.le)
        _ = (2 : ℝ) ^ 517 := by rw [← pow_add]
        _ ≤ (2 : ℝ) ^ 895 := hpow
    exact Int.cast_lt.mp hR
  have hq128_lt : ∀ r < q, ∀ rem : Int, 0 < rem → rem ≤ fpRem0 (D a) →
      fpQ128 rem (D (a + r)) < 2 ^ 256 ∧ fpRad64 rem (D (a + r)) < (2 : Int) ^ 125 := fun r hr rem hrem_p hrem_le => by
    have hDr_p : (0 : Int) < D (a + r) := hD_pos r hr
    have hrem_103 : rem ≤ 103 * D (a + r) := by
      have h1 : (rem : ℝ) ≤ (fpRem0 (D a) : ℝ) := by exact_mod_cast hrem_le
      have h2 := h1.trans (hrem0_div r hr); exact_mod_cast h2
    have hdiv : (rem * (2 : Int) ^ 128) / D (a + r) ≤ 103 * (2 : Int) ^ 128 :=
      Int.ediv_le_of_le_mul hDr_p (by nlinarith only [hrem_103, (pow_pos (by decide : (0 : Int) < 2) 128)])
    have hq_nat : fpQ128 rem (D (a + r)) ≤ 103 * 2 ^ 128 + 1 := by
      unfold fpQ128
      have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / D (a + r) :=
        Int.ediv_nonneg (mul_nonneg hrem_p.le (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) hDr_p.le
      have htn : ((rem * (2 : Int) ^ 128) / D (a + r)).toNat ≤ 103 * 2 ^ 128 := by
        exact_mod_cast (show (((rem * (2 : Int) ^ 128) / D (a + r)).toNat : Int) ≤ 103 * (2 : Int) ^ 128 by
          rw [Int.toNat_of_nonneg hnn]; exact hdiv)
      exact Nat.add_le_add_right htn 1
    refine ⟨lt_of_le_of_lt hq_nat (by norm_num), ?_⟩
    unfold fpRad64
    have hsq : Nat.sqrt (fpQ128 rem (D (a + r))) < 2 ^ 68 := by
      rw [Nat.sqrt_lt']; exact lt_of_le_of_lt hq_nat (by norm_num)
    exact lt_trans (by omega : (Nat.sqrt (fpQ128 rem (D (a + r))) : Int) + 1 < (2 : Int) ^ 68 + 1) (by norm_num)
  refine ⟨hD_pos, hrem0_lt,
    lt_of_lt_of_le (by have h0 := hD_pos 0 (by omega); rw [Nat.add_zero] at h0; exact_mod_cast (lt_trans h0 (fpRem0_gt h0))) hrem0_le_Rtop,
    hRtop_le, hq128_lt, ?_⟩
  intro r hr x rem hrem_p hrem_eq
  have htail_le : fpTailRho 384 MU D a (r + 1) q x ≤ fpRem0 (D a) := by linarith only [hrem_eq, hrem_p]
  have hx_bd : ∀ t, r < t → t < q → (|x t| : ℝ) ≤ 11 * (5 / 2 : ℝ) ^ (q - 1 - t) := by
    have hmain : ∀ d, d < q - 1 - r →
        ∀ t, t = q - 1 - d → (|x t| : ℝ) ≤ 11 * (5 / 2 : ℝ) ^ d := by
      intro d; induction d using Nat.strong_induction_on with
      | ind d ih =>
        intro hd t ht
        have ht_r : r < t := by omega
        have ht_q : t < q := by omega
        have hterm_t : fpTerm 384 (D (a + t)) (fpSj MU a t q x) (x t) ≤ fpRem0 (D a) := by
          have h1 : fpTerm 384 (D (a + t)) (fpSj MU a t q x) (x t) ≤ fpTailRho 384 MU D a (r + 1) q x :=
            Finset.single_le_sum (fun j hj => fpTerm_nonneg (hD_pos j (Finset.mem_Ico.mp hj).2)) (Finset.mem_Ico.mpr ⟨by omega, ht_q⟩)
          exact h1.trans htail_le
        have hu_t := fsb_u_abs_le_11 (hD_lb t ht_q) (hrem0_div t ht_q) hterm_t
        have hsj_t := fsb_tail_geom_16 (a := a) (q := q) (r := t) (B := 11) ht_q (by norm_num) hMU_le
          (fun u hu1 hu2 => by
            have := ih (q - 1 - u) (by omega) (by omega) u (by omega)
            rwa [show q - 1 - u = q - 1 - u from rfl])
        have htri : (|x t| : ℝ) ≤ |(fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384 + (x t : ℝ)| +
            |(fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384| := by
          have h := abs_sub ((fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384 + (x t : ℝ)) ((fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384)
          rwa [add_sub_cancel_left] at h
        have hsj_div : |(fpSj MU a t q x : ℝ) / (2 : ℝ) ^ 384| ≤ 11 * (5 / 2 : ℝ) ^ (q - 1 - t) - 11 := by
          rw [abs_div, abs_of_pos hP_pos, div_le_iff₀ hP_pos]
          exact hsj_t
        rw [show q - 1 - t = d by omega] at hsj_div
        linarith only [htri, hu_t, hsj_div]
    intro t ht1 ht2
    exact hmain (q - 1 - t) (by omega) t (by omega)
  have hx_24 : ∀ t, r < t → t < q → (|x t| : ℝ) < (2 : ℝ) ^ 24 := fun t ht1 ht2 => by
    have h1 := hx_bd t ht1 ht2
    have h2 : (5 / 2 : ℝ) ^ (q - 1 - t) ≤ (5 / 2 : ℝ) ^ 15 := pow_le_pow_right₀ (by norm_num) (by omega)
    exact (h1.trans (mul_le_mul_of_nonneg_left h2 (by norm_num))).trans_lt fsb_11_pow_5_2_15
  have hMU_27 : ∀ t, r < t → t < q → (|MU (a + t) (a + r)| : ℝ) < (2 : ℝ) ^ 394 := fun t ht1 ht2 => by
    have h1 := hMU_le t ht2 r ht1
    have hp : (1503 / 1000 : ℝ) ^ (t - r - 1) ≤ (1503 / 1000 : ℝ) ^ 15 := pow_le_pow_right₀ (by norm_num) (by omega)
    have hnum : (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ 15 < (2 : ℝ) ^ 10 := by norm_num
    calc (|MU (a + t) (a + r)| : ℝ) ≤ (503 / 1000 : ℝ) * (1503 / 1000 : ℝ) ^ 15 * (2 : ℝ) ^ 384 :=
          h1.trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp (by norm_num)) hP_pos.le)
      _ < (2 : ℝ) ^ 10 * (2 : ℝ) ^ 384 := mul_lt_mul_of_pos_right hnum hP_pos
      _ = (2 : ℝ) ^ 394 := by rw [← pow_add]
  have hsj_bd : (|fpSj MU a r q x| : ℝ) < (2 : ℝ) ^ 424 := by
    have h1 := fsb_tail_geom_16 hr (by norm_num) hMU_le hx_bd
    have h2 : (5 / 2 : ℝ) ^ (q - 1 - r) ≤ (5 / 2 : ℝ) ^ 15 := pow_le_pow_right₀ (by norm_num) (by omega)
    have h3 : (11 : ℝ) * (5 / 2 : ℝ) ^ (q - 1 - r) - 11 < (2 : ℝ) ^ 40 :=
      (by linarith only [mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ 11), fsb_11_pow_5_2_15] :
        (11 : ℝ) * (5 / 2 : ℝ) ^ (q - 1 - r) - 11 < (2 : ℝ) ^ 24).trans (pow_lt_pow_right₀ (by norm_num) (by decide))
    exact (h1.trans_lt (mul_lt_mul_of_pos_right h3 hP_pos)).trans_eq (by rw [← pow_add])
  have hterm_nn : 0 ≤ fpTailRho 384 MU D a (r + 1) q x := fpTailRho_nonneg (fun j _ hj => hD_pos j hj) x
  have hrem_le : rem ≤ fpRem0 (D a) := by linarith only [hrem_eq, hterm_nn]
  have hrad_lt := (hq128_lt r hr rem hrem_p hrem_le).2
  have hsj64_105 : |fpSj64 384 (fpSj MU a r q x)| < (2 : Int) ^ 105 := by
    unfold fpSj64; rw [show 384 - 64 = 320 by decide]
    have hP320 : (0 : Int) < (2 : Int) ^ 320 := pow_pos (by decide) 320
    have h1 : ((|fpSj MU a r q x| : Int) : ℝ) < (((2 : Int) ^ 424 : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]; exact hsj_bd
    have h2 : |fpSj MU a r q x| < (2 : Int) ^ 424 := Int.cast_lt.mp h1
    have h3 := abs_lt.mp h2
    rw [abs_lt]; constructor
    · have : -(2 : Int) ^ 104 * (2 : Int) ^ 320 ≤ fpSj MU a r q x := by
        rw [neg_mul, ← pow_add]; exact h3.1.le
      have hdiv := Int.ediv_le_ediv hP320 this
      rw [Int.mul_ediv_cancel _ hP320.ne'] at hdiv
      exact lt_of_lt_of_le (by norm_num : -(2 : Int) ^ 105 < -(2 : Int) ^ 104) hdiv
    · have : fpSj MU a r q x < (2 : Int) ^ 104 * (2 : Int) ^ 320 := by
        rw [← pow_add]; exact h3.2
      have hdiv := Int.ediv_lt_iff_lt_mul hP320 |>.mpr this
      exact lt_trans hdiv (by norm_num : (2 : Int) ^ 104 < (2 : Int) ^ 105)
  have hsj64_lt : |fpSj64 384 (fpSj MU a r q x)| < (2 : Int) ^ 125 :=
    lt_trans hsj64_105 (by norm_num)
  have hx62 : ∀ t, r < t → t < q → -(2 ^ 62 : Int) ≤ x t ∧ x t < (2 : Int) ^ 62 := fun t ht1 ht2 => by
    have h1 := (hx_24 t ht1 ht2).trans (pow_lt_pow_right₀ (by norm_num : (1 : ℝ) < 2) (by decide : 24 < 62))
    have h1' : ((|x t| : Int) : ℝ) < (((2 : Int) ^ 62 : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]; exact h1
    have h2 : |x t| < (2 : Int) ^ 62 := Int.cast_lt.mp h1'
    exact ⟨(abs_lt.mp h2).1.le, (abs_lt.mp h2).2⟩
  have hsum_895 : ∀ m, r + 1 ≤ m → m ≤ q → |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| < (2 : Int) ^ 895 := by
    intro m _ hmq
    have h1 : (|∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| : ℝ) ≤
        ∑ u ∈ Finset.Ico (r + 1) m, (|x u| : ℝ) * (|MU (a + u) (a + r)| : ℝ) := by
      have hi : |∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| ≤
          ∑ u ∈ Finset.Ico (r + 1) m, |x u| * |MU (a + u) (a + r)| :=
        (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun u _ => by rw [abs_mul])
      have hr' := (Int.cast_le (R := ℝ)).mpr hi
      simpa only [Int.cast_sum, Int.cast_mul, Int.cast_abs] using hr'
    have h2 : ∑ u ∈ Finset.Ico (r + 1) m, (|x u| : ℝ) * (|MU (a + u) (a + r)| : ℝ) ≤
        16 * ((2 : ℝ) ^ 24 * (2 : ℝ) ^ 394) := by
      calc _ ≤ ∑ _u ∈ Finset.Ico (r + 1) m, (2 : ℝ) ^ 24 * (2 : ℝ) ^ 394 :=
            Finset.sum_le_sum fun u hu =>
              mul_le_mul (hx_24 u (Finset.mem_Ico.mp hu).1 (lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 hmq)).le
                (hMU_27 u (Finset.mem_Ico.mp hu).1 (lt_of_lt_of_le (Finset.mem_Ico.mp hu).2 hmq)).le
                (by positivity) (by positivity)
        _ = ((m - (r + 1) : Nat) : ℝ) * ((2 : ℝ) ^ 24 * (2 : ℝ) ^ 394) := by
            rw [Finset.sum_const, Nat.card_Ico, nsmul_eq_mul]
        _ ≤ 16 * ((2 : ℝ) ^ 24 * (2 : ℝ) ^ 394) := mul_le_mul_of_nonneg_right (by exact_mod_cast (by omega : m - (r + 1) ≤ 16)) (by positivity)
    have hltR : ((|∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| : Int) : ℝ) < (((2 : Int) ^ 895 : Int) : ℝ) := by
      rw [Int.cast_pow, Int.cast_ofNat]
      calc ((|∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| : Int) : ℝ)
          ≤ 16 * ((2 : ℝ) ^ 24 * (2 : ℝ) ^ 394) := by
            have h1' : ((|∑ u ∈ Finset.Ico (r + 1) m, x u * MU (a + u) (a + r)| : Int) : ℝ) ≤
                ∑ u ∈ Finset.Ico (r + 1) m, (|x u| : ℝ) * (|MU (a + u) (a + r)| : ℝ) := by
              rw [Int.cast_abs, Int.cast_sum]; simp_rw [Int.cast_mul]; exact h1
            exact h1'.trans h2
        _ = (2 : ℝ) ^ 4 * ((2 : ℝ) ^ 24 * (2 : ℝ) ^ 394) := by norm_num
        _ = (2 : ℝ) ^ 422 := by rw [← pow_add, ← pow_add]
        _ < (2 : ℝ) ^ 895 := pow_lt_pow_right₀ (by norm_num) (by decide)
    exact Int.cast_lt.mp hltR
  have hrad_69 : fpRad64 rem (D (a + r)) < (2 : Int) ^ 69 := by
    have hDr_p : (0 : Int) < D (a + r) := hD_pos r hr
    have hrem_103 : rem ≤ 103 * D (a + r) := by
      have h1 : (rem : ℝ) ≤ (fpRem0 (D a) : ℝ) := by exact_mod_cast hrem_le
      exact_mod_cast h1.trans (hrem0_div r hr)
    have hdiv : (rem * (2 : Int) ^ 128) / D (a + r) ≤ 103 * (2 : Int) ^ 128 :=
      Int.ediv_le_of_le_mul hDr_p (by nlinarith only [hrem_103, (pow_pos (by decide : (0 : Int) < 2) 128)])
    have hq_nat : fpQ128 rem (D (a + r)) < 2 ^ 136 := by
      unfold fpQ128
      have hnn : 0 ≤ (rem * (2 : Int) ^ 128) / D (a + r) :=
        Int.ediv_nonneg (mul_nonneg hrem_p.le (pow_nonneg (by decide : (0 : Int) ≤ 2) 128)) hDr_p.le
      have htn : ((rem * (2 : Int) ^ 128) / D (a + r)).toNat ≤ 103 * 2 ^ 128 := by
        exact_mod_cast (show (((rem * (2 : Int) ^ 128) / D (a + r)).toNat : Int) ≤ 103 * (2 : Int) ^ 128 by
          rw [Int.toNat_of_nonneg hnn]; exact hdiv)
      exact lt_of_le_of_lt (Nat.add_le_add_right htn 1) (by norm_num)
    have hsq : Nat.sqrt (fpQ128 rem (D (a + r))) < 2 ^ 68 := by rw [Nat.sqrt_lt']; exact lt_of_lt_of_le hq_nat (by norm_num)
    unfold fpRad64; exact_mod_cast (show Nat.sqrt (fpQ128 rem (D (a + r))) + 1 < 2 ^ 69 by have := hsq; omega)
  have hlo_hi : -(2 ^ 62 : Int) ≤ fpLo 384 (D (a + r)) rem (fpSj MU a r q x) ∧
      fpHi 384 (D (a + r)) rem (fpSj MU a r q x) + 1 < (2 : Int) ^ 62 := by
    have hP64 : (0 : Int) < (2 : Int) ^ 64 := pow_pos (by decide) 64
    have hrad_nn : 0 ≤ fpRad64 rem (D (a + r)) := by unfold fpRad64; omega
    have hlo_num : -(2 : Int) ^ 62 * (2 : Int) ^ 64 ≤ -fpSj64 384 (fpSj MU a r q x) - fpRad64 rem (D (a + r)) - 1 := by
      have h1 := abs_lt.mp hsj64_105
      have h2 : (2 : Int) ^ 105 + (2 : Int) ^ 69 + 1 ≤ (2 : Int) ^ 62 * (2 : Int) ^ 64 := by decide
      omega
    have hhi_num : -fpSj64 384 (fpSj MU a r q x) + fpRad64 rem (D (a + r)) < ((2 : Int) ^ 62 - 1) * (2 : Int) ^ 64 := by
      have h1 := abs_lt.mp hsj64_105
      have h2 : (2 : Int) ^ 105 + (2 : Int) ^ 69 < ((2 : Int) ^ 62 - 1) * (2 : Int) ^ 64 := by decide
      omega
    constructor
    · unfold fpLo; have h := Int.ediv_le_ediv hP64 hlo_num; rwa [Int.mul_ediv_cancel _ hP64.ne'] at h
    · unfold fpHi; have h := (Int.ediv_lt_iff_lt_mul hP64).mpr hhi_num; omega
  refine ⟨hx62, hsum_895, hsj64_lt, hlo_hi, fun xr hlo hhi => ?_⟩
  have hxr_lt : |xr| < (2 : Int) ^ 62 := by
    have h1 : -(2 : Int) ^ 62 ≤ xr := le_trans hlo_hi.1 hlo
    have h2 : xr < (2 : Int) ^ 62 := by have := hlo_hi.2; omega
    -- Wait: strict `-2^62 < xr`: bound fpLo strictly tighter!
    have hP64 : (0 : Int) < (2 : Int) ^ 64 := pow_pos (by decide) 64
    have hs := abs_lt.mp hsj64_105
    have hlo_s : -((2 : Int) ^ 62 - 1) * (2 : Int) ^ 64 ≤ -fpSj64 384 (fpSj MU a r q x) - fpRad64 rem (D (a + r)) - 1 := by
      have h3 : (2 : Int) ^ 105 + (2 : Int) ^ 69 + 1 ≤ ((2 : Int) ^ 62 - 1) * (2 : Int) ^ 64 := by decide
      omega
    have hlo_gt : -((2 : Int) ^ 62 - 1) ≤ fpLo 384 (D (a + r)) rem (fpSj MU a r q x) := by
      unfold fpLo; have h := Int.ediv_le_ediv hP64 hlo_s; rwa [Int.mul_ediv_cancel _ hP64.ne'] at h
    exact abs_lt.mpr ⟨by omega, h2⟩
  have hu_lt : |fpSj MU a r q x + xr * (2 : Int) ^ 384| < (2 : Int) ^ 447 := by
    have h1 : (|fpSj MU a r q x| : ℝ) < (2 : ℝ) ^ 424 := hsj_bd
    have h1' : ((|fpSj MU a r q x| : Int) : ℝ) < (((2 : Int) ^ 424 : Int) : ℝ) := by
      rw [Int.cast_abs, Int.cast_pow, Int.cast_ofNat]; exact h1
    have h2 : |fpSj MU a r q x| < (2 : Int) ^ 424 := Int.cast_lt.mp h1'
    have h3 : |xr * (2 : Int) ^ 384| < (2 : Int) ^ 446 := by
      rw [abs_mul, abs_of_pos hP2_pos]
      calc |xr| * (2 : Int) ^ 384 < (2 : Int) ^ 62 * (2 : Int) ^ 384 := mul_lt_mul_of_pos_right hxr_lt hP2_pos
        _ = (2 : Int) ^ 446 := by rw [← pow_add]
    have h4 : (2 : Int) ^ 424 + (2 : Int) ^ 446 < (2 : Int) ^ 447 := by decide
    have htri := abs_add_le (fpSj MU a r q x) (xr * (2 : Int) ^ 384)
    omega
  have hDr_ub := hD_ub r hr
  have hDr_p := hD_pos r hr
  have h2_894 : (2 : Int) ^ 447 * (2 : Int) ^ 447 = (2 : Int) ^ 894 := by rw [← pow_add]
  have h2_894_lt : (2 : Int) ^ 894 < (2 : Int) ^ 895 := pow_lt_pow_right₀ (by decide) (by decide)
  have huu_le : (fpSj MU a r q x + xr * (2 : Int) ^ 384) * (fpSj MU a r q x + xr * (2 : Int) ^ 384) < (2 : Int) ^ 894 := by
    have hpos_a := abs_lt.mp hu_lt
    rw [← abs_mul_abs_self, ← h2_894]
    exact mul_lt_mul' (abs_lt.mpr hpos_a).le (abs_lt.mpr hpos_a) (abs_nonneg _) (pow_pos (by decide) 447)
  have hu2_lt : ((fpSj MU a r q x + xr * (2 : Int) ^ 384) * (fpSj MU a r q x + xr * (2 : Int) ^ 384)) / (2 : Int) ^ 384 < (2 : Int) ^ 510 := by
    rw [Int.ediv_lt_iff_lt_mul hP2_pos]; rw [← pow_add]; exact huu_le
  have hu2_nn : 0 ≤ ((fpSj MU a r q x + xr * (2 : Int) ^ 384) * (fpSj MU a r q x + xr * (2 : Int) ^ 384)) / (2 : Int) ^ 384 :=
    Int.ediv_nonneg (mul_self_nonneg _) hP2_pos.le
  have hu2D_lt : (((fpSj MU a r q x + xr * (2 : Int) ^ 384) * (fpSj MU a r q x + xr * (2 : Int) ^ 384)) / (2 : Int) ^ 384) * D (a + r) < (2 : Int) ^ 1020 := by
    calc _ < (2 : Int) ^ 510 * (2 : Int) ^ 510 := mul_lt_mul' hu2_lt.le hDr_ub hDr_p.le (pow_pos (by decide) 510)
      _ = (2 : Int) ^ 1020 := by rw [← pow_add]
  have hterm_lt : fpTerm 384 (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ 636 := by
    unfold fpTerm; rw [Int.ediv_lt_iff_lt_mul hP2_pos]; rw [← pow_add]; exact hu2D_lt
  have hterm_nn : 0 ≤ fpTerm 384 (D (a + r)) (fpSj MU a r q x) xr :=
    Int.ediv_nonneg (mul_nonneg hu2_nn hDr_p.le) hP2_pos.le
  have h447_lt : (2 : Int) ^ 447 < (2 : Int) ^ 895 := pow_lt_pow_right₀ (by decide) (by decide)
  have hu_895 : |fpSj MU a r q x + xr * (2 : Int) ^ 384| < (2 : Int) ^ 895 := lt_trans hu_lt h447_lt
  have hu2_895 : ((fpSj MU a r q x + xr * (2 : Int) ^ 384) * (fpSj MU a r q x + xr * (2 : Int) ^ 384)) / (2 : Int) ^ 384 < (2 : Int) ^ 895 :=
    lt_trans hu2_lt (pow_lt_pow_right₀ (by decide) (by decide))
  have hterm_895 : fpTerm 384 (D (a + r)) (fpSj MU a r q x) xr < (2 : Int) ^ 895 :=
    lt_trans hterm_lt (pow_lt_pow_right₀ (by decide) (by decide))
  exact ⟨hu_895, hu2_895, hterm_895⟩

-- =====================================================================
-- Section 3: Exact Relative-Error Bounds (`η = 1/1001`, ANY `G_hi ≤ 2^50`)
-- =====================================================================

/-- Exact `fpProjQForm` relative-error bound for primal Step-0 blocks (`G_hi ≤ 2^50`, `gsSqQ ≥ 2^{-50}`):
uses `gsSqQ(a+r) ≤ 1.36^{r_max - r} * gsSqQ(a+r_max)` so `M_sq` cancels completely (**> 80 bits headroom**)! -/
theorem step0_primal_rho_rel_bounds {k a q : Nat} {B : Fin k → Fin k → Int}
    {MU : Nat → Nat → Int} {D : Nat → Int} {G_hi : ℚ} {x : Nat → Int}
    (hq1 : 1 ≤ q) (hq28 : q ≤ 28) (haq : a + q ≤ k) (hk65 : k ≤ 65)
    (hchol : FPCholeskyInvGen B MU D (a + q) 384 0 (136 / 100) (step0G a G_hi))
    (hG_le : G_hi ≤ (2 : ℚ) ^ 50)
    (hgs_lb : ∀ r (hr : r < q), (1 : ℚ) / (2 : ℚ) ^ 50 ≤ gsSqQ B (a + r) (by omega))
    (hgs_rat : ∀ l r (hl : l ≤ r) (hr : r < q),
      gsSqQ B (a + l) (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + r) (by omega))
    (hD_pos : ∀ r < q, 0 < D (a + r))
    (hnz : ∃ t < q, x t ≠ 0)
    (hx_sum : ∑ t ∈ Finset.range q, |(x t : ℚ)| ≤ (2 : ℚ) ^ 22)
    (hu_le : ∀ r < q, |(x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ 384| ≤ 11) :
    ((1000 / 1001 : ℝ) * (fpProjQForm B a q haq x : ℝ) ≤ (fpRho 384 MU D a q x : ℝ) / (2 : ℝ) ^ 384) ∧
    ((fpRho 384 MU D a q x : ℝ) / (2 : ℝ) ^ 384 ≤ (1002 / 1001 : ℝ) * (fpProjQForm B a q haq x : ℝ)) := by
  have hP_pos : (0 : ℚ) < (2 : ℚ) ^ 384 := by positivity
  set G := step0G a G_hi
  have hGk : G k ≤ (2 : ℚ) ^ 50 := by
    dsimp only [G, step0G]; split_ifs
    · exact one_le_pow₀ (by norm_num)
    · exact hG_le
  set eps8 : ℚ := G k * (8 : ℚ) ^ k / (2 : ℚ) ^ 384
  have heps_le : eps8 ≤ (1 : ℚ) / (2 : ℚ) ^ 139 := by
    dsimp only [eps8]; rw [div_le_div_iff₀ hP_pos (by positivity)]
    have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 195 := by
      have h1 : (8 : ℚ) ^ k ≤ (8 : ℚ) ^ 65 := pow_le_pow_right₀ (by norm_num) hk65
      have h2 : (8 : ℚ) ^ 65 = (2 : ℚ) ^ 195 := by rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul]
      exact h2 ▸ h1
    calc G k * (8 : ℚ) ^ k * (2 : ℚ) ^ 139
        ≤ (2 : ℚ) ^ 50 * (2 : ℚ) ^ 195 * (2 : ℚ) ^ 139 :=
          mul_le_mul_of_nonneg_right (mul_le_mul hGk h8 (by positivity) (by positivity)) (by positivity)
      _ = 1 * (2 : ℚ) ^ 384 := by rw [one_mul, ← pow_add, ← pow_add]
  have heps_nn : 0 ≤ eps8 := div_nonneg (mul_nonneg (by linarith only [hchol.hG_ge1 k]) (by positivity)) hP_pos.le
  -- Find largest nonzero index `rmax < q`
  let S := (Finset.range q).filter (fun t => x t ≠ 0)
  have hSne : S.Nonempty := by
    obtain ⟨t, htq, htx⟩ := hnz; exact ⟨t, Finset.mem_filter.mpr ⟨Finset.mem_range.mpr htq, htx⟩⟩
  set rmax := S.max' hSne
  have hrm_mem : rmax ∈ S := Finset.max'_mem S hSne
  have hrm_q : rmax < q := Finset.mem_range.mp (Finset.mem_filter.mp hrm_mem).1
  have hrm_nz : x rmax ≠ 0 := (Finset.mem_filter.mp hrm_mem).2
  have hx_gt_zero : ∀ t, rmax < t → t < q → x t = 0 := fun t ht1 ht2 => by
    by_contra hne
    have hle := Finset.le_max' S t (Finset.mem_filter.mpr ⟨Finset.mem_range.mpr ht2, hne⟩)
    omega
  -- Lower bound `fpProjQForm ≥ gsSqQ B (a + rmax)`
  have hQ_ge_rm : gsSqQ B (a + rmax) (by omega) ≤ fpProjQForm B a q haq x := by
    unfold fpProjQForm
    have hsingle := Finset.single_le_sum (f := fun r =>
      if hr : r < q then
        gsSqQ B (a + r) (by omega) * ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
          if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
      else 0)
      (fun r _ => by split_ifs with hr; exact mul_nonneg (bStar_props B hchol.hdet (a + r) (by omega)).2.1.le (sq_nonneg _); exact le_rfl)
      (Finset.mem_range.mpr hrm_q)
    rw [dite_eq_left hrm_q] at hsingle
    have hsum0 : ∑ t ∈ Finset.Ico (rmax + 1) q,
        (if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + rmax) (by omega) (by omega) else 0) = 0 :=
      Finset.sum_eq_zero fun t ht => by
        have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
        rw [dite_eq_left h2, hx_gt_zero t (by omega) h2, Int.cast_zero, zero_mul]
    rw [hsum0, add_zero] at hsingle
    have hsq1 : (1 : ℚ) ≤ (x rmax : ℚ) ^ 2 := by
      have : (1 : Int) ≤ x rmax ^ 2 := by have := Int.one_le_abs hrm_nz; nlinarith only [this, sq_abs (x rmax)]
      exact_mod_cast this
    exact (le_mul_of_one_le_right (bStar_props B hchol.hdet (a + rmax) (by omega)).2.1.le hsq1).trans hsingle
  have hQ_pos : 0 < fpProjQForm B a q haq x :=
    lt_of_lt_of_le (bStar_props B hchol.hdet (a + rmax) (by omega)).2.1 hQ_ge_rm
  -- Bound each term `r ≤ rmax` against `gsSqQ (a + rmax)` (`r > rmax` is identically 0!)
  set du : ℚ := 4 * (2 : ℚ) ^ 22 * eps8
  have hdu_nn : 0 ≤ du := by positivity
  have hdu_le : du ≤ (1 : ℚ) / (2 : ℚ) ^ 115 := by
    dsimp only [du]
    calc 4 * (2 : ℚ) ^ 22 * eps8 ≤ (2 : ℚ) ^ 24 * (1 / (2 : ℚ) ^ 139) :=
          mul_le_mul (by norm_num) heps_le heps_nn (by positivity)
      _ = 1 / (2 : ℚ) ^ 115 := by norm_num
  have hterm_err : ∀ r ∈ Finset.range q,
      |(fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ 384 -
        if hr : r < q then
          gsSqQ B (a + r) (by omega) * ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
            if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
        else 0| ≤
      (1 : ℚ) / (2 : ℚ) ^ 97 * gsSqQ B (a + rmax) (by omega) := by
    intro r hr_mem
    have hr : r < q := Finset.mem_range.mp hr_mem
    rw [dite_eq_left hr]
    by_cases hgt : rmax < r
    · have hxr : x r = 0 := hx_gt_zero r hgt hr
      have hsj : fpSj MU a r q x = 0 := Finset.sum_eq_zero fun t ht => by
        have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht; rw [hx_gt_zero t (by omega) h2, zero_mul]
      have hmu0 : ∑ t ∈ Finset.Ico (r + 1) q,
          (if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) = 0 :=
        Finset.sum_eq_zero fun t ht => by
          have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht; rw [dite_eq_left h2, hx_gt_zero t (by omega) h2, Int.cast_zero, zero_mul]
      have ht0 : fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) = 0 := by unfold fpTerm; rw [hsj, hxr]; norm_num
      rw [ht0, hxr, hmu0]; simp only [Int.cast_zero, zero_div, add_zero, zero_pow (by decide : 2 ≠ 0), mul_zero, sub_self, abs_zero]
      exact mul_nonneg (by positivity) (bStar_props B hchol.hdet (a + rmax) (by omega)).2.1.le
    · have hr_le : r ≤ rmax := Nat.le_of_not_lt hgt
      have hgs_rat_r : gsSqQ B (a + r) (by omega) ≤ (2 : ℚ) ^ 13 * gsSqQ B (a + rmax) (by omega) :=
        hgs_rat r rmax hr_le hrm_q
      set u_fp : ℚ := (x r : ℚ) + (fpSj MU a r q x : ℚ) / (2 : ℚ) ^ 384
      set u_ex : ℚ := (x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
        if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0
      have hdu_bd : |u_fp - u_ex| ≤ du := by
        have hdiff : u_fp - u_ex = ∑ t ∈ Finset.Ico (r + 1) q,
            (x t : ℚ) * ((MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ 384 -
              if ht : t < q then gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) := by
          dsimp only [u_fp, u_ex, fpSj]
          rw [Int.cast_sum, Finset.sum_div, add_sub_add_left_eq_sub, ← Finset.sum_sub_distrib]
          refine Finset.sum_congr rfl fun t ht => by
            have htq : t < q := (Finset.mem_Ico.mp ht).2
            simp only [htq, ↓reduceDIte, Int.cast_mul]; ring
        rw [hdiff]
        have h1 : |∑ t ∈ Finset.Ico (r + 1) q,
            (x t : ℚ) * ((MU (a + t) (a + r) : ℚ) / (2 : ℚ) ^ 384 -
              if ht : t < q then gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0)| ≤
            (∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)|) * (4 * eps8) := by
          rw [Finset.sum_mul]
          refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum fun t ht => ?_)
          have ⟨h1, h2⟩ := Finset.mem_Ico.mp ht
          rw [dite_eq_left h2, abs_mul]
          have hme := hchol.hMU_err (a + t) (a + r) (by omega) (by omega)
          have hmul : G (a + r) * (8 : ℚ) ^ (a + r) ≤ G k * (8 : ℚ) ^ k :=
            mul_le_mul (hchol.hG_mono (a + r) k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
              (by positivity) (by linarith only [hchol.hG_ge1 k])
          have h4 : 4 * (G (a + r) * (8 : ℚ) ^ (a + r) / (2 : ℚ) ^ 384) ≤ 4 * eps8 := by
            dsimp only [eps8]; linarith only [div_le_div_of_nonneg_right hmul hP_pos.le]
          exact mul_le_mul_of_nonneg_left (hme.trans h4) (abs_nonneg _)
        have hsub : ∑ t ∈ Finset.Ico (r + 1) q, |(x t : ℚ)| ≤ ∑ t ∈ Finset.range q, |(x t : ℚ)| :=
          Finset.sum_le_sum_of_subset_of_nonneg (fun t ht => Finset.mem_range.mpr (Finset.mem_Ico.mp ht).2)
            (fun _ _ _ => abs_nonneg _)
        exact h1.trans ((mul_le_mul_of_nonneg_right (hsub.trans hx_sum) (by positivity)).trans_eq (by dsimp only [du]; ring))
      have husq_bd : |u_fp ^ 2 - u_ex ^ 2| ≤ (23 : ℚ) * du := by
        rw [show u_fp ^ 2 - u_ex ^ 2 = (u_fp - u_ex) * (u_fp + u_ex) by ring, abs_mul]
        have hsum_le : |u_fp + u_ex| ≤ 23 := by
          have : u_fp + u_ex = 2 * u_fp - (u_fp - u_ex) := by ring
          rw [this]
          have h1 := abs_sub (2 * u_fp) (u_fp - u_ex)
          rw [abs_mul, abs_of_pos (by norm_num : (0 : ℚ) < 2)] at h1
          have hdu1 : du ≤ 1 := hdu_le.trans (by norm_num)
          linarith only [h1, hu_le r hr, hdu_bd, hdu1]
        exact (mul_le_mul hdu_bd hsum_le (abs_nonneg _) hdu_nn).trans_eq (by ring)
      have htb := fpTerm_div_bounds (P := 384) (sj := fpSj MU a r q x) (xr := x r) (hD_pos r hr)
      have hgs_p : 0 < gsSqQ B (a + r) (by omega) := (bStar_props B hchol.hdet (a + r) (by omega)).2.1
      have hD_err : |(D (a + r) : ℚ) / (2 : ℚ) ^ 384 - gsSqQ B (a + r) (by omega)| ≤ eps8 * gsSqQ B (a + r) (by omega) := by
        have h1 := hchol.hD_err (a + r) (by omega); simp only [gsSqS_zero] at h1
        have hmul : G (a + r) * (8 : ℚ) ^ (a + r) ≤ G k * (8 : ℚ) ^ k :=
          mul_le_mul (hchol.hG_mono (a + r) k (by omega)) (pow_le_pow_right₀ (by norm_num) (by omega))
            (by positivity) (by linarith only [hchol.hG_ge1 k])
        exact h1.trans (mul_le_mul_of_nonneg_right (div_le_div_of_nonneg_right hmul hP_pos.le) hgs_p.le)
      have hD_le2 : (D (a + r) : ℚ) / (2 : ℚ) ^ 384 ≤ 2 * gsSqQ B (a + r) (by omega) := by
        have := (abs_le.mp hD_err).2; have he1 : eps8 ≤ 1 := heps_le.trans (by norm_num); nlinarith only [this, he1, hgs_p]
      have h1_abs : |(fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ 384 -
          u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ 384)| ≤ (2 * gsSqQ B (a + r) (by omega) + 1) / (2 : ℚ) ^ 384 := by
        rw [abs_le]
        have hd := div_le_div_of_nonneg_right (by linarith only [hD_le2] : (D (a + r) : ℚ) / (2 : ℚ) ^ 384 + 1 ≤ 2 * gsSqQ B (a + r) (by omega) + 1) hP_pos.le
        exact ⟨by linarith only [htb.1, hd], by linarith only [htb.2, (div_nonneg (by linarith only [hgs_p] : 0 ≤ 2 * gsSqQ B (a + r) (by omega) + 1) hP_pos.le)]⟩
      have h2_abs : |u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ 384) - u_fp ^ 2 * gsSqQ B (a + r) (by omega)| ≤ 121 * eps8 * gsSqQ B (a + r) (by omega) := by
        rw [← mul_sub, abs_mul, abs_of_nonneg (sq_nonneg u_fp), mul_assoc]
        have huf2 : u_fp ^ 2 ≤ 121 := by rw [← sq_abs]; exact (pow_le_pow_left₀ (abs_nonneg _) (hu_le r hr) 2).trans_eq (by norm_num)
        exact mul_le_mul huf2 hD_err (abs_nonneg _) (by norm_num)
      have h3_abs : |u_fp ^ 2 * gsSqQ B (a + r) (by omega) - u_ex ^ 2 * gsSqQ B (a + r) (by omega)| ≤ 23 * du * gsSqQ B (a + r) (by omega) := by
        rw [← sub_mul, abs_mul, abs_of_pos hgs_p]
        exact mul_le_mul_of_nonneg_right husq_bd hgs_p.le
      have htri : |(fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ 384 - u_ex ^ 2 * gsSqQ B (a + r) (by omega)| ≤
          (2 * gsSqQ B (a + r) (by omega) + 1) / (2 : ℚ) ^ 384 + 121 * eps8 * gsSqQ B (a + r) (by omega) + 23 * du * gsSqQ B (a + r) (by omega) := by
        have ha := abs_add_le
          ((fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ 384 - u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ 384))
          (u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ 384) - u_ex ^ 2 * gsSqQ B (a + r) (by omega))
        have hb := abs_add_le
          (u_fp ^ 2 * ((D (a + r) : ℚ) / (2 : ℚ) ^ 384) - u_fp ^ 2 * gsSqQ B (a + r) (by omega))
          (u_fp ^ 2 * gsSqQ B (a + r) (by omega) - u_ex ^ 2 * gsSqQ B (a + r) (by omega))
        rw [sub_add_sub_cancel] at ha hb
        linarith only [ha, hb, h1_abs, h2_abs, h3_abs]
      have h1_gs : (1 : ℚ) ≤ (2 : ℚ) ^ 50 * gsSqQ B (a + r) (by omega) := by
        have := hgs_lb r hr; rw [div_le_iff₀ (by positivity : (0 : ℚ) < (2 : ℚ) ^ 50)] at this; linarith only [this]
      have hcoeff : 2 / (2 : ℚ) ^ 384 + (2 : ℚ) ^ 50 / (2 : ℚ) ^ 384 + 121 * eps8 + 23 * du ≤ (1 : ℚ) / (2 : ℚ) ^ 110 := by
        have hd1 : 2 / (2 : ℚ) ^ 384 + (2 : ℚ) ^ 50 / (2 : ℚ) ^ 384 ≤ 1 / (2 : ℚ) ^ 333 := by
          have hp1 : (2 : ℚ) ^ 384 = (2 : ℚ) ^ 51 * (2 : ℚ) ^ 333 := by rw [← pow_add]
          rw [← add_div, hp1, div_le_div_iff₀ (by positivity) (by positivity)]
          have : (2 : ℚ) + (2 : ℚ) ^ 50 ≤ (2 : ℚ) ^ 51 := by norm_num
          have h333 : (0 : ℚ) < (2 : ℚ) ^ 333 := by positivity
          have hmul := mul_le_mul_of_nonneg_right this h333.le
          rw [one_mul]; exact hmul
        have hd2 : 121 * eps8 ≤ 121 / (2 : ℚ) ^ 139 := by linarith only [heps_le]
        have hd3 : 23 * du ≤ 23 / (2 : ℚ) ^ 115 := by linarith only [hdu_le]
        have hsum : (1 : ℚ) / (2 : ℚ) ^ 333 + 121 / (2 : ℚ) ^ 139 + 23 / (2 : ℚ) ^ 115 ≤ 1 / (2 : ℚ) ^ 110 := by
          have h1 : (1 : ℚ) / (2 : ℚ) ^ 333 ≤ 1 / (2 : ℚ) ^ 139 :=
            one_div_le_one_div_of_le (by positivity) (pow_le_pow_right₀ (by norm_num) (by decide))
          have h122 : (122 : ℚ) / (2 : ℚ) ^ 139 ≤ 1 / (2 : ℚ) ^ 115 := by
            have hp : (2 : ℚ) ^ 139 = (2 : ℚ) ^ 24 * (2 : ℚ) ^ 115 := by rw [← pow_add]
            rw [hp, div_le_div_iff₀ (by positivity) (by positivity)]
            have hle : (122 : ℚ) ≤ (2 : ℚ) ^ 24 := by norm_num
            have hmul := mul_le_mul_of_nonneg_right hle (by positivity : (0 : ℚ) ≤ (2 : ℚ) ^ 115)
            linarith only [hmul]
          have h24 : (24 : ℚ) / (2 : ℚ) ^ 115 ≤ 1 / (2 : ℚ) ^ 110 := by norm_num
          linarith only [h1, h122, h24]
        linarith only [hd1, hd2, hd3, hsum]
      have h1_div : (2 * gsSqQ B (a + r) (by omega) + 1) / (2 : ℚ) ^ 384 ≤
          (2 / (2 : ℚ) ^ 384 + (2 : ℚ) ^ 50 / (2 : ℚ) ^ 384) * gsSqQ B (a + r) (by omega) := by
        rw [show (2 * gsSqQ B (a + r) (by omega) + 1) / (2 : ℚ) ^ 384 =
          2 / (2 : ℚ) ^ 384 * gsSqQ B (a + r) (by omega) + 1 / (2 : ℚ) ^ 384 by ring, add_mul]
        exact add_le_add le_rfl (by rw [show (2 : ℚ) ^ 50 / (2 : ℚ) ^ 384 * gsSqQ B (a + r) (by omega) = ((2 : ℚ) ^ 50 * gsSqQ B (a + r) (by omega)) / (2 : ℚ) ^ 384 by ring]; exact div_le_div_of_nonneg_right h1_gs hP_pos.le)
      calc |(fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ 384 -
              gsSqQ B (a + r) (by omega) * u_ex ^ 2|
          = |(fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ 384 -
              u_ex ^ 2 * gsSqQ B (a + r) (by omega)| := by ring_nf
        _ ≤ (2 / (2 : ℚ) ^ 384 + (2 : ℚ) ^ 50 / (2 : ℚ) ^ 384 + 121 * eps8 + 23 * du) * gsSqQ B (a + r) (by omega) := by
              linarith only [htri, h1_div]
        _ ≤ (1 / (2 : ℚ) ^ 110) * gsSqQ B (a + r) (by omega) := mul_le_mul_of_nonneg_right hcoeff hgs_p.le
        _ ≤ (1 / (2 : ℚ) ^ 110) * ((2 : ℚ) ^ 13 * gsSqQ B (a + rmax) (by omega)) :=
              mul_le_mul_of_nonneg_left hgs_rat_r (by positivity)
        _ = (1 / (2 : ℚ) ^ 97) * gsSqQ B (a + rmax) (by omega) := by
              have : (2 : ℚ) ^ 110 = (2 : ℚ) ^ 13 * (2 : ℚ) ^ 97 := by rw [← pow_add]
              rw [this]; field_simp
  have hrho_eq : (fpRho 384 MU D a q x : ℚ) / (2 : ℚ) ^ 384 - fpProjQForm B a q haq x =
      ∑ r ∈ Finset.range q,
        ((fpTerm 384 (D (a + r)) (fpSj MU a r q x) (x r) : ℚ) / (2 : ℚ) ^ 384 -
          if hr : r < q then
            gsSqQ B (a + r) (by omega) * ((x r : ℚ) + ∑ t ∈ Finset.Ico (r + 1) q,
              if ht : t < q then (x t : ℚ) * gsMuQ B (a + t) (a + r) (by omega) (by omega) else 0) ^ 2
          else 0) := by
    unfold fpRho fpTailRho fpProjQForm
    rw [Nat.Ico_zero_eq_range, Int.cast_sum, Finset.sum_div, ← Finset.sum_sub_distrib]
  have htot_Q : |(fpRho 384 MU D a q x : ℚ) / (2 : ℚ) ^ 384 - fpProjQForm B a q haq x| ≤
      (1 / 1001 : ℚ) * fpProjQForm B a q haq x := by
    rw [hrho_eq]
    calc _ ≤ ∑ _r ∈ Finset.range q, (1 / (2 : ℚ) ^ 97) * gsSqQ B (a + rmax) (by omega) :=
            (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hterm_err)
      _ = (q : ℚ) * (1 / (2 : ℚ) ^ 97) * gsSqQ B (a + rmax) (by omega) := by
            rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul]; ring
      _ ≤ (1 / 1001 : ℚ) * gsSqQ B (a + rmax) (by omega) := by
            refine mul_le_mul_of_nonneg_right ?_ (bStar_props B hchol.hdet (a + rmax) (by omega)).2.1.le
            have hq_le : (q : ℚ) ≤ 28 := by exact_mod_cast hq28
            have hn : (28 : ℚ) * (1 / (2 : ℚ) ^ 97) ≤ 1 / 1001 := by norm_num
            linarith only [hq_le, hn]
      _ ≤ (1 / 1001 : ℚ) * fpProjQForm B a q haq x := mul_le_mul_of_nonneg_left hQ_ge_rm (by norm_num)
  have htot_R := (Rat.cast_le (K := ℝ)).mpr htot_Q
  simp only [Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_intCast, Rat.cast_pow, Rat.cast_mul, Rat.cast_ofNat] at htot_R
  have hab := abs_le.mp htot_R
  exact ⟨by linarith only [hab.1], by linarith only [hab.2]⟩

end Submission.Tower
