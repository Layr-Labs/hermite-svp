import RiscvCandidate.LoopCycleBounds
import RiscvCandidate.InitialPotentialHadamard
import RiscvCandidate.SwapCycles

/-!
Each leading determinant has its own maximum number of future contractions.
Weighting those contraction bounds by index-specific cycle costs gives a
potential for the concrete LLL run.
-/
namespace HermiteSVP.RiscvCandidate

set_option maxRecDepth 10000

/-- The smallest positive integer that can be the starting determinant
of a chain of the given number of contractions by p_k/96 at index `k`. -/
private def minimumSwapDeterminant (k : Nat) : Nat → Nat
  | 0 => 1
  | s+1 => (96 * minimumSwapDeterminant k s + lovaszNumerator k - 1) / lovaszNumerator k

private theorem minimumSwapDeterminant_ge (k s : Nat) : s+1 ≤ minimumSwapDeterminant k s := by
  induction s with
  | zero => simp [minimumSwapDeterminant]
  | succ s ih =>
    rw [minimumSwapDeterminant]
    have high := lovaszNumerator_le k
    have low := lovaszNumerator_gt k
    apply (Nat.le_div_iff_mul_le (by omega)).mpr
    have grow : (s + 1 + 1) * lovaszNumerator k ≤ (minimumSwapDeterminant k s + 1) * lovaszNumerator k :=
      Nat.mul_le_mul_right _ (by omega)
    have step : (minimumSwapDeterminant k s + 1) * lovaszNumerator k ≤
        96 * minimumSwapDeterminant k s + lovaszNumerator k - 1 := by
      have : minimumSwapDeterminant k s * lovaszNumerator k ≤ minimumSwapDeterminant k s * 89 :=
        Nat.mul_le_mul_left _ high
      rw [Nat.add_mul, Nat.one_mul]
      omega
    exact grow.trans step

private theorem minimumSwapDeterminant_pos (k s : Nat) : 0 < minimumSwapDeterminant k s := by
  have h := minimumSwapDeterminant_ge k s
  omega

private theorem swapCeiling_exists (k d : Nat) : ∃ s : Nat, d < minimumSwapDeterminant k s :=
  ⟨d, by have h := minimumSwapDeterminant_ge k d; omega⟩

private noncomputable def swapCeiling (k d : Nat) : Nat := Nat.find (swapCeiling_exists k d)

private noncomputable def pivotFuel (k d : Nat) : Nat := swapCeiling k d - 1

private theorem swapCeiling_spec (k d : Nat) : d < minimumSwapDeterminant k (swapCeiling k d) :=
  Nat.find_spec (swapCeiling_exists k d)

private theorem swapCeiling_le {k d s : Nat} (threshold : d < minimumSwapDeterminant k s) :
    swapCeiling k d ≤ s := Nat.find_min' (swapCeiling_exists k d) threshold

private theorem swapCeiling_pos {k d : Nat} (positive : 0 < d) : 0 < swapCeiling k d := by
  have condition := swapCeiling_spec k d
  by_contra notPositive
  have zero : swapCeiling k d = 0 := by omega
  rw [zero,minimumSwapDeterminant] at condition
  omega

private theorem pivotFuel_mono {k d e : Nat} (order : d ≤ e) : pivotFuel k d ≤ pivotFuel k e := by
  unfold pivotFuel
  exact Nat.sub_le_sub_right (swapCeiling_le (order.trans_lt (swapCeiling_spec k e))) 1

private theorem pivotFuel_decreases {k before after : Nat} (beforePositive : 0 < before)
    (afterPositive : 0 < after) (ratio : 96 * after ≤ lovaszNumerator k * before) :
    pivotFuel k after + 1 ≤ pivotFuel k before := by
  have positive := swapCeiling_pos (k := k) beforePositive
  obtain ⟨s, equal⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : swapCeiling k before ≠ 0)
  have beforeSpec := swapCeiling_spec k before
  rw [equal, minimumSwapDeterminant] at beforeSpec
  have low := lovaszNumerator_gt k
  have scaled : (before + 1) * lovaszNumerator k ≤
      96 * minimumSwapDeterminant k s + lovaszNumerator k - 1 :=
    (Nat.le_div_iff_mul_le (by omega)).mp beforeSpec
  have strict : lovaszNumerator k * before < 96 * minimumSwapDeterminant k s := by
    rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm] at scaled
    omega
  have afterSpec : after < minimumSwapDeterminant k s := by omega
  have ceiling := swapCeiling_le afterSpec
  have afterIsPositive := swapCeiling_pos (k := k) afterPositive
  unfold pivotFuel
  omega

/-- Largest number of contractions at index `k` from a Hadamard-bounded determinant. -/
def swapCountBound (k : Nat) : Nat :=
  if k ≤ 1 then 292 else if k = 2 then 352 else if k = 3 then 344 else if k = 4 then 351
  else if k = 5 then 335 else if k = 6 then 343 else 260

private theorem pivotFuel_initial {k d : Nat} (positive : 0 < k) (small : k ≤ 7)
    (size : d ≤ 2 ^ (35 * k)) : pivotFuel k d ≤ swapCountBound k := by
  have threshold : 2 ^ (35 * k) < minimumSwapDeterminant k (swapCountBound k + 1) := by
    interval_cases k <;> decide
  have bound := swapCeiling_le (size.trans_lt threshold)
  unfold pivotFuel
  omega


open Hex Hex.Internal

def swapAllowanceAt (k denBits : Nat) : Nat :=
  (reductionSweepBudget k k + lovaszSwapBudget k denBits + swapContinuationBudget 8 k denBits +
    (advancePrefixCost k - advancePrefixCost (max (k - 1) 1))) - guaranteedRetreatCredit k

theorem swap_cost_with_prefix {n k : Nat} (denBits : Nat) (positive : 0 < k) (inside : k < n) (dim : n ≤ 8) :
    reductionSweepBudget k k + lovaszSwapBudget k denBits + swapContinuationBudget n k denBits + advancePrefixCost k ≤
      swapAllowanceAt k denBits + advancePrefixCost (max (k - 1) 1) + guaranteedRetreatCredit k := by
  have small : k ≤ 7 := by omega
  have prefixOrder : advancePrefixCost (max (k - 1) 1) ≤ advancePrefixCost k := by
    interval_cases k <;> decide
  have rows := Nat.mul_le_mul_left (swapLaterSplitBudget k denBits)
    (Nat.sub_le_sub_right dim (k + 1))
  have setupOrder : (if k + 1 < n then 13 else 0) ≤ (if k + 1 < 8 then 13 else 0) := by
    split_ifs <;> omega
  unfold swapAllowanceAt swapContinuationBudget swapRowsBudget
  omega

private def thresholdBits (k swaps : Nat) : Nat :=
  min (gramDetBits k) ((minimumSwapDeterminant k swaps - 1).log2 + 1)

/-- Width sufficient for the current pivot, using its contraction allowance. -/
noncomputable def chargedDivisorBits (k d : Nat) : Nat := thresholdBits k (swapCeiling k d)

theorem chargedDivisorBits_rank (k d : Nat) : chargedDivisorBits k d ≤ gramDetBits k :=
  min_le_left _ _

theorem chargedDivisorBits_bound {k d : Nat} (rankBound : d ≤ 2 ^ gramDetBits k) :
    d ≤ 2 ^ chargedDivisorBits k d := by
  have ceiling := swapCeiling_spec k d
  have before : d ≤ minimumSwapDeterminant k (swapCeiling k d) - 1 := by omega
  have bits : minimumSwapDeterminant k (swapCeiling k d) - 1 <
      2 ^ ((minimumSwapDeterminant k (swapCeiling k d) - 1).log2 + 1) := Nat.lt_log2_self
  unfold chargedDivisorBits thresholdBits
  rw [Nat.min_def]
  split
  · exact rankBound
  · exact before.trans bits.le

private def chargeSum (k count : Nat) : Nat :=
  ∑ i ∈ Finset.range count, swapAllowanceAt k (thresholdBits k (i+2))

private theorem chargeSum_mono (k : Nat) {i j : Nat} (order : i ≤ j) :
    chargeSum k i ≤ chargeSum k j :=
  Finset.sum_le_sum_of_subset_of_nonneg (Finset.range_mono order) (fun _ _ _ => Nat.zero_le _)

private theorem chargeSum_step (k : Nat) {before after : Nat}
    (aPos : 0 < before) (bPos : 0 < after)
    (ratio : 96 * after ≤ lovaszNumerator k * before) :
    chargeSum k (pivotFuel k after) + swapAllowanceAt k (chargedDivisorBits k before) ≤
      chargeSum k (pivotFuel k before) := by
  have decreases := pivotFuel_decreases aPos bPos ratio
  have ceilPos := swapCeiling_pos (k := k) aPos
  let prior := pivotFuel k before - 1
  have fuel : pivotFuel k before = prior+1 := by dsimp [prior]; omega
  have ceilEq : swapCeiling k before = prior+2 := by dsimp [prior]; unfold pivotFuel at fuel ⊢; omega
  rw [fuel]
  unfold chargeSum
  rw [Finset.sum_range_succ]
  have earlier := chargeSum_mono k (i := pivotFuel k after) (j := prior) (by omega)
  unfold chargeSum at earlier
  unfold chargedDivisorBits
  rw [ceilEq]
  exact Nat.add_le_add_right earlier _

private noncomputable def pivotCharge {n m : Nat} (state : LLLState n m) (i : Fin 7) : Nat :=
  if present : i.val + 1 < n then
    chargeSum (i.val + 1) (pivotFuel (i.val + 1) (state.d.get ⟨i.val + 1, Nat.lt_succ_of_lt present⟩))
  else 0

noncomputable def pivotPotential {n m : Nat} (state : LLLState n m) : Nat :=
  ∑ i : Fin 7, pivotCharge state i

theorem pivotPotential_eq_of_d_eq {n m : Nat} {a b : LLLState n m}
    (eq : a.d = b.d) : pivotPotential a = pivotPotential b := by
  unfold pivotPotential
  apply Finset.sum_congr rfl
  intro i _
  simp [pivotCharge, eq]

theorem pivotPotential_swap {n m : Nat} (a b : LLLState n m) (k : Nat)
    (positive : 0 < k) (inside : k < n) (dim : n ≤ 8)
    (mono : ∀ i, b.d.get i ≤ a.d.get i)
    (aPos : 0 < a.d.get ⟨k, Nat.lt_succ_of_lt inside⟩)
    (bPos : 0 < b.d.get ⟨k, Nat.lt_succ_of_lt inside⟩)
    (ratio : 96 * b.d.get ⟨k, Nat.lt_succ_of_lt inside⟩ ≤
      lovaszNumerator k * a.d.get ⟨k, Nat.lt_succ_of_lt inside⟩) :
    pivotPotential b +
      swapAllowanceAt k (chargedDivisorBits k (a.d.get ⟨k, Nat.lt_succ_of_lt inside⟩)) ≤
      pivotPotential a := by
  let pivot : Fin 7 := ⟨k - 1, by omega⟩
  have pivot_eq : pivot.val + 1 = k := by dsimp [pivot]; omega
  let cost := swapAllowanceAt k (chargedDivisorBits k (a.d.get ⟨k, Nat.lt_succ_of_lt inside⟩))
  have pointwise (i : Fin 7) :
      pivotCharge b i + (if i = pivot then cost else 0) ≤ pivotCharge a i := by
    by_cases equal : i = pivot
    · subst i
      simp only [pivotCharge, pivot_eq, dif_pos inside, ite_true]
      exact chargeSum_step k aPos bPos ratio
    · simp only [if_neg equal, Nat.add_zero, pivotCharge]
      split
      · rename_i present
        exact chargeSum_mono _ (pivotFuel_mono (mono _))
      · exact le_rfl
  have budget := Finset.sum_le_sum (fun i (_ : i ∈ (Finset.univ : Finset (Fin 7))) => pointwise i)
  rw [Finset.sum_add_distrib] at budget
  simpa [pivotPotential, cost] using budget

set_option maxHeartbeats 1200000 in
theorem pivotPotential_initial {n : Nat} (nle : n ≤ 8) (basis : Hex.Matrix Int n n)
    (fits : EntriesFit riscvEntryBits (HexMatrixTheory.matrixEquiv basis))
    (independent : basis.independent) : pivotPotential (LLLState.ofBasis basis) ≤ 19612388 := by
  have stored (i : Fin 7) :
      pivotCharge (LLLState.ofBasis basis) i ≤ chargeSum (i.val + 1) (swapCountBound (i.val + 1)) := by
    unfold pivotCharge
    split
    · rename_i present
      apply chargeSum_mono
      apply pivotFuel_initial (by omega) (by have := i.isLt; omega)
      rw [(HexLLLTheory.LLLState.ofBasis_valid basis).d_eq]
      exact native_gramDet_hadamard nle basis fits independent (i.val + 1) (by omega)
    · exact Nat.zero_le _
  unfold pivotPotential
  refine (Finset.sum_le_sum (fun i _ => stored i)).trans ?_
  decide

end HermiteSVP.RiscvCandidate
