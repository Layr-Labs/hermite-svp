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
of a chain of the given number of contractions by 77/96. -/
private def minimumSwapDeterminant : Nat → Nat
  | 0 => 1
  | s+1 => (96 * minimumSwapDeterminant s + 76) / 77

private theorem minimumSwapDeterminant_ge (s : Nat) : s+1 ≤ minimumSwapDeterminant s := by
  induction s with
  | zero => decide
  | succ s ih =>
    rw [minimumSwapDeterminant]
    omega

private theorem swapCeiling_exists (d : Nat) : ∃ s : Nat, d < minimumSwapDeterminant s :=
  ⟨d, by have h := minimumSwapDeterminant_ge d; omega⟩

private noncomputable def swapCeiling (d : Nat) : Nat := Nat.find (swapCeiling_exists d)

private noncomputable def pivotFuel (d : Nat) : Nat := swapCeiling d - 1

private theorem swapCeiling_spec (d : Nat) : d < minimumSwapDeterminant (swapCeiling d) :=
  Nat.find_spec (swapCeiling_exists d)

private theorem swapCeiling_le {d s : Nat} (threshold : d < minimumSwapDeterminant s) :
    swapCeiling d ≤ s := Nat.find_min' (swapCeiling_exists d) threshold

private theorem swapCeiling_pos {d : Nat} (positive : 0 < d) : 0 < swapCeiling d := by
  have condition := swapCeiling_spec d
  by_contra notPositive
  have zero : swapCeiling d = 0 := by omega
  rw [zero,minimumSwapDeterminant] at condition
  omega

private theorem pivotFuel_mono {d e : Nat} (order : d ≤ e) : pivotFuel d ≤ pivotFuel e := by
  unfold pivotFuel
  exact Nat.sub_le_sub_right (swapCeiling_le (order.trans_lt (swapCeiling_spec e))) 1

private theorem pivotFuel_decreases {before after : Nat} (beforePositive : 0 < before)
    (afterPositive : 0 < after) (ratio : 96 * after ≤ 77 * before) :
    pivotFuel after + 1 ≤ pivotFuel before := by
  have positive := swapCeiling_pos beforePositive
  obtain ⟨s, equal⟩ := Nat.exists_eq_succ_of_ne_zero (by omega : swapCeiling before ≠ 0)
  have beforeSpec := swapCeiling_spec before
  rw [equal, minimumSwapDeterminant] at beforeSpec
  have afterSpec : after < minimumSwapDeterminant s := by omega
  have ceiling := swapCeiling_le afterSpec
  have afterIsPositive := swapCeiling_pos afterPositive
  unfold pivotFuel
  omega

private theorem pivotFuel_initial {k d : Nat} (positive : 0 < k) (small : k ≤ 7)
    (size : d ≤ 2 ^ (35 * k)) : pivotFuel d ≤ 110 * k - 5 := by
  have threshold : 2 ^ (35 * k) < minimumSwapDeterminant (110 * k - 5 + 1) := by
    interval_cases k <;> decide
  have bound := swapCeiling_le (size.trans_lt threshold)
  unfold pivotFuel
  omega


open Hex Hex.Internal

def swapAllowanceAt (k denBits : Nat) : Nat :=
  (reductionSweepBudget k k + outerLovaszBudget k + swapContinuationBudget 8 k denBits +
    (advancePrefixCost k - advancePrefixCost (max (k - 1) 1))) - guaranteedRetreatCredit k

theorem swap_cost_with_prefix {n k : Nat} (denBits : Nat) (positive : 0 < k) (inside : k < n) (dim : n ≤ 8) :
    reductionSweepBudget k k + outerLovaszBudget k + swapContinuationBudget n k denBits + advancePrefixCost k ≤
      swapAllowanceAt k denBits + advancePrefixCost (max (k - 1) 1) + guaranteedRetreatCredit k := by
  have small : k ≤ 7 := by omega
  have prefixOrder : advancePrefixCost (max (k - 1) 1) ≤ advancePrefixCost k := by
    interval_cases k <;> decide
  have rows := Nat.mul_le_mul_left (swapLaterIterationBudget k denBits)
    (Nat.sub_le_sub_right dim (k + 1))
  unfold swapAllowanceAt swapContinuationBudget swapRowsBudget
  omega

private def thresholdBits (k swaps : Nat) : Nat :=
  min (gramDetBits k) ((minimumSwapDeterminant swaps - 1).log2 + 1)

/-- Width sufficient for the current pivot, using its contraction allowance. -/
noncomputable def chargedDivisorBits (k d : Nat) : Nat := thresholdBits k (swapCeiling d)

theorem chargedDivisorBits_rank (k d : Nat) : chargedDivisorBits k d ≤ gramDetBits k :=
  min_le_left _ _

theorem chargedDivisorBits_bound {k d : Nat} (rankBound : d ≤ 2 ^ gramDetBits k) :
    d ≤ 2 ^ chargedDivisorBits k d := by
  have ceiling := swapCeiling_spec d
  have before : d ≤ minimumSwapDeterminant (swapCeiling d) - 1 := by omega
  have bits : minimumSwapDeterminant (swapCeiling d) - 1 <
      2 ^ ((minimumSwapDeterminant (swapCeiling d) - 1).log2 + 1) := Nat.lt_log2_self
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
    (ratio : 96 * after ≤ 77 * before) :
    chargeSum k (pivotFuel after) + swapAllowanceAt k (chargedDivisorBits k before) ≤
      chargeSum k (pivotFuel before) := by
  have decreases := pivotFuel_decreases aPos bPos ratio
  have ceilPos := swapCeiling_pos aPos
  let prior := pivotFuel before - 1
  have fuel : pivotFuel before = prior+1 := by dsimp [prior]; omega
  have ceilEq : swapCeiling before = prior+2 := by dsimp [prior]; unfold pivotFuel at fuel ⊢; omega
  rw [fuel]
  unfold chargeSum
  rw [Finset.sum_range_succ]
  have earlier := chargeSum_mono k (i := pivotFuel after) (j := prior) (by omega)
  unfold chargeSum at earlier
  unfold chargedDivisorBits
  rw [ceilEq]
  exact Nat.add_le_add_right earlier _

private noncomputable def pivotCharge {n m : Nat} (state : LLLState n m) (i : Fin 7) : Nat :=
  if present : i.val + 1 < n then
    chargeSum (i.val + 1) (pivotFuel (state.d.get ⟨i.val + 1, Nat.lt_succ_of_lt present⟩))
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
    (ratio : 96 * b.d.get ⟨k, Nat.lt_succ_of_lt inside⟩ ≤ 77 * a.d.get ⟨k, Nat.lt_succ_of_lt inside⟩) :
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
    (independent : basis.independent) : pivotPotential (LLLState.ofBasis basis) ≤ 160463578 := by
  have stored (i : Fin 7) :
      pivotCharge (LLLState.ofBasis basis) i ≤ chargeSum (i.val + 1) (110 * (i.val + 1) - 5) := by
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
