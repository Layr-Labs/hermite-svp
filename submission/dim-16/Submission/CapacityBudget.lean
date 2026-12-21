import Submission.CellPhase64Executable
import Submission.CellSwap64Execution
import Submission.CellInitExecution64

/-! Sound static work bounds for the capacity-based LLL controller. Both the
fuel in ordinary instructions and the priced cycles are bounded. The per-call
limits come from Call.leafBudget_bound on the physical cell widths. -/
set_option autoImplicit false
set_option maxHeartbeats 2400000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CapacityBudget
open CellCallChain64 ControlLoop64

abbrev Price := List CellMachineCall64.Call → Nat
def cutoff : Nat := 16
def initCap := max (CellInitExecution64.stepLimit cutoff) (CellInitExecution64.cycleLimit cutoff)

theorem init_bounds (n : Nat) (small : n ≤ cutoff) :
    CellInitExecution64.stepLimit n ≤ initCap ∧ CellInitExecution64.cycleLimit n ≤ initCap := by
  refine ⟨le_trans ?_ (Nat.le_max_left _ _), le_trans ?_ (Nat.le_max_right _ _)⟩
  · unfold CellInitExecution64.stepLimit CellInitExecution64.gramStepLimit CellInitExecution64.gramColumnStepLimit
      CellInitExecution64.schurStepLimit CellInitExecution64.determinantStepLimit
    gcongr
  · unfold CellInitExecution64.cycleLimit CellInitExecution64.gramCycleLimit CellInitExecution64.gramColumnCycleLimit
      CellInitExecution64.schurCycleLimit CellInitExecution64.determinantCycleLimit
    gcongr

theorem weightedCost_mono (f g : Nat → Nat) (i c1 c2 : Nat)
    (hc : c1 ≤ c2) (hf : ∀ j, j < c1 → f (i + j) ≤ g (i + j)) :
    weightedCost f i c1 ≤ weightedCost g i c2 := by
  induction c1 generalizing i c2 with
  | zero =>
    simp only [weightedCost]
    induction c2 generalizing i with
    | zero => exact Nat.le_refl _
    | succ c2' ih2 =>
      rw [weightedCost]
      have h := ih2 (i + 1)
      omega
  | succ c1' ih =>
    cases c2 with
    | zero => omega
    | succ c2' =>
      rw [weightedCost, weightedCost]
      have h0 : f i ≤ g i := by simpa using hf 0 (by omega)
      have hrest := @ih (i + 1) c2' (by omega) (fun j hj => by
        have := hf (j + 1) (by omega)
        simpa only [Nat.add_assoc, Nat.add_comm 1 j] using this)
      omega

def phase (stagePrice effPrice : Price) :=
  2+cutoff*(stagePrice CellController64Calls.stage+7)+4+2+
  weightedCost (fun u => 7+CellSizeColumn64Execution.budget effPrice cutoff (15-u-1)) 0 15+
  2+cutoff*(stagePrice CellController64Calls.commit+7)+4+effPrice CellController64Calls.lovasz

def swap (effPrice : Price) :=
  effPrice CellController64Calls.swapPrepare+2+cutoff*(effPrice CellController64Calls.swapBasis+7)+4+
  2+14*(effPrice CellController64Calls.swapNu+7)+4+
  2+14*(effPrice CellController64Calls.swapTail+7)+4+effPrice CellController64Calls.swapFinish

def phaseCap := max (phase stepLimit effStepLimit) (phase cycleLimit effCycleLimit)
def swapCap := max (swap effStepLimit) (swap effCycleLimit)

theorem phase_bound (stagePrice effPrice : Price) (n k : Nat) (small : n ≤ cutoff) (inside : k < n) :
    CellPhase64Execution.budget stagePrice effPrice (CellSizeColumn64Execution.budget effPrice n) n k ≤
      phase stagePrice effPrice := by
  have hk : k ≤ 15 := by unfold cutoff at small; omega
  have hwc : weightedCost (fun u => 7+CellSizeColumn64Execution.budget effPrice n (k-u-1)) 0 k ≤
      weightedCost (fun u => 7+CellSizeColumn64Execution.budget effPrice cutoff (15-u-1)) 0 15 := by
    apply weightedCost_mono _ _ 0 k 15 hk
    intro j hj
    have hidx : k - (0 + j) - 1 ≤ 15 - (0 + j) - 1 := by omega
    unfold CellSizeColumn64Execution.budget CellSizeTaken64Execution.budget
    gcongr
  unfold CellPhase64Execution.budget phase
  gcongr

theorem phase_bounds (n k : Nat) (small : n ≤ cutoff) (inside : k < n) :
    CellPhase64Execution.budget stepLimit effStepLimit (CellSizeColumn64Execution.budget effStepLimit n) n k ≤ phaseCap ∧
    CellPhase64Execution.budget cycleLimit effCycleLimit (CellSizeColumn64Execution.budget effCycleLimit n) n k ≤ phaseCap :=
  ⟨(phase_bound _ _ _ _ small inside).trans (Nat.le_max_left _ _),
   (phase_bound _ _ _ _ small inside).trans (Nat.le_max_right _ _)⟩

theorem swap_bound (effPrice : Price) (n k : Nat) (small : n ≤ cutoff) (positive : 1 ≤ k) (inside : k < n) :
    CellSwap64Execution.budget effPrice n k ≤ swap effPrice := by
  have a : k-1 ≤ 14 := by unfold cutoff at small; omega
  have b : n-(k+1) ≤ 14 := by unfold cutoff at small; omega
  unfold CellSwap64Execution.budget swap
  gcongr

theorem swap_bounds (n k : Nat) (small : n ≤ cutoff) (positive : 1 ≤ k) (inside : k < n) :
    CellSwap64Execution.budget effStepLimit n k ≤ swapCap ∧ CellSwap64Execution.budget effCycleLimit n k ≤ swapCap :=
  ⟨(swap_bound _ _ _ small positive inside).trans (Nat.le_max_left _ _),
   (swap_bound _ _ _ small positive inside).trans (Nat.le_max_right _ _)⟩

end HermiteSVP.Lll.CapacityBudget
