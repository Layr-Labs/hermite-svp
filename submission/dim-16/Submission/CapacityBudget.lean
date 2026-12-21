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
def cutoff : Nat := 256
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

def phase (stagePrice effPrice : Price) :=
  2+cutoff*(stagePrice CellController64Calls.stage+7)+4+2+
  (cutoff*(14+CellSizeColumn64Execution.budget effPrice cutoff cutoff)+4)+
  2+cutoff*(stagePrice CellController64Calls.commit+7)+4+effPrice CellController64Calls.lovasz

def swap (price : Price) :=
  price CellController64Calls.swapPrepare+2+cutoff*(price CellController64Calls.swapBasis+7)+4+
  2+cutoff*(price CellController64Calls.swapNu+7)+4+
  2+cutoff*(price CellController64Calls.swapTail+7)+4+price CellController64Calls.swapFinish

def phaseCap := max (phase stepLimit effStepLimit) (phase cycleLimit effCycleLimit)
def swapCap := max (swap effStepLimit) (swap effCycleLimit)

theorem sum_le (price : Nat → Nat) (p : Nat) (h : ∀ i, price i ≤ p) (i count : Nat) :
    weightedCost (fun j => 7+price j) i count ≤ count*(14+p)+4 := by
  induction count generalizing i with
  | zero => simp [weightedCost]
  | succ count ih =>
    rw [weightedCost,Nat.succ_mul]
    have := ih (i+1)
    have := h i
    omega

theorem phase_bound (stagePrice effPrice : Price) (n k : Nat) (small : n ≤ cutoff) (inside : k ≤ cutoff) :
    CellPhase64Execution.budget stagePrice effPrice (CellSizeColumn64Execution.budget effPrice n) n k ≤ phase stagePrice effPrice := by
  have columns (i : Nat) : CellSizeColumn64Execution.budget effPrice n (k-i-1) ≤
      CellSizeColumn64Execution.budget effPrice cutoff cutoff := by
    have h : k-i-1 ≤ cutoff := by omega
    unfold CellSizeColumn64Execution.budget CellSizeTaken64Execution.budget
    gcongr
  have total := (sum_le _ _ columns 0 k).trans
    (Nat.add_le_add_right (Nat.mul_le_mul_right _ inside) 4)
  unfold CellPhase64Execution.budget phase
  gcongr

theorem phase_bounds (n k : Nat) (small : n ≤ cutoff) (inside : k ≤ cutoff) :
    CellPhase64Execution.budget stepLimit effStepLimit (CellSizeColumn64Execution.budget effStepLimit n) n k ≤ phaseCap ∧
    CellPhase64Execution.budget cycleLimit effCycleLimit (CellSizeColumn64Execution.budget effCycleLimit n) n k ≤ phaseCap :=
  ⟨(phase_bound _ _ _ _ small inside).trans (Nat.le_max_left _ _),
   (phase_bound _ _ _ _ small inside).trans (Nat.le_max_right _ _)⟩

theorem swap_bound (price : Price) (n k : Nat) (small : n ≤ cutoff) (inside : k < n) :
    CellSwap64Execution.budget price n k ≤ swap price := by
  have a : k-1 ≤ cutoff := by omega
  have b : n-(k+1) ≤ cutoff := by omega
  unfold CellSwap64Execution.budget swap
  gcongr

theorem swap_bounds (n k : Nat) (small : n ≤ cutoff) (_positive : 1 ≤ k) (inside : k < n) :
    CellSwap64Execution.budget effStepLimit n k ≤ swapCap ∧ CellSwap64Execution.budget effCycleLimit n k ≤ swapCap :=
  ⟨(swap_bound _ _ _ small inside).trans (Nat.le_max_left _ _),
   (swap_bound _ _ _ small inside).trans (Nat.le_max_right _ _)⟩

/-! ## Tight `cutoff16 = 16` Static Work Bounds (with Exact Triangular Column Sum) -/

def cutoff16 : Nat := 16
def initCap16 := max (CellInitExecution64.stepLimit cutoff16) (CellInitExecution64.cycleLimit cutoff16)

theorem init_bounds_16 (n : Nat) (small : n ≤ cutoff16) :
    CellInitExecution64.stepLimit n ≤ initCap16 ∧ CellInitExecution64.cycleLimit n ≤ initCap16 := by
  refine ⟨le_trans ?_ (Nat.le_max_left _ _), le_trans ?_ (Nat.le_max_right _ _)⟩
  · unfold CellInitExecution64.stepLimit CellInitExecution64.gramStepLimit CellInitExecution64.gramColumnStepLimit
      CellInitExecution64.schurStepLimit CellInitExecution64.determinantStepLimit
    gcongr
  · unfold CellInitExecution64.cycleLimit CellInitExecution64.gramCycleLimit CellInitExecution64.gramColumnCycleLimit
      CellInitExecution64.schurCycleLimit CellInitExecution64.determinantCycleLimit
    gcongr

theorem weightedCost_mono {f g : Nat → Nat} (hfg : ∀ j, f j ≤ g j) :
    ∀ {c1 c2 i : Nat}, c1 ≤ c2 → weightedCost f i c1 ≤ weightedCost g i c2 := by
  intro c1
  induction c1 with
  | zero =>
    intro c2 i _
    cases c2 with
    | zero => exact le_rfl
    | succ c2' => simp only [weightedCost]; omega
  | succ c1' ih =>
    intro c2 i hc
    cases c2 with
    | zero => omega
    | succ c2' =>
      simp only [weightedCost]
      have h1 := hfg i
      have h2 := @ih c2' (i + 1) (by omega)
      omega

def phase16 (stagePrice effPrice : Price) :=
  2+cutoff16*(stagePrice CellController64Calls.stage+7)+4+2+
  weightedCost (fun u => 7+CellSizeColumn64Execution.budget effPrice cutoff16 (15-u-1)) 0 15+
  2+cutoff16*(stagePrice CellController64Calls.commit+7)+4+effPrice CellController64Calls.lovasz

def swap16 (price : Price) :=
  price CellController64Calls.swapPrepare+2+cutoff16*(price CellController64Calls.swapBasis+7)+4+
  2+14*(price CellController64Calls.swapNu+7)+4+
  2+14*(price CellController64Calls.swapTail+7)+4+price CellController64Calls.swapFinish

def phaseCap16 := max (phase16 stepLimit effStepLimit) (phase16 cycleLimit effCycleLimit)
def swapCap16 := max (swap16 effStepLimit) (swap16 effCycleLimit)

theorem phase_bound_16 (stagePrice effPrice : Price) (n k : Nat) (small : n ≤ cutoff16) (inside : k < n) :
    CellPhase64Execution.budget stagePrice effPrice (CellSizeColumn64Execution.budget effPrice n) n k ≤ phase16 stagePrice effPrice := by
  have hk15 : k ≤ 15 := by unfold cutoff16 at small; omega
  have hwc : weightedCost (fun u => 7+CellSizeColumn64Execution.budget effPrice n (k-u-1)) 0 k ≤
      weightedCost (fun u => 7+CellSizeColumn64Execution.budget effPrice cutoff16 (15-u-1)) 0 15 := by
    apply weightedCost_mono _ hk15
    intro u
    have hu : k - u - 1 ≤ 15 - u - 1 := by omega
    unfold CellSizeColumn64Execution.budget CellSizeTaken64Execution.budget
    gcongr
  unfold CellPhase64Execution.budget phase16
  gcongr

theorem phase_bounds_16 (n k : Nat) (small : n ≤ cutoff16) (inside : k < n) :
    CellPhase64Execution.budget stepLimit effStepLimit (CellSizeColumn64Execution.budget effStepLimit n) n k ≤ phaseCap16 ∧
    CellPhase64Execution.budget cycleLimit effCycleLimit (CellSizeColumn64Execution.budget effCycleLimit n) n k ≤ phaseCap16 :=
  ⟨(phase_bound_16 _ _ _ _ small inside).trans (Nat.le_max_left _ _),
   (phase_bound_16 _ _ _ _ small inside).trans (Nat.le_max_right _ _)⟩

theorem swap_bound_16 (price : Price) (n k : Nat) (small : n ≤ cutoff16) (positive : 1 ≤ k) (inside : k < n) :
    CellSwap64Execution.budget price n k ≤ swap16 price := by
  have h16 : n ≤ 16 := small
  have a : k-1 ≤ 14 := by omega
  have b : n-(k+1) ≤ 14 := by omega
  unfold CellSwap64Execution.budget swap16 cutoff16
  gcongr

theorem swap_bounds_16 (n k : Nat) (small : n ≤ cutoff16) (positive : 1 ≤ k) (inside : k < n) :
    CellSwap64Execution.budget effStepLimit n k ≤ swapCap16 ∧ CellSwap64Execution.budget effCycleLimit n k ≤ swapCap16 :=
  ⟨(swap_bound_16 _ _ _ small positive inside).trans (Nat.le_max_left _ _),
   (swap_bound_16 _ _ _ small positive inside).trans (Nat.le_max_right _ _)⟩

end HermiteSVP.Lll.CapacityBudget
