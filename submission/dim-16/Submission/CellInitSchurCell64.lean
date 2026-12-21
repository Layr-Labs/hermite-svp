import Submission.CellInitSchurBranch64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops

def schurCellStepLimit : Nat := 3+max (stepLimit [CellImage64.call_599]+1) (schurPositiveStepLimit 15)
def schurCellCycleLimit : Nat := 3+max (cycleLimit [CellImage64.call_599]+1) (schurPositiveCycleLimit 15)

theorem schurCell_at (regions : Option MemoryRegions) (s : State) (heap i j : Nat)
    (row : i<16) (col : j<16) (pc : s.pc=ControlLoop64.pcAt 566)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.schurCell i j).map CellPlan64.liftCall) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 927 ∧
      Realizes t heap (CellPlan64.executeCalls ((Initializer64.schurCell i j).map CellPlan64.liftCall) values) ∧
      Persistent s t heap [8] ∧ steps ≤ schurCellStepLimit ∧ cycles ≤ schurCellCycleLimit := by
  obtain ⟨a,selectSteps,selectRun,selectPC,selectValues,selectFrame,selectBound⟩ :=
    schurSelect_at regions s heap j (by omega) pc base storedJ values realizes access
  have aBase : a.getReg .x29=BitVec.ofNat 64 heap := (selectFrame.registers .x29 (Or.inl rfl)).trans base
  have aI : a.getMem (slotAddress heap 6)=BitVec.ofNat 64 i := (selectFrame.controls 6 (by decide) (by decide)).trans storedI
  have aJ : a.getMem (slotAddress heap 5)=BitVec.ofNat 64 j := (selectFrame.controls 5 (by decide) (by decide)).trans storedJ
  by_cases zero : j=0
  · subst j
    obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
      schurZero_at regions a heap i (by omega) (by simpa using selectPC) aBase aI values selectValues space access safe
    refine ⟨t,selectSteps+steps,selectSteps+cycles,selectRun.trans execution,finalPC,finalValues,selectFrame.trans frame,?_,?_⟩
    · have := Nat.le_max_left (stepLimit [CellImage64.call_599]+1) (schurPositiveStepLimit 15)
      unfold schurCellStepLimit
      omega
    · have := Nat.le_max_left (cycleLimit [CellImage64.call_599]+1) (schurPositiveCycleLimit 15)
      unfold schurCellCycleLimit
      omega
  · obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
      schurPositive_at regions a heap i j (by omega) (by omega) (by omega) (by simpa only [if_neg zero] using selectPC)
        aBase aI aJ values selectValues space access safe
    refine ⟨t,selectSteps+steps,selectSteps+cycles,selectRun.trans execution,finalPC,finalValues,selectFrame.trans frame,?_,?_⟩
    · have monotone : schurPositiveStepLimit j≤ schurPositiveStepLimit 15 := by
        have h := Nat.mul_le_mul_right (stepLimit sigmaStepCalls+7) (show j-1≤15-1 by omega)
        unfold schurPositiveStepLimit
        omega
      exact (Nat.add_le_add selectBound (stepBound.trans monotone)).trans
        (Nat.add_le_add_left (Nat.le_max_right (stepLimit [CellImage64.call_599]+1) (schurPositiveStepLimit 15)) 3)
    · have monotone : schurPositiveCycleLimit j≤ schurPositiveCycleLimit 15 := by
        have h := Nat.mul_le_mul_right (cycleLimit sigmaStepCalls+7) (show j-1≤15-1 by omega)
        unfold schurPositiveCycleLimit
        omega
      exact (Nat.add_le_add selectBound (cycleBound.trans monotone)).trans
        (Nat.add_le_add_left (Nat.le_max_right (cycleLimit [CellImage64.call_599]+1) (schurPositiveCycleLimit 15)) 3)

end HermiteSVP.Lll.CellInitExecution64
