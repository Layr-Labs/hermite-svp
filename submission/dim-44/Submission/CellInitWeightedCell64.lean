import Submission.CellInitWeightedPositive64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitWeighted64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64
open CellCallChain64 CellInitializerSafety64 CellIo64.Loops CellInitExecution64

def cellPrice (j : Nat) := 3+positivePrice j

theorem schurCell_at (regions : Option MemoryRegions) (s : State) (heap i j : Nat)
    (row : i<64) (col : j<64) (pc : s.pc=ControlLoop64.pcAt 566)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.schurCell i j).map CellPlan64.liftCall) values)
    (profile : CellProfileCost64.Profiles (Initializer64Profiles.lift (Initializer64Profiles.schurCell i j)) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 927 ∧
      Realizes t heap (CellPlan64.executeCalls ((Initializer64.schurCell i j).map CellPlan64.liftCall) values) ∧
      Persistent s t heap [8] ∧ steps ≤ cellPrice j ∧ cycles ≤ cellPrice j := by
  obtain ⟨a,selectSteps,selectRun,selectPC,selectValues,selectFrame,selectBound⟩ :=
    schurSelect_at regions s heap j col pc base storedJ values realizes access
  have aBase : a.getReg .x29=BitVec.ofNat 64 heap := (selectFrame.registers .x29 (Or.inl rfl)).trans base
  have aI : a.getMem (slotAddress heap 6)=BitVec.ofNat 64 i := (selectFrame.controls 6 (by decide) (by decide)).trans storedI
  have aJ : a.getMem (slotAddress heap 5)=BitVec.ofNat 64 j := (selectFrame.controls 5 (by decide) (by decide)).trans storedJ
  by_cases zero : j=0
  · subst j
    obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
      schurZero_at regions a heap i row (by simpa using selectPC) aBase aI values selectValues space access safe
    refine ⟨t,selectSteps+steps,selectSteps+cycles,selectRun.trans execution,finalPC,finalValues,selectFrame.trans frame,?_,?_⟩
    · have bound : CellCallChain64.stepLimit [CellImage64.call_599]+1≤1000000 := by decide
      unfold cellPrice positivePrice
      omega
    · have bound : CellCallChain64.cycleLimit [CellImage64.call_599]+1≤1000000 := by decide
      unfold cellPrice positivePrice
      omega
  · obtain ⟨t,steps,cycles,execution,finalPC,finalValues,frame,stepBound,cycleBound⟩ :=
      schurPositive_at regions a heap i j row col (by omega) (by simpa only [if_neg zero] using selectPC)
        aBase aI aJ values selectValues space access safe profile
    refine ⟨t,selectSteps+steps,selectSteps+cycles,selectRun.trans execution,finalPC,finalValues,selectFrame.trans frame,?_,?_⟩
    · exact Nat.add_le_add selectBound stepBound
    · exact Nat.add_le_add selectBound cycleBound

end HermiteSVP.Lll.CellInitWeighted64
