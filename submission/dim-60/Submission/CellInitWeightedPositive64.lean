import Submission.CellInitWeightedSigma64

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace HermiteSVP.Lll.CellInitWeighted64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 CellIndex64
open CellMachineCall64 CellCallChain64 CellInitializerSafety64 CellOperand64Values CellIo64.Loops CellInitExecution64

def positivePrice (j : Nat) := 1000000+ControlLoop64.weightedCost sigmaPrice 1 (j-1)

theorem schurPositive_at (regions : Option MemoryRegions) (s : State) (heap i j : Nat)
    (row : i<64) (col : j<64) (positive : 0<j) (pc : s.pc=ControlLoop64.pcAt 601)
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
      Persistent s t heap [8] ∧ steps≤ positivePrice j ∧ cycles≤ positivePrice j := by
  rw [schurCell_positive_plan i j positive,allSafe_append,allSafe_append] at safe
  rw [Initializer64Profiles.schurCell,if_neg (show j≠0 by omega)] at profile
  simp only [Initializer64Profiles.lift,List.map_append] at profile
  rw [CellProfileCost64.profiles_append,CellProfileCost64.profiles_append] at profile
  let firstValues := CellPlan64.executeCalls (schurFirstPlan i j) values
  obtain ⟨a,firstSteps,firstCycles,firstResult,firstStepBound,firstCycleBound⟩ :=
    schurFirst_at regions s heap i j row col pc base storedI storedJ values realizes space access safe.1.1
  have aBase : a.getReg .x29=BitVec.ofNat 64 heap := (firstResult.registers .x29 (Or.inl rfl)).trans base
  have initialized := CellControlAssign64.complete_at ⟨8,by decide⟩ (.literal 1#12) CellImage64.image regions
    644 heap (by decide) (CellImage64.decoded_slice _ _ _ (by rfl)) a firstResult.pc aBase firstValues firstResult.realizes space access
  let b := CellControlAssign64.state ⟨8,by decide⟩ (.literal 1#12) a
  have before : Persistent s b heap [8] := (firstResult.persistent [8]).trans initialized.persistent
  have bBase : b.getReg .x29=BitVec.ofNat 64 heap := (before.registers .x29 (Or.inl rfl)).trans base
  have bI : b.getMem (slotAddress heap 6)=BitVec.ofNat 64 i := (before.controls 6 (by decide) (by decide)).trans storedI
  have bJ : b.getMem (slotAddress heap 5)=BitVec.ofNat 64 j := (before.controls 5 (by decide) (by decide)).trans storedJ
  have sigmaProfile : CellProfileCost64.Profiles (sigmaAnnotations i j (j-1)) firstValues := by
    rw [sigmaAnnotations_source]
    exact profile.1.2
  obtain ⟨c,sigmaSteps,sigmaCycles,sigmaRun,sigmaPC,sigmaValues,sigmaFrame,sigmaStepBound,sigmaCycleBound⟩ :=
    sigma_at regions b heap i j row col positive initialized.pc bBase bI bJ initialized.assigned
      firstValues initialized.realizes space access safe.1.2 sigmaProfile
  have after : Persistent s c heap [8] := before.trans sigmaFrame
  have cBase : c.getReg .x29=BitVec.ofNat 64 heap := (after.registers .x29 (Or.inl rfl)).trans base
  have cI : c.getMem (slotAddress heap 6)=BitVec.ofNat 64 i := (after.controls 6 (by decide) (by decide)).trans storedI
  have cJ : c.getMem (slotAddress heap 5)=BitVec.ofNat 64 j := (after.controls 5 (by decide) (by decide)).trans storedJ
  obtain ⟨t,postSteps,postCycles,postResult,postStepBound,postCycleBound⟩ :=
    schurPost_at regions c heap i j row col positive sigmaPC cBase cI cJ _ sigmaValues space access safe.2
  refine ⟨t,((firstSteps+2)+sigmaSteps)+postSteps,((firstCycles+2)+sigmaCycles)+postCycles,
    ((firstResult.execution.trans initialized.execution).trans sigmaRun).trans postResult.execution,
    postResult.pc,?_,after.trans (postResult.persistent [8]),?_,?_⟩
  · rw [schurCell_positive_plan i j positive,CellPlan64.executeCalls_append,CellPlan64.executeCalls_append]
    exact postResult.realizes
  · have overhead : CellCallChain64.stepLimit schurFirstCalls+2+CellCallChain64.stepLimit schurPostCalls≤1000000 := by decide
    unfold positivePrice
    omega
  · have overhead : CellCallChain64.cycleLimit schurFirstCalls+2+CellCallChain64.cycleLimit schurPostCalls≤1000000 := by decide
    unfold positivePrice
    omega

end HermiteSVP.Lll.CellInitWeighted64
