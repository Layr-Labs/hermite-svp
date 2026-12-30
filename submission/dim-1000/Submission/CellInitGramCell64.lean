import Submission.CellInitGramProducts64

set_option autoImplicit false
set_option maxHeartbeats 1400000
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 CellIndex64
open CellMachineCall64 CellCallChain64 CellInitializerSafety64 CellOperand64Values CellIo64.Loops

theorem gramCell_plan (n i j : Nat) : (Initializer64.gramCell n i j).map CellPlan64.liftCall=
    [CellPlan64.liftCall (.zero (.wide 0))]++gramPrefix i j n++[CellPlan64.liftCall (.copy (.gram i j) (.wide 0))] := by
  simp [Initializer64.gramCell,gramPrefix,List.map_flatMap]

theorem gramCopy_physical (s : State) (heap i j : Nat) (row : i<1024) (col : j<1024)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j) :
    physicalCalls [CellImage64.call_505] s=[CellPlan64.liftCall (.copy (.gram i j) (.wide 0))] := by
  have matrix : (Operand.mk .gram (.matrix (.control ⟨6,by decide⟩ (0 : BitVec 12))
      (.control ⟨5,by decide⟩ (0 : BitVec 12)))).cell s=⟨.gram,1024*i+j⟩ :=
    matrix_cell .gram _ _ s i j row col (control_zero ⟨6,by decide⟩ s heap i base storedI)
      (control_zero ⟨5,by decide⟩ s heap j base storedJ)
  simp only [physicalCalls,List.map_cons,List.map_nil,CellImage64.call_505,Call.concrete,
    CellPlan64.liftCall,Initializer64.Cell.toLayout]
  rw [matrix]
  rfl

theorem gramCell_at (regions : Option MemoryRegions) (s : State) (heap n i j : Nat)
    (small : n≤1024) (row : i<n) (col : j<n) (pc : s.pc=ControlLoop64.pcAt 349)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedN : s.getMem (slotAddress heap 2)=BitVec.ofNat 64 n)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.gramCell n i j).map CellPlan64.liftCall) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 506 ∧
      Realizes t heap (CellPlan64.executeCalls ((Initializer64.gramCell n i j).map CellPlan64.liftCall) values) ∧
      Persistent s t heap [7] ∧ steps≤n*576722679+108134460 ∧ cycles≤n*576722687+108134463 := by
  rw [gramCell_plan,allSafe_append,allSafe_append] at safe
  let zeroValues := CellPlan64.executeCall values (CellPlan64.liftCall (.zero (.wide 0)))
  have zeroSafe : AllSafe (physicalCalls [CellImage64.call_362] s) values := safe.1.1
  obtain ⟨a,zeroSteps,zeroCycles,zeroResult,zeroStepBound,zeroCycleBound⟩ :=
    chain_at [CellImage64.call_362] CellImage64.image regions 349 heap
      ⟨CellImage64.call_362_site,True.intro⟩ s pc base values realizes space access zeroSafe
  have aBase : a.getReg .x29=BitVec.ofNat 64 heap := (zeroResult.registers .x29 (Or.inl rfl)).trans base
  have cleared := CellControlAssign64.complete_at ⟨7,by decide⟩ (.literal 0#12) CellImage64.image regions
    363 heap (by decide) (CellImage64.decoded_slice _ _ _ (by rfl)) a zeroResult.pc aBase zeroValues zeroResult.realizes space access
  let b := CellControlAssign64.state ⟨7,by decide⟩ (.literal 0#12) a
  have before : Persistent s b heap [7] := (zeroResult.persistent [7]).trans cleared.persistent
  have bBase : b.getReg .x29=BitVec.ofNat 64 heap := (before.registers .x29 (Or.inl rfl)).trans base
  have bN : b.getMem (slotAddress heap 2)=BitVec.ofNat 64 n := (before.controls 2 (by decide) (by decide)).trans storedN
  have bI : b.getMem (slotAddress heap 6)=BitVec.ofNat 64 i := (before.controls 6 (by decide) (by decide)).trans storedI
  have bJ : b.getMem (slotAddress heap 5)=BitVec.ofNat 64 j := (before.controls 5 (by decide) (by decide)).trans storedJ
  obtain ⟨c,productSteps,productCycles,productRun,productPC,productValues,productFrame,productStepBound,productCycleBound⟩ :=
    gramProducts_at regions b heap n i j small row col cleared.pc bBase bN bI bJ cleared.assigned
      zeroValues cleared.realizes space access safe.1.2
  have after : Persistent s c heap [7] := before.trans productFrame
  have cBase : c.getReg .x29=BitVec.ofNat 64 heap := (after.registers .x29 (Or.inl rfl)).trans base
  have cI : c.getMem (slotAddress heap 6)=BitVec.ofNat 64 i := (after.controls 6 (by decide) (by decide)).trans storedI
  have cJ : c.getMem (slotAddress heap 5)=BitVec.ofNat 64 j := (after.controls 5 (by decide) (by decide)).trans storedJ
  have copyCalls := gramCopy_physical c heap i j (by omega) (by omega) cBase cI cJ
  have copySafe : AllSafe (physicalCalls [CellImage64.call_505] c) (CellPlan64.executeCalls (gramPrefix i j n) zeroValues) := by
    rw [copyCalls]
    exact safe.2
  obtain ⟨t,copySteps,copyCycles,copyResult,copyStepBound,copyCycleBound⟩ :=
    chain_at [CellImage64.call_505] CellImage64.image regions 478 heap
      ⟨CellImage64.call_505_site,True.intro⟩ c productPC cBase _ productValues space access copySafe
  refine ⟨t,((zeroSteps+2)+productSteps)+copySteps,((zeroCycles+2)+productCycles)+copyCycles,
    ((zeroResult.execution.trans cleared.execution).trans productRun).trans copyResult.execution,
    copyResult.pc,?_,after.trans (copyResult.persistent [7]),?_,?_⟩
  · rw [gramCell_plan,CellPlan64.executeCalls_append,CellPlan64.executeCalls_append]
    rw [copyCalls] at copyResult
    exact copyResult.realizes
  · change zeroSteps≤19 at zeroStepBound
    change copySteps≤108134435 at copyStepBound
    omega
  · change zeroCycles≤20 at zeroCycleBound
    change copyCycles≤108134437 at copyCycleBound
    omega

end HermiteSVP.Lll.CellInitExecution64
