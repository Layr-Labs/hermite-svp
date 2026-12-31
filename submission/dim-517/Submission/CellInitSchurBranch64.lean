import Submission.CellInitSchurPositive64
import Submission.CellImage64Gates

set_option autoImplicit false
set_option maxHeartbeats 1400000
set_option maxRecDepth 4096
namespace HermiteSVP.Lll.CellInitExecution64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 CellIndex64
open CellMachineCall64 CellCallChain64 CellInitializerSafety64 CellOperand64Values CellIo64.Loops

theorem schurSelect_at (regions : Option MemoryRegions) (s : State) (heap j : Nat)
    (col : j<1024) (pc : s.pc=ControlLoop64.pcAt 566)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedJ : s.getMem (slotAddress heap 5)=BitVec.ofNat 64 j)
    (values : Heap) (realizes : Realizes s heap values)
    (access : CellPorts64.Access CellImage64.image regions heap) :
    ∃t steps,ControlLoop64.Cps CellImage64.image regions s t steps steps ∧
      t.pc=ControlLoop64.pcAt (if j=0 then 569 else 601) ∧ Realizes t heap values ∧
      Persistent s t heap [8] ∧ steps≤3 := by
  let atom : Scalar := .control ⟨5,by decide⟩ 0#12
  let a := atom.state .x21 s
  have loadRun := atom.run_at .x21 CellImage64.image regions 566 heap (by decide)
    (CellImage64.decoded_slice _ _ _ (by rfl)) s pc base (CellIo64.control_read access 5 (by decide))
  have loadPC : a.pc=ControlLoop64.pcAt 567 := by
    rw [Scalar.state_pc,pc]
    rfl
  have loadValue : a.getReg .x21=BitVec.ofNat 64 j :=
    (atom.state_value .x21 (by decide) s).trans (control_zero ⟨5,by decide⟩ s heap j base storedJ)
  have zeroRegister : a.getReg .x0=0#64 := rfl
  have test : ControlGate64.Condition.test .equal .x21 .x0 a=decide (j=0) := by
    simp only [ControlGate64.Condition.test,loadValue,zeroRegister]
    have fit : j<2^64 := by omega
    by_cases zero : j=0
    · subst j
      rfl
    · have nz : BitVec.ofNat 64 j≠0#64 := by
        intro same
        have h := congrArg BitVec.toNat same
        simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt fit] at h
        exact zero h
      simp [zero,nz]
  let t := ControlGate64.state .equal .x21 .x0 (BitVec.ofNat 21 132) a
  have branchRun := ControlGate64.run_at (regions:=regions) CellImage64.gate_567 a loadPC
  have loadFrame : Persistent s a heap [8] := Persistent.of_memory (atom.state_memory .x21 s)
    (fun r kept => atom.state_register .x21 s r (by rcases kept with rfl|rfl <;> decide)) heap [8]
  have branchFrame : Persistent a t heap [8] := Persistent.of_memory
    (ControlGate64.state_memory .equal .x21 .x0 _ a)
    (fun r _ => ControlGate64.state_register .equal .x21 .x0 _ a r) heap [8]
  refine ⟨t,1+ControlGate64.cost .equal .x21 .x0 a,loadRun.trans branchRun,?_,
    realizes_of_memory (realizes_of_memory realizes (atom.state_memory .x21 s))
      (ControlGate64.state_memory .equal .x21 .x0 _ a),loadFrame.trans branchFrame,?_⟩
  · have branchPC := ControlGate64.state_pc CellImage64.gate_567 a loadPC
    simpa only [test,decide_eq_true_eq] using branchPC
  · unfold ControlGate64.cost
    split <;> omega

theorem schurZero_physical (s : State) (heap i : Nat) (row : i<1024)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i) :
    physicalCalls [CellImage64.call_599] s=(Initializer64.schurCell i 0).map CellPlan64.liftCall := by
  have iv := control_zero ⟨6,by decide⟩ s heap i base storedI
  have zero := literal 0 (by decide) s
  have target : (Operand.mk .nu (.matrix (.control ⟨6,by decide⟩ (0 : BitVec 12))
      (.literal (0 : BitVec 12)))).cell s=⟨.nu,1024*i+0⟩ :=
    matrix_cell .nu _ _ s i 0 row (by decide) iv zero
  have source : (Operand.mk .gram (.matrix (.control ⟨6,by decide⟩ (0 : BitVec 12))
      (.literal (0 : BitVec 12)))).cell s=⟨.gram,1024*i+0⟩ :=
    matrix_cell .gram _ _ s i 0 row (by decide) iv zero
  simp only [physicalCalls,List.map_cons,List.map_nil,CellImage64.call_599,Call.concrete,
    Initializer64.schurCell,ite_true,CellPlan64.liftCall,Initializer64.Cell.toLayout]
  rw [target,source]

theorem schurZero_at (regions : Option MemoryRegions) (s : State) (heap i : Nat)
    (row : i<1024) (pc : s.pc=ControlLoop64.pcAt 569)
    (base : s.getReg .x29=BitVec.ofNat 64 heap)
    (storedI : s.getMem (slotAddress heap 6)=BitVec.ofNat 64 i)
    (values : Heap) (realizes : Realizes s heap values) (space : heap+scratchBytes≤2^64)
    (access : CellPorts64.Access CellImage64.image regions heap)
    (safe : AllSafe ((Initializer64.schurCell i 0).map CellPlan64.liftCall) values) :
    ∃t steps cycles,ControlLoop64.Cps CellImage64.image regions s t steps cycles ∧
      t.pc=ControlLoop64.pcAt 927 ∧
      Realizes t heap (CellPlan64.executeCalls ((Initializer64.schurCell i 0).map CellPlan64.liftCall) values) ∧
      Persistent s t heap [8] ∧ steps≤ stepLimit [CellImage64.call_599]+1 ∧ cycles≤cycleLimit [CellImage64.call_599]+1 := by
  have physical := schurZero_physical s heap i row base storedI
  have safe' : AllSafe (physicalCalls [CellImage64.call_599] s) values := by rw [physical];exact safe
  obtain ⟨a,steps,cycles,result,stepBound,cycleBound⟩ :=
    chain_at [CellImage64.call_599] CellImage64.image regions 569 heap
      ⟨CellImage64.call_599_site,True.intro⟩ s pc base values realizes space access safe'
  rw [physical] at result
  let t := Digit32FloorEntry.jump a (BitVec.ofNat 21 1308)
  have jumpRun := ControlLoop64.instruction_at CellImage64.image regions 600 (by decide)
    (.JAL .x0 (BitVec.ofNat 21 1308)) (by rfl) rfl a result.pc (by cases regions <;> rfl) (by rfl)
  have jumpPC : t.pc=ControlLoop64.pcAt 927 := by
    change a.pc+signExtend21 (BitVec.ofNat 21 1308)=_
    rw [result.pc]
    rfl
  refine ⟨t,steps+1,cycles+1,result.execution.trans jumpRun,jumpPC,
    realizes_of_memory result.realizes (Digit32FloorEntry.jump_memory a _),
    (result.persistent [8]).trans (Persistent.of_memory (Digit32FloorEntry.jump_memory a _)
      (fun r _ => Digit32FloorEntry.jump_register a _ r) heap [8]),?_,?_⟩ <;> omega

end HermiteSVP.Lll.CellInitExecution64
