import Submission.Digit32SignedAddRuns
import Submission.Digit32SignedAddMath

namespace HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def kind (subtract : Bool) : Digit32AddSubControl.Kind := if subtract then .sub else .add
def tailKind (subtract : Bool) : Digit32AddSubControl.Kind := if subtract then .subTail else .addTail
def prepIndex (subtract : Bool) : Nat := if subtract then 75 else 17
def loopIndex (subtract : Bool) : Nat := if subtract then 79 else 21
def bridgeIndex (subtract : Bool) : Nat := if subtract then 92 else 34
def tailIndex (subtract : Bool) : Nat := if subtract then 94 else 36
def endIndex (subtract : Bool) : Nat := if subtract then 105 else 47

def prepBlock (subtract : Bool) : List Instr :=
  [.ADDI .x31 .x12 (if subtract then 0 else 1),.SUB .x22 .x12 .x13,.ADDI .x21 .x13 0,.ADDI .x11 .x0 0]
def prepared (subtract : Bool) (s : State) : State := runBlock (prepBlock subtract) s

theorem prepared_memory (subtract : Bool) (s : State) : (prepared subtract s).mem=s.mem := by cases subtract <;> rfl

theorem prepared_register (subtract : Bool) (s : State) (r : Reg) (apart : r∉[.x31,.x22,.x21,.x11]) :
    (prepared subtract s).getReg r=s.getReg r := by
  cases subtract <;> cases r <;> simp at apart <;> rfl

theorem prepared_fields (subtract : Bool) (s : State) :
    (prepared subtract s).getReg .x31=(if subtract then s.getReg .x12 else s.getReg .x12+1) ∧
    (prepared subtract s).getReg .x22=s.getReg .x12-s.getReg .x13 ∧
    (prepared subtract s).getReg .x21=s.getReg .x13 ∧ (prepared subtract s).getReg .x11=0 := by
  cases subtract <;> simp [prepared,prepBlock,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

theorem prepared_pc (subtract : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start (prepIndex subtract)) :
    (prepared subtract s).pc=pcAt start (loopIndex subtract) := by
  have h := block_pc (prepBlock subtract) (SignedControl.advances_of_all _ (by cases subtract <;> rfl)) s
  change (prepared subtract s).pc=s.pc+16 at h
  rw [h,pc]
  exact (pcAt_add start (prepIndex subtract) 4).trans
    (congrArg (pcAt start) (show prepIndex subtract+4=loopIndex subtract by cases subtract <;> rfl))

theorem prepared_cps (subtract : Bool) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start (prepIndex subtract)) :
    Cps whole regions s (prepared subtract s) 4 := by
  intro fuel
  exact registerBlock_at (prepBlock subtract) (by cases subtract <;> simp [prepBlock,pureRegister])
    whole (start+prepIndex subtract)
    (by cases subtract <;> change _+4<2^40 <;> simp only [prepIndex,Bool.false_eq_true,ite_false,ite_true] <;> omega)
    (by
      intro i hi
      have small : i<4 := by cases subtract <;> exact hi
      rw [show start+prepIndex subtract+i=start+(prepIndex subtract+i) by omega,
        placed (prepIndex subtract+i) (by cases subtract <;> simp only [prepIndex,Bool.false_eq_true,ite_false,ite_true] <;> omega)]
      cases subtract <;> interval_cases i <;> rfl)
    s pc fuel regions

def counterState (s : State) : State := execInstrBr s (.ADDI .x21 .x22 0)
def bridged (s : State) : State := execInstrBr (counterState s) (.BEQ .x21 .x0 48)

private theorem beq_memory (s : State) (offset : BitVec 13) : (execInstrBr s (.BEQ .x21 .x0 offset)).mem=s.mem := by
  simp only [execInstrBr];split <;> rfl

private theorem beq_register (s : State) (offset : BitVec 13) (r : Reg) :
    (execInstrBr s (.BEQ .x21 .x0 offset)).getReg r=s.getReg r := by
  simp only [execInstrBr];split <;> rfl

theorem bridged_memory (s : State) : (bridged s).mem=s.mem := (beq_memory (counterState s) 48).trans rfl

theorem bridged_counter (s : State) : (bridged s).getReg .x21=s.getReg .x22 := by
  rw [bridged,beq_register]
  simp [counterState,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]

theorem bridged_register (s : State) (r : Reg) (apart : r≠.x21) : (bridged s).getReg r=s.getReg r := by
  rw [bridged,beq_register]
  cases r <;> simp at apart <;> rfl

private theorem beq_pc (s : State) (r1 r2 : Reg) (d : BitVec 13) :
    (execInstrBr s (.BEQ r1 r2 d)).pc=
      if s.getReg r1 == s.getReg r2 then s.pc+signExtend13 d else s.pc+4 := by
  simp only [execInstrBr];split <;> rfl

theorem bridged_pc (s : State) :
    (bridged s).pc=if s.getReg .x22=0 then s.pc+52 else s.pc+8 := by
  rw [bridged,beq_pc]
  have counter : (counterState s).getReg .x21=s.getReg .x22 := by
    simp [counterState,execInstrBr,MachineState.getReg,MachineState.setReg,MachineState.setPC,signExtend12]
  have pc : (counterState s).pc=s.pc+4 := rfl
  rw [counter,pc]
  change (if s.getReg .x22 == (0 : Word) then s.pc+4+48 else s.pc+4+4)=_
  by_cases zero : s.getReg .x22=0
  · rw [zero];simp only [BEq.rfl,ite_true,BitVec.add_assoc];rfl
  · have flag : (s.getReg .x22 == (0 : Word))=false := beq_eq_false_iff_ne.mpr zero
    simp only [flag,Bool.false_eq_true,ite_false,ite_eq_right zero,BitVec.add_assoc];rfl

theorem bridged_loop_pc (subtract : Bool) (s : State) (start count : Nat) (bound : count<2^64)
    (pc : s.pc=pcAt start (bridgeIndex subtract)) (counter : s.getReg .x22=BitVec.ofNat 64 count) :
    (bridged s).pc=Digit32AddSubControl.loopPC (tailKind subtract) (start+tailIndex subtract) count := by
  have toEnd : pcAt start (bridgeIndex subtract)+52=pcAt start (endIndex subtract) :=
    (pcAt_add start (bridgeIndex subtract) 13).trans
      (congrArg (pcAt start) (show bridgeIndex subtract+13=endIndex subtract by cases subtract <;> rfl))
  have toTail : pcAt start (bridgeIndex subtract)+8=pcAt start (tailIndex subtract) :=
    (pcAt_add start (bridgeIndex subtract) 2).trans
      (congrArg (pcAt start) (show bridgeIndex subtract+2=tailIndex subtract by cases subtract <;> rfl))
  rw [bridged_pc,counter,pc]
  by_cases zero : count=0
  · subst count
    have target : Digit32AddSubControl.loopPC (tailKind subtract) (start+tailIndex subtract) 0=pcAt start (endIndex subtract) := by
      cases subtract <;> simp only [tailKind,tailIndex,endIndex,Digit32AddSubControl.loopPC,
        Digit32AddSubControl.Kind.steps,ite_true,Bool.false_eq_true,ite_false,pcAt]
      all_goals congr 1 <;> omega
    change pcAt start (bridgeIndex subtract)+52=_
    exact toEnd.trans target.symm
  · have nonzero : (BitVec.ofNat 64 count : Word)≠0 := by
      intro eq
      have h := congrArg BitVec.toNat eq
      simp only [BitVec.toNat_ofNat,Nat.mod_eq_of_lt bound] at h
      exact zero h
    rw [ite_eq_right nonzero,Digit32AddSubControl.loopPC,ite_eq_right zero]
    exact toTail

theorem bridged_cps (subtract : Bool) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State)
    (pc : s.pc=pcAt start (bridgeIndex subtract)) : Cps whole regions s (bridged s) 2 := by
  have one : Cps whole regions s (counterState s) 1 := by
    intro fuel
    have h := ordinary_step whole s fuel regions (.ADDI .x21 .x22 0)
      (fetch_of_code whole s (start+bridgeIndex subtract) _
        (by cases subtract <;> simp only [bridgeIndex,ite_true,Bool.false_eq_true,ite_false] <;> omega) pc
        (by rw [placed (bridgeIndex subtract) (by cases subtract <;> decide)];cases subtract <;> rfl))
      (by cases regions <;> rfl) rfl
    simpa only [Nat.add_comm,counterState,show instructionCycles (.base (.ADDI .x21 .x22 0))=1 from rfl] using h
  apply Cps.trans (b:=1) one
  intro fuel
  have here : (counterState s).pc=pcAt start (bridgeIndex subtract+1) := by
    change s.pc+4=_
    rw [pc]
    unfold pcAt
    bv_omega
  have h := ordinary_step whole (counterState s) fuel regions (.BEQ .x21 .x0 48)
    (fetch_of_code whole (counterState s) (start+(bridgeIndex subtract+1)) _
      (by cases subtract <;> simp only [bridgeIndex,ite_true,Bool.false_eq_true,ite_false] <;> omega) here
      (by rw [placed (bridgeIndex subtract+1) (by cases subtract <;> decide)];cases subtract <;> rfl))
    (by cases regions <;> rfl) rfl
  simpa only [Nat.add_comm,bridged,show instructionCycles (.base (.BEQ .x21 .x0 48))=1 from rfl] using h

theorem common_fragment (subtract : Bool) (whole : Image) (start : Nat) (placed : Placed whole start) :
    Digit32AddSubControl.Fragment (kind subtract) whole (start+loopIndex subtract) := by
  constructor
  · intro i hi
    have small : i<8 := by cases subtract <;> exact hi
    rw [show start+loopIndex subtract+i=start+(loopIndex subtract+i) by omega,
      placed (loopIndex subtract+i) (by cases subtract <;> simp only [loopIndex,ite_true,Bool.false_eq_true,ite_false] <;> omega)]
    cases subtract <;> interval_cases i <;> rfl
  · intro i hi
    rw [show start+loopIndex subtract+(kind subtract).steps+i=start+(loopIndex subtract+(kind subtract).steps+i) by omega,
      placed (loopIndex subtract+(kind subtract).steps+i) (by cases subtract <;> simp only [loopIndex,kind,Digit32AddSubControl.Kind.steps,ite_true,Bool.false_eq_true,ite_false] <;> omega)]
    cases subtract <;> interval_cases i <;> rfl
  · rw [show start+loopIndex subtract+(kind subtract).steps+4=start+(loopIndex subtract+(kind subtract).steps+4) by omega,
      placed (loopIndex subtract+(kind subtract).steps+4) (by cases subtract <;> decide)]
    cases subtract <;> rfl

theorem tail_fragment (subtract : Bool) (whole : Image) (start : Nat) (placed : Placed whole start) :
    Digit32AddSubControl.Fragment (tailKind subtract) whole (start+tailIndex subtract) := by
  constructor
  · intro i hi
    have small : i<6 := by cases subtract <;> exact hi
    rw [show start+tailIndex subtract+i=start+(tailIndex subtract+i) by omega,
      placed (tailIndex subtract+i) (by cases subtract <;> simp only [tailIndex,ite_true,Bool.false_eq_true,ite_false] <;> omega)]
    cases subtract <;> interval_cases i <;> rfl
  · intro i hi
    rw [show start+tailIndex subtract+(tailKind subtract).steps+i=start+(tailIndex subtract+(tailKind subtract).steps+i) by omega,
      placed (tailIndex subtract+(tailKind subtract).steps+i) (by cases subtract <;> simp only [tailIndex,tailKind,Digit32AddSubControl.Kind.steps,ite_true,Bool.false_eq_true,ite_false] <;> omega)]
    cases subtract <;> interval_cases i <;> rfl
  · rw [show start+tailIndex subtract+(tailKind subtract).steps+4=start+(tailIndex subtract+(tailKind subtract).steps+4) by omega,
      placed (tailIndex subtract+(tailKind subtract).steps+4) (by cases subtract <;> decide)]
    cases subtract <;> rfl

end HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
