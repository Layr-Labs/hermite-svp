import Submission.Digit32SignedAddDispatchTypes

namespace HermiteSVP.Lll.Digit32SignedAdd.Dispatch.Entry
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic LimbArithmetic LimbMemory SignedMemory StraightExecution
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def flagged (subtract : Bool) (s : State) : State := execInstrBr s (.ADDI .x10 .x0 (if subtract then 1 else 0))
def entered (subtract : Bool) (s : State) : State :=
  if subtract then flagged subtract s else execInstrBr (flagged subtract s) (.JAL .x0 8)
def frontSteps (subtract : Bool) : Nat := if subtract then 1 else 2

def headerBlock : List Instr := [.LD .x12 .x18 (-16),.LD .x13 .x19 (-16),.LD .x28 .x18 (-8),
  .LD .x14 .x19 (-8),.XOR .x14 .x14 .x10,.ADDI .x23 .x20 0]
def headers (s : State) : State := runBlock headerBlock s
def run (subtract : Bool) (s : State) : State := headers (entered subtract s)
def steps (subtract : Bool) : Nat := frontSteps subtract+6

private theorem jump_memory (s : State) (offset : BitVec 21) :
    (execInstrBr s (.JAL .x0 offset)).mem=s.mem := rfl
private theorem jump_register (s : State) (offset : BitVec 21) (r : Reg) :
    (execInstrBr s (.JAL .x0 offset)).getReg r=s.getReg r := rfl
private theorem jump_pc (s : State) (offset : BitVec 21) :
    (execInstrBr s (.JAL .x0 offset)).pc=s.pc+signExtend21 offset := rfl

theorem entered_memory (subtract : Bool) (s : State) : (entered subtract s).mem=s.mem := by
  cases subtract
  · exact (jump_memory (flagged false s) 8).trans rfl
  · rfl

theorem entered_register (subtract : Bool) (s : State) (r : Reg) (apart : r≠.x10) :
    (entered subtract s).getReg r=s.getReg r := by
  cases subtract
  · change (execInstrBr (flagged false s) (.JAL .x0 8)).getReg r=_
    rw [jump_register]
    cases r <;> simp at apart <;> rfl
  · cases r <;> simp at apart <;> rfl

theorem entered_flag (subtract : Bool) (s : State) : (entered subtract s).getReg .x10=bitWord subtract := by
  cases subtract
  · change (execInstrBr (flagged false s) (.JAL .x0 8)).getReg .x10=_
    rw [jump_register]
    rfl
  · rfl

theorem entered_pc (subtract : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start (entryIndex subtract)) :
    (entered subtract s).pc=pcAt start 3 := by
  cases subtract
  · change (execInstrBr (flagged false s) (.JAL .x0 8)).pc=_
    rw [jump_pc]
    change s.pc+4+8=_
    rw [pc,BitVec.add_assoc]
    exact pcAt_add start 0 3
  · change s.pc+4=_
    rw [pc]
    exact pcAt_add start 2 1

theorem headers_memory (s : State) : (headers s).mem=s.mem := rfl

theorem headers_register (s : State) (r : Reg) (apart : r∉[.x12,.x13,.x14,.x23,.x28]) :
    (headers s).getReg r=s.getReg r := by cases r <;> simp at apart <;> rfl

theorem headers_fields (s : State) :
    (headers s).getReg .x12=s.getMem (s.getReg .x18-16) ∧
    (headers s).getReg .x13=s.getMem (s.getReg .x19-16) ∧
    (headers s).getReg .x28=s.getMem (s.getReg .x18-8) ∧
    (headers s).getReg .x14=s.getMem (s.getReg .x19-8) ^^^ s.getReg .x10 ∧
    (headers s).getReg .x23=s.getReg .x20 := by
  simp [headers,headerBlock,runBlock,execInstrBr,MachineState.getReg,MachineState.getMem,
    MachineState.setReg,MachineState.setPC,signExtend12,BitVec.sub_eq_add_neg]

theorem run_memory (subtract : Bool) (s : State) : (run subtract s).mem=s.mem :=
  (headers_memory (entered subtract s)).trans (entered_memory subtract s)

theorem run_register (subtract : Bool) (s : State) (r : Reg)
    (apart : r∉[.x10,.x12,.x13,.x14,.x23,.x28]) : (run subtract s).getReg r=s.getReg r := by
  have a : r∉[.x12,.x13,.x14,.x23,.x28] := by simp only [List.mem_cons,List.mem_singleton,not_or] at *;tauto
  have b : r≠.x10 := by intro eq;subst r;simp at apart
  exact (headers_register (entered subtract s) r a).trans (entered_register subtract s r b)

theorem run_pointers (subtract : Bool) (s : State) :
    (run subtract s).getReg .x18=s.getReg .x18 ∧ (run subtract s).getReg .x19=s.getReg .x19 ∧
    (run subtract s).getReg .x20=s.getReg .x20 :=
  ⟨run_register subtract s .x18 (by decide),run_register subtract s .x19 (by decide),run_register subtract s .x20 (by decide)⟩

theorem run_fields (whole : Image) (regions : Option MemoryRegions) (start : Nat) (subtract : Bool)
    (s : State) (m n : Nat) (sa sb : Bool) (input : Input whole regions start subtract s m n sa sb) :
    (run subtract s).getReg .x12=BitVec.ofNat 64 m ∧
    (run subtract s).getReg .x13=BitVec.ofNat 64 n ∧
    (run subtract s).getReg .x28=bitWord sa ∧
    (run subtract s).getReg .x14=bitWord (sb != subtract) ∧
    (run subtract s).getReg .x23=s.getReg .x20 := by
  have a := entered_register subtract s .x18 (by decide)
  have b := entered_register subtract s .x19 (by decide)
  have out := entered_register subtract s .x20 (by decide)
  have h := headers_fields (entered subtract s)
  have memory (address : Word) : (entered subtract s).getMem address=s.getMem address := congrFun (entered_memory subtract s) address
  rw [a,b,out,memory,memory,memory,memory,entered_flag,input.lengthA,input.lengthB,input.signA,input.signB] at h
  have sign : bitWord sb ^^^ bitWord subtract=bitWord (sb != subtract) := by cases sb <;> cases subtract <;> rfl
  rw [sign] at h
  exact h

theorem run_pc (subtract : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start (entryIndex subtract)) :
    (run subtract s).pc=pcAt start 9 := by
  have h := block_pc headerBlock (SignedControl.advances_of_all _ (by rfl)) (entered subtract s)
  change (run subtract s).pc=(entered subtract s).pc+24 at h
  rw [h,entered_pc subtract s start pc]
  exact pcAt_add start 3 6

private theorem load_ok (whole : Image) (regions : Option MemoryRegions) (s : State)
    (rd rs : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions whole (s.getReg rs+signExtend12 offset) false=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions whole s (.base (.LD rd rs offset))=true ∧
    ordinaryStep s (.base (.LD rd rs offset))=some (execInstrBr s (.LD rd rs offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

def HeaderAccess (whole : Image) (regions : Option MemoryRegions) (base : Word) : Prop :=
  ∀offset∈[16,8],MemoryCopy.allows regions whole (base-BitVec.ofNat 64 offset) false=true ∧
    accessValid (base-BitVec.ofNat 64 offset) 8=true

theorem headers_safe (whole : Image) (regions : Option MemoryRegions) (s : State)
    (a : HeaderAccess whole regions (s.getReg .x18)) (b : HeaderAccess whole regions (s.getReg .x19)) :
    Safe whole regions headerBlock s := by
  have a16 := a 16 (by simp)
  have b16 := b 16 (by simp)
  have a8 := a 8 (by simp)
  have b8 := b 8 (by simp)
  have h0 := load_ok whole regions s .x12 .x18 (-16)
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using a16.1)
    (by simpa [signExtend12,BitVec.sub_eq_add_neg] using a16.2)
  let s1 := execInstrBr s (.LD .x12 .x18 (-16))
  have p1 : s1.getReg .x19=s.getReg .x19 := rfl
  have h1 := load_ok whole regions s1 .x13 .x19 (-16)
    (by rw [p1];simpa [signExtend12,BitVec.sub_eq_add_neg] using b16.1)
    (by rw [p1];simpa [signExtend12,BitVec.sub_eq_add_neg] using b16.2)
  let s2 := execInstrBr s1 (.LD .x13 .x19 (-16))
  have p2 : s2.getReg .x18=s.getReg .x18 := rfl
  have h2 := load_ok whole regions s2 .x28 .x18 (-8)
    (by rw [p2];simpa [signExtend12,BitVec.sub_eq_add_neg] using a8.1)
    (by rw [p2];simpa [signExtend12,BitVec.sub_eq_add_neg] using a8.2)
  let s3 := execInstrBr s2 (.LD .x28 .x18 (-8))
  have p3 : s3.getReg .x19=s.getReg .x19 := rfl
  have h3 := load_ok whole regions s3 .x14 .x19 (-8)
    (by rw [p3];simpa [signExtend12,BitVec.sub_eq_add_neg] using b8.1)
    (by rw [p3];simpa [signExtend12,BitVec.sub_eq_add_neg] using b8.2)
  let s4 := execInstrBr s3 (.LD .x14 .x19 (-8))
  have h4 := FixedMemorySafety.pure_ok whole regions s4 (.XOR .x14 .x14 .x10) rfl
  let s5 := execInstrBr s4 (.XOR .x14 .x14 .x10)
  have h5 := FixedMemorySafety.pure_ok whole regions s5 (.ADDI .x23 .x20 0) rfl
  exact ⟨h0.1,h0.2,h1.1,h1.2,h2.1,h2.2,h3.1,h3.2,h4.1,h4.2,h5.1,h5.2,True.intro⟩

theorem headers_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start 3)
    (a : HeaderAccess whole regions (s.getReg .x18)) (b : HeaderAccess whole regions (s.getReg .x19)) :
    Cps whole regions s (headers s) 6 := by
  intro fuel
  apply block_at headerBlock (SignedControl.advances_of_all _ (by rfl)) whole (start+3) (by change _+6<2^40;omega)
  · intro j hj
    change j<6 at hj
    rw [show start+3+j=start+(3+j) by omega,placed (3+j) (by omega)]
    interval_cases j <;> rfl
  · exact pc
  · exact headers_safe whole regions s a b

theorem flagged_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (subtract : Bool) (s : State)
    (pc : s.pc=pcAt start (entryIndex subtract)) : Cps whole regions s (flagged subtract s) 1 := by
  intro fuel
  have h := ordinary_step whole s fuel regions (.ADDI .x10 .x0 (if subtract then 1 else 0))
    (fetch_of_code whole s (start+entryIndex subtract) _
      (by cases subtract <;> simp only [entryIndex,ite_true,Bool.false_eq_true,ite_false] <;> omega) pc
      (by rw [placed (entryIndex subtract) (by cases subtract <;> decide)];cases subtract <;> rfl))
    (by cases regions <;> rfl) rfl
  simpa only [Nat.add_comm,flagged,show instructionCycles (.base (.ADDI .x10 .x0 (if subtract then 1 else 0)))=1 from rfl] using h

theorem entered_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (subtract : Bool) (s : State)
    (pc : s.pc=pcAt start (entryIndex subtract)) : Cps whole regions s (entered subtract s) (frontSteps subtract) := by
  cases subtract
  · apply Cps.trans (b:=1) (flagged_cps whole regions start bounded placed false s pc)
    intro fuel
    have here : (flagged false s).pc=pcAt start 1 := by
      change s.pc+4=_
      rw [pc];exact pcAt_add start 0 1
    have h := ordinary_step whole (flagged false s) fuel regions (.JAL .x0 8)
      (fetch_of_code whole (flagged false s) (start+1) _ (by omega) here (by rw [placed 1 (by decide)];rfl))
      (by cases regions <;> rfl) rfl
    simpa only [Nat.add_comm,entered,ite_false,Bool.false_eq_true,show instructionCycles (.base (.JAL .x0 8))=1 from rfl] using h
  · exact flagged_cps whole regions start bounded placed true s pc

theorem run_cps (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (subtract : Bool) (s : State)
    (m n : Nat) (sa sb : Bool) (input : Input whole regions start subtract s m n sa sb) :
    Cps whole regions s (run subtract s) (steps subtract) := by
  apply Cps.trans (entered_cps whole regions start bounded placed subtract s input.pc)
  apply headers_cps whole regions start bounded placed (entered subtract s) (entered_pc subtract s start input.pc)
  · rw [entered_register subtract s .x18 (by decide)];exact input.headersA
  · rw [entered_register subtract s .x19 (by decide)];exact input.headersB

theorem steps_bound (subtract : Bool) : steps subtract≤8 := by cases subtract <;> decide

end HermiteSVP.Lll.Digit32SignedAdd.Dispatch.Entry
