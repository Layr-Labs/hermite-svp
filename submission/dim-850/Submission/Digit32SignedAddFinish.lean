import Submission.Digit32SignedAddArithmeticControl
import Submission.Digit32MemoryLists

namespace HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution LimbMemory
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000

def endPrefixBlock (subtract : Bool) : List Instr :=
  [(if subtract then .ADDI .x20 .x20 (-8) else .SD .x20 .x11 0),.ADDI .x19 .x23 0]
def endPrefix (subtract : Bool) (s : State) : State := runBlock (endPrefixBlock subtract) s
def endJump (subtract : Bool) : BitVec 21 := if subtract then 4 else 236
def finished (subtract : Bool) (s : State) : State := execInstrBr (endPrefix subtract s) (.JAL .x0 (endJump subtract))

private theorem jal_memory (s : State) (offset : BitVec 21) : (execInstrBr s (.JAL .x0 offset)).mem=s.mem := rfl
private theorem jal_register (s : State) (offset : BitVec 21) (r : Reg) : (execInstrBr s (.JAL .x0 offset)).getReg r=s.getReg r := rfl
private theorem jal_pc (s : State) (offset : BitVec 21) : (execInstrBr s (.JAL .x0 offset)).pc=s.pc+signExtend21 offset := rfl

theorem endPrefix_memory (subtract : Bool) (s : State) :
    (endPrefix subtract s).mem=if subtract then s.mem else (s.setMem (s.getReg .x20) (s.getReg .x11)).mem := by
  cases subtract <;> simp [endPrefix,endPrefixBlock,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.setMem,MachineState.setPC,signExtend12]

theorem endPrefix_register (subtract : Bool) (s : State) (r : Reg) (apart : r∉[.x19,.x20]) :
    (endPrefix subtract s).getReg r=s.getReg r := by
  cases subtract <;> cases r <;> simp at apart <;> rfl

theorem endPrefix_fields (subtract : Bool) (s : State) :
    (endPrefix subtract s).getReg .x19=s.getReg .x23 ∧
    (endPrefix subtract s).getReg .x20=if subtract then s.getReg .x20-8 else s.getReg .x20 := by
  cases subtract <;> simp [endPrefix,endPrefixBlock,runBlock,execInstrBr,
    MachineState.getReg,MachineState.setReg,MachineState.setMem,MachineState.setPC,signExtend12,BitVec.sub_eq_add_neg]

theorem endPrefix_pc (subtract : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start (endIndex subtract)) :
    (endPrefix subtract s).pc=pcAt start (endIndex subtract+2) := by
  have h := block_pc (endPrefixBlock subtract) (SignedControl.advances_of_all _ (by cases subtract <;> rfl)) s
  change (endPrefix subtract s).pc=s.pc+8 at h
  rw [h,pc]
  exact pcAt_add start (endIndex subtract) 2

theorem finished_memory (subtract : Bool) (s : State) :
    (finished subtract s).mem=if subtract then s.mem else (s.setMem (s.getReg .x20) (s.getReg .x11)).mem :=
  (jal_memory (endPrefix subtract s) (endJump subtract)).trans (endPrefix_memory subtract s)

theorem finished_register (subtract : Bool) (s : State) (r : Reg) (apart : r∉[.x19,.x20]) :
    (finished subtract s).getReg r=s.getReg r :=
  (jal_register (endPrefix subtract s) (endJump subtract) r).trans (endPrefix_register subtract s r apart)

theorem finished_fields (subtract : Bool) (s : State) :
    (finished subtract s).getReg .x19=s.getReg .x23 ∧
    (finished subtract s).getReg .x20=if subtract then s.getReg .x20-8 else s.getReg .x20 :=
  ⟨(jal_register (endPrefix subtract s) (endJump subtract) .x19).trans (endPrefix_fields subtract s).1,
    (jal_register (endPrefix subtract s) (endJump subtract) .x20).trans (endPrefix_fields subtract s).2⟩

theorem finished_pc (subtract : Bool) (s : State) (start : Nat) (pc : s.pc=pcAt start (endIndex subtract)) :
    (finished subtract s).pc=pcAt start 108 := by
  rw [finished,jal_pc,endPrefix_pc subtract s start pc]
  cases subtract
  · exact pcAt_add start 49 59
  · exact pcAt_add start 107 1

private theorem store_ok (image : Image) (regions : Option MemoryRegions) (s : State)
    (rs rt : Reg) (offset : BitVec 12)
    (permit : MemoryCopy.allows regions image (s.getReg rs+signExtend12 offset) true=true)
    (align : accessValid (s.getReg rs+signExtend12 offset) 8=true) :
    instructionMemoryAllowed regions image s (.base (.SD rs rt offset))=true ∧
    ordinaryStep s (.base (.SD rs rt offset))=some (execInstrBr s (.SD rs rt offset)) := by
  constructor
  · cases regions <;> exact permit
  · change (if accessValid (s.getReg rs+signExtend12 offset) 8 then some _ else none)=_
    rw [align]
    rfl

theorem endPrefix_cps (subtract : Bool) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start (endIndex subtract))
    (allowed : subtract=false → MemoryCopy.allows regions whole (s.getReg .x20) true=true)
    (aligned : subtract=false → accessValid (s.getReg .x20) 8=true) :
    Cps whole regions s (endPrefix subtract s) 2 := by
  intro fuel
  have h := block_at (endPrefixBlock subtract) (SignedControl.advances_of_all _ (by cases subtract <;> rfl))
    whole (start+endIndex subtract)
    (by cases subtract <;> change _+2<2^40 <;> simp only [endIndex,Bool.false_eq_true,ite_false,ite_true] <;> omega)
    (by
      intro i hi
      have small : i<2 := by cases subtract <;> exact hi
      rw [show start+endIndex subtract+i=start+(endIndex subtract+i) by omega,
        placed (endIndex subtract+i) (by cases subtract <;> simp only [endIndex,Bool.false_eq_true,ite_false,ite_true] <;> omega)]
      cases subtract <;> interval_cases i <;> rfl)
    s pc fuel regions (by
      cases subtract
      · have h0 := store_ok whole regions s .x20 .x11 0
          (by simpa [signExtend12] using allowed rfl) (by simpa [signExtend12] using aligned rfl)
        let next := execInstrBr s (.SD .x20 .x11 0)
        have h1 := FixedMemorySafety.pure_ok whole regions next (.ADDI .x19 .x23 0) rfl
        exact ⟨h0.1,h0.2,h1.1,h1.2,True.intro⟩
      · have h0 := FixedMemorySafety.pure_ok whole regions s (.ADDI .x20 .x20 (-8)) rfl
        let next := execInstrBr s (.ADDI .x20 .x20 (-8))
        have h1 := FixedMemorySafety.pure_ok whole regions next (.ADDI .x19 .x23 0) rfl
        exact ⟨h0.1,h0.2,h1.1,h1.2,True.intro⟩)
  have len : (endPrefixBlock subtract).length=2 := by cases subtract <;> rfl
  have cost : ((endPrefixBlock subtract).map (fun i => instructionCycles (.base i))).sum=2 := by cases subtract <;> rfl
  simpa only [len,cost,endPrefix] using h

theorem finished_cps (subtract : Bool) (whole : Image) (regions : Option MemoryRegions) (start : Nat)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (pc : s.pc=pcAt start (endIndex subtract))
    (allowed : subtract=false → MemoryCopy.allows regions whole (s.getReg .x20) true=true)
    (aligned : subtract=false → accessValid (s.getReg .x20) 8=true) :
    Cps whole regions s (finished subtract s) 3 := by
  apply Cps.trans (b:=1) (endPrefix_cps subtract whole regions start bounded placed s pc allowed aligned)
  intro fuel
  have h := ordinary_step whole (endPrefix subtract s) fuel regions (.JAL .x0 (endJump subtract))
    (fetch_of_code whole (endPrefix subtract s) (start+(endIndex subtract+2)) _
      (by cases subtract <;> simp only [endIndex,Bool.false_eq_true,ite_false,ite_true] <;> omega)
      (endPrefix_pc subtract s start pc)
      (by rw [placed (endIndex subtract+2) (by cases subtract <;> decide)];cases subtract <;> rfl))
    (by cases regions <;> rfl) rfl
  simpa only [Nat.add_comm,finished,show instructionCycles (.base (.JAL .x0 (endJump subtract)))=1 from rfl] using h

theorem add_finish_effect (original s : State) (base : Word) (ws : List Word)
    (memory : s.mem=(original.writeWords base ws).mem)
    (pointer : s.getReg .x20=base+BitVec.ofNat 64 (8*ws.length)) :
    (finished false s).mem=(original.writeWords base (ws++[s.getReg .x11])).mem := by
  simp only [finished_memory,Bool.false_eq_true,ite_false,pointer]
  exact (Digit32MemoryLists.store_same_memory s (original.writeWords base ws) memory _ _).trans
    (Digit32MemoryLists.append_one_memory original base ws (s.getReg .x11)).symm

end HermiteSVP.Lll.Digit32SignedAdd.Arithmetic
