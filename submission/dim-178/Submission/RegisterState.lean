import Submission.RegisterExecution

namespace HermiteSVP.Lll.WordArithmetic
open RiscvZkvm.Rv64 Riscv

theorem registerBlock_pc (block : List Instr) (hreg : ∀ i∈block, pureRegister i=true)
    (s : State) : (runBlock block s).pc=s.pc+BitVec.ofNat 64 (4*block.length) := by
  induction block generalizing s with
  | nil => simp [runBlock]
  | cons i rest ih =>
    have hi := hreg i (by simp)
    have hr : ∀ j∈rest, pureRegister j=true := by
      intro j hj
      exact hreg j (by simp [hj])
    change (runBlock rest (execInstrBr s i)).pc=s.pc+BitVec.ofNat 64 (4*(rest.length+1))
    rw [ih hr, pureRegister_pc i hi s, BitVec.add_assoc]
    congr 1
    have he : 4+4*rest.length=4*(rest.length+1) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he

def sequentialInstruction (i : Instr) : Bool :=
  pureRegister i || match i with | .LD .. | .SD .. => true | _ => false

theorem sequentialInstruction_pc (i : Instr) (hi : sequentialInstruction i=true) (s : State) :
    (execInstrBr s i).pc=s.pc+4 := by
  cases i <;> simp only [sequentialInstruction, pureRegister, Bool.false_or,
    Bool.true_or, Bool.false_eq_true] at hi
  all_goals rfl

theorem sequentialBlock_pc (block : List Instr) (hreg : ∀ i∈block, sequentialInstruction i=true)
    (s : State) : (runBlock block s).pc=s.pc+BitVec.ofNat 64 (4*block.length) := by
  induction block generalizing s with
  | nil => simp [runBlock]
  | cons i rest ih =>
    have hi := hreg i (by simp)
    have hr : ∀ j∈rest, sequentialInstruction j=true := by
      intro j hj
      exact hreg j (by simp [hj])
    change (runBlock rest (execInstrBr s i)).pc=s.pc+BitVec.ofNat 64 (4*(rest.length+1))
    rw [ih hr, sequentialInstruction_pc i hi s, BitVec.add_assoc]
    congr 1
    have he : 4+4*rest.length=4*(rest.length+1) := by omega
    simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he

end HermiteSVP.Lll.WordArithmetic

#print axioms HermiteSVP.Lll.WordArithmetic.registerBlock_pc
