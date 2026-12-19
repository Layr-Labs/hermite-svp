import Submission.WordArithmetic
import RiscvCandidate.Execution

/-! Composable execution of real register-only RV64 arithmetic code fragments. -/
namespace HermiteSVP.Lll.WordArithmetic

open RiscvZkvm.Rv64 Riscv RiscvCandidate

def pureRegister : Instr → Bool
  | .ADD .. | .SUB .. | .SLTU .. | .ADDI ..
  | .MUL .. | .MULHU .. | .SLLI .. | .SRLI .. | .SRL ..
  | .AND .. | .OR .. | .XOR .. | .ANDI .. | .ORI .. | .XORI .. | .SLTIU .. => true
  | _ => false

theorem pureRegister_pc (i : Instr) (hi : pureRegister i=true) (s : State) :
    (execInstrBr s i).pc=s.pc+4 := by
  cases i <;> simp only [pureRegister, Bool.false_eq_true] at hi
  all_goals rfl

theorem register_step (image : Image) (s : State) (fuel : Nat)
    (regions : Option MemoryRegions) (i : Instr) (hi : pureRegister i=true)
    (found : fetch image s=some (.base i)) :
    execute image (fuel+1) s regions =
      (execute image fuel (execInstrBr s i) regions).charge (instructionCycles (.base i)) := by
  cases i <;> simp only [pureRegister, Bool.false_eq_true] at hi
  all_goals rw [execute, found]
  all_goals cases regions <;> rfl

theorem registerBlock_at (block : List Instr) (hreg : ∀ i∈block, pureRegister i=true)
    (image : Image) (start : Nat) (bounded : start+block.length<2^40)
    (codeAt : ∀ j (hj : j<block.length),
      (image.code[start+j]?).bind decodeInstruction=some (.base block[j]))
    (s : State) (hpc : s.pc=BitVec.ofNat 64 (4096+4*start)) (fuel : Nat)
    (regions : Option MemoryRegions) :
    execute image (block.length+fuel) s regions =
      (execute image fuel (runBlock block s) regions).charge
        ((block.map fun i => instructionCycles (.base i)).sum) := by
  induction block generalizing start s with
  | nil => simp [runBlock, charge_zero]
  | cons i rest ih =>
    have hi : pureRegister i=true := hreg i (by simp)
    have hr : ∀ j∈rest, pureRegister j=true := by
      intro j hj
      exact hreg j (by simp [hj])
    have found : fetch image s=some (.base i) :=
      fetch_of_code image s start _ (by simp only [List.length_cons] at bounded; omega)
        hpc (by
          have hc := codeAt 0 (by simp)
          change (image.code[start+0]?).bind decodeInstruction=some (.base i) at hc
          simpa only [Nat.add_zero] using hc)
    let next := execInstrBr s i
    have pcNext : next.pc=BitVec.ofNat 64 (4096+4*(start+1)) := by
      rw [show next.pc=s.pc+4 from pureRegister_pc i hi s, hpc]
      have he : 4096+4*start+4=4096+4*(start+1) := by omega
      simpa [BitVec.ofNat_add] using congrArg (BitVec.ofNat 64) he
    have tailCode : ∀ j (hj : j<rest.length),
        (image.code[(start+1)+j]?).bind decodeInstruction=some (.base rest[j]) := by
      intro j hj
      have h := codeAt (j+1) (by simp; omega)
      simpa only [List.getElem_cons_succ, Nat.add_right_comm, Nat.add_assoc] using h
    have runTail := ih hr (start+1) (by simp only [List.length_cons] at bounded; omega)
      tailCode next pcNext
    rw [List.length_cons, show rest.length+1+fuel=(rest.length+fuel)+1 by omega,
      register_step image s _ regions i hi found, runTail, charge_add]
    rfl

end HermiteSVP.Lll.WordArithmetic

#print axioms HermiteSVP.Lll.WordArithmetic.registerBlock_at
