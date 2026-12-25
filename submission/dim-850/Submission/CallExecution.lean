import Submission.StraightExecution
import Submission.MachineData

/-! Actual JAL/leaf/JALR composition. Instruction fuel and charged cycles are
kept separate because multiplication instructions cost more than one cycle. -/
namespace HermiteSVP.Lll.CallExecution
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic StraightExecution MachineData
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000

def callState (offset : BitVec 21) (s : State) : State := execInstrBr s (.JAL .x1 offset)
def returnState (s : State) : State := execInstrBr s (.JALR .x0 .x1 0)

theorem call_memory (offset : BitVec 21) (s : State) : (callState offset s).mem=s.mem := rfl

theorem call_register (offset : BitVec 21) (s : State) (r : Reg) (apart : r≠.x1) :
    (callState offset s).getReg r=s.getReg r := by
  exact MachineState.getReg_setReg_ne s .x1 r (s.pc+4) (Ne.symm apart)

theorem call_readSigned (offset : BitVec 21) (s : State) (base : Word) (n : Nat) :
    SignedMemory.readSigned (callState offset s) base n=SignedMemory.readSigned s base n :=
  SignedMemory.readSigned_of_mem_eq (callState offset s) s rfl base n

theorem call_readWords (offset : BitVec 21) (s : State) (base : Word) (n : Nat) :
    (callState offset s).readWords base n=s.readWords base n :=
  LimbMemory.readWords_of_mem_eq (callState offset s) s rfl base n

theorem call_pointers (offset : BitVec 21) (s : State) :
    (callState offset s).getReg .x18=s.getReg .x18 ∧
    (callState offset s).getReg .x19=s.getReg .x19 ∧
    (callState offset s).getReg .x20=s.getReg .x20 ∧
    (callState offset s).getReg .x21=s.getReg .x21 ∧
    (callState offset s).getReg .x29=s.getReg .x29 ∧
    (callState offset s).getReg .x30=s.getReg .x30 := ⟨rfl,rfl,rfl,rfl,rfl,rfl⟩

theorem call_link (offset : BitVec 21) (s : State) (caller : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*caller)) :
    (callState offset s).getReg .x1=BitVec.ofNat 64 (4096+4*(caller+1)) := by
  change s.pc+4=_
  rw [pc]
  change BitVec.ofNat 64 (4096+4*caller)+BitVec.ofNat 64 4=_
  rw [← BitVec.ofNat_add]
  congr 1 <;> omega

theorem call_pc (offset : BitVec 21) (s : State) (caller target : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (lands : BitVec.ofNat 64 (4096+4*caller)+signExtend21 offset=
      BitVec.ofNat 64 (4096+4*target)) :
    (callState offset s).pc=BitVec.ofNat 64 (4096+4*target) := by
  change s.pc+signExtend21 offset=_
  rw [pc,lands]

theorem return_data (s : State) : DataEq (returnState s) s := ⟨rfl,rfl⟩

theorem instruction_pc_even (index : Nat) :
    (BitVec.ofNat 64 (4096+4*index) &&& ~~~(1#64))=BitVec.ofNat 64 (4096+4*index) := by
  apply BitVec.eq_of_getLsbD_eq
  intro i
  simp only [BitVec.getLsbD_and,BitVec.getLsbD_not,BitVec.getLsbD_one]
  by_cases hi : i=0
  · subst i
    have even : (BitVec.ofNat 64 (4096+4*index)).getLsbD 0=false := by
      rw [BitVec.getLsbD_ofNat]
      simp [Nat.testBit_zero,Nat.add_mod,Nat.mul_mod]
    rw [even]
    simp
  · by_cases inside : i<64
    · simp [hi,inside]
    · simp [hi,inside,BitVec.getLsbD_ofNat]

theorem return_pc (s : State) (caller : Nat)
    (link : s.getReg .x1=BitVec.ofNat 64 (4096+4*(caller+1))) :
    (returnState s).pc=BitVec.ofNat 64 (4096+4*(caller+1)) := by
  change ((s.getReg .x1+signExtend12 0) &&& ~~~(1#64))=_
  rw [link]
  simpa only [show signExtend12 (0 : BitVec 12)=(0#64) from rfl,BitVec.add_zero] using instruction_pc_even (caller+1)

theorem jal_at (image : Image) (caller : Nat) (bounded : caller<2^40) (offset : BitVec 21)
    (word : (image.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (fuel : Nat) (regions : Option MemoryRegions) :
    execute image (1+fuel) s regions=(execute image fuel (callState offset s) regions).charge 1 := by
  have h := ordinary_step image s fuel regions (.JAL .x1 offset)
    (fetch_of_code image s caller _ bounded pc word) (by cases regions <;> rfl) rfl
  simpa only [Nat.add_comm,show instructionCycles (.base (.JAL .x1 offset))=1 from rfl,callState] using h

theorem jalr_at (image : Image) (exitIndex : Nat) (bounded : exitIndex<2^40)
    (word : (image.code[exitIndex]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (s : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*exitIndex))
    (fuel : Nat) (regions : Option MemoryRegions) :
    execute image (1+fuel) s regions=(execute image fuel (returnState s) regions).charge 1 := by
  have h := ordinary_step image s fuel regions (.JALR .x0 .x1 0)
    (fetch_of_code image s exitIndex _ bounded pc word) (by cases regions <;> rfl) rfl
  simpa only [Nat.add_comm,show instructionCycles (.base (.JALR .x0 .x1 0))=1 from rfl,returnState] using h

/-- Compose one genuine caller JAL, any proved leaf execution, and the genuine
JALR word appended immediately after that leaf's result PC. -/
theorem call_at (image : Image) (caller exitIndex : Nat)
    (callerBound : caller<2^40) (exitBound : exitIndex<2^40) (offset : BitVec 21)
    (callWord : (image.code[caller]?).bind decodeInstruction=some (.base (.JAL .x1 offset)))
    (returnWord : (image.code[exitIndex]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)))
    (s leafResult : State) (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (leafSteps leafCycles : Nat) (regions : Option MemoryRegions)
    (leaf_at : ∀ fuel, execute image (leafSteps+fuel) (callState offset s) regions=
      (execute image fuel leafResult regions).charge leafCycles)
    (leaf_pc : leafResult.pc=BitVec.ofNat 64 (4096+4*exitIndex)) (fuel : Nat) :
    execute image (leafSteps+2+fuel) s regions=
      (execute image fuel (returnState leafResult) regions).charge (leafCycles+2) := by
  rw [show leafSteps+2+fuel=1+(leafSteps+(1+fuel)) by omega,
    jal_at image caller callerBound offset callWord s pc _ regions,
    leaf_at,jalr_at image exitIndex exitBound returnWord leafResult leaf_pc fuel regions,
    charge_add,charge_add]
  congr 1 <;> omega

/-- A returning leaf keeps the JAL-created link; the caller's previous x1 is
intentionally replaced by its continuation address. All return data is exact. -/
theorem call_return_pc (offset : BitVec 21) (s leafResult : State) (caller : Nat)
    (pc : s.pc=BitVec.ofNat 64 (4096+4*caller))
    (preserved : leafResult.getReg .x1=(callState offset s).getReg .x1) :
    (returnState leafResult).pc=BitVec.ofNat 64 (4096+4*(caller+1)) :=
  return_pc leafResult caller (preserved.trans (call_link offset s caller pc))

theorem call_frame (offset : BitVec 21) (s leafResult : State) (address : Word)
    (leaf_frame : leafResult.getMem address=(callState offset s).getMem address) :
    (returnState leafResult).getMem address=s.getMem address := by
  exact (return_data leafResult).getMem address |>.trans (leaf_frame.trans rfl)

theorem call_preserved_register (offset : BitVec 21) (s leafResult : State) (r : Reg)
    (apart : r≠.x1)
    (leaf_frame : leafResult.getReg r=(callState offset s).getReg r) :
    (returnState leafResult).getReg r=s.getReg r :=
  ((return_data leafResult).getReg r).trans (leaf_frame.trans (call_register offset s r apart))

end HermiteSVP.Lll.CallExecution
#print axioms HermiteSVP.Lll.CallExecution.call_at
#print axioms HermiteSVP.Lll.CallExecution.call_return_pc
#print axioms HermiteSVP.Lll.CallExecution.call_frame
#print axioms HermiteSVP.Lll.CallExecution.call_preserved_register
