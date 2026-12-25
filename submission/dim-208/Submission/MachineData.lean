import Submission.RegisterState
import Submission.SignedMemory

/-! Data equivalence ignores the program counter. It is used only to connect
control transfers to arithmetic refinements; execution proofs retain full states. -/
namespace HermiteSVP.Lll.MachineData
open RiscvZkvm.Rv64 Riscv WordArithmetic

structure DataEq (s t : State) : Prop where
  mem : s.mem=t.mem
  regs : s.regs=t.regs

theorem DataEq.refl (s : State) : DataEq s s := ⟨rfl,rfl⟩
theorem DataEq.symm {s t : State} (h : DataEq s t) : DataEq t s := ⟨h.mem.symm,h.regs.symm⟩
theorem DataEq.trans {s t u : State} (h : DataEq s t) (k : DataEq t u) : DataEq s u :=
  ⟨h.mem.trans k.mem,h.regs.trans k.regs⟩

theorem DataEq.getReg {s t : State} (h : DataEq s t) (r : Reg) : s.getReg r=t.getReg r := by
  simp only [MachineState.getReg,h.regs]

theorem DataEq.getMem {s t : State} (h : DataEq s t) (address : Word) : s.getMem address=t.getMem address := by
  simp only [MachineState.getMem,h.mem]

theorem DataEq.setPC {s t : State} (h : DataEq s t) (a b : Word) :
    DataEq (s.setPC a) (t.setPC b) := ⟨h.mem,h.regs⟩

theorem DataEq.setReg {s t : State} (h : DataEq s t) (r : Reg) (a b : Word) (same : a=b) :
    DataEq (s.setReg r a) (t.setReg r b) := by
  subst b
  cases r <;> exact ⟨h.mem,by simp only [MachineState.setReg,h.regs]⟩

theorem DataEq.setMem {s t : State} (h : DataEq s t) (a b x y : Word)
    (address : a=b) (value : x=y) : DataEq (s.setMem a x) (t.setMem b y) := by
  subst b; subst y
  exact ⟨by simp only [MachineState.setMem,h.mem],h.regs⟩

theorem instruction_data (i : Instr) (hi : sequentialInstruction i=true)
    (s t : State) (h : DataEq s t) : DataEq (execInstrBr s i) (execInstrBr t i) := by
  cases i <;> simp only [sequentialInstruction,pureRegister,Bool.false_or,
    Bool.true_or,Bool.false_eq_true] at hi
  all_goals simp only [execInstrBr]
  all_goals first
  | apply DataEq.setPC; apply DataEq.setReg h; simp only [h.getReg,h.getMem]
  | apply DataEq.setPC; apply DataEq.setMem h <;> simp only [h.getReg,h.getMem]

theorem block_data (block : List Instr) (valid : ∀ i∈block, sequentialInstruction i=true)
    (s t : State) (h : DataEq s t) : DataEq (runBlock block s) (runBlock block t) := by
  induction block generalizing s t with
  | nil => exact h
  | cons i rest ih =>
    apply ih
    · intro j hj
      exact valid j (by simp [hj])
    · exact instruction_data i (valid i (by simp)) s t h

theorem branch_data (s : State) (rs rt : Reg) (offset : BitVec 13) :
    DataEq (execInstrBr s (.BNE rs rt offset)) s := by
  change DataEq (if s.getReg rs != s.getReg rt then s.setPC (s.pc+signExtend13 offset)
    else s.setPC (s.pc+4)) s
  split <;> exact ⟨rfl,rfl⟩

theorem jump_data (s : State) (offset : BitVec 21) :
    DataEq (execInstrBr s (.JAL .x0 offset)) s := ⟨rfl,rfl⟩

theorem DataEq.readSigned {s t : State} (h : DataEq s t) (base : Word) (n : Nat) :
    SignedMemory.readSigned s base n=SignedMemory.readSigned t base n :=
  SignedMemory.readSigned_of_mem_eq s t h.mem base n

end HermiteSVP.Lll.MachineData

#print axioms HermiteSVP.Lll.MachineData.block_data
