import RiscvCandidate.ProgramDivBodyCommon
import RiscvCandidate.ProgramMulStored
import RiscvCandidate.RestoringDivision
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramDivFinish

open Riscv RiscvZkvm.Rv64 ProgramLayout ProgramMemory ProgramDiv ProgramDivBody
set_option maxRecDepth 4096

def signLoad (state : State) : State := execInstrBr state (.LD .x5 .x16 8)
def signBranch (state : State) : State := execInstrBr (signLoad state) (.BEQ .x5 .x0 12)
def signSet (state : State) : State := execInstrBr state (.ADDI .x5 .x0 1)
def signWrite (state : State) : State := execInstrBr (signSet state) (.SD .x16 .x5 0)

theorem signBranch_memory (state : State) (address : Word) :
    (signBranch state).getMem address = state.getMem address := by
  rw [signBranch, beq_memory]
  rfl

theorem signBranch_registers (state : State) (reg : Reg) (h5 : reg ≠ .x5) :
    (signBranch state).getReg reg = state.getReg reg := by
  rw [signBranch, beq_register]
  simp [signLoad, execInstrBr, MachineState.getReg, MachineState.setReg, MachineState.setPC, h5]

theorem signBranch_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 907)) :
    (signBranch state).pc = BitVec.ofNat 64
      (4096 + 4 * if state.getMem (state.getReg .x16 + 8#64) = 0#64 then 911 else 909) := by
  have branch (s : State) :
      (execInstrBr s (.BEQ .x5 .x0 12)).pc =
        if s.getReg .x5 = 0#64 then s.pc + signExtend13 12 else s.pc + 4 := by
    by_cases zero : s.getReg .x5 = 0#64 <;>
      simp [execInstrBr, MachineState.setPC, show s.getReg .x0 = 0#64 from rfl, zero]
  have counter : (signLoad state).getReg .x5 = state.getMem (state.getReg .x16 + 8#64) := rfl
  have loadPC : (signLoad state).pc = state.pc + 4 := rfl
  rw [signBranch, branch, counter, loadPC]
  change (if state.getMem (state.getReg .x16 + 8#64) = 0#64
    then state.pc + 4 + 12 else state.pc + 4 + 4) = _
  split <;> simp_all [pc]

theorem run_signBranch (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 907))
    (safe : SlotSafe (state.getReg .x16)) :
    Runs Program.image state (signBranch state) 2 2 := by
  have first : Runs Program.image state (signLoad state) 1 1 := by
    apply Runs.ordinary (instruction := .base (.LD .x5 .x16 8))
    · exact fetch_fast Program.image state 907 _ (by decide) pc (by rfl)
    · change (if accessValid (state.getReg .x16 + signExtend12 8) 8 then some _ else none) = _
      apply if_pos
      exact slotWord_access safe 1 (by decide)
  have second : Runs Program.image (signLoad state) (signBranch state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image (signLoad state) 908
      (.base (.BEQ .x5 .x0 12)) (by decide)
      (by simp [signLoad, execInstrBr, MachineState.setPC, pc]) (by rfl)) (by rfl)
  exact first.thenDo second

theorem signWrite_memory (state : State) (address : Word) :
    (signWrite state).getMem address =
      if address = state.getReg .x16 then 1#64 else state.getMem address := by
  simp [signWrite, signSet, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.getMem, MachineState.setMem, signExtend12]
  rfl

theorem signWrite_registers (state : State) (reg : Reg) (h5 : reg ≠ .x5) :
    (signWrite state).getReg reg = state.getReg reg := by
  simp [signWrite, signSet, execInstrBr, MachineState.getReg, MachineState.setReg,
    MachineState.setPC, MachineState.setMem, h5]

theorem signWrite_pc (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 909)) :
    (signWrite state).pc = BitVec.ofNat 64 (4096 + 4 * 911) := by
  simp [signWrite, signSet, execInstrBr, MachineState.setPC, pc]

theorem run_signWrite (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 909))
    (safe : SlotSafe (state.getReg .x16)) :
    Runs Program.image state (signWrite state) 2 2 := by
  have first : Runs Program.image state (signSet state) 1 1 :=
    Runs.ordinary (fetch_fast Program.image state 909 (.base (.ADDI .x5 .x0 1))
      (by decide) pc (by rfl)) (by rfl)
  have second : Runs Program.image (signSet state) (signWrite state) 1 1 := by
    apply Runs.ordinary (instruction := .base (.SD .x16 .x5 0))
    · exact fetch_fast Program.image (signSet state) 910 _ (by decide)
        (by simp [signSet, execInstrBr, MachineState.setPC, pc]) (by rfl)
    · change (if accessValid ((signSet state).getReg .x16 + signExtend12 0) 8
        then some _ else none) = _
      apply if_pos
      simpa [signSet, execInstrBr, MachineState.getReg, MachineState.setReg,
        MachineState.setPC, signExtend12, wordAddress] using slotWord_access safe 0 (by decide)
  exact first.thenDo second

theorem signWrite_stores (state : State) (digits : List Nat)
    (stored : Stores state (state.getReg .x16) false digits)
    (safe : SlotSafe (state.getReg .x16)) (nonempty : digits ≠ []) :
    Stores (signWrite state) (state.getReg .x16) true digits := by
  have notHeader : state.getReg .x16 + 8#64 ≠ state.getReg .x16 := by
    have injection := wordAddress_injective safe 8 0 (by decide) (by decide)
    intro equal
    have := injection.mp (by simpa [wordAddress] using equal)
    omega
  refine ⟨?_, ?_, stored.2.2.1, stored.2.2.2.1, ?_, stored.2.2.2.2.2.1, ?_⟩
  · rw [signWrite_memory, if_pos rfl]
    rfl
  · change (signWrite state).getMem (state.getReg .x16 + 8#64) = _
    rw [signWrite_memory, if_neg notHeader]
    exact stored.2.1
  · exact fun empty => False.elim (nonempty empty)
  · intro i
    rw [signWrite_memory, if_neg (ProgramNormalize.limb_ne_headers safe i.val
      (by have bound : digits.length ≤ 256 := stored.2.2.1; omega)).1]
    exact stored.2.2.2.2.2.2 i

theorem run_negativeSign (state : State) (digits : List Nat)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 907))
    (safe : SlotSafe (state.getReg .x16))
    (stored : Stores state (state.getReg .x16) false digits) :
    ∃ finish steps negative, Runs Program.image state finish steps steps ∧ steps ≤ 4 ∧
      finish.pc = BitVec.ofNat 64 (4096 + 4 * 911) ∧
      Stores finish (state.getReg .x16) negative digits ∧
      signedLimbValue negative digits = -(limbValue digits : Int) ∧
      Preserved state finish ∧
      (∀ address, address ≠ state.getReg .x16 → finish.getMem address = state.getMem address) := by
  have branchRun := run_signBranch state pc safe
  have branchStored : Stores (signBranch state) ((signBranch state).getReg .x16) false digits := by
    rw [signBranch_registers _ .x16 (by decide)]
    exact ProgramAddSubFrame.stores_mem_eq _ _ _ _ _ stored (signBranch_memory state)
  have preserved : Preserved state (signBranch state) := by
    intro reg member
    exact signBranch_registers state reg (by intro equal; subst reg; simp at member)
  have storedLength : state.getMem (state.getReg .x16 + 8#64) = BitVec.ofNat 64 digits.length :=
    stored.2.1
  by_cases empty : digits = []
  · have length : state.getMem (state.getReg .x16 + 8#64) = 0#64 := by
      rw [storedLength, empty]
      rfl
    refine ⟨signBranch state, 2, false, branchRun, by decide, ?_, ?_, ?_, preserved, ?_⟩
    · rw [signBranch_pc state pc, if_pos length]
    · rwa [signBranch_registers _ .x16 (by decide)] at branchStored
    · simp [empty, signedLimbValue, limbValue]
    · intro address _
      exact signBranch_memory state address
  · have nonzero : state.getMem (state.getReg .x16 + 8#64) ≠ 0#64 := by
      rw [storedLength]
      intro equal
      have equal := congrArg BitVec.toNat equal
      have bound : digits.length ≤ 256 := stored.2.2.1
      change digits.length % 2^64 = 0 at equal
      rw [Nat.mod_eq_of_lt (by omega)] at equal
      exact empty (List.length_eq_zero_iff.mp equal)
    have branchPC : (signBranch state).pc = BitVec.ofNat 64 (4096 + 4 * 909) := by
      rw [signBranch_pc state pc, if_neg nonzero]
    have branchSafe : SlotSafe ((signBranch state).getReg .x16) := by
      rw [signBranch_registers _ .x16 (by decide)]
      exact safe
    refine ⟨signWrite (signBranch state), 4, true,
      branchRun.thenDo (run_signWrite _ branchPC branchSafe), by decide,
      signWrite_pc _ branchPC, ?_, rfl, ?_, ?_⟩
    · have written := signWrite_stores (signBranch state) digits branchStored branchSafe empty
      rwa [signBranch_registers _ .x16 (by decide)] at written
    · apply preserved.trans
      intro reg member
      exact signWrite_registers _ reg (by intro equal; subst reg; simp at member)
    · intro address outside
      rw [signWrite_memory, signBranch_registers _ .x16 (by decide),
        if_neg outside, signBranch_memory]

end HermiteSVP.RiscvCandidate.ProgramDivFinish
