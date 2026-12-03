import RiscvCandidate.ProgramMulRow
import RiscvCandidate.ProgramFast

namespace HermiteSVP.RiscvCandidate.ProgramMul

open Riscv RiscvZkvm.Rv64 ProgramLayout

set_option maxRecDepth 4096

def backedgeBump (state : State) : State := execInstrBr state (.ADDI .x21 .x21 1)
def backedgeEnd (state : State) : State := execInstrBr (backedgeBump state) (.BLTU .x21 .x19 (-104))

theorem backedge_register (state : State) (reg : Reg) :
    (backedgeEnd state).getReg reg = (backedgeBump state).getReg reg := by
  change (if BitVec.ult ((backedgeBump state).getReg .x21) ((backedgeBump state).getReg .x19)
    then (backedgeBump state).setPC ((backedgeBump state).pc + signExtend13 (-104))
    else (backedgeBump state).setPC ((backedgeBump state).pc + 4)).getReg reg = _
  rw [apply_ite (fun s : State => s.getReg reg)]
  simp only [MachineState.getReg_setPC, ite_self]

theorem backedge_counter (state : State) (row : Nat)
    (counter : state.getReg .x21 = BitVec.ofNat 64 row) :
    (backedgeEnd state).getReg .x21 = BitVec.ofNat 64 (row + 1) := by
  rw [backedge_register]
  change state.getReg .x21 + signExtend12 1 = _
  rw [counter]
  change BitVec.ofNat 64 row + BitVec.ofNat 64 1 = _
  rw [← BitVec.ofNat_add]

theorem backedge_register_frame (state : State) (reg : Reg) (preserved : reg ≠ .x21) :
    (backedgeEnd state).getReg reg = state.getReg reg := by
  rw [backedge_register]
  simp only [backedgeBump, execInstrBr, MachineState.getReg_setPC]
  exact MachineState.getReg_setReg_ne state .x21 reg _ (Ne.symm preserved)

theorem backedge_memory (state : State) (address : BitVec 64) :
    (backedgeEnd state).getMem address = state.getMem address := by
  change (if BitVec.ult ((backedgeBump state).getReg .x21) ((backedgeBump state).getReg .x19)
    then (backedgeBump state).setPC ((backedgeBump state).pc + signExtend13 (-104))
    else (backedgeBump state).setPC ((backedgeBump state).pc + 4)).getMem address = _
  rw [apply_ite (fun s : State => s.getMem address)]
  simp [backedgeBump, execInstrBr]

theorem backedge_pc (state : State) (row leftCount : Nat)
    (bounded : row + 1 < 2 ^ 64) (leftBound : leftCount < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 772))
    (counter : state.getReg .x21 = BitVec.ofNat 64 row)
    (limit : state.getReg .x19 = BitVec.ofNat 64 leftCount) :
    (backedgeEnd state).pc = BitVec.ofNat 64
      (4096 + 4 * if row + 1 < leftCount then 747 else 774) := by
  have counterRaw : state.regs .x21 = BitVec.ofNat 64 row := counter
  have limitRaw : state.regs .x19 = BitVec.ofNat 64 leftCount := limit
  have advance : BitVec.ofNat 64 row + signExtend12 1#12 = BitVec.ofNat 64 (row + 1) := by
    change BitVec.ofNat 64 row + BitVec.ofNat 64 1 = _
    rw [← BitVec.ofNat_add]
  have comparison : BitVec.ult (BitVec.ofNat 64 (row + 1)) (BitVec.ofNat 64 leftCount) =
      decide (row + 1 < leftCount) := by
    change decide ((row + 1) % 2 ^ 64 < leftCount % 2 ^ 64) = _
    simp only [Nat.mod_eq_of_lt bounded, Nat.mod_eq_of_lt leftBound]
  by_cases more : row + 1 < leftCount <;>
    simp [backedgeEnd, backedgeBump, execInstrBr, MachineState.setReg,
      MachineState.setPC, MachineState.getReg, counterRaw, limitRaw,
      advance, comparison, pc, more, signExtend13]

theorem run_backedge (state : State)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 772)) :
    Runs Program.image state (backedgeEnd state) 2 2 := by
  have firstFetch := fetch_fast Program.image state 772 (.base (.ADDI .x21 .x21 1))
    (by decide) pc (by rfl)
  have nextPc : (backedgeBump state).pc = BitVec.ofNat 64 (4096 + 4 * 773) := by
    simp [backedgeBump, execInstrBr, MachineState.setPC, pc]
  have lastFetch := fetch_fast Program.image (backedgeBump state) 773
    (.base (.BLTU .x21 .x19 (-104))) (by decide) nextPc (by rfl)
  have first : Runs Program.image state (backedgeBump state) 1 1 :=
    Runs.ordinary firstFetch (by rfl)
  have last : Runs Program.image (backedgeBump state) (backedgeEnd state) 1 1 :=
    Runs.ordinary lastFetch (by rfl)
  exact first.thenDo last

def rowEnd (rightCount : Nat) (state : State) : State :=
  backedgeEnd (limbRowEnd rightCount (setupEnd state))

theorem rowEnd_counter (rightCount : Nat) (state : State) (row : Nat)
    (counter : state.getReg .x21 = BitVec.ofNat 64 row) :
    (rowEnd rightCount state).getReg .x21 = BitVec.ofNat 64 (row + 1) := by
  apply backedge_counter
  rw [limbRowEnd_preserved _ _ .x21 (by decide),
    setupEnd_register_frame state .x21 (by decide) (by decide) (by decide)
      (by decide) (by decide) (by decide)]
  exact counter

theorem rowEnd_register_frame (rightCount : Nat) (state : State) (reg : Reg)
    (h5 : reg ≠ .x5) (h6 : reg ≠ .x6) (h7 : reg ≠ .x7)
    (h8 : reg ≠ .x8) (h9 : reg ≠ .x9) (h10 : reg ≠ .x10)
    (h11 : reg ≠ .x11) (h12 : reg ≠ .x12) (h14 : reg ≠ .x14)
    (h15 : reg ≠ .x15) (h21 : reg ≠ .x21) :
    (rowEnd rightCount state).getReg reg = state.getReg reg := by
  rw [rowEnd, backedge_register_frame _ reg h21,
    limbRowEnd_preserved _ _ reg (by
      simpa [limbRowClobbers] using
        And.intro h6 ⟨h7, h8, h9, h10, h11, h12, h14, h15⟩),
    setupEnd_register_frame state reg h5 h6 h9 h12 h14 h15]

theorem rowEnd_memory (rightCount : Nat) (state : State) (address : BitVec 64) :
    (rowEnd rightCount state).getMem address =
      (limbRowEnd rightCount (setupEnd state)).getMem address :=
  backedge_memory _ address

theorem rowEnd_stable (rightCount : Nat) (state : State) (reg : Reg)
    (allowed : reg ∈ [.x16, .x17, .x18, .x19, .x20]) :
    (rowEnd rightCount state).getReg reg = state.getReg reg := by
  apply rowEnd_register_frame <;> intro equal <;> subst reg <;> simp at allowed

theorem rowEnd_pc (rightCount row leftCount : Nat) (state : State)
    (rightBound : rightCount ≤ 256) (rowBound : row + 1 < 2 ^ 64)
    (leftBound : leftCount < 2 ^ 64)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 747))
    (counter : state.getReg .x21 = BitVec.ofNat 64 row)
    (rightLength : state.getReg .x20 = BitVec.ofNat 64 rightCount)
    (leftLength : state.getReg .x19 = BitVec.ofNat 64 leftCount) :
    (rowEnd rightCount state).pc = BitVec.ofNat 64
      (4096 + 4 * if row + 1 < leftCount then 747 else 774) := by
  apply backedge_pc _ row leftCount rowBound leftBound
  · apply row_pc (setupEnd state) rightCount rightBound
    · rw [setupEnd_pc, pc]
      rfl
    · exact (setupEnd_registers state row counter).2.2.2.2.trans rightLength
  · rw [limbRowEnd_preserved _ _ .x21 (by decide),
      setupEnd_register_frame state .x21 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
    exact counter
  · rw [limbRowEnd_preserved _ _ .x19 (by decide),
      setupEnd_register_frame state .x19 (by decide) (by decide) (by decide)
        (by decide) (by decide) (by decide)]
    exact leftLength

theorem run_rowEnd (rightCount row : Nat) (state : State)
    (bounded : rightCount ≤ 256)
    (fit : row + rightCount < Program.limbCapacity)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * 747))
    (counter : state.getReg .x21 = BitVec.ofNat 64 row)
    (rightLength : state.getReg .x20 = BitVec.ofNat 64 rightCount)
    (leftSafe : SlotSafe (state.getReg .x17))
    (rightSafe : SlotSafe (state.getReg .x18))
    (destinationSafe : SlotSafe (state.getReg .x16)) :
    Runs Program.image state (rowEnd rightCount state)
      (14 * rightCount + 13) (17 * rightCount + 13) := by
  have fitNat : row + rightCount < 256 := fit
  have setup := run_setup state row pc counter
    (slotLimb_access leftSafe row (by change row < 256; omega))
  have currentPc : (setupEnd state).pc =
      BitVec.ofNat 64 (4096 + 4 * Program.limb_row_blockIndex) := by
    rw [setupEnd_pc, pc]
    rfl
  have currentCount : (setupEnd state).getReg .x15 = BitVec.ofNat 64 rightCount :=
    (setupEnd_registers state row counter).2.2.2.2.trans rightLength
  have core := run_row (setupEnd state) rightCount bounded currentPc currentCount
    (by intro i hi
        rw [(setupEnd_registers state row counter).2.2.1, wordAddress_add]
        exact slotLimb_access rightSafe i (by change i < 256; omega))
    (by intro i hi
        rw [(setupEnd_registers state row counter).2.2.2.1, rowAddress_add]
        exact slotLimb_access destinationSafe (row + i) (by change row + i < 256; omega))
  have last := run_backedge (limbRowEnd rightCount (setupEnd state))
    (row_pc (setupEnd state) rightCount bounded currentPc currentCount)
  change Runs Program.image state (backedgeEnd (limbRowEnd rightCount (setupEnd state))) _ _
  convert setup.thenDo core |>.thenDo last using 1 <;> omega

end HermiteSVP.RiscvCandidate.ProgramMul
