import RiscvCandidate.MainGramRead
import RiscvCandidate.ProgramFast

/-! Signed decoding and actual execution of each initial Gram-matrix input load. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

def gramReadBranch (right : Bool) (state : State) : State :=
  execInstrBr (gramReadPrefix right state) (.BEQ (gramReadSign right) .x0 8)
def gramReadEnd (right : Bool) (state : State) : State :=
  if (gramReadPrefix right state).getReg (gramReadSign right) = 0#64 then
    gramReadBranch right state
  else execInstrBr (gramReadBranch right state)
    (.SUB (gramReadValue right) .x0 (gramReadValue right))

private theorem branch_pc (state : State) (reg : Reg) :
    (execInstrBr state (.BEQ reg .x0 8)).pc =
      if state.getReg reg = 0#64 then state.pc + 8#64 else state.pc + 4#64 := by
  cases reg <;> simp [execInstrBr, MachineState.getReg, MachineState.setPC, signExtend13]
  all_goals split <;> simp_all
private theorem branch_reg (state : State) (sign reg : Reg) :
    (execInstrBr state (.BEQ sign .x0 8)).getReg reg = state.getReg reg := by
  simp only [execInstrBr]
  split <;> rfl
private theorem branch_mem (state : State) (sign : Reg) (address : BitVec 64) :
    (execInstrBr state (.BEQ sign .x0 8)).getMem address = state.getMem address := by
  simp only [execInstrBr]
  split <;> rfl
private theorem negate_pc (state : State) (reg : Reg) :
    (execInstrBr state (.SUB reg .x0 reg)).pc = state.pc + 4#64 := rfl
private theorem negate_value (right : Bool) (state : State) :
    (execInstrBr state (.SUB (gramReadValue right) .x0 (gramReadValue right))).getReg
      (gramReadValue right) = -state.getReg (gramReadValue right) := by
  cases right <;> simp [gramReadValue, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC]
private theorem negate_reg (right : Bool) (state : State) (reg : Reg)
    (other : reg ≠ gramReadValue right) :
    (execInstrBr state (.SUB (gramReadValue right) .x0 (gramReadValue right))).getReg reg =
      state.getReg reg := by
  cases right <;> cases reg <;> simp_all [gramReadValue, execInstrBr, MachineState.getReg,
    MachineState.setReg, MachineState.setPC]
private theorem negate_mem (state : State) (reg : Reg) (address : BitVec 64) :
    (execInstrBr state (.SUB reg .x0 reg)).getMem address = state.getMem address := by
  cases reg <;> rfl

theorem signedMagnitude_word (value : Int) :
    (if value < 0 then -BitVec.ofNat 64 value.natAbs else BitVec.ofNat 64 value.natAbs) =
      BitVec.ofInt 64 value := by
  rw [← BitVec.ofInt_natCast]
  by_cases negative : value < 0
  · rw [if_pos negative, ← BitVec.ofInt_neg, Int.natCast_natAbs, abs_of_neg negative, neg_neg]
  · rw [if_neg negative, Int.natAbs_of_nonneg (by omega)]

theorem gramReadEnd_fields (right : Bool) (state : State) (row col : Nat) (value : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * gramReadIndex right))
    (rowReg : state.getReg (gramReadRow right) = BitVec.ofNat 64 row)
    (colReg : state.getReg .x21 = BitVec.ofNat 64 col)
    (stored : InitialWordStored state (basisSlot row col) value) :
    (gramReadEnd right state).pc = BitVec.ofNat 64 (4096 + 4 * (gramReadIndex right + 9)) ∧
    (gramReadEnd right state).getReg (gramReadValue right) = BitVec.ofInt 64 value ∧
    (∀ address, (gramReadEnd right state).getMem address = state.getMem address) ∧
    (∀ reg, reg ≠ .x5 → reg ≠ .x15 → reg ≠ gramReadValue right → reg ≠ gramReadSign right →
      (gramReadEnd right state).getReg reg = state.getReg reg) := by
  have fields := gramReadPrefix_fields right state row col pc rowReg colReg
  have sign := fields.2.2.1.trans stored.2.1
  have magnitude := fields.2.1.trans stored.2.2
  have convert := signedMagnitude_word value
  by_cases negative : value < 0
  · rw [if_pos negative] at sign convert
    have nonzero : (gramReadPrefix right state).getReg (gramReadSign right) ≠ 0#64 := by
      rw [sign]; decide
    simp only [gramReadEnd, nonzero, ↓reduceIte, gramReadBranch,
      negate_pc, branch_pc, negate_value, branch_reg, negate_mem, branch_mem]
    rw [fields.1, magnitude, convert]
    refine ⟨?_, rfl, fields.2.2.2.1, ?_⟩
    · cases right <;> decide
    · intro reg h5 h15 hv hs
      rw [negate_reg right _ reg hv, branch_reg]
      exact fields.2.2.2.2 reg h5 h15 hv hs
  · rw [if_neg negative] at sign convert
    simp only [gramReadEnd, sign, ↓reduceIte, gramReadBranch, branch_pc, branch_reg, branch_mem]
    rw [fields.1, magnitude, convert]
    refine ⟨?_, rfl, fields.2.2.2.1, fields.2.2.2.2⟩
    cases right <;> decide

theorem run_gramRead (right : Bool) (state : State) (row col : Nat) (value : Int)
    (pc : state.pc = BitVec.ofNat 64 (4096 + 4 * gramReadIndex right))
    (rowReg : state.getReg (gramReadRow right) = BitVec.ofNat 64 row)
    (colReg : state.getReg .x21 = BitVec.ofNat 64 col)
    (rowBound : row < 8) (colBound : col < 8)
    (stored : InitialWordStored state (basisSlot row col) value) :
    Runs Program.image state (gramReadEnd right state)
      (8 + if value < 0 then 1 else 0) (8 + if value < 0 then 1 else 0) := by
  have prefixRun := run_gramReadPrefix right state row col pc rowReg colReg rowBound colBound
  have fields := gramReadPrefix_fields right state row col pc rowReg colReg
  have sign := fields.2.2.1.trans stored.2.1
  have branch : Runs Program.image (gramReadPrefix right state) (gramReadBranch right state) 1 1 := by
    apply Runs.ordinary (fetch_fast _ _ (gramReadIndex right + 7)
      (.base (.BEQ (gramReadSign right) .x0 8))
      (by cases right <;> decide) fields.1 (by cases right <;> rfl))
    rfl
  by_cases negative : value < 0
  · rw [if_pos negative] at sign
    have nonzero : (gramReadPrefix right state).getReg (gramReadSign right) ≠ 0#64 := by
      rw [sign]; decide
    have next : (gramReadBranch right state).pc =
        BitVec.ofNat 64 (4096 + 4 * (gramReadIndex right + 8)) := by
      rw [gramReadBranch, branch_pc, if_neg nonzero, fields.1]
      cases right <;> decide
    have subtract : Runs Program.image (gramReadBranch right state) (gramReadEnd right state) 1 1 := by
      rw [gramReadEnd, if_neg nonzero]
      apply Runs.ordinary (fetch_fast _ _ (gramReadIndex right + 8)
        (.base (.SUB (gramReadValue right) .x0 (gramReadValue right)))
        (by cases right <;> decide) next (by cases right <;> rfl))
      rfl
    simpa only [negative, ↓reduceIte, Nat.reduceAdd] using prefixRun.thenDo branch |>.thenDo subtract
  · rw [if_neg negative] at sign
    simpa only [gramReadEnd, sign, ↓reduceIte, negative, Nat.reduceAdd] using prefixRun.thenDo branch

attribute [irreducible] gramReadBranch gramReadEnd

end HermiteSVP.RiscvCandidate.MainExecution
