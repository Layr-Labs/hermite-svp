import RiscvCandidate.MulFastBits
import RiscvCandidate.ExactDivCode
import RiscvCandidate.ProgramMul

/-! Step lemmas for the fused later-row segments. -/
namespace HermiteSVP.RiscvCandidate.Fz

open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize MulWide

theorem xpc_SUB (s : State) (rd a b : Reg) : (execInstrBr s (.SUB rd a b)).pc = s.pc + 4 := rfl
theorem xrg_SUB (s : State) (rd a b r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.SUB rd a b)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_SRL (s : State) (rd a b : Reg) : (execInstrBr s (.SRL rd a b)).pc = s.pc + 4 := rfl
theorem xrg_SRL (s : State) (rd a b r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.SRL rd a b)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_SLL (s : State) (rd a b : Reg) : (execInstrBr s (.SLL rd a b)).pc = s.pc + 4 := rfl
theorem xrg_SLL (s : State) (rd a b r : Reg) (h : r ≠ rd) :
    (execInstrBr s (.SLL rd a b)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_XORI (s : State) (rd a : Reg) (k) : (execInstrBr s (.XORI rd a k)).pc = s.pc + 4 := rfl
theorem xrg_XORI (s : State) (rd a r : Reg) (k) (h : r ≠ rd) :
    (execInstrBr s (.XORI rd a k)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]
theorem xpc_LUI (s : State) (rd : Reg) (k) : (execInstrBr s (.LUI rd k)).pc = s.pc + 4 := rfl
theorem xrg_LUI (s : State) (rd r : Reg) (k) (h : r ≠ rd) :
    (execInstrBr s (.LUI rd k)).getReg r = s.getReg r := by
  show (s.setReg rd _).getReg r = _
  rw [reg_set]; by_cases h0 : r = .x0
  · rw [if_pos h0, h0]; rfl
  · rw [if_neg h0, if_neg h]

end HermiteSVP.RiscvCandidate.Fz
