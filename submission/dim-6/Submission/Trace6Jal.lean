import Submission.DetAccum6

namespace HermiteSVP.RiscvChallenge
set_option maxRecDepth 1000000
set_option maxHeartbeats 20000000
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

theorem trace6_exec_jal_x0 (s : State) (off : BitVec 21) :
    execInstrBr s (.JAL .x0 off) = s.setPC (s.pc + signExtend21 off) := by
  rfl

theorem trace6_jal_x0_pc (s : State) (imm : Int) :
    (execInstrBr s (.JAL .x0 imm)).pc = s.pc + signExtend21 imm := by
  rfl

theorem trace6_jal_x0_getReg (s : State) (imm : Int) (r : Reg) :
    (execInstrBr s (.JAL .x0 imm)).getReg r = s.getReg r := by
  cases r <;> rfl

/-- A jump to register zero leaves guest memory unchanged. -/
theorem trace6_jal_x0_mem (s : State) (imm : Int) :
    (execInstrBr s (.JAL .x0 imm)).mem = s.mem := by
  simp [execInstrBr, MachineState.setReg, MachineState.setPC]

end HermiteSVP.RiscvChallenge
