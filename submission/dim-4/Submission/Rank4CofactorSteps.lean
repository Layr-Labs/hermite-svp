import Submission.Rank4Steps

namespace HermiteSVP.Rank4Research
open Riscv RiscvZkvm.Rv64
set_option maxHeartbeats 0

theorem step_mulh {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.MULH rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (rv64_mulh v1 v2)).setPC (pcAt (idx + 1))) 1 2 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (rv64_mulh (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

theorem step_mulhsu {regions : MemoryRegions} {s : State} {idx : Nat} {rd rs1 rs2 : Reg}
    {v1 v2 : Word}
    (hidx : idx < 755) (hpc : s.pc = pcAt idx)
    (hexp : expectedInstr idx = some (.base (.MULHSU rd rs1 rs2)))
    (hv1 : s.getReg rs1 = v1) (hv2 : s.getReg rs2 = v2) :
    GuardedRuns regions s ((s.setReg rd (rv64_mulhsu v1 v2)).setPC (pcAt (idx + 1))) 1 2 := by
  refine GuardedRuns.ordinary (fetch_at s idx hidx hpc _ hexp) rfl ?_
  change some ((s.setReg rd (rv64_mulhsu (s.getReg rs1) (s.getReg rs2))).setPC (s.pc + 4)) = _
  rw [hv1, hv2, hpc, pcAt_add_four idx hidx]

end HermiteSVP.Rank4Research
