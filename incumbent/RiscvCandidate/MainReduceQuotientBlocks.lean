import RiscvCandidate.MainWorkDivision

/-! Address arithmetic shared by the reduction blocks. (The PC196–213 call setup
of the nearest quotient was replaced by the jump into the `nq` block, see
`NQRun.lean`.) -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramNormalize
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem quotientAddress_calc (index : Nat) :
    (BitVec.ofNat 64 index <<< 12) + 1835008#64 = workSlot (192 + index) := by
  rw [BitVec.shiftLeft_eq_mul_twoPow]
  change BitVec.ofNat 64 index * BitVec.ofNat 64 4096 + BitVec.ofNat 64 1835008 = _
  rw [← BitVec.ofNat_mul, ← BitVec.ofNat_add]
  unfold workSlot indexedSlot Program.basisBase
  congr 1
  omega

end HermiteSVP.RiscvCandidate.MainExecution
