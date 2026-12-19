import Submission.CellImage64
import Submission.ControlGate64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1000000
namespace HermiteSVP.Lll.CellImage64
open RiscvZkvm.Rv64 Riscv RiscvCandidate

theorem gate_567 : ControlGate64.Code image 567 601 .equal .x21 .x0
    (BitVec.ofNat 21 132) := by
  constructor <;> first | rfl | decide

theorem gate_1000 : ControlGate64.Code image 1000 2989 .less .x21 .x22
    (BitVec.ofNat 21 7952) := by
  constructor <;> first | rfl | decide

theorem gate_1004 : ControlGate64.Code image 1004 3022 .less .x21 .x22
    (BitVec.ofNat 21 8068) := by
  constructor <;> first | rfl | decide

theorem gate_1222 : ControlGate64.Code image 1222 1684 .different .x2 .x0
    (BitVec.ofNat 21 1844) := by
  constructor <;> first | rfl | decide

theorem gate_2075 : ControlGate64.Code image 2075 2081 .equal .x2 .x0
    (BitVec.ofNat 21 20) := by
  constructor <;> first | rfl | decide

theorem gate_2980 : ControlGate64.Code image 2980 2985 .different .x21 .x22
    (BitVec.ofNat 21 16) := by
  constructor <;> first | rfl | decide

end HermiteSVP.Lll.CellImage64
