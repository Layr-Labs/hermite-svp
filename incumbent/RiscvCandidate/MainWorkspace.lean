import RiscvCandidate.MainPrimitives
import RiscvCandidate.MainWorkspaceBase

/-! Frame facts of the integer calls in the fixed main-program workspace. -/
namespace HermiteSVP.RiscvCandidate.MainExecution
open Riscv RiscvZkvm.Rv64 ProgramMemory ProgramLayout ProgramFrame144
set_option maxRecDepth 10000
set_option maxHeartbeats 1000000

theorem IntegerCallResult.main {start finish : State} {value : Int}
    (result : IntegerCallResult start finish value) : MainPreserved start finish := by
  intro reg saved
  exact result.register reg (Or.inr saved)

theorem IntegerCallResult.workFrame {start finish : State} {value : Int}
    (result : IntegerCallResult start finish value) (destination index : Nat)
    (dest : start.getReg .x10 = workSlot destination) (hd : destination < 288)
    (hi : index < 288) (different : index ≠ destination)
    (sp : start.getReg .x2 = BitVec.ofNat 64 Program.stackTop) :
    SlotMemoryEq start finish (workSlot index) := by
  apply result.frame (workSlot index) (workSlot_safe index hi)
  · rw [dest]; exact workSlot_safe destination hd
  · rw [dest]; exact workSlot_disjoint index destination hi hd different
  · exact mainStack_safe start sp
  · exact workSlot_stack start index hi sp

end HermiteSVP.RiscvCandidate.MainExecution
