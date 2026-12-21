import Submission.CellIo64LoopFrame

set_option autoImplicit false
namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate

theorem ControlsExcept.weaken {s t : State} {heap : Nat} {changed more : List Nat}
    (frame : ControlsExcept s t heap changed) (included : ∀slot∈changed,slot∈more) :
    ControlsExcept s t heap more := by
  intro slot small kept
  exact frame slot small (fun member => kept (included slot member))

theorem Persistent.weaken {s t : State} {heap : Nat} {changed more : List Nat}
    (frame : Persistent s t heap changed) (included : ∀slot∈changed,slot∈more) :
    Persistent s t heap more := ⟨frame.registers,frame.controls.weaken included⟩

end HermiteSVP.Lll.CellIo64.Loops
