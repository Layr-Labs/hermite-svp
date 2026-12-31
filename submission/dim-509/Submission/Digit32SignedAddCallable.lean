import Submission.Digit32SignedAddDispatch
import Submission.Digit32SignedAddDispatchBinding

namespace HermiteSVP.Lll.Digit32SignedAdd
open RiscvZkvm.Rv64 Riscv RiscvCandidate

/-- Actual complete variable-length signed addition/subtraction, including dispatch,
zero extension, magnitude arithmetic, trimming, canonical headers and caller frame.
The fixed image has two entries (add0/sub2) and one exit121 for an appended return. -/
theorem callable (whole : Image) (regions : Option MemoryRegions) (start : Nat) (subtract : Bool)
    (bounded : start+121<2^40) (placed : Placed whole start) (s : State) (m n capacity : Nat) (sa sb : Bool)
    (source : Dispatch.Input whole regions start subtract s m n sa sb)
    (output : Dispatch.OutputInput whole regions s m n capacity) :
    ∃target cycles,Outcome whole regions start s target capacity (max m n) cycles (Dispatch.expected subtract s) :=
  Dispatch.from_dispatch whole regions start subtract bounded placed s m n capacity sa sb source output
    (Dispatch.complete whole regions start bounded placed subtract s m n sa sb source)

end HermiteSVP.Lll.Digit32SignedAdd
