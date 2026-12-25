import Submission.WideOutputFinish
import Submission.WideOutputPrep

set_option autoImplicit false
namespace HermiteSVP.Lll.WideOutput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic ControlLoop64 Digit32MemorySplice CellLayout64 CellIo64 CellHeap64 CellControl64

structure Inv (origin t : State) (heap base limbs j : Nat) (source : Cell) (k : Nat) : Prop where
  current : t.getReg .x4=outputAddress base (j*limbs+k)
  stop : t.getReg .x5=outputAddress base (j*limbs+limbs)
  used : (t.getReg .x6).toNat=Digit32Cell.usedLength origin (source.pointer heap)
  bounded : (t.getReg .x7).toNat≤1
  carry : remaining (Digit32Cell.sign origin (source.pointer heap))
      (Digit32.value ((Digit32Cell.words origin (source.pointer heap)).drop (2*k))) (t.getReg .x7)=
      shifted (Digit32Cell.value origin (source.pointer heap)) k
  complement : t.getReg .x8=mask (Digit32Cell.sign origin (source.pointer heap))
  digits : t.getReg .x9=atOffset (source.pointer heap) (2*k)
  index : t.getReg .x10=BitVec.ofNat 64 (2*k)
  retained : ∀r,r=.x1 ∨ r=.x29 ∨ r=.x30 → t.getReg r=origin.getReg r
  written : ∀i<k, t.getMem (outputAddress base (j*limbs+i))=signedLimb (Digit32Cell.value origin (source.pointer heap)) i
  frame : ∀address, (∀i<k, address≠outputAddress base (j*limbs+i)) → t.getMem address=origin.getMem address

end HermiteSVP.Lll.WideOutput
