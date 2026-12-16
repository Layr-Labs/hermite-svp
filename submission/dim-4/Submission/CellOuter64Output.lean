import Submission.CellOuter64Success
import Submission.CellExpandEntry128

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64 CellIo64.Loops

/-- Return the first row in the requested ABI slots and halt. Each coordinate fits
a signed word. Two-word slots receive the corresponding signed extension. -/
theorem output_wide_at {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData CellImage64.image regions origin heap base n) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 2989)
    (positive : 0<n) (limbs : Nat) (width : limbs=1 ∨ limbs=2) (heapEq : heap=base+8*n*limbs)
    (ports : ∀j<n*limbs, NormalizedQuotientSafety.ReadWrite CellImage64.image regions (outputAddress base j))
    (bounded : ∀i:Fin n, |values (CellStaging64.basis 0 i.val)|<(2:Int)^63) :
    ∃ t steps cycles, (∀ extra, execute CellImage64.image (steps+extra) origin regions =
        {exit:=.success,state:=t,cycles:=cycles}) ∧ steps ≤ 48*n+15 ∧ cycles ≤ 49*n+15 ∧
      ∀i:Fin n, decodeSigned limbs (fun j => t.getMem (outputAddress base (i.val*limbs+j)))=
        values (CellStaging64.basis 0 i.val) := by
  have compact := output_image_at data values realizes pc
  let s := outputImageState n origin
  have kept := compact.2.2.2.persistent
  have global : s.getReg .x29=BitVec.ofNat 64 heap := (kept.registers .x29 (Or.inl rfl)).trans data.global
  have size : s.getReg .x30=BitVec.ofNat 64 n := (kept.registers .x30 (Or.inr rfl)).trans data.dimensionReg
  have dest : s.getMem (slotAddress heap 1)=BitVec.ofNat 64 base :=
    (kept.controls 1 (by decide) (by simp)).trans data.destination
  obtain ⟨t,k,run,halt,limit,decoded⟩ := CellExpand128.expansion regions s base heap n limbs
    compact.2.1 global size dest data.access positive width heapEq data.space ports
  have before := compact.1.trans run
  have limits := output_total_bounds n outputBack outputCallOffset origin
  refine ⟨successState t,outputSteps n outputBack outputCallOffset origin+k+3,
    outputCyclesTotal n outputBack outputCallOffset origin+k+3,?_,by omega,by omega,?_⟩
  · intro extra
    rw [Nat.add_assoc,Nat.add_comm 3 extra,before,success_at regions t halt extra]
    simp only [Execution.charge,Nat.add_comm 3]
  · intro i
    change decodeSigned limbs (fun j => t.getMem (outputAddress base (i.val*limbs+j)))=_
    rw [decoded i,output_image_words data values realizes pc i]
    have both := abs_lt.mp (bounded i)
    exact BitVec.toInt_ofInt_eq_self (by decide) both.1.le both.2

end HermiteSVP.Lll.CellOuter64
