import Submission.CellOuter64Success

set_option autoImplicit false
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64 CellIo64.Loops

theorem output_success_at {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : OutputData CellImage64.image regions origin heap base n limbs) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 2989) :
    ∃t steps cycles, (∀ extra, execute CellImage64.image (steps+extra) origin regions=
        {exit:=.success,state:=t,cycles:=cycles}) ∧
      (∀j : Fin n, ∀k : Fin limbs, t.getMem (outputAddress base (j.val*limbs+k.val))=
        signedLimb (values (CellStaging64.basis 0 j.val)) k.val) ∧
      steps≤n*(41+16*limbs)+9 ∧ cycles≤n*(46+16*limbs)+9 := by
  obtain ⟨t,steps,cycles,run,finish,invariant,stepBound,cycleBound⟩ :=
    output_loops_at data 2989 3532 outputCallOffset outputExit outputBack output_code values realizes pc
  refine ⟨successState t,steps+3,cycles+3,?_,?_,by omega,by omega⟩
  · intro extra
    rw [show steps+3+extra=steps+(extra+3) by omega,run,success_at regions _ finish extra]
    rfl
  · intro j k
    exact (read_memory (success_memory t) _).trans (invariant.written j.val j.isLt k.val k.isLt)

end HermiteSVP.Lll.CellOuter64
