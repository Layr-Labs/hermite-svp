import Submission.CellOuter64Success

set_option autoImplicit false
namespace HermiteSVP.Lll.CellOuter64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellLayout64 CellHeap64 CellControl64 ControlLoop64 CellIo64 CellIo64.Loops

def outputState (n : Nat) (s : State) : State := successState (outputImageState n s)

theorem output_success_at {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData CellImage64.image regions origin heap base n) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 2989) (extra : Nat) :
    execute CellImage64.image (outputSteps n outputBack outputCallOffset origin+(extra+3)) origin regions=
      {exit:=.success,state:=outputState n origin,cycles:=outputCyclesTotal n outputBack outputCallOffset origin+3} := by
  have output := output_image_at data values realizes pc
  rw [output.1,success_at regions _ output.2.1 extra]
  rfl

theorem output_words {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData CellImage64.image regions origin heap base n) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 2989) (j : Fin n) :
    (outputState n origin).getMem (outputAddress base j.val)=BitVec.ofInt 64 (values (CellStaging64.basis 0 j.val)) :=
  (read_memory (success_memory (outputImageState n origin)) _).trans (output_image_words data values realizes pc j)

theorem output_integer {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData CellImage64.image regions origin heap base n) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 2989) (j : Fin n)
    (bounded : |values (CellStaging64.basis 0 j.val)|<(2:Int)^38) :
    ((outputState n origin).getMem (outputAddress base j.val)).toInt=values (CellStaging64.basis 0 j.val) := by
  change ((successState (outputImageState n origin)).getMem _).toInt=_
  rw [read_memory (success_memory (outputImageState n origin))]
  exact output_image_integers data values realizes pc j bounded

end HermiteSVP.Lll.CellOuter64
