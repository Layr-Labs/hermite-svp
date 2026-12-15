import Submission.CellIo64InputRows
import Submission.CellIo64OutputComplete
import Submission.CellImage64Loops
import Submission.CellImage64Decoded

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64

def inputCallOffset : BitVec 21 := BitVec.ofNat 21 12660
def inputOuterExit : BitVec 21 := BitVec.ofNat 21 156
def inputOuterBack : BitVec 21 := BitVec.ofNat 21 2096988
def inputInnerExit : BitVec 21 := BitVec.ofNat 21 116
def inputInnerBack : BitVec 21 := BitVec.ofNat 21 2097028
def outputCallOffset : BitVec 21 := BitVec.ofNat 21 104
def outputExit : BitVec 21 := BitVec.ofNat 21 100
def outputBack : BitVec 21 := BitVec.ofNat 21 2097044

theorem input_site : InputCode CellImage64.image 305 3493 inputCallOffset := by
  refine ⟨by decide,by decide,?_,by rfl,CellImage64.digit32_input_return,CellImage64.digit32_input_placed,by rfl⟩
  exact CellImage64.decoded_slice CellImage64.image 305 inputPrefixBlock (by rfl)
theorem output_site : OutputCode CellImage64.image 2995 3040 outputCallOffset := by
  refine ⟨by decide,by decide,?_,by rfl,CellImage64.digit32_output_return,CellImage64.digit32_output_placed,by rfl⟩
  exact CellImage64.decoded_slice CellImage64.image 2995 outputPrefixBlock (by rfl)

theorem input_code : InputLoopsCode CellImage64.image 293 3493 inputCallOffset inputOuterExit inputOuterBack inputInnerExit inputInnerBack := by
  refine ⟨by decide,CellImage64.loop_input_rows,CellImage64.loop_input_coordinates,input_site,?_,?_⟩
  · exact CellImage64.decoded_slice CellImage64.image 293 (CellControlAssign64.block ⟨6,by decide⟩ (.literal 0)) (by rfl)
  · exact CellImage64.decoded_slice CellImage64.image 299 (CellControlAssign64.block ⟨7,by decide⟩ (.literal 0)) (by rfl)
theorem output_code : OutputLoopsCode CellImage64.image 2989 3040 outputCallOffset outputExit outputBack := by
  refine ⟨by decide,CellImage64.loop_output_coordinates,output_site,?_⟩
  exact CellImage64.decoded_slice CellImage64.image 2989 (CellControlAssign64.block ⟨7,by decide⟩ (.literal 0)) (by rfl)

def inputImageState (n : Nat) (s : State) : State := inputLoopsState n inputOuterExit inputOuterBack inputInnerExit inputInnerBack inputCallOffset s
def outputImageState (n : Nat) (s : State) : State := outputLoopsState n outputExit outputBack outputCallOffset s

theorem input_image_at {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : InputData CellImage64.image regions origin heap base n) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 293) :
    Cps CellImage64.image regions origin (inputImageState n origin) (46*n*n+13*n+6) (48*n*n+13*n+6) ∧
    (inputImageState n origin).pc=pcAt 337 ∧ Input (inputImageState n origin) heap 6 2 n n ∧
    InputRowsInvariant origin (inputImageState n origin) heap base n n values :=
  input_loops_at data 293 3493 inputCallOffset inputOuterExit inputOuterBack inputInnerExit inputInnerBack input_code values realizes pc

theorem input_image_counters {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : InputData CellImage64.image regions origin heap base n) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 293) :
    (inputImageState n origin).getMem (slotAddress heap 6)=BitVec.ofNat 64 n ∧
    (inputImageState n origin).getMem (slotAddress heap 7)=BitVec.ofNat 64 n := by
  have result := input_image_at data values realizes pc
  exact ⟨result.2.2.1.indexValue,result.2.2.2.column data.positive⟩

theorem input_image_basis {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : InputData CellImage64.image regions origin heap base n) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 293) (matrix : Hex.Matrix Int n n)
    (encoded : ∀i j : Fin n,origin.getMem (inputAddress base n i.val j.val)=BitVec.ofInt 64 ((matrix.row i)[j]))
    (bounded : ∀i j : Fin n,|(matrix.row i)[j]|<(2:Int)^48) (i j : Fin n) :
    CellHeap64.value (inputImageState n origin) heap (CellStaging64.basis i.val j.val)=(matrix.row i)[j] := by
  have result := input_image_at data values realizes pc
  have stored := result.2.2.2.realizes (CellStaging64.basis i.val j.val)
    (basis_placed i.val j.val (by have small:=data.cutoff;omega) (by have small:=data.cutoff;omega))
  rw [stored.2,inputRows_basis _ n n i.val j.val values data.cutoff (by have small:=data.cutoff;omega),
    if_pos ⟨i.isLt,j.isLt⟩]
  exact inputValues_encoded origin base matrix encoded bounded i j

theorem output_image_at {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData CellImage64.image regions origin heap base n) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 2989) :
    Cps CellImage64.image regions origin (outputImageState n origin)
      (outputSteps n outputBack outputCallOffset origin) (outputCyclesTotal n outputBack outputCallOffset origin) ∧
    (outputImageState n origin).pc=pcAt 3019 ∧ Input (outputImageState n origin) heap 7 2 n n ∧
    OutputInvariant origin (outputImageState n origin) heap base n values :=
  output_loops_at data 2989 3040 outputCallOffset outputExit outputBack output_code values realizes pc

theorem output_image_words {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData CellImage64.image regions origin heap base n) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 2989) (j : Fin n) :
    (outputImageState n origin).getMem (outputAddress base j.val)=BitVec.ofInt 64 (values (CellStaging64.basis 0 j.val)) :=
  (output_image_at data values realizes pc).2.2.2.word data j
theorem output_image_integers {regions : Option MemoryRegions} {origin : State} {heap base n : Nat}
    (data : OutputData CellImage64.image regions origin heap base n) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 2989) (j : Fin n)
    (bounded : |values (CellStaging64.basis 0 j.val)|<(2:Int)^38) :
    ((outputImageState n origin).getMem (outputAddress base j.val)).toInt=values (CellStaging64.basis 0 j.val) :=
  (output_image_at data values realizes pc).2.2.2.integer data j bounded

end HermiteSVP.Lll.CellIo64.Loops
