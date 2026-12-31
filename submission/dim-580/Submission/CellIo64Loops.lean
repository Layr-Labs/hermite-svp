import Submission.CellIo64InputRows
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

theorem input_site : InputCode CellImage64.image 305 3493 inputCallOffset := by
  refine ⟨by decide,by decide,?_,by rfl,CellImage64.digit32_input_return,?_,by rfl⟩
  exact CellImage64.decoded_slice CellImage64.image 305 inputPrefixBlock (by rfl)
  exact ⟨CellImage64.decoded_slice CellImage64.image 3493 WideInput.prepare (by rfl),
    CellImage64.decoded_slice CellImage64.image 3511 WideInput.body (by rfl),rfl,rfl⟩
theorem input_code : InputLoopsCode CellImage64.image 293 3493 inputCallOffset inputOuterExit inputOuterBack inputInnerExit inputInnerBack := by
  refine ⟨by decide,CellImage64.loop_input_rows,CellImage64.loop_input_coordinates,input_site,?_,?_⟩
  · exact CellImage64.decoded_slice CellImage64.image 293 (CellControlAssign64.block ⟨6,by decide⟩ (.literal 0)) (by rfl)
  · exact CellImage64.decoded_slice CellImage64.image 299 (CellControlAssign64.block ⟨7,by decide⟩ (.literal 0)) (by rfl)
def inputImageState (n limbs : Nat) (s : State) : State := inputLoopsState n limbs inputOuterExit inputOuterBack inputInnerExit inputInnerBack inputCallOffset s

theorem input_image_at {regions : Option MemoryRegions} {origin : State} {heap base n limbs : Nat}
    (data : InputData CellImage64.image regions origin heap base n limbs) (values : Heap)
    (realizes : Realizes origin heap values) (pc : origin.pc=pcAt 293) :
    Cps CellImage64.image regions origin (inputImageState n limbs origin) ((51+19*limbs)*n*n+13*n+6) ((58+20*limbs)*n*n+13*n+6) ∧
    (inputImageState n limbs origin).pc=pcAt 337 ∧ Input (inputImageState n limbs origin) heap 6 2 n n ∧
    InputRowsInvariant origin (inputImageState n limbs origin) heap base n limbs n values :=
  input_loops_at data 293 3493 inputCallOffset inputOuterExit inputOuterBack inputInnerExit inputInnerBack input_code values realizes pc

end HermiteSVP.Lll.CellIo64.Loops
