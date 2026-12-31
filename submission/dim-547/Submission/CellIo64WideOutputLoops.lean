import Submission.CellIo64OutputComplete
import Submission.CellImage64Loops
import Submission.CellImage64Decoded

set_option autoImplicit false
set_option maxHeartbeats 2000000
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellIo64.Loops
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic CellLayout64 CellHeap64 CellControl64 ControlLoop64

def outputCallOffset : BitVec 21 := BitVec.ofNat 21 2072
def outputExit : BitVec 21 := BitVec.ofNat 21 100
def outputBack : BitVec 21 := BitVec.ofNat 21 2097044

theorem output_site : OutputCode CellImage64.image 2995 3532 outputCallOffset := by
  refine ⟨by decide,by decide,?_,by rfl,by rfl,?_,by rfl⟩
  · exact CellImage64.decoded_slice CellImage64.image 2995 outputPrefixBlock (by rfl)
  · exact CellImage64.fragment_of_slice CellImage64.image 3532 29 WideOutput.image.code (by rfl)

theorem output_code : OutputLoopsCode CellImage64.image 2989 3532 outputCallOffset outputExit outputBack := by
  refine ⟨by decide,CellImage64.loop_output_coordinates,output_site,?_⟩
  exact CellImage64.decoded_slice CellImage64.image 2989 (CellControlAssign64.block ⟨7,by decide⟩ (.literal 0)) (by rfl)

end HermiteSVP.Lll.CellIo64.Loops
