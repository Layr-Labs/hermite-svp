import Submission.CellTest64
import Submission.CellImage64Decoded
import Submission.CellMachineCall64

set_option autoImplicit false
set_option maxRecDepth 16384
namespace HermiteSVP.Lll.CellImage64
open RiscvZkvm.Rv64 Riscv RiscvCandidate CellMachineCall64

def sizeTest : Operand := ⟨.wide,.scalar (.literal 2)⟩
def lovaszTest : Operand := ⟨.wide,.scalar (.literal 3)⟩

theorem size_test_code : CellTest64.Code image 1203 sizeTest := by
  constructor
  · decide
  · exact decoded_slice image 1203 (CellIndex64.pointerBlock sizeTest.index sizeTest.kind .destination) (by rfl)
  · exact size_negative_placed

theorem lovasz_test_code : CellTest64.Code image 2056 lovaszTest := by
  constructor
  · decide
  · exact decoded_slice image 2056 (CellIndex64.pointerBlock lovaszTest.index lovaszTest.kind .destination) (by rfl)
  · exact lovasz_negative_placed

def call_1165 : Call := .abs ⟨.wide,.scalar (.literal 1)⟩
theorem call_1165_steps : call_1165.steps=12 := rfl
theorem call_1165_site : call_1165.Site image 1153 := by
  constructor
  · decide
  · exact decoded_slice image 1153 call_1165.block (by rfl)
  · exact ⟨by decide,by rfl⟩

end HermiteSVP.Lll.CellImage64
