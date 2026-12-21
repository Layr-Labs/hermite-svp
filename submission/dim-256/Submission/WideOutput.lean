import Submission.Digit32OutputWord
import Submission.ControlLoop64Execution
import Submission.CellIo64Geometry

set_option autoImplicit false
namespace HermiteSVP.Lll.WideOutput
open RiscvZkvm.Rv64 Riscv RiscvCandidate WordArithmetic ControlLoop64 Digit32MemorySplice

def image : Image := {code := [0x8eb103,0x402e81b3,0x3e1d1b3,0x402a0233,0x325213,0x2320233,0x220233,0x3202b3,0xff093303,0xff893383,0x40700433,0x90493,0x513,0x593,0x657e63,0x4b583,0x150613,0x667863,0x84b603,0x2061613,0xc5e5b3,0x85c5b3,0x758633,0xb633b3,0xc23023,0x820213,0x1048493,0x250513,0xfc5212e3],data := []}
def Placed (whole : Image) (leaf : Nat) : Prop := ∀i<29,whole.code[leaf+i]?=image.code[i]?

end HermiteSVP.Lll.WideOutput
