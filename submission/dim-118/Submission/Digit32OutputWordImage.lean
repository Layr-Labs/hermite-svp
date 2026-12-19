import Submission.Digit32SignedAddRuns

namespace HermiteSVP.Lll.Digit32OutputWord
open Riscv RiscvZkvm.Rv64
def image : Image := {code := [0xff093103,0x100193,0x93203,0x310863,0x893103,0x2011113,0x220233,0xff893103,0x10463,0x40400233,0x4a3023],data := []}
theorem image_length : image.code.length=11 := rfl
end HermiteSVP.Lll.Digit32OutputWord
