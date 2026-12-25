import Submission.Digit32SignedAddRuns

namespace HermiteSVP.Lll.Digit32CellCopy
open Riscv RiscvZkvm.Rv64
def image : Image := {code := [0xff093a83,0xff893183,0xff5a3823,0xfe3a3c23,0xa0993,0x93103,0x2a3023,0x890913,0x8a0a13,0xfffa8a93,0xfe0a96e3,0x98a13],data := []}
theorem image_length : image.code.length=12 := rfl
end HermiteSVP.Lll.Digit32CellCopy
