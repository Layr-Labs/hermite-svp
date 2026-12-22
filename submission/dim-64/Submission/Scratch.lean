import Submission.Copy
open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter
namespace HermiteSVP.FirstColumnCopy
example : image.code[92 + 0]? = some 0x00853403 := by decide
example : decodeInstruction 0x00853403 = some (row5InstrN (0 / 5) (0 % 5)) := by rfl
example : (image.code[92]?.bind decodeInstruction) = some (row5InstrN (0 / 5) (0 % 5)) := by
  refine ⟨0x00853403, by decide, rfl⟩
example : (image.code[92 + 5]?.bind decodeInstruction) = some (row5InstrN (5 / 5) (5 % 5)) := by
  refine ⟨0x650533, by decide, rfl⟩
example : (image.code[100]?.bind decodeInstruction) = some (row5InstrN (8 / 5) (8 % 5)) := by
  refine ⟨0x00695bc23, by decide, rfl⟩
end HermiteSVP.FirstColumnCopy
