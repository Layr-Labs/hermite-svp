import Submission.CellImage64
import Submission.CellClear64Complete
import Submission.CellSetSmall64
import Submission.Digit32InputWordSafety
import Submission.Digit32OutputWord
import Submission.Digit32CellCopyComplete
import Submission.Digit32MultiplyComplete
import Submission.Digit32SignedAddCallable
import Submission.Digit32FloorComplete
import Submission.CellNegative64

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 2000000
namespace HermiteSVP.Lll.CellImage64
open RiscvZkvm.Rv64 Riscv RiscvCandidate

theorem fragment_of_slice (whole : Image) (start count : Nat) (code : List (BitVec 32))
    (slice : (whole.code.drop start).take count=code) :
    ∀i<count,whole.code[start+i]?=code[i]? := by
  intro i hi
  have entry := congrArg (fun words : List (BitVec 32) => words[i]?) slice
  simpa only [List.getElem?_take_of_lt hi,List.getElem?_drop] using entry

theorem cell_set_small_slice : (image.code.drop 3025).take 4=CellSetSmall64.image.code := rfl
theorem cell_set_small_placed : ∀i<4,image.code[3025+i]?=CellSetSmall64.image.code[i]? :=
  fragment_of_slice image 3025 4 CellSetSmall64.image.code cell_set_small_slice
theorem cell_set_small_return : (image.code[3029]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)) := rfl

theorem digit32_input_slice : (image.code.drop 3493).take 14=Digit32InputWord.image.code := rfl
theorem digit32_input_placed : ∀i<14,image.code[3493+i]?=Digit32InputWord.image.code[i]? :=
  fragment_of_slice image 3493 14 Digit32InputWord.image.code digit32_input_slice
theorem digit32_input_return : (image.code[3507]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)) := rfl

theorem digit32_output_slice : (image.code.drop 3040).take 11=Digit32OutputWord.image.code := rfl
theorem digit32_output_placed : ∀i<11,image.code[3040+i]?=Digit32OutputWord.image.code[i]? :=
  fragment_of_slice image 3040 11 Digit32OutputWord.image.code digit32_output_slice
theorem digit32_output_return : (image.code[3051]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)) := rfl

theorem digit32_copy_slice : (image.code.drop 3052).take 12=Digit32CellCopy.image.code := rfl
theorem digit32_copy_placed : ∀i<12,image.code[3052+i]?=Digit32CellCopy.image.code[i]? :=
  fragment_of_slice image 3052 12 Digit32CellCopy.image.code digit32_copy_slice
theorem digit32_copy_return : (image.code[3064]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)) := rfl

theorem digit32_mul_slice : (image.code.drop 3065).take 53=Digit32FullMultiply.image.code := rfl
theorem digit32_mul_placed : ∀i<53,image.code[3065+i]?=Digit32FullMultiply.image.code[i]? :=
  fragment_of_slice image 3065 53 Digit32FullMultiply.image.code digit32_mul_slice
theorem digit32_mul_return : (image.code[3118]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)) := rfl

theorem digit32_add_slice : (image.code.drop 3119).take 121=Digit32SignedAdd.image.code := rfl
theorem digit32_add_placed : ∀i<121,image.code[3119+i]?=Digit32SignedAdd.image.code[i]? :=
  fragment_of_slice image 3119 121 Digit32SignedAdd.image.code digit32_add_slice
theorem digit32_add_return : (image.code[3240]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)) := rfl

theorem digit32_floor_slice : (image.code.drop 3241).take 251=Digit32Floor.image.code := rfl
theorem digit32_floor_placed : ∀i<251,image.code[3241+i]?=Digit32Floor.image.code[i]? :=
  fragment_of_slice image 3241 251 Digit32Floor.image.code digit32_floor_slice
theorem digit32_floor_return : (image.code[3492]?).bind decodeInstruction=some (.base (.JALR .x0 .x1 0)) := rfl

theorem clear_slice : (image.code.drop 7).take 230=CellClear64.allImage.code := rfl
theorem clear_placed : ∀i<230,image.code[7+i]?=CellClear64.allImage.code[i]? :=
  fragment_of_slice image 7 230 CellClear64.allImage.code clear_slice

theorem size_negative_slice : (image.code.drop 1215).take 7=CellNegative64.image.code := rfl
theorem size_negative_placed : ∀i<7,image.code[1215+i]?=CellNegative64.image.code[i]? :=
  fragment_of_slice image 1215 7 CellNegative64.image.code size_negative_slice

theorem lovasz_negative_slice : (image.code.drop 2068).take 7=CellNegative64.image.code := rfl
theorem lovasz_negative_placed : ∀i<7,image.code[2068+i]?=CellNegative64.image.code[i]? :=
  fragment_of_slice image 2068 7 CellNegative64.image.code lovasz_negative_slice

end HermiteSVP.Lll.CellImage64
