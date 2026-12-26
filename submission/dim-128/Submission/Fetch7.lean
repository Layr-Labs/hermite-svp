import Submission.Code

/-! Decoded RV64IM instruction lemmas [3500..3522]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_3500 : (image.code[3500]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (8 : BitVec 12))) := by rw [root_getElem?_eq 3500 (by unfold codeLen; omega)]; rfl
theorem dec_3501 : (image.code[3501]?).bind decodeInstruction = some (.base (.JAL .x0 (2097064 : BitVec 21))) := by rw [root_getElem?_eq 3501 (by unfold codeLen; omega)]; rfl
theorem dec_3502 : (image.code[3502]?).bind decodeInstruction = some (.base (.SD .x21 .x0 (64 : BitVec 12))) := by rw [root_getElem?_eq 3502 (by unfold codeLen; omega)]; rfl
theorem dec_3503 : (image.code[3503]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 3503 (by unfold codeLen; omega)]; rfl
theorem dec_3504 : (image.code[3504]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (64 : BitVec 13))) := by rw [root_getElem?_eq 3504 (by unfold codeLen; omega)]; rfl
theorem dec_3505 : (image.code[3505]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (104 : BitVec 12))) := by rw [root_getElem?_eq 3505 (by unfold codeLen; omega)]; rfl
theorem dec_3506 : (image.code[3506]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x6)) := by rw [root_getElem?_eq 3506 (by unfold codeLen; omega)]; rfl
theorem dec_3507 : (image.code[3507]?).bind decodeInstruction = some (.base (.SLLI .x7 .x7 (3 : BitVec 6))) := by rw [root_getElem?_eq 3507 (by unfold codeLen; omega)]; rfl
theorem dec_3508 : (image.code[3508]?).bind decodeInstruction = some (.base (.LD .x28 .x21 (120 : BitVec 12))) := by rw [root_getElem?_eq 3508 (by unfold codeLen; omega)]; rfl
theorem dec_3509 : (image.code[3509]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x7)) := by rw [root_getElem?_eq 3509 (by unfold codeLen; omega)]; rfl
theorem dec_3510 : (image.code[3510]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (80 : BitVec 12))) := by rw [root_getElem?_eq 3510 (by unfold codeLen; omega)]; rfl
theorem dec_3511 : (image.code[3511]?).bind decodeInstruction = some (.base (.MUL .x29 .x5 .x29)) := by rw [root_getElem?_eq 3511 (by unfold codeLen; omega)]; rfl
theorem dec_3512 : (image.code[3512]?).bind decodeInstruction = some (.base (.ADD .x11 .x19 .x29)) := by rw [root_getElem?_eq 3512 (by unfold codeLen; omega)]; rfl
theorem dec_3513 : (image.code[3513]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 3513 (by unfold codeLen; omega)]; rfl
theorem dec_3514 : (image.code[3514]?).bind decodeInstruction = some (.base (.ADDI .x13 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 3514 (by unfold codeLen; omega)]; rfl
theorem dec_3515 : (image.code[3515]?).bind decodeInstruction = some (.base (.JAL .x1 (2086184 : BitVec 21))) := by rw [root_getElem?_eq 3515 (by unfold codeLen; omega)]; rfl
theorem dec_3516 : (image.code[3516]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 3516 (by unfold codeLen; omega)]; rfl
theorem dec_3517 : (image.code[3517]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 3517 (by unfold codeLen; omega)]; rfl
theorem dec_3518 : (image.code[3518]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 3518 (by unfold codeLen; omega)]; rfl
theorem dec_3519 : (image.code[3519]?).bind decodeInstruction = some (.base (.JAL .x0 (2097088 : BitVec 21))) := by rw [root_getElem?_eq 3519 (by unfold codeLen; omega)]; rfl
theorem dec_3520 : (image.code[3520]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3520 (by unfold codeLen; omega)]; rfl
theorem dec_3521 : (image.code[3521]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3521 (by unfold codeLen; omega)]; rfl
theorem dec_3522 : (image.code[3522]?).bind decodeInstruction = some (.base (.ECALL)) := by rw [root_getElem?_eq 3522 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
