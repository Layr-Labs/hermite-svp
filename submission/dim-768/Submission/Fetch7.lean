import Submission.Code

/-! Decoded RV64IM instruction lemmas [3500..3827]. -/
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
theorem dec_3523 : (image.code[3523]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (999 : BitVec 12))) := by rw [root_getElem?_eq 3523 (by unfold codeLen; omega)]; rfl
theorem dec_3524 : (image.code[3524]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (192 : BitVec 12))) := by rw [root_getElem?_eq 3524 (by unfold codeLen; omega)]; rfl
theorem dec_3525 : (image.code[3525]?).bind decodeInstruction = some (.base (.BEQ .x7 .x0 (24 : BitVec 13))) := by rw [root_getElem?_eq 3525 (by unfold codeLen; omega)]; rfl
theorem dec_3526 : (image.code[3526]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (288 : BitVec 12))) := by rw [root_getElem?_eq 3526 (by unfold codeLen; omega)]; rfl
theorem dec_3527 : (image.code[3527]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3527 (by unfold codeLen; omega)]; rfl
theorem dec_3528 : (image.code[3528]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 3528 (by unfold codeLen; omega)]; rfl
theorem dec_3529 : (image.code[3529]?).bind decodeInstruction = some (.base (.BLT .x5 .x6 (8 : BitVec 13))) := by rw [root_getElem?_eq 3529 (by unfold codeLen; omega)]; rfl
theorem dec_3530 : (image.code[3530]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (953 : BitVec 12))) := by rw [root_getElem?_eq 3530 (by unfold codeLen; omega)]; rfl
theorem dec_3531 : (image.code[3531]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 3531 (by unfold codeLen; omega)]; rfl
theorem dec_3532 : (image.code[3532]?).bind decodeInstruction = some (.base (.JAL .x0 (832 : BitVec 21))) := by rw [root_getElem?_eq 3532 (by unfold codeLen; omega)]; rfl
theorem dec_3533 : (image.code[3533]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 3533 (by unfold codeLen; omega)]; rfl
theorem dec_3534 : (image.code[3534]?).bind decodeInstruction = some (.base (.BLT .x28 .x29 (20 : BitVec 13))) := by rw [root_getElem?_eq 3534 (by unfold codeLen; omega)]; rfl
theorem dec_3535 : (image.code[3535]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 3535 (by unfold codeLen; omega)]; rfl
theorem dec_3536 : (image.code[3536]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (85 : BitVec 12))) := by rw [root_getElem?_eq 3536 (by unfold codeLen; omega)]; rfl
theorem dec_3537 : (image.code[3537]?).bind decodeInstruction = some (.base (.BLT .x28 .x29 (8 : BitVec 13))) := by rw [root_getElem?_eq 3537 (by unfold codeLen; omega)]; rfl
theorem dec_3538 : (image.code[3538]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (84 : BitVec 12))) := by rw [root_getElem?_eq 3538 (by unfold codeLen; omega)]; rfl
theorem dec_3539 : (image.code[3539]?).bind decodeInstruction = some (.base (.JALR .x0 .x3 (0 : BitVec 12))) := by rw [root_getElem?_eq 3539 (by unfold codeLen; omega)]; rfl
theorem dec_3540 : (image.code[3540]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1280 : BitVec 12))) := by rw [root_getElem?_eq 3540 (by unfold codeLen; omega)]; rfl
theorem dec_3541 : (image.code[3541]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1280 : BitVec 12))) := by rw [root_getElem?_eq 3541 (by unfold codeLen; omega)]; rfl
theorem dec_3542 : (image.code[3542]?).bind decodeInstruction = some (.base (.JALR .x0 .x3 (0 : BitVec 12))) := by rw [root_getElem?_eq 3542 (by unfold codeLen; omega)]; rfl
theorem dec_3543 : (image.code[3543]?).bind decodeInstruction = some (.base (.ADDI .x3 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 3543 (by unfold codeLen; omega)]; rfl
theorem dec_3544 : (image.code[3544]?).bind decodeInstruction = some (.base (.JAL .x1 (2083508 : BitVec 21))) := by rw [root_getElem?_eq 3544 (by unfold codeLen; omega)]; rfl
theorem dec_3545 : (image.code[3545]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 3545 (by unfold codeLen; omega)]; rfl
theorem dec_3546 : (image.code[3546]?).bind decodeInstruction = some (.base (.LD .x14 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 3546 (by unfold codeLen; omega)]; rfl
theorem dec_3547 : (image.code[3547]?).bind decodeInstruction = some (.base (.LD .x15 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 3547 (by unfold codeLen; omega)]; rfl
theorem dec_3548 : (image.code[3548]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3548 (by unfold codeLen; omega)]; rfl
theorem dec_3549 : (image.code[3549]?).bind decodeInstruction = some (.base (.MUL .x14 .x14 .x18)) := by rw [root_getElem?_eq 3549 (by unfold codeLen; omega)]; rfl
theorem dec_3550 : (image.code[3550]?).bind decodeInstruction = some (.base (.ADD .x14 .x23 .x14)) := by rw [root_getElem?_eq 3550 (by unfold codeLen; omega)]; rfl
theorem dec_3551 : (image.code[3551]?).bind decodeInstruction = some (.base (.ADDI .x16 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3551 (by unfold codeLen; omega)]; rfl
theorem dec_3552 : (image.code[3552]?).bind decodeInstruction = some (.base (.ADDI .x17 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3552 (by unfold codeLen; omega)]; rfl
theorem dec_3553 : (image.code[3553]?).bind decodeInstruction = some (.base (.ADDI .x2 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3553 (by unfold codeLen; omega)]; rfl
theorem dec_3554 : (image.code[3554]?).bind decodeInstruction = some (.base (.ADDI .x4 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3554 (by unfold codeLen; omega)]; rfl
theorem dec_3555 : (image.code[3555]?).bind decodeInstruction = some (.base (.ADDI .x5 .x9 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3555 (by unfold codeLen; omega)]; rfl
theorem dec_3556 : (image.code[3556]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 3556 (by unfold codeLen; omega)]; rfl
theorem dec_3557 : (image.code[3557]?).bind decodeInstruction = some (.base (.ADD .x6 .x14 .x6)) := by rw [root_getElem?_eq 3557 (by unfold codeLen; omega)]; rfl
theorem dec_3558 : (image.code[3558]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 3558 (by unfold codeLen; omega)]; rfl
theorem dec_3559 : (image.code[3559]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (12 : BitVec 13))) := by rw [root_getElem?_eq 3559 (by unfold codeLen; omega)]; rfl
theorem dec_3560 : (image.code[3560]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3560 (by unfold codeLen; omega)]; rfl
theorem dec_3561 : (image.code[3561]?).bind decodeInstruction = some (.base (.BGE .x5 .x0 (8172 : BitVec 13))) := by rw [root_getElem?_eq 3561 (by unfold codeLen; omega)]; rfl
theorem dec_3562 : (image.code[3562]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3562 (by unfold codeLen; omega)]; rfl
theorem dec_3563 : (image.code[3563]?).bind decodeInstruction = some (.base (.BEQ .x5 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 3563 (by unfold codeLen; omega)]; rfl
theorem dec_3564 : (image.code[3564]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (4088 : BitVec 12))) := by rw [root_getElem?_eq 3564 (by unfold codeLen; omega)]; rfl
theorem dec_3565 : (image.code[3565]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3565 (by unfold codeLen; omega)]; rfl
theorem dec_3566 : (image.code[3566]?).bind decodeInstruction = some (.base (.ADDI .x30 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 3566 (by unfold codeLen; omega)]; rfl
theorem dec_3567 : (image.code[3567]?).bind decodeInstruction = some (.base (.SRLI .x31 .x30 (32 : BitVec 6))) := by rw [root_getElem?_eq 3567 (by unfold codeLen; omega)]; rfl
theorem dec_3568 : (image.code[3568]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (12 : BitVec 13))) := by rw [root_getElem?_eq 3568 (by unfold codeLen; omega)]; rfl
theorem dec_3569 : (image.code[3569]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (32 : BitVec 12))) := by rw [root_getElem?_eq 3569 (by unfold codeLen; omega)]; rfl
theorem dec_3570 : (image.code[3570]?).bind decodeInstruction = some (.base (.ADDI .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 3570 (by unfold codeLen; omega)]; rfl
theorem dec_3571 : (image.code[3571]?).bind decodeInstruction = some (.base (.SRLI .x31 .x30 (16 : BitVec 6))) := by rw [root_getElem?_eq 3571 (by unfold codeLen; omega)]; rfl
theorem dec_3572 : (image.code[3572]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (12 : BitVec 13))) := by rw [root_getElem?_eq 3572 (by unfold codeLen; omega)]; rfl
theorem dec_3573 : (image.code[3573]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (16 : BitVec 12))) := by rw [root_getElem?_eq 3573 (by unfold codeLen; omega)]; rfl
theorem dec_3574 : (image.code[3574]?).bind decodeInstruction = some (.base (.ADDI .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 3574 (by unfold codeLen; omega)]; rfl
theorem dec_3575 : (image.code[3575]?).bind decodeInstruction = some (.base (.SRLI .x31 .x30 (8 : BitVec 6))) := by rw [root_getElem?_eq 3575 (by unfold codeLen; omega)]; rfl
theorem dec_3576 : (image.code[3576]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (12 : BitVec 13))) := by rw [root_getElem?_eq 3576 (by unfold codeLen; omega)]; rfl
theorem dec_3577 : (image.code[3577]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (8 : BitVec 12))) := by rw [root_getElem?_eq 3577 (by unfold codeLen; omega)]; rfl
theorem dec_3578 : (image.code[3578]?).bind decodeInstruction = some (.base (.ADDI .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 3578 (by unfold codeLen; omega)]; rfl
theorem dec_3579 : (image.code[3579]?).bind decodeInstruction = some (.base (.SRLI .x31 .x30 (4 : BitVec 6))) := by rw [root_getElem?_eq 3579 (by unfold codeLen; omega)]; rfl
theorem dec_3580 : (image.code[3580]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (12 : BitVec 13))) := by rw [root_getElem?_eq 3580 (by unfold codeLen; omega)]; rfl
theorem dec_3581 : (image.code[3581]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (4 : BitVec 12))) := by rw [root_getElem?_eq 3581 (by unfold codeLen; omega)]; rfl
theorem dec_3582 : (image.code[3582]?).bind decodeInstruction = some (.base (.ADDI .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 3582 (by unfold codeLen; omega)]; rfl
theorem dec_3583 : (image.code[3583]?).bind decodeInstruction = some (.base (.SRLI .x31 .x30 (2 : BitVec 6))) := by rw [root_getElem?_eq 3583 (by unfold codeLen; omega)]; rfl
theorem dec_3584 : (image.code[3584]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (12 : BitVec 13))) := by rw [root_getElem?_eq 3584 (by unfold codeLen; omega)]; rfl
theorem dec_3585 : (image.code[3585]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (2 : BitVec 12))) := by rw [root_getElem?_eq 3585 (by unfold codeLen; omega)]; rfl
theorem dec_3586 : (image.code[3586]?).bind decodeInstruction = some (.base (.ADDI .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 3586 (by unfold codeLen; omega)]; rfl
theorem dec_3587 : (image.code[3587]?).bind decodeInstruction = some (.base (.SRLI .x31 .x30 (1 : BitVec 6))) := by rw [root_getElem?_eq 3587 (by unfold codeLen; omega)]; rfl
theorem dec_3588 : (image.code[3588]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 3588 (by unfold codeLen; omega)]; rfl
theorem dec_3589 : (image.code[3589]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (1 : BitVec 12))) := by rw [root_getElem?_eq 3589 (by unfold codeLen; omega)]; rfl
theorem dec_3590 : (image.code[3590]?).bind decodeInstruction = some (.base (.JAL .x0 (656 : BitVec 21))) := by rw [root_getElem?_eq 3590 (by unfold codeLen; omega)]; rfl
theorem dec_3591 : (image.code[3591]?).bind decodeInstruction = some (.base (.BLT .x29 .x30 (20 : BitVec 13))) := by rw [root_getElem?_eq 3591 (by unfold codeLen; omega)]; rfl
theorem dec_3592 : (image.code[3592]?).bind decodeInstruction = some (.base (.SUB .x31 .x29 .x30)) := by rw [root_getElem?_eq 3592 (by unfold codeLen; omega)]; rfl
theorem dec_3593 : (image.code[3593]?).bind decodeInstruction = some (.base (.SRL .x7 .x7 .x31)) := by rw [root_getElem?_eq 3593 (by unfold codeLen; omega)]; rfl
theorem dec_3594 : (image.code[3594]?).bind decodeInstruction = some (.base (.ANDI .x7 .x7 (255 : BitVec 12))) := by rw [root_getElem?_eq 3594 (by unfold codeLen; omega)]; rfl
theorem dec_3595 : (image.code[3595]?).bind decodeInstruction = some (.base (.JAL .x0 (28 : BitVec 21))) := by rw [root_getElem?_eq 3595 (by unfold codeLen; omega)]; rfl
theorem dec_3596 : (image.code[3596]?).bind decodeInstruction = some (.base (.SUB .x31 .x30 .x29)) := by rw [root_getElem?_eq 3596 (by unfold codeLen; omega)]; rfl
theorem dec_3597 : (image.code[3597]?).bind decodeInstruction = some (.base (.SLL .x7 .x7 .x31)) := by rw [root_getElem?_eq 3597 (by unfold codeLen; omega)]; rfl
theorem dec_3598 : (image.code[3598]?).bind decodeInstruction = some (.base (.ADDI .x30 .x29 (56 : BitVec 12))) := by rw [root_getElem?_eq 3598 (by unfold codeLen; omega)]; rfl
theorem dec_3599 : (image.code[3599]?).bind decodeInstruction = some (.base (.SRL .x28 .x28 .x30)) := by rw [root_getElem?_eq 3599 (by unfold codeLen; omega)]; rfl
theorem dec_3600 : (image.code[3600]?).bind decodeInstruction = some (.base (.OR .x7 .x7 .x28)) := by rw [root_getElem?_eq 3600 (by unfold codeLen; omega)]; rfl
theorem dec_3601 : (image.code[3601]?).bind decodeInstruction = some (.base (.ANDI .x7 .x7 (255 : BitVec 12))) := by rw [root_getElem?_eq 3601 (by unfold codeLen; omega)]; rfl
theorem dec_3602 : (image.code[3602]?).bind decodeInstruction = some (.base (.SLLI .x30 .x5 (6 : BitVec 6))) := by rw [root_getElem?_eq 3602 (by unfold codeLen; omega)]; rfl
theorem dec_3603 : (image.code[3603]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x29)) := by rw [root_getElem?_eq 3603 (by unfold codeLen; omega)]; rfl
theorem dec_3604 : (image.code[3604]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 3604 (by unfold codeLen; omega)]; rfl
theorem dec_3605 : (image.code[3605]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (256 : BitVec 12))) := by rw [root_getElem?_eq 3605 (by unfold codeLen; omega)]; rfl
theorem dec_3606 : (image.code[3606]?).bind decodeInstruction = some (.base (.SUB .x28 .x28 .x7)) := by rw [root_getElem?_eq 3606 (by unfold codeLen; omega)]; rfl
theorem dec_3607 : (image.code[3607]?).bind decodeInstruction = some (.base (.MUL .x28 .x7 .x28)) := by rw [root_getElem?_eq 3607 (by unfold codeLen; omega)]; rfl
theorem dec_3608 : (image.code[3608]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 3608 (by unfold codeLen; omega)]; rfl
theorem dec_3609 : (image.code[3609]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x29)) := by rw [root_getElem?_eq 3609 (by unfold codeLen; omega)]; rfl
theorem dec_3610 : (image.code[3610]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 3610 (by unfold codeLen; omega)]; rfl
theorem dec_3611 : (image.code[3611]?).bind decodeInstruction = some (.base (.SRLI .x28 .x28 (11 : BitVec 6))) := by rw [root_getElem?_eq 3611 (by unfold codeLen; omega)]; rfl
theorem dec_3612 : (image.code[3612]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (2 : BitVec 12))) := by rw [root_getElem?_eq 3612 (by unfold codeLen; omega)]; rfl
theorem dec_3613 : (image.code[3613]?).bind decodeInstruction = some (.base (.SLLI .x30 .x30 (8 : BitVec 6))) := by rw [root_getElem?_eq 3613 (by unfold codeLen; omega)]; rfl
theorem dec_3614 : (image.code[3614]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x7)) := by rw [root_getElem?_eq 3614 (by unfold codeLen; omega)]; rfl
theorem dec_3615 : (image.code[3615]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x28)) := by rw [root_getElem?_eq 3615 (by unfold codeLen; omega)]; rfl
theorem dec_3616 : (image.code[3616]?).bind decodeInstruction = some (.base (.ADD .x17 .x17 .x30)) := by rw [root_getElem?_eq 3616 (by unfold codeLen; omega)]; rfl
theorem dec_3617 : (image.code[3617]?).bind decodeInstruction = some (.base (.ADDI .x16 .x16 (1 : BitVec 12))) := by rw [root_getElem?_eq 3617 (by unfold codeLen; omega)]; rfl
theorem dec_3618 : (image.code[3618]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 3618 (by unfold codeLen; omega)]; rfl
theorem dec_3619 : (image.code[3619]?).bind decodeInstruction = some (.base (.BLT .x16 .x30 (152 : BitVec 13))) := by rw [root_getElem?_eq 3619 (by unfold codeLen; omega)]; rfl
theorem dec_3620 : (image.code[3620]?).bind decodeInstruction = some (.base (.ADD .x5 .x17 .x16)) := by rw [root_getElem?_eq 3620 (by unfold codeLen; omega)]; rfl
theorem dec_3621 : (image.code[3621]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 3621 (by unfold codeLen; omega)]; rfl
theorem dec_3622 : (image.code[3622]?).bind decodeInstruction = some (.base (.DIVU .x5 .x5 .x16)) := by rw [root_getElem?_eq 3622 (by unfold codeLen; omega)]; rfl
theorem dec_3623 : (image.code[3623]?).bind decodeInstruction = some (.base (.JAL .x0 (644 : BitVec 21))) := by rw [root_getElem?_eq 3623 (by unfold codeLen; omega)]; rfl
theorem dec_3624 : (image.code[3624]?).bind decodeInstruction = some (.base (.ANDI .x7 .x5 (255 : BitVec 12))) := by rw [root_getElem?_eq 3624 (by unfold codeLen; omega)]; rfl
theorem dec_3625 : (image.code[3625]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 3625 (by unfold codeLen; omega)]; rfl
theorem dec_3626 : (image.code[3626]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x7)) := by rw [root_getElem?_eq 3626 (by unfold codeLen; omega)]; rfl
theorem dec_3627 : (image.code[3627]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1025 : BitVec 12))) := by rw [root_getElem?_eq 3627 (by unfold codeLen; omega)]; rfl
theorem dec_3628 : (image.code[3628]?).bind decodeInstruction = some (.base (.ADDI .x29 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 3628 (by unfold codeLen; omega)]; rfl
theorem dec_3629 : (image.code[3629]?).bind decodeInstruction = some (.base (.SRLI .x29 .x29 (2 : BitVec 6))) := by rw [root_getElem?_eq 3629 (by unfold codeLen; omega)]; rfl
theorem dec_3630 : (image.code[3630]?).bind decodeInstruction = some (.base (.SUB .x28 .x28 .x29)) := by rw [root_getElem?_eq 3630 (by unfold codeLen; omega)]; rfl
theorem dec_3631 : (image.code[3631]?).bind decodeInstruction = some (.base (.MUL .x29 .x7 .x7)) := by rw [root_getElem?_eq 3631 (by unfold codeLen; omega)]; rfl
theorem dec_3632 : (image.code[3632]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 3632 (by unfold codeLen; omega)]; rfl
theorem dec_3633 : (image.code[3633]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x30)) := by rw [root_getElem?_eq 3633 (by unfold codeLen; omega)]; rfl
theorem dec_3634 : (image.code[3634]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 3634 (by unfold codeLen; omega)]; rfl
theorem dec_3635 : (image.code[3635]?).bind decodeInstruction = some (.base (.SRLI .x29 .x29 (10 : BitVec 6))) := by rw [root_getElem?_eq 3635 (by unfold codeLen; omega)]; rfl
theorem dec_3636 : (image.code[3636]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := by rw [root_getElem?_eq 3636 (by unfold codeLen; omega)]; rfl
theorem dec_3637 : (image.code[3637]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (31 : BitVec 12))) := by rw [root_getElem?_eq 3637 (by unfold codeLen; omega)]; rfl
theorem dec_3638 : (image.code[3638]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x16)) := by rw [root_getElem?_eq 3638 (by unfold codeLen; omega)]; rfl
theorem dec_3639 : (image.code[3639]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (296 : BitVec 12))) := by rw [root_getElem?_eq 3639 (by unfold codeLen; omega)]; rfl
theorem dec_3640 : (image.code[3640]?).bind decodeInstruction = some (.base (.MUL .x5 .x29 .x28)) := by rw [root_getElem?_eq 3640 (by unfold codeLen; omega)]; rfl
theorem dec_3641 : (image.code[3641]?).bind decodeInstruction = some (.base (.BEQ .x2 .x0 (56 : BitVec 13))) := by rw [root_getElem?_eq 3641 (by unfold codeLen; omega)]; rfl
theorem dec_3642 : (image.code[3642]?).bind decodeInstruction = some (.base (.SUB .x28 .x6 .x4)) := by rw [root_getElem?_eq 3642 (by unfold codeLen; omega)]; rfl
theorem dec_3643 : (image.code[3643]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 3643 (by unfold codeLen; omega)]; rfl
theorem dec_3644 : (image.code[3644]?).bind decodeInstruction = some (.base (.BGE .x28 .x29 (52 : BitVec 13))) := by rw [root_getElem?_eq 3644 (by unfold codeLen; omega)]; rfl
theorem dec_3645 : (image.code[3645]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (4086 : BitVec 12))) := by rw [root_getElem?_eq 3645 (by unfold codeLen; omega)]; rfl
theorem dec_3646 : (image.code[3646]?).bind decodeInstruction = some (.base (.BLT .x28 .x29 (36 : BitVec 13))) := by rw [root_getElem?_eq 3646 (by unfold codeLen; omega)]; rfl
theorem dec_3647 : (image.code[3647]?).bind decodeInstruction = some (.base (.BLT .x28 .x0 (16 : BitVec 13))) := by rw [root_getElem?_eq 3647 (by unfold codeLen; omega)]; rfl
theorem dec_3648 : (image.code[3648]?).bind decodeInstruction = some (.base (.SLL .x30 .x5 .x28)) := by rw [root_getElem?_eq 3648 (by unfold codeLen; omega)]; rfl
theorem dec_3649 : (image.code[3649]?).bind decodeInstruction = some (.base (.BLTU .x30 .x2 (24 : BitVec 13))) := by rw [root_getElem?_eq 3649 (by unfold codeLen; omega)]; rfl
theorem dec_3650 : (image.code[3650]?).bind decodeInstruction = some (.base (.JAL .x0 (28 : BitVec 21))) := by rw [root_getElem?_eq 3650 (by unfold codeLen; omega)]; rfl
theorem dec_3651 : (image.code[3651]?).bind decodeInstruction = some (.base (.SUB .x28 .x0 .x28)) := by rw [root_getElem?_eq 3651 (by unfold codeLen; omega)]; rfl
theorem dec_3652 : (image.code[3652]?).bind decodeInstruction = some (.base (.SLL .x30 .x2 .x28)) := by rw [root_getElem?_eq 3652 (by unfold codeLen; omega)]; rfl
theorem dec_3653 : (image.code[3653]?).bind decodeInstruction = some (.base (.BLTU .x5 .x30 (8 : BitVec 13))) := by rw [root_getElem?_eq 3653 (by unfold codeLen; omega)]; rfl
theorem dec_3654 : (image.code[3654]?).bind decodeInstruction = some (.base (.JAL .x0 (12 : BitVec 21))) := by rw [root_getElem?_eq 3654 (by unfold codeLen; omega)]; rfl
theorem dec_3655 : (image.code[3655]?).bind decodeInstruction = some (.base (.ADDI .x2 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 3655 (by unfold codeLen; omega)]; rfl
theorem dec_3656 : (image.code[3656]?).bind decodeInstruction = some (.base (.ADDI .x4 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 3656 (by unfold codeLen; omega)]; rfl
theorem dec_3657 : (image.code[3657]?).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x18)) := by rw [root_getElem?_eq 3657 (by unfold codeLen; omega)]; rfl
theorem dec_3658 : (image.code[3658]?).bind decodeInstruction = some (.base (.BLT .x16 .x15 (7780 : BitVec 13))) := by rw [root_getElem?_eq 3658 (by unfold codeLen; omega)]; rfl
theorem dec_3659 : (image.code[3659]?).bind decodeInstruction = some (.base (.BEQ .x2 .x0 (124 : BitVec 13))) := by rw [root_getElem?_eq 3659 (by unfold codeLen; omega)]; rfl
theorem dec_3660 : (image.code[3660]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (22 : BitVec 12))) := by rw [root_getElem?_eq 3660 (by unfold codeLen; omega)]; rfl
theorem dec_3661 : (image.code[3661]?).bind decodeInstruction = some (.base (.BLTU .x4 .x28 (116 : BitVec 13))) := by rw [root_getElem?_eq 3661 (by unfold codeLen; omega)]; rfl
theorem dec_3662 : (image.code[3662]?).bind decodeInstruction = some (.base (.SUB .x4 .x4 .x28)) := by rw [root_getElem?_eq 3662 (by unfold codeLen; omega)]; rfl
theorem dec_3663 : (image.code[3663]?).bind decodeInstruction = some (.base (.SRLI .x14 .x4 (6 : BitVec 6))) := by rw [root_getElem?_eq 3663 (by unfold codeLen; omega)]; rfl
theorem dec_3664 : (image.code[3664]?).bind decodeInstruction = some (.base (.ANDI .x15 .x4 (63 : BitVec 12))) := by rw [root_getElem?_eq 3664 (by unfold codeLen; omega)]; rfl
theorem dec_3665 : (image.code[3665]?).bind decodeInstruction = some (.base (.ADDI .x28 .x14 (1 : BitVec 12))) := by rw [root_getElem?_eq 3665 (by unfold codeLen; omega)]; rfl
theorem dec_3666 : (image.code[3666]?).bind decodeInstruction = some (.base (.BGEU .x28 .x9 (96 : BitVec 13))) := by rw [root_getElem?_eq 3666 (by unfold codeLen; omega)]; rfl
theorem dec_3667 : (image.code[3667]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 3667 (by unfold codeLen; omega)]; rfl
theorem dec_3668 : (image.code[3668]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 3668 (by unfold codeLen; omega)]; rfl
theorem dec_3669 : (image.code[3669]?).bind decodeInstruction = some (.base (.JAL .x1 (2082840 : BitVec 21))) := by rw [root_getElem?_eq 3669 (by unfold codeLen; omega)]; rfl
theorem dec_3670 : (image.code[3670]?).bind decodeInstruction = some (.base (.SLLI .x5 .x14 (3 : BitVec 6))) := by rw [root_getElem?_eq 3670 (by unfold codeLen; omega)]; rfl
theorem dec_3671 : (image.code[3671]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 3671 (by unfold codeLen; omega)]; rfl
theorem dec_3672 : (image.code[3672]?).bind decodeInstruction = some (.base (.SLL .x6 .x2 .x15)) := by rw [root_getElem?_eq 3672 (by unfold codeLen; omega)]; rfl
theorem dec_3673 : (image.code[3673]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 3673 (by unfold codeLen; omega)]; rfl
theorem dec_3674 : (image.code[3674]?).bind decodeInstruction = some (.base (.BEQ .x15 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 3674 (by unfold codeLen; omega)]; rfl
theorem dec_3675 : (image.code[3675]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (64 : BitVec 12))) := by rw [root_getElem?_eq 3675 (by unfold codeLen; omega)]; rfl
theorem dec_3676 : (image.code[3676]?).bind decodeInstruction = some (.base (.SUB .x7 .x7 .x15)) := by rw [root_getElem?_eq 3676 (by unfold codeLen; omega)]; rfl
theorem dec_3677 : (image.code[3677]?).bind decodeInstruction = some (.base (.SRL .x6 .x2 .x7)) := by rw [root_getElem?_eq 3677 (by unfold codeLen; omega)]; rfl
theorem dec_3678 : (image.code[3678]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (8 : BitVec 12))) := by rw [root_getElem?_eq 3678 (by unfold codeLen; omega)]; rfl
theorem dec_3679 : (image.code[3679]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 3679 (by unfold codeLen; omega)]; rfl
theorem dec_3680 : (image.code[3680]?).bind decodeInstruction = some (.base (.LD .x14 .x5 (112 : BitVec 12))) := by rw [root_getElem?_eq 3680 (by unfold codeLen; omega)]; rfl
theorem dec_3681 : (image.code[3681]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 3681 (by unfold codeLen; omega)]; rfl
theorem dec_3682 : (image.code[3682]?).bind decodeInstruction = some (.base (.ADDI .x11 .x14 (0 : BitVec 12))) := by rw [root_getElem?_eq 3682 (by unfold codeLen; omega)]; rfl
theorem dec_3683 : (image.code[3683]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 3683 (by unfold codeLen; omega)]; rfl
theorem dec_3684 : (image.code[3684]?).bind decodeInstruction = some (.base (.JAL .x1 (2083244 : BitVec 21))) := by rw [root_getElem?_eq 3684 (by unfold codeLen; omega)]; rfl
theorem dec_3685 : (image.code[3685]?).bind decodeInstruction = some (.base (.BGE .x10 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 3685 (by unfold codeLen; omega)]; rfl
theorem dec_3686 : (image.code[3686]?).bind decodeInstruction = some (.base (.ADDI .x10 .x14 (0 : BitVec 12))) := by rw [root_getElem?_eq 3686 (by unfold codeLen; omega)]; rfl
theorem dec_3687 : (image.code[3687]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 3687 (by unfold codeLen; omega)]; rfl
theorem dec_3688 : (image.code[3688]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 3688 (by unfold codeLen; omega)]; rfl
theorem dec_3689 : (image.code[3689]?).bind decodeInstruction = some (.base (.JAL .x1 (2082792 : BitVec 21))) := by rw [root_getElem?_eq 3689 (by unfold codeLen; omega)]; rfl
theorem dec_3690 : (image.code[3690]?).bind decodeInstruction = some (.base (.JALR .x0 .x3 (0 : BitVec 12))) := by rw [root_getElem?_eq 3690 (by unfold codeLen; omega)]; rfl
theorem dec_3691 : (image.code[3691]?).bind decodeInstruction = some (.base (.JAL .x3 (2090016 : BitVec 21))) := by rw [root_getElem?_eq 3691 (by unfold codeLen; omega)]; rfl
theorem dec_3692 : (image.code[3692]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (192 : BitVec 12))) := by rw [root_getElem?_eq 3692 (by unfold codeLen; omega)]; rfl
theorem dec_3693 : (image.code[3693]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 3693 (by unfold codeLen; omega)]; rfl
theorem dec_3694 : (image.code[3694]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (272 : BitVec 12))) := by rw [root_getElem?_eq 3694 (by unfold codeLen; omega)]; rfl
theorem dec_3695 : (image.code[3695]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (12 : BitVec 13))) := by rw [root_getElem?_eq 3695 (by unfold codeLen; omega)]; rfl
theorem dec_3696 : (image.code[3696]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (64 : BitVec 12))) := by rw [root_getElem?_eq 3696 (by unfold codeLen; omega)]; rfl
theorem dec_3697 : (image.code[3697]?).bind decodeInstruction = some (.base (.JAL .x0 (2086296 : BitVec 21))) := by rw [root_getElem?_eq 3697 (by unfold codeLen; omega)]; rfl
theorem dec_3698 : (image.code[3698]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3698 (by unfold codeLen; omega)]; rfl
theorem dec_3699 : (image.code[3699]?).bind decodeInstruction = some (.base (.JAL .x0 (2086232 : BitVec 21))) := by rw [root_getElem?_eq 3699 (by unfold codeLen; omega)]; rfl
theorem dec_3700 : (image.code[3700]?).bind decodeInstruction = some (.base (.ADDI .x7 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 3700 (by unfold codeLen; omega)]; rfl
theorem dec_3701 : (image.code[3701]?).bind decodeInstruction = some (.base (.JAL .x3 (2089976 : BitVec 21))) := by rw [root_getElem?_eq 3701 (by unfold codeLen; omega)]; rfl
theorem dec_3702 : (image.code[3702]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (192 : BitVec 12))) := by rw [root_getElem?_eq 3702 (by unfold codeLen; omega)]; rfl
theorem dec_3703 : (image.code[3703]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (12 : BitVec 13))) := by rw [root_getElem?_eq 3703 (by unfold codeLen; omega)]; rfl
theorem dec_3704 : (image.code[3704]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (280 : BitVec 12))) := by rw [root_getElem?_eq 3704 (by unfold codeLen; omega)]; rfl
theorem dec_3705 : (image.code[3705]?).bind decodeInstruction = some (.base (.JAL .x0 (8 : BitVec 21))) := by rw [root_getElem?_eq 3705 (by unfold codeLen; omega)]; rfl
theorem dec_3706 : (image.code[3706]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (0 : BitVec 12))) := by rw [root_getElem?_eq 3706 (by unfold codeLen; omega)]; rfl
theorem dec_3707 : (image.code[3707]?).bind decodeInstruction = some (.base (.BLT .x7 .x6 (8 : BitVec 13))) := by rw [root_getElem?_eq 3707 (by unfold codeLen; omega)]; rfl
theorem dec_3708 : (image.code[3708]?).bind decodeInstruction = some (.base (.JAL .x0 (2087596 : BitVec 21))) := by rw [root_getElem?_eq 3708 (by unfold codeLen; omega)]; rfl
theorem dec_3709 : (image.code[3709]?).bind decodeInstruction = some (.base (.JAL .x0 (2086256 : BitVec 21))) := by rw [root_getElem?_eq 3709 (by unfold codeLen; omega)]; rfl
theorem dec_3710 : (image.code[3710]?).bind decodeInstruction = some (.base (.JAL .x3 (2089940 : BitVec 21))) := by rw [root_getElem?_eq 3710 (by unfold codeLen; omega)]; rfl
theorem dec_3711 : (image.code[3711]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (192 : BitVec 12))) := by rw [root_getElem?_eq 3711 (by unfold codeLen; omega)]; rfl
theorem dec_3712 : (image.code[3712]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 3712 (by unfold codeLen; omega)]; rfl
theorem dec_3713 : (image.code[3713]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (16 : BitVec 13))) := by rw [root_getElem?_eq 3713 (by unfold codeLen; omega)]; rfl
theorem dec_3714 : (image.code[3714]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (272 : BitVec 12))) := by rw [root_getElem?_eq 3714 (by unfold codeLen; omega)]; rfl
theorem dec_3715 : (image.code[3715]?).bind decodeInstruction = some (.base (.BNE .x7 .x6 (8 : BitVec 13))) := by rw [root_getElem?_eq 3715 (by unfold codeLen; omega)]; rfl
theorem dec_3716 : (image.code[3716]?).bind decodeInstruction = some (.base (.JAL .x0 (2087440 : BitVec 21))) := by rw [root_getElem?_eq 3716 (by unfold codeLen; omega)]; rfl
theorem dec_3717 : (image.code[3717]?).bind decodeInstruction = some (.base (.ADDI .x5 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 3717 (by unfold codeLen; omega)]; rfl
theorem dec_3718 : (image.code[3718]?).bind decodeInstruction = some (.base (.JAL .x0 (2086944 : BitVec 21))) := by rw [root_getElem?_eq 3718 (by unfold codeLen; omega)]; rfl
theorem dec_3719 : (image.code[3719]?).bind decodeInstruction = some (.base (.LD .x30 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 3719 (by unfold codeLen; omega)]; rfl
theorem dec_3720 : (image.code[3720]?).bind decodeInstruction = some (.base (.SLLI .x30 .x30 (3 : BitVec 6))) := by rw [root_getElem?_eq 3720 (by unfold codeLen; omega)]; rfl
theorem dec_3721 : (image.code[3721]?).bind decodeInstruction = some (.base (.LD .x31 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 3721 (by unfold codeLen; omega)]; rfl
theorem dec_3722 : (image.code[3722]?).bind decodeInstruction = some (.base (.ADD .x30 .x31 .x30)) := by rw [root_getElem?_eq 3722 (by unfold codeLen; omega)]; rfl
theorem dec_3723 : (image.code[3723]?).bind decodeInstruction = some (.base (.LD .x30 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 3723 (by unfold codeLen; omega)]; rfl
theorem dec_3724 : (image.code[3724]?).bind decodeInstruction = some (.base (.BNE .x30 .x0 (12 : BitVec 13))) := by rw [root_getElem?_eq 3724 (by unfold codeLen; omega)]; rfl
theorem dec_3725 : (image.code[3725]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3725 (by unfold codeLen; omega)]; rfl
theorem dec_3726 : (image.code[3726]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 3726 (by unfold codeLen; omega)]; rfl
theorem dec_3727 : (image.code[3727]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 3727 (by unfold codeLen; omega)]; rfl
theorem dec_3728 : (image.code[3728]?).bind decodeInstruction = some (.base (.JAL .x0 (2091644 : BitVec 21))) := by rw [root_getElem?_eq 3728 (by unfold codeLen; omega)]; rfl
theorem dec_3729 : (image.code[3729]?).bind decodeInstruction = some (.base (.BEQ .x7 .x0 (28 : BitVec 13))) := by rw [root_getElem?_eq 3729 (by unfold codeLen; omega)]; rfl
theorem dec_3730 : (image.code[3730]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (192 : BitVec 12))) := by rw [root_getElem?_eq 3730 (by unfold codeLen; omega)]; rfl
theorem dec_3731 : (image.code[3731]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 3731 (by unfold codeLen; omega)]; rfl
theorem dec_3732 : (image.code[3732]?).bind decodeInstruction = some (.base (.BLT .x28 .x29 (12 : BitVec 13))) := by rw [root_getElem?_eq 3732 (by unfold codeLen; omega)]; rfl
theorem dec_3733 : (image.code[3733]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (4080 : BitVec 12))) := by rw [root_getElem?_eq 3733 (by unfold codeLen; omega)]; rfl
theorem dec_3734 : (image.code[3734]?).bind decodeInstruction = some (.base (.BNE .x28 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 3734 (by unfold codeLen; omega)]; rfl
theorem dec_3735 : (image.code[3735]?).bind decodeInstruction = some (.base (.JAL .x0 (2094712 : BitVec 21))) := by rw [root_getElem?_eq 3735 (by unfold codeLen; omega)]; rfl
theorem dec_3736 : (image.code[3736]?).bind decodeInstruction = some (.base (.JAL .x0 (2095476 : BitVec 21))) := by rw [root_getElem?_eq 3736 (by unfold codeLen; omega)]; rfl
theorem dec_3737 : (image.code[3737]?).bind decodeInstruction = some (.base (.JAL .x1 (2086072 : BitVec 21))) := by rw [root_getElem?_eq 3737 (by unfold codeLen; omega)]; rfl
theorem dec_3738 : (image.code[3738]?).bind decodeInstruction = some (.base (.JAL .x3 (2089828 : BitVec 21))) := by rw [root_getElem?_eq 3738 (by unfold codeLen; omega)]; rfl
theorem dec_3739 : (image.code[3739]?).bind decodeInstruction = some (.base (.JAL .x0 (2096172 : BitVec 21))) := by rw [root_getElem?_eq 3739 (by unfold codeLen; omega)]; rfl
theorem dec_3740 : (image.code[3740]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (21 : BitVec 12))) := by rw [root_getElem?_eq 3740 (by unfold codeLen; omega)]; rfl
theorem dec_3741 : (image.code[3741]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 3741 (by unfold codeLen; omega)]; rfl
theorem dec_3742 : (image.code[3742]?).bind decodeInstruction = some (.base (.BLT .x28 .x29 (44 : BitVec 13))) := by rw [root_getElem?_eq 3742 (by unfold codeLen; omega)]; rfl
theorem dec_3743 : (image.code[3743]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 3743 (by unfold codeLen; omega)]; rfl
theorem dec_3744 : (image.code[3744]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (69 : BitVec 12))) := by rw [root_getElem?_eq 3744 (by unfold codeLen; omega)]; rfl
theorem dec_3745 : (image.code[3745]?).bind decodeInstruction = some (.base (.BLT .x28 .x29 (32 : BitVec 13))) := by rw [root_getElem?_eq 3745 (by unfold codeLen; omega)]; rfl
theorem dec_3746 : (image.code[3746]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (68 : BitVec 12))) := by rw [root_getElem?_eq 3746 (by unfold codeLen; omega)]; rfl
theorem dec_3747 : (image.code[3747]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (99 : BitVec 12))) := by rw [root_getElem?_eq 3747 (by unfold codeLen; omega)]; rfl
theorem dec_3748 : (image.code[3748]?).bind decodeInstruction = some (.base (.BLT .x28 .x29 (20 : BitVec 13))) := by rw [root_getElem?_eq 3748 (by unfold codeLen; omega)]; rfl
theorem dec_3749 : (image.code[3749]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (98 : BitVec 12))) := by rw [root_getElem?_eq 3749 (by unfold codeLen; omega)]; rfl
theorem dec_3750 : (image.code[3750]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (125 : BitVec 12))) := by rw [root_getElem?_eq 3750 (by unfold codeLen; omega)]; rfl
theorem dec_3751 : (image.code[3751]?).bind decodeInstruction = some (.base (.BLT .x28 .x29 (8 : BitVec 13))) := by rw [root_getElem?_eq 3751 (by unfold codeLen; omega)]; rfl
theorem dec_3752 : (image.code[3752]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (124 : BitVec 12))) := by rw [root_getElem?_eq 3752 (by unfold codeLen; omega)]; rfl
theorem dec_3753 : (image.code[3753]?).bind decodeInstruction = some (.base (.JALR .x0 .x3 (0 : BitVec 12))) := by rw [root_getElem?_eq 3753 (by unfold codeLen; omega)]; rfl
theorem dec_3754 : (image.code[3754]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 3754 (by unfold codeLen; omega)]; rfl
theorem dec_3755 : (image.code[3755]?).bind decodeInstruction = some (.base (.BLT .x29 .x30 (20 : BitVec 13))) := by rw [root_getElem?_eq 3755 (by unfold codeLen; omega)]; rfl
theorem dec_3756 : (image.code[3756]?).bind decodeInstruction = some (.base (.SUB .x31 .x29 .x30)) := by rw [root_getElem?_eq 3756 (by unfold codeLen; omega)]; rfl
theorem dec_3757 : (image.code[3757]?).bind decodeInstruction = some (.base (.SRL .x7 .x7 .x31)) := by rw [root_getElem?_eq 3757 (by unfold codeLen; omega)]; rfl
theorem dec_3758 : (image.code[3758]?).bind decodeInstruction = some (.base (.ANDI .x7 .x7 (1023 : BitVec 12))) := by rw [root_getElem?_eq 3758 (by unfold codeLen; omega)]; rfl
theorem dec_3759 : (image.code[3759]?).bind decodeInstruction = some (.base (.JAL .x0 (28 : BitVec 21))) := by rw [root_getElem?_eq 3759 (by unfold codeLen; omega)]; rfl
theorem dec_3760 : (image.code[3760]?).bind decodeInstruction = some (.base (.SUB .x31 .x30 .x29)) := by rw [root_getElem?_eq 3760 (by unfold codeLen; omega)]; rfl
theorem dec_3761 : (image.code[3761]?).bind decodeInstruction = some (.base (.SLL .x7 .x7 .x31)) := by rw [root_getElem?_eq 3761 (by unfold codeLen; omega)]; rfl
theorem dec_3762 : (image.code[3762]?).bind decodeInstruction = some (.base (.ADDI .x30 .x29 (54 : BitVec 12))) := by rw [root_getElem?_eq 3762 (by unfold codeLen; omega)]; rfl
theorem dec_3763 : (image.code[3763]?).bind decodeInstruction = some (.base (.SRL .x28 .x28 .x30)) := by rw [root_getElem?_eq 3763 (by unfold codeLen; omega)]; rfl
theorem dec_3764 : (image.code[3764]?).bind decodeInstruction = some (.base (.OR .x7 .x7 .x28)) := by rw [root_getElem?_eq 3764 (by unfold codeLen; omega)]; rfl
theorem dec_3765 : (image.code[3765]?).bind decodeInstruction = some (.base (.ANDI .x7 .x7 (1023 : BitVec 12))) := by rw [root_getElem?_eq 3765 (by unfold codeLen; omega)]; rfl
theorem dec_3766 : (image.code[3766]?).bind decodeInstruction = some (.base (.SLLI .x30 .x5 (6 : BitVec 6))) := by rw [root_getElem?_eq 3766 (by unfold codeLen; omega)]; rfl
theorem dec_3767 : (image.code[3767]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x29)) := by rw [root_getElem?_eq 3767 (by unfold codeLen; omega)]; rfl
theorem dec_3768 : (image.code[3768]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 3768 (by unfold codeLen; omega)]; rfl
theorem dec_3769 : (image.code[3769]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (1024 : BitVec 12))) := by rw [root_getElem?_eq 3769 (by unfold codeLen; omega)]; rfl
theorem dec_3770 : (image.code[3770]?).bind decodeInstruction = some (.base (.SUB .x28 .x28 .x7)) := by rw [root_getElem?_eq 3770 (by unfold codeLen; omega)]; rfl
theorem dec_3771 : (image.code[3771]?).bind decodeInstruction = some (.base (.MUL .x28 .x7 .x28)) := by rw [root_getElem?_eq 3771 (by unfold codeLen; omega)]; rfl
theorem dec_3772 : (image.code[3772]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (863 : BitVec 12))) := by rw [root_getElem?_eq 3772 (by unfold codeLen; omega)]; rfl
theorem dec_3773 : (image.code[3773]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (4 : BitVec 6))) := by rw [root_getElem?_eq 3773 (by unfold codeLen; omega)]; rfl
theorem dec_3774 : (image.code[3774]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 3774 (by unfold codeLen; omega)]; rfl
theorem dec_3775 : (image.code[3775]?).bind decodeInstruction = some (.base (.MUL .x31 .x7 .x31)) := by rw [root_getElem?_eq 3775 (by unfold codeLen; omega)]; rfl
theorem dec_3776 : (image.code[3776]?).bind decodeInstruction = some (.base (.SUB .x29 .x29 .x31)) := by rw [root_getElem?_eq 3776 (by unfold codeLen; omega)]; rfl
theorem dec_3777 : (image.code[3777]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x29)) := by rw [root_getElem?_eq 3777 (by unfold codeLen; omega)]; rfl
theorem dec_3778 : (image.code[3778]?).bind decodeInstruction = some (.base (.SRLI .x28 .x28 (25 : BitVec 6))) := by rw [root_getElem?_eq 3778 (by unfold codeLen; omega)]; rfl
theorem dec_3779 : (image.code[3779]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (2 : BitVec 12))) := by rw [root_getElem?_eq 3779 (by unfold codeLen; omega)]; rfl
theorem dec_3780 : (image.code[3780]?).bind decodeInstruction = some (.base (.SLLI .x30 .x30 (10 : BitVec 6))) := by rw [root_getElem?_eq 3780 (by unfold codeLen; omega)]; rfl
theorem dec_3781 : (image.code[3781]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x7)) := by rw [root_getElem?_eq 3781 (by unfold codeLen; omega)]; rfl
theorem dec_3782 : (image.code[3782]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x28)) := by rw [root_getElem?_eq 3782 (by unfold codeLen; omega)]; rfl
theorem dec_3783 : (image.code[3783]?).bind decodeInstruction = some (.base (.JAL .x0 (2096484 : BitVec 21))) := by rw [root_getElem?_eq 3783 (by unfold codeLen; omega)]; rfl
theorem dec_3784 : (image.code[3784]?).bind decodeInstruction = some (.base (.SRLI .x6 .x5 (10 : BitVec 6))) := by rw [root_getElem?_eq 3784 (by unfold codeLen; omega)]; rfl
theorem dec_3785 : (image.code[3785]?).bind decodeInstruction = some (.base (.ANDI .x7 .x5 (1023 : BitVec 12))) := by rw [root_getElem?_eq 3785 (by unfold codeLen; omega)]; rfl
theorem dec_3786 : (image.code[3786]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (355 : BitVec 12))) := by rw [root_getElem?_eq 3786 (by unfold codeLen; omega)]; rfl
theorem dec_3787 : (image.code[3787]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 3787 (by unfold codeLen; omega)]; rfl
theorem dec_3788 : (image.code[3788]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x7)) := by rw [root_getElem?_eq 3788 (by unfold codeLen; omega)]; rfl
theorem dec_3789 : (image.code[3789]?).bind decodeInstruction = some (.base (.SRLI .x28 .x28 (10 : BitVec 6))) := by rw [root_getElem?_eq 3789 (by unfold codeLen; omega)]; rfl
theorem dec_3790 : (image.code[3790]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 3790 (by unfold codeLen; omega)]; rfl
theorem dec_3791 : (image.code[3791]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (12 : BitVec 6))) := by rw [root_getElem?_eq 3791 (by unfold codeLen; omega)]; rfl
theorem dec_3792 : (image.code[3792]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (3 : BitVec 12))) := by rw [root_getElem?_eq 3792 (by unfold codeLen; omega)]; rfl
theorem dec_3793 : (image.code[3793]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := by rw [root_getElem?_eq 3793 (by unfold codeLen; omega)]; rfl
theorem dec_3794 : (image.code[3794]?).bind decodeInstruction = some (.base (.MUL .x29 .x7 .x7)) := by rw [root_getElem?_eq 3794 (by unfold codeLen; omega)]; rfl
theorem dec_3795 : (image.code[3795]?).bind decodeInstruction = some (.base (.SLLI .x30 .x7 (3 : BitVec 6))) := by rw [root_getElem?_eq 3795 (by unfold codeLen; omega)]; rfl
theorem dec_3796 : (image.code[3796]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 (1998 : BitVec 12))) := by rw [root_getElem?_eq 3796 (by unfold codeLen; omega)]; rfl
theorem dec_3797 : (image.code[3797]?).bind decodeInstruction = some (.base (.SLLI .x31 .x31 (4 : BitVec 6))) := by rw [root_getElem?_eq 3797 (by unfold codeLen; omega)]; rfl
theorem dec_3798 : (image.code[3798]?).bind decodeInstruction = some (.base (.ADD .x30 .x31 .x30)) := by rw [root_getElem?_eq 3798 (by unfold codeLen; omega)]; rfl
theorem dec_3799 : (image.code[3799]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x30)) := by rw [root_getElem?_eq 3799 (by unfold codeLen; omega)]; rfl
theorem dec_3800 : (image.code[3800]?).bind decodeInstruction = some (.base (.SRLI .x29 .x29 (25 : BitVec 6))) := by rw [root_getElem?_eq 3800 (by unfold codeLen; omega)]; rfl
theorem dec_3801 : (image.code[3801]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := by rw [root_getElem?_eq 3801 (by unfold codeLen; omega)]; rfl
theorem dec_3802 : (image.code[3802]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 3802 (by unfold codeLen; omega)]; rfl
theorem dec_3803 : (image.code[3803]?).bind decodeInstruction = some (.base (.BLT .x16 .x30 (40 : BitVec 13))) := by rw [root_getElem?_eq 3803 (by unfold codeLen; omega)]; rfl
theorem dec_3804 : (image.code[3804]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (19 : BitVec 12))) := by rw [root_getElem?_eq 3804 (by unfold codeLen; omega)]; rfl
theorem dec_3805 : (image.code[3805]?).bind decodeInstruction = some (.base (.BLT .x16 .x30 (44 : BitVec 13))) := by rw [root_getElem?_eq 3805 (by unfold codeLen; omega)]; rfl
theorem dec_3806 : (image.code[3806]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (41 : BitVec 12))) := by rw [root_getElem?_eq 3806 (by unfold codeLen; omega)]; rfl
theorem dec_3807 : (image.code[3807]?).bind decodeInstruction = some (.base (.BLT .x16 .x30 (48 : BitVec 13))) := by rw [root_getElem?_eq 3807 (by unfold codeLen; omega)]; rfl
theorem dec_3808 : (image.code[3808]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (85 : BitVec 12))) := by rw [root_getElem?_eq 3808 (by unfold codeLen; omega)]; rfl
theorem dec_3809 : (image.code[3809]?).bind decodeInstruction = some (.base (.BLT .x16 .x30 (52 : BitVec 13))) := by rw [root_getElem?_eq 3809 (by unfold codeLen; omega)]; rfl
theorem dec_3810 : (image.code[3810]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (125 : BitVec 12))) := by rw [root_getElem?_eq 3810 (by unfold codeLen; omega)]; rfl
theorem dec_3811 : (image.code[3811]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (890 : BitVec 12))) := by rw [root_getElem?_eq 3811 (by unfold codeLen; omega)]; rfl
theorem dec_3812 : (image.code[3812]?).bind decodeInstruction = some (.base (.JAL .x0 (48 : BitVec 21))) := by rw [root_getElem?_eq 3812 (by unfold codeLen; omega)]; rfl
theorem dec_3813 : (image.code[3813]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (147 : BitVec 12))) := by rw [root_getElem?_eq 3813 (by unfold codeLen; omega)]; rfl
theorem dec_3814 : (image.code[3814]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (916 : BitVec 12))) := by rw [root_getElem?_eq 3814 (by unfold codeLen; omega)]; rfl
theorem dec_3815 : (image.code[3815]?).bind decodeInstruction = some (.base (.JAL .x0 (36 : BitVec 21))) := by rw [root_getElem?_eq 3815 (by unfold codeLen; omega)]; rfl
theorem dec_3816 : (image.code[3816]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (132 : BitVec 12))) := by rw [root_getElem?_eq 3816 (by unfold codeLen; omega)]; rfl
theorem dec_3817 : (image.code[3817]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (1031 : BitVec 12))) := by rw [root_getElem?_eq 3817 (by unfold codeLen; omega)]; rfl
theorem dec_3818 : (image.code[3818]?).bind decodeInstruction = some (.base (.JAL .x0 (24 : BitVec 21))) := by rw [root_getElem?_eq 3818 (by unfold codeLen; omega)]; rfl
theorem dec_3819 : (image.code[3819]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (124 : BitVec 12))) := by rw [root_getElem?_eq 3819 (by unfold codeLen; omega)]; rfl
theorem dec_3820 : (image.code[3820]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (1181 : BitVec 12))) := by rw [root_getElem?_eq 3820 (by unfold codeLen; omega)]; rfl
theorem dec_3821 : (image.code[3821]?).bind decodeInstruction = some (.base (.JAL .x0 (12 : BitVec 21))) := by rw [root_getElem?_eq 3821 (by unfold codeLen; omega)]; rfl
theorem dec_3822 : (image.code[3822]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (120 : BitVec 12))) := by rw [root_getElem?_eq 3822 (by unfold codeLen; omega)]; rfl
theorem dec_3823 : (image.code[3823]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (1357 : BitVec 12))) := by rw [root_getElem?_eq 3823 (by unfold codeLen; omega)]; rfl
theorem dec_3824 : (image.code[3824]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x16)) := by rw [root_getElem?_eq 3824 (by unfold codeLen; omega)]; rfl
theorem dec_3825 : (image.code[3825]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x30)) := by rw [root_getElem?_eq 3825 (by unfold codeLen; omega)]; rfl
theorem dec_3826 : (image.code[3826]?).bind decodeInstruction = some (.base (.MUL .x5 .x29 .x28)) := by rw [root_getElem?_eq 3826 (by unfold codeLen; omega)]; rfl
theorem dec_3827 : (image.code[3827]?).bind decodeInstruction = some (.base (.JAL .x0 (2096408 : BitVec 21))) := by rw [root_getElem?_eq 3827 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
