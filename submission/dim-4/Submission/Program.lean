import Submission.Machine

namespace HermiteSVP.Cramer

open Riscv RiscvCandidate RiscvZkvm.Rv64 Starter

/-- The submitted program: 159 instructions, no embedded data. -/
def image : Image := ⟨[
  0x00400293, --   0: addi x5, x0, 4
  0x18561463, --   1: bne x12, x5, OTHER
  0x00853303, --   2: ld x6, 8, x10
  0x01053383, --   3: ld x7, 16, x10
  0x01853403, --   4: ld x8, 24, x10
  0x02053483, --   5: ld x9, 32, x10
  0x02853603, --   6: ld x12, 40, x10
  0x03053683, --   7: ld x13, 48, x10
  0x03853703, --   8: ld x14, 56, x10
  0x04053783, --   9: ld x15, 64, x10
  0x02d30e33, --  10: mul x28, x6, x13
  0x02c38eb3, --  11: mul x29, x7, x12
  0x41de0833, --  12: sub x16, x28, x29
  0x02c40e33, --  13: mul x28, x8, x12
  0x02e30eb3, --  14: mul x29, x6, x14
  0x41de08b3, --  15: sub x17, x28, x29
  0x02f30e33, --  16: mul x28, x6, x15
  0x02c48eb3, --  17: mul x29, x9, x12
  0x41de0933, --  18: sub x18, x28, x29
  0x02e38e33, --  19: mul x28, x7, x14
  0x02d40eb3, --  20: mul x29, x8, x13
  0x41de09b3, --  21: sub x19, x28, x29
  0x02d48e33, --  22: mul x28, x9, x13
  0x02f38eb3, --  23: mul x29, x7, x15
  0x41de0a33, --  24: sub x20, x28, x29
  0x02f40e33, --  25: mul x28, x8, x15
  0x02e48eb3, --  26: mul x29, x9, x14
  0x41de0ab3, --  27: sub x21, x28, x29
  0x04853b03, --  28: ld x22, 72, x10
  0x05053b83, --  29: ld x23, 80, x10
  0x05853c03, --  30: ld x24, 88, x10
  0x06053c83, --  31: ld x25, 96, x10
  0x06853d03, --  32: ld x26, 104, x10
  0x07053d83, --  33: ld x27, 112, x10
  0x07853f03, --  34: ld x30, 120, x10
  0x08053f83, --  35: ld x31, 128, x10
  0x03fc0e33, --  36: mul x28, x24, x31
  0x03ec8eb3, --  37: mul x29, x25, x30
  0x41de03b3, --  38: sub x7, x28, x29
  0x027800b3, --  39: mul x1, x16, x7
  0x02781133, --  40: mulh x2, x16, x7
  0x03fb8e33, --  41: mul x28, x23, x31
  0x03bc8eb3, --  42: mul x29, x25, x27
  0x41de03b3, --  43: sub x7, x28, x29
  0x02788433, --  44: mul x8, x17, x7
  0x027894b3, --  45: mulh x9, x17, x7
  0x008080b3, --  46: add x1, x1, x8
  0x0080b6b3, --  47: sltu x13, x1, x8
  0x00910133, --  48: add x2, x2, x9
  0x00d10133, --  49: add x2, x2, x13
  0x03eb8e33, --  50: mul x28, x23, x30
  0x03bc0eb3, --  51: mul x29, x24, x27
  0x41de03b3, --  52: sub x7, x28, x29
  0x02790433, --  53: mul x8, x18, x7
  0x027914b3, --  54: mulh x9, x18, x7
  0x008080b3, --  55: add x1, x1, x8
  0x0080b6b3, --  56: sltu x13, x1, x8
  0x00910133, --  57: add x2, x2, x9
  0x00d10133, --  58: add x2, x2, x13
  0x03fb0e33, --  59: mul x28, x22, x31
  0x03ac8eb3, --  60: mul x29, x25, x26
  0x41de03b3, --  61: sub x7, x28, x29
  0x02798433, --  62: mul x8, x19, x7
  0x027994b3, --  63: mulh x9, x19, x7
  0x008080b3, --  64: add x1, x1, x8
  0x0080b6b3, --  65: sltu x13, x1, x8
  0x00910133, --  66: add x2, x2, x9
  0x00d10133, --  67: add x2, x2, x13
  0x03eb0e33, --  68: mul x28, x22, x30
  0x03ac0eb3, --  69: mul x29, x24, x26
  0x41de03b3, --  70: sub x7, x28, x29
  0x027a0433, --  71: mul x8, x20, x7
  0x027a14b3, --  72: mulh x9, x20, x7
  0x008080b3, --  73: add x1, x1, x8
  0x0080b6b3, --  74: sltu x13, x1, x8
  0x00910133, --  75: add x2, x2, x9
  0x00d10133, --  76: add x2, x2, x13
  0x03bb0e33, --  77: mul x28, x22, x27
  0x03ab8eb3, --  78: mul x29, x23, x26
  0x41de03b3, --  79: sub x7, x28, x29
  0x027a8433, --  80: mul x8, x21, x7
  0x027a94b3, --  81: mulh x9, x21, x7
  0x008080b3, --  82: add x1, x1, x8
  0x0080b6b3, --  83: sltu x13, x1, x8
  0x00910133, --  84: add x2, x2, x9
  0x00d10133, --  85: add x2, x2, x13
  0x00100293, --  86: addi x5, x0, 1
  0x00000513, --  87: addi x10, x0, 0
  0x43f0d393, --  88: srai x7, x1, 63
  0x00239a63, --  89: bne x7, x2, COL4
  0x4120d393, --  90: srai x7, x1, 18
  0x00138393, --  91: addi x7, x7, 1
  0x0023b393, --  92: sltiu x7, x7, 2
  0x10039063, --  93: bne x7, x0, DET
  0x0065b023, --  94: sd x6, 0, x11
  0x00c5b423, --  95: sd x12, 8, x11
  0x0165b823, --  96: sd x22, 16, x11
  0x01a5bc23, --  97: sd x26, 24, x11
  0x00000073, --  98: ecall
  0x00300293, --  99: addi x5, x0, 3
  0x06560063, -- 100: beq x12, x5, K3
  0x00200293, -- 101: addi x5, x0, 2
  0x00560c63, -- 102: beq x12, x5, K2
  0x00853303, -- 103: ld x6, 8, x10
  0x0065b023, -- 104: sd x6, 0, x11
  0x00100293, -- 105: addi x5, x0, 1
  0x00000513, -- 106: addi x10, x0, 0
  0x00000073, -- 107: ecall
  0x00853303, -- 108: ld x6, 8, x10
  0x01053383, -- 109: ld x7, 16, x10
  0x01853603, -- 110: ld x12, 24, x10
  0x02053683, -- 111: ld x13, 32, x10
  0x02d30e33, -- 112: mul x28, x6, x13
  0x02c38eb3, -- 113: mul x29, x7, x12
  0x41de00b3, -- 114: sub x1, x28, x29
  0x00100293, -- 115: addi x5, x0, 1
  0x00000513, -- 116: addi x10, x0, 0
  0x4120d393, -- 117: srai x7, x1, 18
  0x00138393, -- 118: addi x7, x7, 1
  0x0023b393, -- 119: sltiu x7, x7, 2
  0x08039a63, -- 120: bne x7, x0, DET
  0x0065b023, -- 121: sd x6, 0, x11
  0x00c5b423, -- 122: sd x12, 8, x11
  0x00000073, -- 123: ecall
  0x00853303, -- 124: ld x6, 8, x10
  0x01053383, -- 125: ld x7, 16, x10
  0x01853403, -- 126: ld x8, 24, x10
  0x02053603, -- 127: ld x12, 32, x10
  0x02853683, -- 128: ld x13, 40, x10
  0x03053703, -- 129: ld x14, 48, x10
  0x03853783, -- 130: ld x15, 56, x10
  0x04053803, -- 131: ld x16, 64, x10
  0x04853883, -- 132: ld x17, 72, x10
  0x03168e33, -- 133: mul x28, x13, x17
  0x03070eb3, -- 134: mul x29, x14, x16
  0x41de0e33, -- 135: sub x28, x28, x29
  0x03c300b3, -- 136: mul x1, x6, x28
  0x02f70e33, -- 137: mul x28, x14, x15
  0x03160eb3, -- 138: mul x29, x12, x17
  0x41de0e33, -- 139: sub x28, x28, x29
  0x03c38e33, -- 140: mul x28, x7, x28
  0x01c080b3, -- 141: add x1, x1, x28
  0x03060e33, -- 142: mul x28, x12, x16
  0x02f68eb3, -- 143: mul x29, x13, x15
  0x41de0e33, -- 144: sub x28, x28, x29
  0x03c40e33, -- 145: mul x28, x8, x28
  0x01c080b3, -- 146: add x1, x1, x28
  0x00100293, -- 147: addi x5, x0, 1
  0x00000513, -- 148: addi x10, x0, 0
  0x4120d393, -- 149: srai x7, x1, 18
  0x00138393, -- 150: addi x7, x7, 1
  0x0023b393, -- 151: sltiu x7, x7, 2
  0x00039a63, -- 152: bne x7, x0, DET
  0x0065b023, -- 153: sd x6, 0, x11
  0x00c5b423, -- 154: sd x12, 8, x11
  0x00f5b823, -- 155: sd x15, 16, x11
  0x00000073, -- 156: ecall
  0x0015b023, -- 157: sd x1, 0, x11
  0x00000073 -- 158: ecall
], []⟩

def seg_d0 : List Instr := [
  .ADDI .x5 .x0 4]

theorem len_d0 : seg_d0.length = 1 := by decide
theorem dec_d0 : decodes image 0 seg_d0 = true := by decide
theorem sha_d0 : seg_d0.all shapeB = true := by decide
theorem cyc_d0 : cyc seg_d0 = 1 := by decide

def seg_a4 : List Instr := [
  .LD .x6 .x10 8,
  .LD .x7 .x10 16,
  .LD .x8 .x10 24,
  .LD .x9 .x10 32,
  .LD .x12 .x10 40,
  .LD .x13 .x10 48,
  .LD .x14 .x10 56,
  .LD .x15 .x10 64,
  .MUL .x28 .x6 .x13,
  .MUL .x29 .x7 .x12,
  .SUB .x16 .x28 .x29,
  .MUL .x28 .x8 .x12,
  .MUL .x29 .x6 .x14,
  .SUB .x17 .x28 .x29,
  .MUL .x28 .x6 .x15,
  .MUL .x29 .x9 .x12,
  .SUB .x18 .x28 .x29,
  .MUL .x28 .x7 .x14,
  .MUL .x29 .x8 .x13,
  .SUB .x19 .x28 .x29,
  .MUL .x28 .x9 .x13,
  .MUL .x29 .x7 .x15,
  .SUB .x20 .x28 .x29,
  .MUL .x28 .x8 .x15,
  .MUL .x29 .x9 .x14,
  .SUB .x21 .x28 .x29,
  .LD .x22 .x10 72,
  .LD .x23 .x10 80,
  .LD .x24 .x10 88,
  .LD .x25 .x10 96,
  .LD .x26 .x10 104,
  .LD .x27 .x10 112,
  .LD .x30 .x10 120,
  .LD .x31 .x10 128,
  .MUL .x28 .x24 .x31,
  .MUL .x29 .x25 .x30,
  .SUB .x7 .x28 .x29,
  .MUL .x1 .x16 .x7,
  .MULH .x2 .x16 .x7,
  .MUL .x28 .x23 .x31,
  .MUL .x29 .x25 .x27,
  .SUB .x7 .x28 .x29,
  .MUL .x8 .x17 .x7,
  .MULH .x9 .x17 .x7,
  .ADD .x1 .x1 .x8,
  .SLTU .x13 .x1 .x8,
  .ADD .x2 .x2 .x9,
  .ADD .x2 .x2 .x13,
  .MUL .x28 .x23 .x30,
  .MUL .x29 .x24 .x27,
  .SUB .x7 .x28 .x29,
  .MUL .x8 .x18 .x7,
  .MULH .x9 .x18 .x7,
  .ADD .x1 .x1 .x8,
  .SLTU .x13 .x1 .x8,
  .ADD .x2 .x2 .x9,
  .ADD .x2 .x2 .x13,
  .MUL .x28 .x22 .x31,
  .MUL .x29 .x25 .x26,
  .SUB .x7 .x28 .x29,
  .MUL .x8 .x19 .x7,
  .MULH .x9 .x19 .x7,
  .ADD .x1 .x1 .x8,
  .SLTU .x13 .x1 .x8,
  .ADD .x2 .x2 .x9,
  .ADD .x2 .x2 .x13,
  .MUL .x28 .x22 .x30,
  .MUL .x29 .x24 .x26,
  .SUB .x7 .x28 .x29,
  .MUL .x8 .x20 .x7,
  .MULH .x9 .x20 .x7,
  .ADD .x1 .x1 .x8,
  .SLTU .x13 .x1 .x8,
  .ADD .x2 .x2 .x9,
  .ADD .x2 .x2 .x13,
  .MUL .x28 .x22 .x27,
  .MUL .x29 .x23 .x26,
  .SUB .x7 .x28 .x29,
  .MUL .x8 .x21 .x7,
  .MULH .x9 .x21 .x7,
  .ADD .x1 .x1 .x8,
  .SLTU .x13 .x1 .x8,
  .ADD .x2 .x2 .x9,
  .ADD .x2 .x2 .x13]

theorem len_a4 : seg_a4.length = 84 := by decide
theorem dec_a4 : decodes image 2 seg_a4 = true := by decide
theorem sha_a4 : seg_a4.all shapeA = true := by decide
theorem cyc_a4 : cyc seg_a4 = 120 := by decide

def seg_b4 : List Instr := [
  .ADDI .x5 .x0 1,
  .ADDI .x10 .x0 0,
  .SRAI .x7 .x1 63]

theorem len_b4 : seg_b4.length = 3 := by decide
theorem dec_b4 : decodes image 86 seg_b4 = true := by decide
theorem sha_b4 : seg_b4.all shapeB = true := by decide
theorem cyc_b4 : cyc seg_b4 = 3 := by decide

def seg_c4 : List Instr := [
  .SRAI .x7 .x1 18,
  .ADDI .x7 .x7 1,
  .SLTIU .x7 .x7 2]

theorem len_c4 : seg_c4.length = 3 := by decide
theorem dec_c4 : decodes image 90 seg_c4 = true := by decide
theorem sha_c4 : seg_c4.all shapeB = true := by decide
theorem cyc_c4 : cyc seg_c4 = 3 := by decide

def seg_o1a : List Instr := [
  .ADDI .x5 .x0 3]

theorem len_o1a : seg_o1a.length = 1 := by decide
theorem dec_o1a : decodes image 99 seg_o1a = true := by decide
theorem sha_o1a : seg_o1a.all shapeB = true := by decide
theorem cyc_o1a : cyc seg_o1a = 1 := by decide

def seg_o1b : List Instr := [
  .ADDI .x5 .x0 2]

theorem len_o1b : seg_o1b.length = 1 := by decide
theorem dec_o1b : decodes image 101 seg_o1b = true := by decide
theorem sha_o1b : seg_o1b.all shapeB = true := by decide
theorem cyc_o1b : cyc seg_o1b = 1 := by decide

def seg_k1a : List Instr := [
  .LD .x6 .x10 8]

theorem len_k1a : seg_k1a.length = 1 := by decide
theorem dec_k1a : decodes image 103 seg_k1a = true := by decide
theorem sha_k1a : seg_k1a.all shapeA = true := by decide
theorem cyc_k1a : cyc seg_k1a = 1 := by decide

def seg_k1b : List Instr := [
  .ADDI .x5 .x0 1,
  .ADDI .x10 .x0 0]

theorem len_k1b : seg_k1b.length = 2 := by decide
theorem dec_k1b : decodes image 105 seg_k1b = true := by decide
theorem sha_k1b : seg_k1b.all shapeB = true := by decide
theorem cyc_k1b : cyc seg_k1b = 2 := by decide

def seg_a2 : List Instr := [
  .LD .x6 .x10 8,
  .LD .x7 .x10 16,
  .LD .x12 .x10 24,
  .LD .x13 .x10 32,
  .MUL .x28 .x6 .x13,
  .MUL .x29 .x7 .x12,
  .SUB .x1 .x28 .x29]

theorem len_a2 : seg_a2.length = 7 := by decide
theorem dec_a2 : decodes image 108 seg_a2 = true := by decide
theorem sha_a2 : seg_a2.all shapeA = true := by decide
theorem cyc_a2 : cyc seg_a2 = 9 := by decide

def seg_b2 : List Instr := [
  .ADDI .x5 .x0 1,
  .ADDI .x10 .x0 0,
  .SRAI .x7 .x1 18,
  .ADDI .x7 .x7 1,
  .SLTIU .x7 .x7 2]

theorem len_b2 : seg_b2.length = 5 := by decide
theorem dec_b2 : decodes image 115 seg_b2 = true := by decide
theorem sha_b2 : seg_b2.all shapeB = true := by decide
theorem cyc_b2 : cyc seg_b2 = 5 := by decide

def seg_a3 : List Instr := [
  .LD .x6 .x10 8,
  .LD .x7 .x10 16,
  .LD .x8 .x10 24,
  .LD .x12 .x10 32,
  .LD .x13 .x10 40,
  .LD .x14 .x10 48,
  .LD .x15 .x10 56,
  .LD .x16 .x10 64,
  .LD .x17 .x10 72,
  .MUL .x28 .x13 .x17,
  .MUL .x29 .x14 .x16,
  .SUB .x28 .x28 .x29,
  .MUL .x1 .x6 .x28,
  .MUL .x28 .x14 .x15,
  .MUL .x29 .x12 .x17,
  .SUB .x28 .x28 .x29,
  .MUL .x28 .x7 .x28,
  .ADD .x1 .x1 .x28,
  .MUL .x28 .x12 .x16,
  .MUL .x29 .x13 .x15,
  .SUB .x28 .x28 .x29,
  .MUL .x28 .x8 .x28,
  .ADD .x1 .x1 .x28]

theorem len_a3 : seg_a3.length = 23 := by decide
theorem dec_a3 : decodes image 124 seg_a3 = true := by decide
theorem sha_a3 : seg_a3.all shapeA = true := by decide
theorem cyc_a3 : cyc seg_a3 = 32 := by decide

def seg_b3 : List Instr := [
  .ADDI .x5 .x0 1,
  .ADDI .x10 .x0 0,
  .SRAI .x7 .x1 18,
  .ADDI .x7 .x7 1,
  .SLTIU .x7 .x7 2]

theorem len_b3 : seg_b3.length = 5 := by decide
theorem dec_b3 : decodes image 147 seg_b3 = true := by decide
theorem sha_b3 : seg_b3.all shapeB = true := by decide
theorem cyc_b3 : cyc seg_b3 = 5 := by decide

theorem fd_bne_dispatch : (image.code[1]?).bind decodeInstruction = some (.base (.BNE .x12 .x5 392)) := by rfl
theorem fd_bne_hi : (image.code[89]?).bind decodeInstruction = some (.base (.BNE .x7 .x2 20)) := by rfl
theorem fd_bne_flag4 : (image.code[93]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 256)) := by rfl
theorem fd_sd4_0 : (image.code[94]?).bind decodeInstruction = some (.base (.SD .x11 .x6 0)) := by rfl
theorem fd_sd4_1 : (image.code[95]?).bind decodeInstruction = some (.base (.SD .x11 .x12 8)) := by rfl
theorem fd_sd4_2 : (image.code[96]?).bind decodeInstruction = some (.base (.SD .x11 .x22 16)) := by rfl
theorem fd_sd4_3 : (image.code[97]?).bind decodeInstruction = some (.base (.SD .x11 .x26 24)) := by rfl
theorem fd_ecall4 : (image.code[98]?).bind decodeInstruction = some (.base (.ECALL)) := by rfl
theorem fd_beq_k3 : (image.code[100]?).bind decodeInstruction = some (.base (.BEQ .x12 .x5 96)) := by rfl
theorem fd_beq_k2 : (image.code[102]?).bind decodeInstruction = some (.base (.BEQ .x12 .x5 24)) := by rfl
theorem fd_sd1 : (image.code[104]?).bind decodeInstruction = some (.base (.SD .x11 .x6 0)) := by rfl
theorem fd_ecall1 : (image.code[107]?).bind decodeInstruction = some (.base (.ECALL)) := by rfl
theorem fd_bne_flag2 : (image.code[120]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 148)) := by rfl
theorem fd_sd2_0 : (image.code[121]?).bind decodeInstruction = some (.base (.SD .x11 .x6 0)) := by rfl
theorem fd_sd2_1 : (image.code[122]?).bind decodeInstruction = some (.base (.SD .x11 .x12 8)) := by rfl
theorem fd_ecall2 : (image.code[123]?).bind decodeInstruction = some (.base (.ECALL)) := by rfl
theorem fd_bne_flag3 : (image.code[152]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 20)) := by rfl
theorem fd_sd3_0 : (image.code[153]?).bind decodeInstruction = some (.base (.SD .x11 .x6 0)) := by rfl
theorem fd_sd3_1 : (image.code[154]?).bind decodeInstruction = some (.base (.SD .x11 .x12 8)) := by rfl
theorem fd_sd3_2 : (image.code[155]?).bind decodeInstruction = some (.base (.SD .x11 .x15 16)) := by rfl
theorem fd_ecall3 : (image.code[156]?).bind decodeInstruction = some (.base (.ECALL)) := by rfl
theorem fd_sdD : (image.code[157]?).bind decodeInstruction = some (.base (.SD .x11 .x1 0)) := by rfl
theorem fd_ecallD : (image.code[158]?).bind decodeInstruction = some (.base (.ECALL)) := by rfl

theorem image_size : image.code.length = 159 := by rfl

end HermiteSVP.Cramer
