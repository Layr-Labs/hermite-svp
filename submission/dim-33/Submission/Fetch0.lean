import Submission.Code

/-! Decoded RV64IM instruction lemmas [0..639]. -/
namespace HermiteSVP.Gen

open Riscv RiscvZkvm.Rv64

theorem dec_0 : (image.code[0]?).bind decodeInstruction = some (.base (.ADDI .x8 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 0 (by unfold codeLen; omega)]; rfl
theorem dec_1 : (image.code[1]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 1 (by unfold codeLen; omega)]; rfl
theorem dec_2 : (image.code[2]?).bind decodeInstruction = some (.base (.SLLI .x18 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 2 (by unfold codeLen; omega)]; rfl
theorem dec_3 : (image.code[3]?).bind decodeInstruction = some (.base (.ADDI .x19 .x10 (8 : BitVec 12))) := by rw [root_getElem?_eq 3 (by unfold codeLen; omega)]; rfl
theorem dec_4 : (image.code[4]?).bind decodeInstruction = some (.base (.ADDI .x20 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 4 (by unfold codeLen; omega)]; rfl
theorem dec_5 : (image.code[5]?).bind decodeInstruction = some (.base (.ADDI .x21 .x15 (0 : BitVec 12))) := by rw [root_getElem?_eq 5 (by unfold codeLen; omega)]; rfl
theorem dec_6 : (image.code[6]?).bind decodeInstruction = some (.base (.ADDI .x22 .x21 (512 : BitVec 12))) := by rw [root_getElem?_eq 6 (by unfold codeLen; omega)]; rfl
theorem dec_7 : (image.code[7]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (48 : BitVec 12))) := by rw [root_getElem?_eq 7 (by unfold codeLen; omega)]; rfl
theorem dec_8 : (image.code[8]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 8 (by unfold codeLen; omega)]; rfl
theorem dec_9 : (image.code[9]?).bind decodeInstruction = some (.base (.ADD .x23 .x22 .x5)) := by rw [root_getElem?_eq 9 (by unfold codeLen; omega)]; rfl
theorem dec_10 : (image.code[10]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (5 : BitVec 12))) := by rw [root_getElem?_eq 10 (by unfold codeLen; omega)]; rfl
theorem dec_11 : (image.code[11]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x8)) := by rw [root_getElem?_eq 11 (by unfold codeLen; omega)]; rfl
theorem dec_12 : (image.code[12]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 12 (by unfold codeLen; omega)]; rfl
theorem dec_13 : (image.code[13]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 13 (by unfold codeLen; omega)]; rfl
theorem dec_14 : (image.code[14]?).bind decodeInstruction = some (.base (.ADD .x24 .x23 .x5)) := by rw [root_getElem?_eq 14 (by unfold codeLen; omega)]; rfl
theorem dec_15 : (image.code[15]?).bind decodeInstruction = some (.base (.ADDI .x25 .x0 (99 : BitVec 12))) := by rw [root_getElem?_eq 15 (by unfold codeLen; omega)]; rfl
theorem dec_16 : (image.code[16]?).bind decodeInstruction = some (.base (.ADDI .x26 .x0 (100 : BitVec 12))) := by rw [root_getElem?_eq 16 (by unfold codeLen; omega)]; rfl
theorem dec_17 : (image.code[17]?).bind decodeInstruction = some (.base (.SLLI .x27 .x8 (3 : BitVec 6))) := by rw [root_getElem?_eq 17 (by unfold codeLen; omega)]; rfl
theorem dec_18 : (image.code[18]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (28 : BitVec 12))) := by rw [root_getElem?_eq 18 (by unfold codeLen; omega)]; rfl
theorem dec_19 : (image.code[19]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 19 (by unfold codeLen; omega)]; rfl
theorem dec_20 : (image.code[20]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 20 (by unfold codeLen; omega)]; rfl
theorem dec_21 : (image.code[21]?).bind decodeInstruction = some (.base (.SLLI .x11 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 21 (by unfold codeLen; omega)]; rfl
theorem dec_22 : (image.code[22]?).bind decodeInstruction = some (.base (.JAL .x1 (276 : BitVec 21))) := by rw [root_getElem?_eq 22 (by unfold codeLen; omega)]; rfl
theorem dec_23 : (image.code[23]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 23 (by unfold codeLen; omega)]; rfl
theorem dec_24 : (image.code[24]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 24 (by unfold codeLen; omega)]; rfl
theorem dec_25 : (image.code[25]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 25 (by unfold codeLen; omega)]; rfl
theorem dec_26 : (image.code[26]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 26 (by unfold codeLen; omega)]; rfl
theorem dec_27 : (image.code[27]?).bind decodeInstruction = some (.base (.JAL .x1 (256 : BitVec 21))) := by rw [root_getElem?_eq 27 (by unfold codeLen; omega)]; rfl
theorem dec_28 : (image.code[28]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (30 : BitVec 12))) := by rw [root_getElem?_eq 28 (by unfold codeLen; omega)]; rfl
theorem dec_29 : (image.code[29]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 29 (by unfold codeLen; omega)]; rfl
theorem dec_30 : (image.code[30]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 30 (by unfold codeLen; omega)]; rfl
theorem dec_31 : (image.code[31]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 31 (by unfold codeLen; omega)]; rfl
theorem dec_32 : (image.code[32]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 32 (by unfold codeLen; omega)]; rfl
theorem dec_33 : (image.code[33]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 33 (by unfold codeLen; omega)]; rfl
theorem dec_34 : (image.code[34]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (76 : BitVec 13))) := by rw [root_getElem?_eq 34 (by unfold codeLen; omega)]; rfl
theorem dec_35 : (image.code[35]?).bind decodeInstruction = some (.base (.ADDI .x6 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 35 (by unfold codeLen; omega)]; rfl
theorem dec_36 : (image.code[36]?).bind decodeInstruction = some (.base (.BGE .x6 .x8 (60 : BitVec 13))) := by rw [root_getElem?_eq 36 (by unfold codeLen; omega)]; rfl
theorem dec_37 : (image.code[37]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x27)) := by rw [root_getElem?_eq 37 (by unfold codeLen; omega)]; rfl
theorem dec_38 : (image.code[38]?).bind decodeInstruction = some (.base (.SLLI .x28 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 38 (by unfold codeLen; omega)]; rfl
theorem dec_39 : (image.code[39]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 39 (by unfold codeLen; omega)]; rfl
theorem dec_40 : (image.code[40]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x7)) := by rw [root_getElem?_eq 40 (by unfold codeLen; omega)]; rfl
theorem dec_41 : (image.code[41]?).bind decodeInstruction = some (.base (.MUL .x28 .x6 .x27)) := by rw [root_getElem?_eq 41 (by unfold codeLen; omega)]; rfl
theorem dec_42 : (image.code[42]?).bind decodeInstruction = some (.base (.SLLI .x29 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 42 (by unfold codeLen; omega)]; rfl
theorem dec_43 : (image.code[43]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := by rw [root_getElem?_eq 43 (by unfold codeLen; omega)]; rfl
theorem dec_44 : (image.code[44]?).bind decodeInstruction = some (.base (.ADD .x28 .x19 .x28)) := by rw [root_getElem?_eq 44 (by unfold codeLen; omega)]; rfl
theorem dec_45 : (image.code[45]?).bind decodeInstruction = some (.base (.LD .x29 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 45 (by unfold codeLen; omega)]; rfl
theorem dec_46 : (image.code[46]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 46 (by unfold codeLen; omega)]; rfl
theorem dec_47 : (image.code[47]?).bind decodeInstruction = some (.base (.SD .x7 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 47 (by unfold codeLen; omega)]; rfl
theorem dec_48 : (image.code[48]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 48 (by unfold codeLen; omega)]; rfl
theorem dec_49 : (image.code[49]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 49 (by unfold codeLen; omega)]; rfl
theorem dec_50 : (image.code[50]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 50 (by unfold codeLen; omega)]; rfl
theorem dec_51 : (image.code[51]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 51 (by unfold codeLen; omega)]; rfl
theorem dec_52 : (image.code[52]?).bind decodeInstruction = some (.base (.JAL .x0 (2097080 : BitVec 21))) := by rw [root_getElem?_eq 52 (by unfold codeLen; omega)]; rfl
theorem dec_53 : (image.code[53]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 53 (by unfold codeLen; omega)]; rfl
theorem dec_54 : (image.code[54]?).bind decodeInstruction = some (.base (.BNE .x8 .x5 (24 : BitVec 13))) := by rw [root_getElem?_eq 54 (by unfold codeLen; omega)]; rfl
theorem dec_55 : (image.code[55]?).bind decodeInstruction = some (.base (.LD .x6 .x19 (0 : BitVec 12))) := by rw [root_getElem?_eq 55 (by unfold codeLen; omega)]; rfl
theorem dec_56 : (image.code[56]?).bind decodeInstruction = some (.base (.SD .x20 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 56 (by unfold codeLen; omega)]; rfl
theorem dec_57 : (image.code[57]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 57 (by unfold codeLen; omega)]; rfl
theorem dec_58 : (image.code[58]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 58 (by unfold codeLen; omega)]; rfl
theorem dec_59 : (image.code[59]?).bind decodeInstruction = some (.base (.ECALL)) := by rw [root_getElem?_eq 59 (by unfold codeLen; omega)]; rfl
theorem dec_60 : (image.code[60]?).bind decodeInstruction = some (.base (.JAL .x1 (10636 : BitVec 21))) := by rw [root_getElem?_eq 60 (by unfold codeLen; omega)]; rfl
theorem dec_61 : (image.code[61]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 61 (by unfold codeLen; omega)]; rfl
theorem dec_62 : (image.code[62]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (32 : BitVec 13))) := by rw [root_getElem?_eq 62 (by unfold codeLen; omega)]; rfl
theorem dec_63 : (image.code[63]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 63 (by unfold codeLen; omega)]; rfl
theorem dec_64 : (image.code[64]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x6)) := by rw [root_getElem?_eq 64 (by unfold codeLen; omega)]; rfl
theorem dec_65 : (image.code[65]?).bind decodeInstruction = some (.base (.LD .x10 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 65 (by unfold codeLen; omega)]; rfl
theorem dec_66 : (image.code[66]?).bind decodeInstruction = some (.base (.ADD .x7 .x20 .x6)) := by rw [root_getElem?_eq 66 (by unfold codeLen; omega)]; rfl
theorem dec_67 : (image.code[67]?).bind decodeInstruction = some (.base (.SD .x7 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 67 (by unfold codeLen; omega)]; rfl
theorem dec_68 : (image.code[68]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 68 (by unfold codeLen; omega)]; rfl
theorem dec_69 : (image.code[69]?).bind decodeInstruction = some (.base (.JAL .x0 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 69 (by unfold codeLen; omega)]; rfl
theorem dec_70 : (image.code[70]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 70 (by unfold codeLen; omega)]; rfl
theorem dec_71 : (image.code[71]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 71 (by unfold codeLen; omega)]; rfl
theorem dec_72 : (image.code[72]?).bind decodeInstruction = some (.base (.ECALL)) := by rw [root_getElem?_eq 72 (by unfold codeLen; omega)]; rfl
theorem dec_73 : (image.code[73]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 73 (by unfold codeLen; omega)]; rfl
theorem dec_74 : (image.code[74]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 74 (by unfold codeLen; omega)]; rfl
theorem dec_75 : (image.code[75]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 75 (by unfold codeLen; omega)]; rfl
theorem dec_76 : (image.code[76]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 76 (by unfold codeLen; omega)]; rfl
theorem dec_77 : (image.code[77]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 77 (by unfold codeLen; omega)]; rfl
theorem dec_78 : (image.code[78]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 78 (by unfold codeLen; omega)]; rfl
theorem dec_79 : (image.code[79]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 79 (by unfold codeLen; omega)]; rfl
theorem dec_80 : (image.code[80]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 80 (by unfold codeLen; omega)]; rfl
theorem dec_81 : (image.code[81]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 81 (by unfold codeLen; omega)]; rfl
theorem dec_82 : (image.code[82]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 82 (by unfold codeLen; omega)]; rfl
theorem dec_83 : (image.code[83]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 83 (by unfold codeLen; omega)]; rfl
theorem dec_84 : (image.code[84]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 84 (by unfold codeLen; omega)]; rfl
theorem dec_85 : (image.code[85]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 85 (by unfold codeLen; omega)]; rfl
theorem dec_86 : (image.code[86]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 86 (by unfold codeLen; omega)]; rfl
theorem dec_87 : (image.code[87]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 87 (by unfold codeLen; omega)]; rfl
theorem dec_88 : (image.code[88]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 88 (by unfold codeLen; omega)]; rfl
theorem dec_89 : (image.code[89]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 89 (by unfold codeLen; omega)]; rfl
theorem dec_90 : (image.code[90]?).bind decodeInstruction = some (.base (.ADDI .x0 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 90 (by unfold codeLen; omega)]; rfl
theorem dec_91 : (image.code[91]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 91 (by unfold codeLen; omega)]; rfl
theorem dec_92 : (image.code[92]?).bind decodeInstruction = some (.base (.BGE .x5 .x11 (24 : BitVec 13))) := by rw [root_getElem?_eq 92 (by unfold codeLen; omega)]; rfl
theorem dec_93 : (image.code[93]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 93 (by unfold codeLen; omega)]; rfl
theorem dec_94 : (image.code[94]?).bind decodeInstruction = some (.base (.ADD .x6 .x10 .x6)) := by rw [root_getElem?_eq 94 (by unfold codeLen; omega)]; rfl
theorem dec_95 : (image.code[95]?).bind decodeInstruction = some (.base (.SD .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 95 (by unfold codeLen; omega)]; rfl
theorem dec_96 : (image.code[96]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 96 (by unfold codeLen; omega)]; rfl
theorem dec_97 : (image.code[97]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))) := by rw [root_getElem?_eq 97 (by unfold codeLen; omega)]; rfl
theorem dec_98 : (image.code[98]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 98 (by unfold codeLen; omega)]; rfl
theorem dec_99 : (image.code[99]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 99 (by unfold codeLen; omega)]; rfl
theorem dec_100 : (image.code[100]?).bind decodeInstruction = some (.base (.BGE .x5 .x12 (32 : BitVec 13))) := by rw [root_getElem?_eq 100 (by unfold codeLen; omega)]; rfl
theorem dec_101 : (image.code[101]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 101 (by unfold codeLen; omega)]; rfl
theorem dec_102 : (image.code[102]?).bind decodeInstruction = some (.base (.ADD .x7 .x11 .x6)) := by rw [root_getElem?_eq 102 (by unfold codeLen; omega)]; rfl
theorem dec_103 : (image.code[103]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x6)) := by rw [root_getElem?_eq 103 (by unfold codeLen; omega)]; rfl
theorem dec_104 : (image.code[104]?).bind decodeInstruction = some (.base (.LD .x29 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 104 (by unfold codeLen; omega)]; rfl
theorem dec_105 : (image.code[105]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 105 (by unfold codeLen; omega)]; rfl
theorem dec_106 : (image.code[106]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 106 (by unfold codeLen; omega)]; rfl
theorem dec_107 : (image.code[107]?).bind decodeInstruction = some (.base (.JAL .x0 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 107 (by unfold codeLen; omega)]; rfl
theorem dec_108 : (image.code[108]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 108 (by unfold codeLen; omega)]; rfl
theorem dec_109 : (image.code[109]?).bind decodeInstruction = some (.base (.SD .x10 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 109 (by unfold codeLen; omega)]; rfl
theorem dec_110 : (image.code[110]?).bind decodeInstruction = some (.base (.SRAI .x7 .x11 (63 : BitVec 6))) := by rw [root_getElem?_eq 110 (by unfold codeLen; omega)]; rfl
theorem dec_111 : (image.code[111]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 111 (by unfold codeLen; omega)]; rfl
theorem dec_112 : (image.code[112]?).bind decodeInstruction = some (.base (.BGE .x5 .x12 (24 : BitVec 13))) := by rw [root_getElem?_eq 112 (by unfold codeLen; omega)]; rfl
theorem dec_113 : (image.code[113]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 113 (by unfold codeLen; omega)]; rfl
theorem dec_114 : (image.code[114]?).bind decodeInstruction = some (.base (.ADD .x6 .x10 .x6)) := by rw [root_getElem?_eq 114 (by unfold codeLen; omega)]; rfl
theorem dec_115 : (image.code[115]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 115 (by unfold codeLen; omega)]; rfl
theorem dec_116 : (image.code[116]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 116 (by unfold codeLen; omega)]; rfl
theorem dec_117 : (image.code[117]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))) := by rw [root_getElem?_eq 117 (by unfold codeLen; omega)]; rfl
theorem dec_118 : (image.code[118]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 118 (by unfold codeLen; omega)]; rfl
theorem dec_119 : (image.code[119]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 119 (by unfold codeLen; omega)]; rfl
theorem dec_120 : (image.code[120]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 120 (by unfold codeLen; omega)]; rfl
theorem dec_121 : (image.code[121]?).bind decodeInstruction = some (.base (.BGE .x5 .x12 (44 : BitVec 13))) := by rw [root_getElem?_eq 121 (by unfold codeLen; omega)]; rfl
theorem dec_122 : (image.code[122]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 122 (by unfold codeLen; omega)]; rfl
theorem dec_123 : (image.code[123]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 123 (by unfold codeLen; omega)]; rfl
theorem dec_124 : (image.code[124]?).bind decodeInstruction = some (.base (.ADD .x29 .x10 .x6)) := by rw [root_getElem?_eq 124 (by unfold codeLen; omega)]; rfl
theorem dec_125 : (image.code[125]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 125 (by unfold codeLen; omega)]; rfl
theorem dec_126 : (image.code[126]?).bind decodeInstruction = some (.base (.XORI .x30 .x30 (4095 : BitVec 12))) := by rw [root_getElem?_eq 126 (by unfold codeLen; omega)]; rfl
theorem dec_127 : (image.code[127]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x7)) := by rw [root_getElem?_eq 127 (by unfold codeLen; omega)]; rfl
theorem dec_128 : (image.code[128]?).bind decodeInstruction = some (.base (.SLTU .x7 .x31 .x7)) := by rw [root_getElem?_eq 128 (by unfold codeLen; omega)]; rfl
theorem dec_129 : (image.code[129]?).bind decodeInstruction = some (.base (.SD .x29 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 129 (by unfold codeLen; omega)]; rfl
theorem dec_130 : (image.code[130]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 130 (by unfold codeLen; omega)]; rfl
theorem dec_131 : (image.code[131]?).bind decodeInstruction = some (.base (.JAL .x0 (2097112 : BitVec 21))) := by rw [root_getElem?_eq 131 (by unfold codeLen; omega)]; rfl
theorem dec_132 : (image.code[132]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 132 (by unfold codeLen; omega)]; rfl
theorem dec_133 : (image.code[133]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 133 (by unfold codeLen; omega)]; rfl
theorem dec_134 : (image.code[134]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 134 (by unfold codeLen; omega)]; rfl
theorem dec_135 : (image.code[135]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (60 : BitVec 13))) := by rw [root_getElem?_eq 135 (by unfold codeLen; omega)]; rfl
theorem dec_136 : (image.code[136]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 136 (by unfold codeLen; omega)]; rfl
theorem dec_137 : (image.code[137]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 137 (by unfold codeLen; omega)]; rfl
theorem dec_138 : (image.code[138]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 138 (by unfold codeLen; omega)]; rfl
theorem dec_139 : (image.code[139]?).bind decodeInstruction = some (.base (.ADD .x29 .x12 .x6)) := by rw [root_getElem?_eq 139 (by unfold codeLen; omega)]; rfl
theorem dec_140 : (image.code[140]?).bind decodeInstruction = some (.base (.LD .x29 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 140 (by unfold codeLen; omega)]; rfl
theorem dec_141 : (image.code[141]?).bind decodeInstruction = some (.base (.ADD .x30 .x28 .x29)) := by rw [root_getElem?_eq 141 (by unfold codeLen; omega)]; rfl
theorem dec_142 : (image.code[142]?).bind decodeInstruction = some (.base (.SLTU .x31 .x30 .x28)) := by rw [root_getElem?_eq 142 (by unfold codeLen; omega)]; rfl
theorem dec_143 : (image.code[143]?).bind decodeInstruction = some (.base (.ADD .x28 .x30 .x7)) := by rw [root_getElem?_eq 143 (by unfold codeLen; omega)]; rfl
theorem dec_144 : (image.code[144]?).bind decodeInstruction = some (.base (.SLTU .x7 .x28 .x30)) := by rw [root_getElem?_eq 144 (by unfold codeLen; omega)]; rfl
theorem dec_145 : (image.code[145]?).bind decodeInstruction = some (.base (.OR .x7 .x31 .x7)) := by rw [root_getElem?_eq 145 (by unfold codeLen; omega)]; rfl
theorem dec_146 : (image.code[146]?).bind decodeInstruction = some (.base (.ADD .x29 .x10 .x6)) := by rw [root_getElem?_eq 146 (by unfold codeLen; omega)]; rfl
theorem dec_147 : (image.code[147]?).bind decodeInstruction = some (.base (.SD .x29 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 147 (by unfold codeLen; omega)]; rfl
theorem dec_148 : (image.code[148]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 148 (by unfold codeLen; omega)]; rfl
theorem dec_149 : (image.code[149]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 149 (by unfold codeLen; omega)]; rfl
theorem dec_150 : (image.code[150]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 150 (by unfold codeLen; omega)]; rfl
theorem dec_151 : (image.code[151]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 151 (by unfold codeLen; omega)]; rfl
theorem dec_152 : (image.code[152]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 152 (by unfold codeLen; omega)]; rfl
theorem dec_153 : (image.code[153]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (60 : BitVec 13))) := by rw [root_getElem?_eq 153 (by unfold codeLen; omega)]; rfl
theorem dec_154 : (image.code[154]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 154 (by unfold codeLen; omega)]; rfl
theorem dec_155 : (image.code[155]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 155 (by unfold codeLen; omega)]; rfl
theorem dec_156 : (image.code[156]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 156 (by unfold codeLen; omega)]; rfl
theorem dec_157 : (image.code[157]?).bind decodeInstruction = some (.base (.ADD .x29 .x12 .x6)) := by rw [root_getElem?_eq 157 (by unfold codeLen; omega)]; rfl
theorem dec_158 : (image.code[158]?).bind decodeInstruction = some (.base (.LD .x29 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 158 (by unfold codeLen; omega)]; rfl
theorem dec_159 : (image.code[159]?).bind decodeInstruction = some (.base (.SLTU .x31 .x28 .x29)) := by rw [root_getElem?_eq 159 (by unfold codeLen; omega)]; rfl
theorem dec_160 : (image.code[160]?).bind decodeInstruction = some (.base (.SUB .x30 .x28 .x29)) := by rw [root_getElem?_eq 160 (by unfold codeLen; omega)]; rfl
theorem dec_161 : (image.code[161]?).bind decodeInstruction = some (.base (.SLTU .x28 .x30 .x7)) := by rw [root_getElem?_eq 161 (by unfold codeLen; omega)]; rfl
theorem dec_162 : (image.code[162]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 162 (by unfold codeLen; omega)]; rfl
theorem dec_163 : (image.code[163]?).bind decodeInstruction = some (.base (.OR .x7 .x31 .x28)) := by rw [root_getElem?_eq 163 (by unfold codeLen; omega)]; rfl
theorem dec_164 : (image.code[164]?).bind decodeInstruction = some (.base (.ADD .x29 .x10 .x6)) := by rw [root_getElem?_eq 164 (by unfold codeLen; omega)]; rfl
theorem dec_165 : (image.code[165]?).bind decodeInstruction = some (.base (.SD .x29 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 165 (by unfold codeLen; omega)]; rfl
theorem dec_166 : (image.code[166]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 166 (by unfold codeLen; omega)]; rfl
theorem dec_167 : (image.code[167]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 167 (by unfold codeLen; omega)]; rfl
theorem dec_168 : (image.code[168]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 168 (by unfold codeLen; omega)]; rfl
theorem dec_169 : (image.code[169]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 169 (by unfold codeLen; omega)]; rfl
theorem dec_170 : (image.code[170]?).bind decodeInstruction = some (.base (.BGE .x5 .x11 (28 : BitVec 13))) := by rw [root_getElem?_eq 170 (by unfold codeLen; omega)]; rfl
theorem dec_171 : (image.code[171]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 171 (by unfold codeLen; omega)]; rfl
theorem dec_172 : (image.code[172]?).bind decodeInstruction = some (.base (.ADD .x6 .x10 .x6)) := by rw [root_getElem?_eq 172 (by unfold codeLen; omega)]; rfl
theorem dec_173 : (image.code[173]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 173 (by unfold codeLen; omega)]; rfl
theorem dec_174 : (image.code[174]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (20 : BitVec 13))) := by rw [root_getElem?_eq 174 (by unfold codeLen; omega)]; rfl
theorem dec_175 : (image.code[175]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 175 (by unfold codeLen; omega)]; rfl
theorem dec_176 : (image.code[176]?).bind decodeInstruction = some (.base (.JAL .x0 (2097128 : BitVec 21))) := by rw [root_getElem?_eq 176 (by unfold codeLen; omega)]; rfl
theorem dec_177 : (image.code[177]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 177 (by unfold codeLen; omega)]; rfl
theorem dec_178 : (image.code[178]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 178 (by unfold codeLen; omega)]; rfl
theorem dec_179 : (image.code[179]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 179 (by unfold codeLen; omega)]; rfl
theorem dec_180 : (image.code[180]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 180 (by unfold codeLen; omega)]; rfl
theorem dec_181 : (image.code[181]?).bind decodeInstruction = some (.base (.ADDI .x5 .x12 (4095 : BitVec 12))) := by rw [root_getElem?_eq 181 (by unfold codeLen; omega)]; rfl
theorem dec_182 : (image.code[182]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (92 : BitVec 13))) := by rw [root_getElem?_eq 182 (by unfold codeLen; omega)]; rfl
theorem dec_183 : (image.code[183]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 183 (by unfold codeLen; omega)]; rfl
theorem dec_184 : (image.code[184]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x6)) := by rw [root_getElem?_eq 184 (by unfold codeLen; omega)]; rfl
theorem dec_185 : (image.code[185]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 185 (by unfold codeLen; omega)]; rfl
theorem dec_186 : (image.code[186]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 186 (by unfold codeLen; omega)]; rfl
theorem dec_187 : (image.code[187]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 187 (by unfold codeLen; omega)]; rfl
theorem dec_188 : (image.code[188]?).bind decodeInstruction = some (.base (.BLT .x7 .x28 (52 : BitVec 13))) := by rw [root_getElem?_eq 188 (by unfold codeLen; omega)]; rfl
theorem dec_189 : (image.code[189]?).bind decodeInstruction = some (.base (.BLT .x28 .x7 (56 : BitVec 13))) := by rw [root_getElem?_eq 189 (by unfold codeLen; omega)]; rfl
theorem dec_190 : (image.code[190]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 190 (by unfold codeLen; omega)]; rfl
theorem dec_191 : (image.code[191]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (56 : BitVec 13))) := by rw [root_getElem?_eq 191 (by unfold codeLen; omega)]; rfl
theorem dec_192 : (image.code[192]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 192 (by unfold codeLen; omega)]; rfl
theorem dec_193 : (image.code[193]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x6)) := by rw [root_getElem?_eq 193 (by unfold codeLen; omega)]; rfl
theorem dec_194 : (image.code[194]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 194 (by unfold codeLen; omega)]; rfl
theorem dec_195 : (image.code[195]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 195 (by unfold codeLen; omega)]; rfl
theorem dec_196 : (image.code[196]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 196 (by unfold codeLen; omega)]; rfl
theorem dec_197 : (image.code[197]?).bind decodeInstruction = some (.base (.BLTU .x7 .x28 (16 : BitVec 13))) := by rw [root_getElem?_eq 197 (by unfold codeLen; omega)]; rfl
theorem dec_198 : (image.code[198]?).bind decodeInstruction = some (.base (.BLTU .x28 .x7 (20 : BitVec 13))) := by rw [root_getElem?_eq 198 (by unfold codeLen; omega)]; rfl
theorem dec_199 : (image.code[199]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 199 (by unfold codeLen; omega)]; rfl
theorem dec_200 : (image.code[200]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 200 (by unfold codeLen; omega)]; rfl
theorem dec_201 : (image.code[201]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4095 : BitVec 12))) := by rw [root_getElem?_eq 201 (by unfold codeLen; omega)]; rfl
theorem dec_202 : (image.code[202]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 202 (by unfold codeLen; omega)]; rfl
theorem dec_203 : (image.code[203]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 203 (by unfold codeLen; omega)]; rfl
theorem dec_204 : (image.code[204]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 204 (by unfold codeLen; omega)]; rfl
theorem dec_205 : (image.code[205]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 205 (by unfold codeLen; omega)]; rfl
theorem dec_206 : (image.code[206]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 206 (by unfold codeLen; omega)]; rfl
theorem dec_207 : (image.code[207]?).bind decodeInstruction = some (.base (.ADDI .x5 .x12 (4095 : BitVec 12))) := by rw [root_getElem?_eq 207 (by unfold codeLen; omega)]; rfl
theorem dec_208 : (image.code[208]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (56 : BitVec 13))) := by rw [root_getElem?_eq 208 (by unfold codeLen; omega)]; rfl
theorem dec_209 : (image.code[209]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 209 (by unfold codeLen; omega)]; rfl
theorem dec_210 : (image.code[210]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x6)) := by rw [root_getElem?_eq 210 (by unfold codeLen; omega)]; rfl
theorem dec_211 : (image.code[211]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 211 (by unfold codeLen; omega)]; rfl
theorem dec_212 : (image.code[212]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 212 (by unfold codeLen; omega)]; rfl
theorem dec_213 : (image.code[213]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 213 (by unfold codeLen; omega)]; rfl
theorem dec_214 : (image.code[214]?).bind decodeInstruction = some (.base (.BLTU .x7 .x28 (16 : BitVec 13))) := by rw [root_getElem?_eq 214 (by unfold codeLen; omega)]; rfl
theorem dec_215 : (image.code[215]?).bind decodeInstruction = some (.base (.BLTU .x28 .x7 (20 : BitVec 13))) := by rw [root_getElem?_eq 215 (by unfold codeLen; omega)]; rfl
theorem dec_216 : (image.code[216]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 216 (by unfold codeLen; omega)]; rfl
theorem dec_217 : (image.code[217]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 217 (by unfold codeLen; omega)]; rfl
theorem dec_218 : (image.code[218]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4095 : BitVec 12))) := by rw [root_getElem?_eq 218 (by unfold codeLen; omega)]; rfl
theorem dec_219 : (image.code[219]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 219 (by unfold codeLen; omega)]; rfl
theorem dec_220 : (image.code[220]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 220 (by unfold codeLen; omega)]; rfl
theorem dec_221 : (image.code[221]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 221 (by unfold codeLen; omega)]; rfl
theorem dec_222 : (image.code[222]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 222 (by unfold codeLen; omega)]; rfl
theorem dec_223 : (image.code[223]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 223 (by unfold codeLen; omega)]; rfl
theorem dec_224 : (image.code[224]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (32 : BitVec 12))) := by rw [root_getElem?_eq 224 (by unfold codeLen; omega)]; rfl
theorem dec_225 : (image.code[225]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (128 : BitVec 12))) := by rw [root_getElem?_eq 225 (by unfold codeLen; omega)]; rfl
theorem dec_226 : (image.code[226]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (136 : BitVec 12))) := by rw [root_getElem?_eq 226 (by unfold codeLen; omega)]; rfl
theorem dec_227 : (image.code[227]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (144 : BitVec 12))) := by rw [root_getElem?_eq 227 (by unfold codeLen; omega)]; rfl
theorem dec_228 : (image.code[228]?).bind decodeInstruction = some (.base (.SD .x21 .x13 (152 : BitVec 12))) := by rw [root_getElem?_eq 228 (by unfold codeLen; omega)]; rfl
theorem dec_229 : (image.code[229]?).bind decodeInstruction = some (.base (.SLLI .x11 .x13 (1 : BitVec 6))) := by rw [root_getElem?_eq 229 (by unfold codeLen; omega)]; rfl
theorem dec_230 : (image.code[230]?).bind decodeInstruction = some (.base (.JAL .x1 (2096596 : BitVec 21))) := by rw [root_getElem?_eq 230 (by unfold codeLen; omega)]; rfl
theorem dec_231 : (image.code[231]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (128 : BitVec 12))) := by rw [root_getElem?_eq 231 (by unfold codeLen; omega)]; rfl
theorem dec_232 : (image.code[232]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 232 (by unfold codeLen; omega)]; rfl
theorem dec_233 : (image.code[233]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 233 (by unfold codeLen; omega)]; rfl
theorem dec_234 : (image.code[234]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 234 (by unfold codeLen; omega)]; rfl
theorem dec_235 : (image.code[235]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 235 (by unfold codeLen; omega)]; rfl
theorem dec_236 : (image.code[236]?).bind decodeInstruction = some (.base (.BGE .x14 .x13 (124 : BitVec 13))) := by rw [root_getElem?_eq 236 (by unfold codeLen; omega)]; rfl
theorem dec_237 : (image.code[237]?).bind decodeInstruction = some (.base (.SLLI .x5 .x14 (3 : BitVec 6))) := by rw [root_getElem?_eq 237 (by unfold codeLen; omega)]; rfl
theorem dec_238 : (image.code[238]?).bind decodeInstruction = some (.base (.ADD .x5 .x11 .x5)) := by rw [root_getElem?_eq 238 (by unfold codeLen; omega)]; rfl
theorem dec_239 : (image.code[239]?).bind decodeInstruction = some (.base (.LD .x17 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 239 (by unfold codeLen; omega)]; rfl
theorem dec_240 : (image.code[240]?).bind decodeInstruction = some (.base (.ADDI .x16 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 240 (by unfold codeLen; omega)]; rfl
theorem dec_241 : (image.code[241]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 241 (by unfold codeLen; omega)]; rfl
theorem dec_242 : (image.code[242]?).bind decodeInstruction = some (.base (.BGE .x15 .x13 (76 : BitVec 13))) := by rw [root_getElem?_eq 242 (by unfold codeLen; omega)]; rfl
theorem dec_243 : (image.code[243]?).bind decodeInstruction = some (.base (.SLLI .x5 .x15 (3 : BitVec 6))) := by rw [root_getElem?_eq 243 (by unfold codeLen; omega)]; rfl
theorem dec_244 : (image.code[244]?).bind decodeInstruction = some (.base (.ADD .x5 .x12 .x5)) := by rw [root_getElem?_eq 244 (by unfold codeLen; omega)]; rfl
theorem dec_245 : (image.code[245]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 245 (by unfold codeLen; omega)]; rfl
theorem dec_246 : (image.code[246]?).bind decodeInstruction = some (.base (.MUL .x7 .x17 .x6)) := by rw [root_getElem?_eq 246 (by unfold codeLen; omega)]; rfl
theorem dec_247 : (image.code[247]?).bind decodeInstruction = some (.base (.MULHU .x28 .x17 .x6)) := by rw [root_getElem?_eq 247 (by unfold codeLen; omega)]; rfl
theorem dec_248 : (image.code[248]?).bind decodeInstruction = some (.base (.ADD .x5 .x14 .x15)) := by rw [root_getElem?_eq 248 (by unfold codeLen; omega)]; rfl
theorem dec_249 : (image.code[249]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 249 (by unfold codeLen; omega)]; rfl
theorem dec_250 : (image.code[250]?).bind decodeInstruction = some (.base (.ADD .x5 .x10 .x5)) := by rw [root_getElem?_eq 250 (by unfold codeLen; omega)]; rfl
theorem dec_251 : (image.code[251]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 251 (by unfold codeLen; omega)]; rfl
theorem dec_252 : (image.code[252]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 252 (by unfold codeLen; omega)]; rfl
theorem dec_253 : (image.code[253]?).bind decodeInstruction = some (.base (.SLTU .x31 .x30 .x7)) := by rw [root_getElem?_eq 253 (by unfold codeLen; omega)]; rfl
theorem dec_254 : (image.code[254]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x31)) := by rw [root_getElem?_eq 254 (by unfold codeLen; omega)]; rfl
theorem dec_255 : (image.code[255]?).bind decodeInstruction = some (.base (.ADD .x7 .x30 .x16)) := by rw [root_getElem?_eq 255 (by unfold codeLen; omega)]; rfl
theorem dec_256 : (image.code[256]?).bind decodeInstruction = some (.base (.SLTU .x31 .x7 .x30)) := by rw [root_getElem?_eq 256 (by unfold codeLen; omega)]; rfl
theorem dec_257 : (image.code[257]?).bind decodeInstruction = some (.base (.ADD .x16 .x28 .x31)) := by rw [root_getElem?_eq 257 (by unfold codeLen; omega)]; rfl
theorem dec_258 : (image.code[258]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 258 (by unfold codeLen; omega)]; rfl
theorem dec_259 : (image.code[259]?).bind decodeInstruction = some (.base (.ADDI .x15 .x15 (1 : BitVec 12))) := by rw [root_getElem?_eq 259 (by unfold codeLen; omega)]; rfl
theorem dec_260 : (image.code[260]?).bind decodeInstruction = some (.base (.JAL .x0 (2097080 : BitVec 21))) := by rw [root_getElem?_eq 260 (by unfold codeLen; omega)]; rfl
theorem dec_261 : (image.code[261]?).bind decodeInstruction = some (.base (.ADD .x5 .x14 .x13)) := by rw [root_getElem?_eq 261 (by unfold codeLen; omega)]; rfl
theorem dec_262 : (image.code[262]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 262 (by unfold codeLen; omega)]; rfl
theorem dec_263 : (image.code[263]?).bind decodeInstruction = some (.base (.ADD .x5 .x10 .x5)) := by rw [root_getElem?_eq 263 (by unfold codeLen; omega)]; rfl
theorem dec_264 : (image.code[264]?).bind decodeInstruction = some (.base (.SD .x5 .x16 (0 : BitVec 12))) := by rw [root_getElem?_eq 264 (by unfold codeLen; omega)]; rfl
theorem dec_265 : (image.code[265]?).bind decodeInstruction = some (.base (.ADDI .x14 .x14 (1 : BitVec 12))) := by rw [root_getElem?_eq 265 (by unfold codeLen; omega)]; rfl
theorem dec_266 : (image.code[266]?).bind decodeInstruction = some (.base (.JAL .x0 (2097032 : BitVec 21))) := by rw [root_getElem?_eq 266 (by unfold codeLen; omega)]; rfl
theorem dec_267 : (image.code[267]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (32 : BitVec 12))) := by rw [root_getElem?_eq 267 (by unfold codeLen; omega)]; rfl
theorem dec_268 : (image.code[268]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 268 (by unfold codeLen; omega)]; rfl
theorem dec_269 : (image.code[269]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (24 : BitVec 12))) := by rw [root_getElem?_eq 269 (by unfold codeLen; omega)]; rfl
theorem dec_270 : (image.code[270]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (128 : BitVec 12))) := by rw [root_getElem?_eq 270 (by unfold codeLen; omega)]; rfl
theorem dec_271 : (image.code[271]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (136 : BitVec 12))) := by rw [root_getElem?_eq 271 (by unfold codeLen; omega)]; rfl
theorem dec_272 : (image.code[272]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (144 : BitVec 12))) := by rw [root_getElem?_eq 272 (by unfold codeLen; omega)]; rfl
theorem dec_273 : (image.code[273]?).bind decodeInstruction = some (.base (.SD .x21 .x13 (152 : BitVec 12))) := by rw [root_getElem?_eq 273 (by unfold codeLen; omega)]; rfl
theorem dec_274 : (image.code[274]?).bind decodeInstruction = some (.base (.ADDI .x5 .x13 (4095 : BitVec 12))) := by rw [root_getElem?_eq 274 (by unfold codeLen; omega)]; rfl
theorem dec_275 : (image.code[275]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 275 (by unfold codeLen; omega)]; rfl
theorem dec_276 : (image.code[276]?).bind decodeInstruction = some (.base (.ADD .x6 .x11 .x5)) := by rw [root_getElem?_eq 276 (by unfold codeLen; omega)]; rfl
theorem dec_277 : (image.code[277]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 277 (by unfold codeLen; omega)]; rfl
theorem dec_278 : (image.code[278]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (63 : BitVec 6))) := by rw [root_getElem?_eq 278 (by unfold codeLen; omega)]; rfl
theorem dec_279 : (image.code[279]?).bind decodeInstruction = some (.base (.ADD .x7 .x12 .x5)) := by rw [root_getElem?_eq 279 (by unfold codeLen; omega)]; rfl
theorem dec_280 : (image.code[280]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 280 (by unfold codeLen; omega)]; rfl
theorem dec_281 : (image.code[281]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (63 : BitVec 6))) := by rw [root_getElem?_eq 281 (by unfold codeLen; omega)]; rfl
theorem dec_282 : (image.code[282]?).bind decodeInstruction = some (.base (.XOR .x28 .x6 .x7)) := by rw [root_getElem?_eq 282 (by unfold codeLen; omega)]; rfl
theorem dec_283 : (image.code[283]?).bind decodeInstruction = some (.base (.SD .x21 .x28 (208 : BitVec 12))) := by rw [root_getElem?_eq 283 (by unfold codeLen; omega)]; rfl
theorem dec_284 : (image.code[284]?).bind decodeInstruction = some (.base (.BNE .x6 .x0 (32 : BitVec 13))) := by rw [root_getElem?_eq 284 (by unfold codeLen; omega)]; rfl
theorem dec_285 : (image.code[285]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 285 (by unfold codeLen; omega)]; rfl
theorem dec_286 : (image.code[286]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 286 (by unfold codeLen; omega)]; rfl
theorem dec_287 : (image.code[287]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 287 (by unfold codeLen; omega)]; rfl
theorem dec_288 : (image.code[288]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 288 (by unfold codeLen; omega)]; rfl
theorem dec_289 : (image.code[289]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 289 (by unfold codeLen; omega)]; rfl
theorem dec_290 : (image.code[290]?).bind decodeInstruction = some (.base (.JAL .x1 (2096388 : BitVec 21))) := by rw [root_getElem?_eq 290 (by unfold codeLen; omega)]; rfl
theorem dec_291 : (image.code[291]?).bind decodeInstruction = some (.base (.JAL .x0 (28 : BitVec 21))) := by rw [root_getElem?_eq 291 (by unfold codeLen; omega)]; rfl
theorem dec_292 : (image.code[292]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 292 (by unfold codeLen; omega)]; rfl
theorem dec_293 : (image.code[293]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 293 (by unfold codeLen; omega)]; rfl
theorem dec_294 : (image.code[294]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 294 (by unfold codeLen; omega)]; rfl
theorem dec_295 : (image.code[295]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 295 (by unfold codeLen; omega)]; rfl
theorem dec_296 : (image.code[296]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 296 (by unfold codeLen; omega)]; rfl
theorem dec_297 : (image.code[297]?).bind decodeInstruction = some (.base (.JAL .x1 (2096440 : BitVec 21))) := by rw [root_getElem?_eq 297 (by unfold codeLen; omega)]; rfl
theorem dec_298 : (image.code[298]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 298 (by unfold codeLen; omega)]; rfl
theorem dec_299 : (image.code[299]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 299 (by unfold codeLen; omega)]; rfl
theorem dec_300 : (image.code[300]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 300 (by unfold codeLen; omega)]; rfl
theorem dec_301 : (image.code[301]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 301 (by unfold codeLen; omega)]; rfl
theorem dec_302 : (image.code[302]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x5)) := by rw [root_getElem?_eq 302 (by unfold codeLen; omega)]; rfl
theorem dec_303 : (image.code[303]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 303 (by unfold codeLen; omega)]; rfl
theorem dec_304 : (image.code[304]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (63 : BitVec 6))) := by rw [root_getElem?_eq 304 (by unfold codeLen; omega)]; rfl
theorem dec_305 : (image.code[305]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (32 : BitVec 13))) := by rw [root_getElem?_eq 305 (by unfold codeLen; omega)]; rfl
theorem dec_306 : (image.code[306]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 306 (by unfold codeLen; omega)]; rfl
theorem dec_307 : (image.code[307]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 307 (by unfold codeLen; omega)]; rfl
theorem dec_308 : (image.code[308]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 308 (by unfold codeLen; omega)]; rfl
theorem dec_309 : (image.code[309]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 309 (by unfold codeLen; omega)]; rfl
theorem dec_310 : (image.code[310]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 310 (by unfold codeLen; omega)]; rfl
theorem dec_311 : (image.code[311]?).bind decodeInstruction = some (.base (.JAL .x1 (2096304 : BitVec 21))) := by rw [root_getElem?_eq 311 (by unfold codeLen; omega)]; rfl
theorem dec_312 : (image.code[312]?).bind decodeInstruction = some (.base (.JAL .x0 (28 : BitVec 21))) := by rw [root_getElem?_eq 312 (by unfold codeLen; omega)]; rfl
theorem dec_313 : (image.code[313]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 313 (by unfold codeLen; omega)]; rfl
theorem dec_314 : (image.code[314]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 314 (by unfold codeLen; omega)]; rfl
theorem dec_315 : (image.code[315]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 315 (by unfold codeLen; omega)]; rfl
theorem dec_316 : (image.code[316]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 316 (by unfold codeLen; omega)]; rfl
theorem dec_317 : (image.code[317]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 317 (by unfold codeLen; omega)]; rfl
theorem dec_318 : (image.code[318]?).bind decodeInstruction = some (.base (.JAL .x1 (2096356 : BitVec 21))) := by rw [root_getElem?_eq 318 (by unfold codeLen; omega)]; rfl
theorem dec_319 : (image.code[319]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (128 : BitVec 12))) := by rw [root_getElem?_eq 319 (by unfold codeLen; omega)]; rfl
theorem dec_320 : (image.code[320]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 320 (by unfold codeLen; omega)]; rfl
theorem dec_321 : (image.code[321]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 321 (by unfold codeLen; omega)]; rfl
theorem dec_322 : (image.code[322]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 322 (by unfold codeLen; omega)]; rfl
theorem dec_323 : (image.code[323]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (10 : BitVec 12))) := by rw [root_getElem?_eq 323 (by unfold codeLen; omega)]; rfl
theorem dec_324 : (image.code[324]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 324 (by unfold codeLen; omega)]; rfl
theorem dec_325 : (image.code[325]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 325 (by unfold codeLen; omega)]; rfl
theorem dec_326 : (image.code[326]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 326 (by unfold codeLen; omega)]; rfl
theorem dec_327 : (image.code[327]?).bind decodeInstruction = some (.base (.JAL .x1 (2096740 : BitVec 21))) := by rw [root_getElem?_eq 327 (by unfold codeLen; omega)]; rfl
theorem dec_328 : (image.code[328]?).bind decodeInstruction = some (.base (.LD .x28 .x21 (208 : BitVec 12))) := by rw [root_getElem?_eq 328 (by unfold codeLen; omega)]; rfl
theorem dec_329 : (image.code[329]?).bind decodeInstruction = some (.base (.BEQ .x28 .x0 (24 : BitVec 13))) := by rw [root_getElem?_eq 329 (by unfold codeLen; omega)]; rfl
theorem dec_330 : (image.code[330]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (128 : BitVec 12))) := by rw [root_getElem?_eq 330 (by unfold codeLen; omega)]; rfl
theorem dec_331 : (image.code[331]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 331 (by unfold codeLen; omega)]; rfl
theorem dec_332 : (image.code[332]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 332 (by unfold codeLen; omega)]; rfl
theorem dec_333 : (image.code[333]?).bind decodeInstruction = some (.base (.SLLI .x12 .x12 (1 : BitVec 6))) := by rw [root_getElem?_eq 333 (by unfold codeLen; omega)]; rfl
theorem dec_334 : (image.code[334]?).bind decodeInstruction = some (.base (.JAL .x1 (2096292 : BitVec 21))) := by rw [root_getElem?_eq 334 (by unfold codeLen; omega)]; rfl
theorem dec_335 : (image.code[335]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (24 : BitVec 12))) := by rw [root_getElem?_eq 335 (by unfold codeLen; omega)]; rfl
theorem dec_336 : (image.code[336]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 336 (by unfold codeLen; omega)]; rfl
theorem dec_337 : (image.code[337]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (40 : BitVec 12))) := by rw [root_getElem?_eq 337 (by unfold codeLen; omega)]; rfl
theorem dec_338 : (image.code[338]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (160 : BitVec 12))) := by rw [root_getElem?_eq 338 (by unfold codeLen; omega)]; rfl
theorem dec_339 : (image.code[339]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (168 : BitVec 12))) := by rw [root_getElem?_eq 339 (by unfold codeLen; omega)]; rfl
theorem dec_340 : (image.code[340]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (176 : BitVec 12))) := by rw [root_getElem?_eq 340 (by unfold codeLen; omega)]; rfl
theorem dec_341 : (image.code[341]?).bind decodeInstruction = some (.base (.SD .x21 .x13 (184 : BitVec 12))) := by rw [root_getElem?_eq 341 (by unfold codeLen; omega)]; rfl
theorem dec_342 : (image.code[342]?).bind decodeInstruction = some (.base (.SD .x21 .x14 (192 : BitVec 12))) := by rw [root_getElem?_eq 342 (by unfold codeLen; omega)]; rfl
theorem dec_343 : (image.code[343]?).bind decodeInstruction = some (.base (.SD .x21 .x15 (200 : BitVec 12))) := by rw [root_getElem?_eq 343 (by unfold codeLen; omega)]; rfl
theorem dec_344 : (image.code[344]?).bind decodeInstruction = some (.base (.ADDI .x11 .x14 (0 : BitVec 12))) := by rw [root_getElem?_eq 344 (by unfold codeLen; omega)]; rfl
theorem dec_345 : (image.code[345]?).bind decodeInstruction = some (.base (.JAL .x1 (2096136 : BitVec 21))) := by rw [root_getElem?_eq 345 (by unfold codeLen; omega)]; rfl
theorem dec_346 : (image.code[346]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (168 : BitVec 12))) := by rw [root_getElem?_eq 346 (by unfold codeLen; omega)]; rfl
theorem dec_347 : (image.code[347]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (200 : BitVec 12))) := by rw [root_getElem?_eq 347 (by unfold codeLen; omega)]; rfl
theorem dec_348 : (image.code[348]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (1 : BitVec 12))) := by rw [root_getElem?_eq 348 (by unfold codeLen; omega)]; rfl
theorem dec_349 : (image.code[349]?).bind decodeInstruction = some (.base (.JAL .x1 (2096120 : BitVec 21))) := by rw [root_getElem?_eq 349 (by unfold codeLen; omega)]; rfl
theorem dec_350 : (image.code[350]?).bind decodeInstruction = some (.base (.LD .x14 .x21 (192 : BitVec 12))) := by rw [root_getElem?_eq 350 (by unfold codeLen; omega)]; rfl
theorem dec_351 : (image.code[351]?).bind decodeInstruction = some (.base (.SLLI .x16 .x14 (6 : BitVec 6))) := by rw [root_getElem?_eq 351 (by unfold codeLen; omega)]; rfl
theorem dec_352 : (image.code[352]?).bind decodeInstruction = some (.base (.ADDI .x16 .x16 (4095 : BitVec 12))) := by rw [root_getElem?_eq 352 (by unfold codeLen; omega)]; rfl
theorem dec_353 : (image.code[353]?).bind decodeInstruction = some (.base (.BLT .x16 .x0 (292 : BitVec 13))) := by rw [root_getElem?_eq 353 (by unfold codeLen; omega)]; rfl
theorem dec_354 : (image.code[354]?).bind decodeInstruction = some (.base (.SRLI .x5 .x16 (6 : BitVec 6))) := by rw [root_getElem?_eq 354 (by unfold codeLen; omega)]; rfl
theorem dec_355 : (image.code[355]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 355 (by unfold codeLen; omega)]; rfl
theorem dec_356 : (image.code[356]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (176 : BitVec 12))) := by rw [root_getElem?_eq 356 (by unfold codeLen; omega)]; rfl
theorem dec_357 : (image.code[357]?).bind decodeInstruction = some (.base (.ADD .x5 .x6 .x5)) := by rw [root_getElem?_eq 357 (by unfold codeLen; omega)]; rfl
theorem dec_358 : (image.code[358]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 358 (by unfold codeLen; omega)]; rfl
theorem dec_359 : (image.code[359]?).bind decodeInstruction = some (.base (.ANDI .x6 .x16 (63 : BitVec 12))) := by rw [root_getElem?_eq 359 (by unfold codeLen; omega)]; rfl
theorem dec_360 : (image.code[360]?).bind decodeInstruction = some (.base (.SRL .x5 .x5 .x6)) := by rw [root_getElem?_eq 360 (by unfold codeLen; omega)]; rfl
theorem dec_361 : (image.code[361]?).bind decodeInstruction = some (.base (.ANDI .x17 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 361 (by unfold codeLen; omega)]; rfl
theorem dec_362 : (image.code[362]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (168 : BitVec 12))) := by rw [root_getElem?_eq 362 (by unfold codeLen; omega)]; rfl
theorem dec_363 : (image.code[363]?).bind decodeInstruction = some (.base (.LD .x28 .x21 (200 : BitVec 12))) := by rw [root_getElem?_eq 363 (by unfold codeLen; omega)]; rfl
theorem dec_364 : (image.code[364]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 364 (by unfold codeLen; omega)]; rfl
theorem dec_365 : (image.code[365]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 365 (by unfold codeLen; omega)]; rfl
theorem dec_366 : (image.code[366]?).bind decodeInstruction = some (.base (.BGE .x5 .x28 (44 : BitVec 13))) := by rw [root_getElem?_eq 366 (by unfold codeLen; omega)]; rfl
theorem dec_367 : (image.code[367]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 367 (by unfold codeLen; omega)]; rfl
theorem dec_368 : (image.code[368]?).bind decodeInstruction = some (.base (.ADD .x6 .x7 .x6)) := by rw [root_getElem?_eq 368 (by unfold codeLen; omega)]; rfl
theorem dec_369 : (image.code[369]?).bind decodeInstruction = some (.base (.LD .x29 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 369 (by unfold codeLen; omega)]; rfl
theorem dec_370 : (image.code[370]?).bind decodeInstruction = some (.base (.SRLI .x30 .x29 (63 : BitVec 6))) := by rw [root_getElem?_eq 370 (by unfold codeLen; omega)]; rfl
theorem dec_371 : (image.code[371]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (1 : BitVec 6))) := by rw [root_getElem?_eq 371 (by unfold codeLen; omega)]; rfl
theorem dec_372 : (image.code[372]?).bind decodeInstruction = some (.base (.OR .x29 .x29 .x17)) := by rw [root_getElem?_eq 372 (by unfold codeLen; omega)]; rfl
theorem dec_373 : (image.code[373]?).bind decodeInstruction = some (.base (.SD .x6 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 373 (by unfold codeLen; omega)]; rfl
theorem dec_374 : (image.code[374]?).bind decodeInstruction = some (.base (.ADDI .x17 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 374 (by unfold codeLen; omega)]; rfl
theorem dec_375 : (image.code[375]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 375 (by unfold codeLen; omega)]; rfl
theorem dec_376 : (image.code[376]?).bind decodeInstruction = some (.base (.JAL .x0 (2097112 : BitVec 21))) := by rw [root_getElem?_eq 376 (by unfold codeLen; omega)]; rfl
theorem dec_377 : (image.code[377]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (168 : BitVec 12))) := by rw [root_getElem?_eq 377 (by unfold codeLen; omega)]; rfl
theorem dec_378 : (image.code[378]?).bind decodeInstruction = some (.base (.LD .x28 .x21 (200 : BitVec 12))) := by rw [root_getElem?_eq 378 (by unfold codeLen; omega)]; rfl
theorem dec_379 : (image.code[379]?).bind decodeInstruction = some (.base (.SLLI .x5 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 379 (by unfold codeLen; omega)]; rfl
theorem dec_380 : (image.code[380]?).bind decodeInstruction = some (.base (.ADD .x5 .x7 .x5)) := by rw [root_getElem?_eq 380 (by unfold codeLen; omega)]; rfl
theorem dec_381 : (image.code[381]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 381 (by unfold codeLen; omega)]; rfl
theorem dec_382 : (image.code[382]?).bind decodeInstruction = some (.base (.BNE .x5 .x0 (24 : BitVec 13))) := by rw [root_getElem?_eq 382 (by unfold codeLen; omega)]; rfl
theorem dec_383 : (image.code[383]?).bind decodeInstruction = some (.base (.ADDI .x10 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 383 (by unfold codeLen; omega)]; rfl
theorem dec_384 : (image.code[384]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (184 : BitVec 12))) := by rw [root_getElem?_eq 384 (by unfold codeLen; omega)]; rfl
theorem dec_385 : (image.code[385]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 385 (by unfold codeLen; omega)]; rfl
theorem dec_386 : (image.code[386]?).bind decodeInstruction = some (.base (.JAL .x1 (2096436 : BitVec 21))) := by rw [root_getElem?_eq 386 (by unfold codeLen; omega)]; rfl
theorem dec_387 : (image.code[387]?).bind decodeInstruction = some (.base (.BLT .x10 .x0 (148 : BitVec 13))) := by rw [root_getElem?_eq 387 (by unfold codeLen; omega)]; rfl
theorem dec_388 : (image.code[388]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (168 : BitVec 12))) := by rw [root_getElem?_eq 388 (by unfold codeLen; omega)]; rfl
theorem dec_389 : (image.code[389]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 389 (by unfold codeLen; omega)]; rfl
theorem dec_390 : (image.code[390]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (184 : BitVec 12))) := by rw [root_getElem?_eq 390 (by unfold codeLen; omega)]; rfl
theorem dec_391 : (image.code[391]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (200 : BitVec 12))) := by rw [root_getElem?_eq 391 (by unfold codeLen; omega)]; rfl
theorem dec_392 : (image.code[392]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 392 (by unfold codeLen; omega)]; rfl
theorem dec_393 : (image.code[393]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 393 (by unfold codeLen; omega)]; rfl
theorem dec_394 : (image.code[394]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (60 : BitVec 13))) := by rw [root_getElem?_eq 394 (by unfold codeLen; omega)]; rfl
theorem dec_395 : (image.code[395]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 395 (by unfold codeLen; omega)]; rfl
theorem dec_396 : (image.code[396]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 396 (by unfold codeLen; omega)]; rfl
theorem dec_397 : (image.code[397]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 397 (by unfold codeLen; omega)]; rfl
theorem dec_398 : (image.code[398]?).bind decodeInstruction = some (.base (.ADD .x29 .x12 .x6)) := by rw [root_getElem?_eq 398 (by unfold codeLen; omega)]; rfl
theorem dec_399 : (image.code[399]?).bind decodeInstruction = some (.base (.LD .x29 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 399 (by unfold codeLen; omega)]; rfl
theorem dec_400 : (image.code[400]?).bind decodeInstruction = some (.base (.SLTU .x31 .x28 .x29)) := by rw [root_getElem?_eq 400 (by unfold codeLen; omega)]; rfl
theorem dec_401 : (image.code[401]?).bind decodeInstruction = some (.base (.SUB .x30 .x28 .x29)) := by rw [root_getElem?_eq 401 (by unfold codeLen; omega)]; rfl
theorem dec_402 : (image.code[402]?).bind decodeInstruction = some (.base (.SLTU .x28 .x30 .x7)) := by rw [root_getElem?_eq 402 (by unfold codeLen; omega)]; rfl
theorem dec_403 : (image.code[403]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 403 (by unfold codeLen; omega)]; rfl
theorem dec_404 : (image.code[404]?).bind decodeInstruction = some (.base (.OR .x7 .x31 .x28)) := by rw [root_getElem?_eq 404 (by unfold codeLen; omega)]; rfl
theorem dec_405 : (image.code[405]?).bind decodeInstruction = some (.base (.ADD .x29 .x10 .x6)) := by rw [root_getElem?_eq 405 (by unfold codeLen; omega)]; rfl
theorem dec_406 : (image.code[406]?).bind decodeInstruction = some (.base (.SD .x29 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 406 (by unfold codeLen; omega)]; rfl
theorem dec_407 : (image.code[407]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 407 (by unfold codeLen; omega)]; rfl
theorem dec_408 : (image.code[408]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 408 (by unfold codeLen; omega)]; rfl
theorem dec_409 : (image.code[409]?).bind decodeInstruction = some (.base (.SLLI .x6 .x13 (3 : BitVec 6))) := by rw [root_getElem?_eq 409 (by unfold codeLen; omega)]; rfl
theorem dec_410 : (image.code[410]?).bind decodeInstruction = some (.base (.ADD .x6 .x10 .x6)) := by rw [root_getElem?_eq 410 (by unfold codeLen; omega)]; rfl
theorem dec_411 : (image.code[411]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 411 (by unfold codeLen; omega)]; rfl
theorem dec_412 : (image.code[412]?).bind decodeInstruction = some (.base (.SUB .x28 .x28 .x7)) := by rw [root_getElem?_eq 412 (by unfold codeLen; omega)]; rfl
theorem dec_413 : (image.code[413]?).bind decodeInstruction = some (.base (.SD .x6 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 413 (by unfold codeLen; omega)]; rfl
theorem dec_414 : (image.code[414]?).bind decodeInstruction = some (.base (.SRLI .x5 .x16 (6 : BitVec 6))) := by rw [root_getElem?_eq 414 (by unfold codeLen; omega)]; rfl
theorem dec_415 : (image.code[415]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 415 (by unfold codeLen; omega)]; rfl
theorem dec_416 : (image.code[416]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (160 : BitVec 12))) := by rw [root_getElem?_eq 416 (by unfold codeLen; omega)]; rfl
theorem dec_417 : (image.code[417]?).bind decodeInstruction = some (.base (.ADD .x5 .x6 .x5)) := by rw [root_getElem?_eq 417 (by unfold codeLen; omega)]; rfl
theorem dec_418 : (image.code[418]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 418 (by unfold codeLen; omega)]; rfl
theorem dec_419 : (image.code[419]?).bind decodeInstruction = some (.base (.ANDI .x28 .x16 (63 : BitVec 12))) := by rw [root_getElem?_eq 419 (by unfold codeLen; omega)]; rfl
theorem dec_420 : (image.code[420]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 420 (by unfold codeLen; omega)]; rfl
theorem dec_421 : (image.code[421]?).bind decodeInstruction = some (.base (.SLL .x29 .x29 .x28)) := by rw [root_getElem?_eq 421 (by unfold codeLen; omega)]; rfl
theorem dec_422 : (image.code[422]?).bind decodeInstruction = some (.base (.OR .x7 .x7 .x29)) := by rw [root_getElem?_eq 422 (by unfold codeLen; omega)]; rfl
theorem dec_423 : (image.code[423]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 423 (by unfold codeLen; omega)]; rfl
theorem dec_424 : (image.code[424]?).bind decodeInstruction = some (.base (.ADDI .x16 .x16 (4095 : BitVec 12))) := by rw [root_getElem?_eq 424 (by unfold codeLen; omega)]; rfl
theorem dec_425 : (image.code[425]?).bind decodeInstruction = some (.base (.JAL .x0 (2096864 : BitVec 21))) := by rw [root_getElem?_eq 425 (by unfold codeLen; omega)]; rfl
theorem dec_426 : (image.code[426]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (40 : BitVec 12))) := by rw [root_getElem?_eq 426 (by unfold codeLen; omega)]; rfl
theorem dec_427 : (image.code[427]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 427 (by unfold codeLen; omega)]; rfl
theorem dec_428 : (image.code[428]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (24 : BitVec 12))) := by rw [root_getElem?_eq 428 (by unfold codeLen; omega)]; rfl
theorem dec_429 : (image.code[429]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (128 : BitVec 12))) := by rw [root_getElem?_eq 429 (by unfold codeLen; omega)]; rfl
theorem dec_430 : (image.code[430]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (136 : BitVec 12))) := by rw [root_getElem?_eq 430 (by unfold codeLen; omega)]; rfl
theorem dec_431 : (image.code[431]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (144 : BitVec 12))) := by rw [root_getElem?_eq 431 (by unfold codeLen; omega)]; rfl
theorem dec_432 : (image.code[432]?).bind decodeInstruction = some (.base (.SD .x21 .x13 (152 : BitVec 12))) := by rw [root_getElem?_eq 432 (by unfold codeLen; omega)]; rfl
theorem dec_433 : (image.code[433]?).bind decodeInstruction = some (.base (.SLLI .x5 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 433 (by unfold codeLen; omega)]; rfl
theorem dec_434 : (image.code[434]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 434 (by unfold codeLen; omega)]; rfl
theorem dec_435 : (image.code[435]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 435 (by unfold codeLen; omega)]; rfl
theorem dec_436 : (image.code[436]?).bind decodeInstruction = some (.base (.ADD .x6 .x12 .x5)) := by rw [root_getElem?_eq 436 (by unfold codeLen; omega)]; rfl
theorem dec_437 : (image.code[437]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 437 (by unfold codeLen; omega)]; rfl
theorem dec_438 : (image.code[438]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (63 : BitVec 6))) := by rw [root_getElem?_eq 438 (by unfold codeLen; omega)]; rfl
theorem dec_439 : (image.code[439]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (208 : BitVec 12))) := by rw [root_getElem?_eq 439 (by unfold codeLen; omega)]; rfl
theorem dec_440 : (image.code[440]?).bind decodeInstruction = some (.base (.BNE .x6 .x0 (32 : BitVec 13))) := by rw [root_getElem?_eq 440 (by unfold codeLen; omega)]; rfl
theorem dec_441 : (image.code[441]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (11 : BitVec 12))) := by rw [root_getElem?_eq 441 (by unfold codeLen; omega)]; rfl
theorem dec_442 : (image.code[442]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 442 (by unfold codeLen; omega)]; rfl
theorem dec_443 : (image.code[443]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 443 (by unfold codeLen; omega)]; rfl
theorem dec_444 : (image.code[444]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 444 (by unfold codeLen; omega)]; rfl
theorem dec_445 : (image.code[445]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 445 (by unfold codeLen; omega)]; rfl
theorem dec_446 : (image.code[446]?).bind decodeInstruction = some (.base (.JAL .x1 (2095764 : BitVec 21))) := by rw [root_getElem?_eq 446 (by unfold codeLen; omega)]; rfl
theorem dec_447 : (image.code[447]?).bind decodeInstruction = some (.base (.JAL .x0 (28 : BitVec 21))) := by rw [root_getElem?_eq 447 (by unfold codeLen; omega)]; rfl
theorem dec_448 : (image.code[448]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (11 : BitVec 12))) := by rw [root_getElem?_eq 448 (by unfold codeLen; omega)]; rfl
theorem dec_449 : (image.code[449]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 449 (by unfold codeLen; omega)]; rfl
theorem dec_450 : (image.code[450]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 450 (by unfold codeLen; omega)]; rfl
theorem dec_451 : (image.code[451]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (144 : BitVec 12))) := by rw [root_getElem?_eq 451 (by unfold codeLen; omega)]; rfl
theorem dec_452 : (image.code[452]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 452 (by unfold codeLen; omega)]; rfl
theorem dec_453 : (image.code[453]?).bind decodeInstruction = some (.base (.JAL .x1 (2095816 : BitVec 21))) := by rw [root_getElem?_eq 453 (by unfold codeLen; omega)]; rfl
theorem dec_454 : (image.code[454]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (128 : BitVec 12))) := by rw [root_getElem?_eq 454 (by unfold codeLen; omega)]; rfl
theorem dec_455 : (image.code[455]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 455 (by unfold codeLen; omega)]; rfl
theorem dec_456 : (image.code[456]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (11 : BitVec 12))) := by rw [root_getElem?_eq 456 (by unfold codeLen; omega)]; rfl
theorem dec_457 : (image.code[457]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 457 (by unfold codeLen; omega)]; rfl
theorem dec_458 : (image.code[458]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 458 (by unfold codeLen; omega)]; rfl
theorem dec_459 : (image.code[459]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (152 : BitVec 12))) := by rw [root_getElem?_eq 459 (by unfold codeLen; omega)]; rfl
theorem dec_460 : (image.code[460]?).bind decodeInstruction = some (.base (.SLLI .x14 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 460 (by unfold codeLen; omega)]; rfl
theorem dec_461 : (image.code[461]?).bind decodeInstruction = some (.base (.ADDI .x15 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 461 (by unfold codeLen; omega)]; rfl
theorem dec_462 : (image.code[462]?).bind decodeInstruction = some (.base (.JAL .x1 (2096652 : BitVec 21))) := by rw [root_getElem?_eq 462 (by unfold codeLen; omega)]; rfl
theorem dec_463 : (image.code[463]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (208 : BitVec 12))) := by rw [root_getElem?_eq 463 (by unfold codeLen; omega)]; rfl
theorem dec_464 : (image.code[464]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (36 : BitVec 13))) := by rw [root_getElem?_eq 464 (by unfold codeLen; omega)]; rfl
theorem dec_465 : (image.code[465]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (128 : BitVec 12))) := by rw [root_getElem?_eq 465 (by unfold codeLen; omega)]; rfl
theorem dec_466 : (image.code[466]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 466 (by unfold codeLen; omega)]; rfl
theorem dec_467 : (image.code[467]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 467 (by unfold codeLen; omega)]; rfl
theorem dec_468 : (image.code[468]?).bind decodeInstruction = some (.base (.JAL .x1 (2095756 : BitVec 21))) := by rw [root_getElem?_eq 468 (by unfold codeLen; omega)]; rfl
theorem dec_469 : (image.code[469]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (136 : BitVec 12))) := by rw [root_getElem?_eq 469 (by unfold codeLen; omega)]; rfl
theorem dec_470 : (image.code[470]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 470 (by unfold codeLen; omega)]; rfl
theorem dec_471 : (image.code[471]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (1 : BitVec 12))) := by rw [root_getElem?_eq 471 (by unfold codeLen; omega)]; rfl
theorem dec_472 : (image.code[472]?).bind decodeInstruction = some (.base (.JAL .x1 (2095740 : BitVec 21))) := by rw [root_getElem?_eq 472 (by unfold codeLen; omega)]; rfl
theorem dec_473 : (image.code[473]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (24 : BitVec 12))) := by rw [root_getElem?_eq 473 (by unfold codeLen; omega)]; rfl
theorem dec_474 : (image.code[474]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 474 (by unfold codeLen; omega)]; rfl
theorem dec_475 : (image.code[475]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (56 : BitVec 12))) := by rw [root_getElem?_eq 475 (by unfold codeLen; omega)]; rfl
theorem dec_476 : (image.code[476]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (248 : BitVec 12))) := by rw [root_getElem?_eq 476 (by unfold codeLen; omega)]; rfl
theorem dec_477 : (image.code[477]?).bind decodeInstruction = some (.base (.ADDI .x13 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 477 (by unfold codeLen; omega)]; rfl
theorem dec_478 : (image.code[478]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 478 (by unfold codeLen; omega)]; rfl
theorem dec_479 : (image.code[479]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 479 (by unfold codeLen; omega)]; rfl
theorem dec_480 : (image.code[480]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 480 (by unfold codeLen; omega)]; rfl
theorem dec_481 : (image.code[481]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 481 (by unfold codeLen; omega)]; rfl
theorem dec_482 : (image.code[482]?).bind decodeInstruction = some (.base (.JAL .x1 (2096936 : BitVec 21))) := by rw [root_getElem?_eq 482 (by unfold codeLen; omega)]; rfl
theorem dec_483 : (image.code[483]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 483 (by unfold codeLen; omega)]; rfl
theorem dec_484 : (image.code[484]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 484 (by unfold codeLen; omega)]; rfl
theorem dec_485 : (image.code[485]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 485 (by unfold codeLen; omega)]; rfl
theorem dec_486 : (image.code[486]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 486 (by unfold codeLen; omega)]; rfl
theorem dec_487 : (image.code[487]?).bind decodeInstruction = some (.base (.JAL .x1 (2095880 : BitVec 21))) := by rw [root_getElem?_eq 487 (by unfold codeLen; omega)]; rfl
theorem dec_488 : (image.code[488]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (84 : BitVec 13))) := by rw [root_getElem?_eq 488 (by unfold codeLen; omega)]; rfl
theorem dec_489 : (image.code[489]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 489 (by unfold codeLen; omega)]; rfl
theorem dec_490 : (image.code[490]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 490 (by unfold codeLen; omega)]; rfl
theorem dec_491 : (image.code[491]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 491 (by unfold codeLen; omega)]; rfl
theorem dec_492 : (image.code[492]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 492 (by unfold codeLen; omega)]; rfl
theorem dec_493 : (image.code[493]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 493 (by unfold codeLen; omega)]; rfl
theorem dec_494 : (image.code[494]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 494 (by unfold codeLen; omega)]; rfl
theorem dec_495 : (image.code[495]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (56 : BitVec 13))) := by rw [root_getElem?_eq 495 (by unfold codeLen; omega)]; rfl
theorem dec_496 : (image.code[496]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 496 (by unfold codeLen; omega)]; rfl
theorem dec_497 : (image.code[497]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 497 (by unfold codeLen; omega)]; rfl
theorem dec_498 : (image.code[498]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 498 (by unfold codeLen; omega)]; rfl
theorem dec_499 : (image.code[499]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 499 (by unfold codeLen; omega)]; rfl
theorem dec_500 : (image.code[500]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (36 : BitVec 13))) := by rw [root_getElem?_eq 500 (by unfold codeLen; omega)]; rfl
theorem dec_501 : (image.code[501]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 501 (by unfold codeLen; omega)]; rfl
theorem dec_502 : (image.code[502]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 502 (by unfold codeLen; omega)]; rfl
theorem dec_503 : (image.code[503]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 503 (by unfold codeLen; omega)]; rfl
theorem dec_504 : (image.code[504]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x7)) := by rw [root_getElem?_eq 504 (by unfold codeLen; omega)]; rfl
theorem dec_505 : (image.code[505]?).bind decodeInstruction = some (.base (.SLTU .x7 .x31 .x7)) := by rw [root_getElem?_eq 505 (by unfold codeLen; omega)]; rfl
theorem dec_506 : (image.code[506]?).bind decodeInstruction = some (.base (.SD .x29 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 506 (by unfold codeLen; omega)]; rfl
theorem dec_507 : (image.code[507]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 507 (by unfold codeLen; omega)]; rfl
theorem dec_508 : (image.code[508]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 508 (by unfold codeLen; omega)]; rfl
theorem dec_509 : (image.code[509]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (56 : BitVec 12))) := by rw [root_getElem?_eq 509 (by unfold codeLen; omega)]; rfl
theorem dec_510 : (image.code[510]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 510 (by unfold codeLen; omega)]; rfl
theorem dec_511 : (image.code[511]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (56 : BitVec 12))) := by rw [root_getElem?_eq 511 (by unfold codeLen; omega)]; rfl
theorem dec_512 : (image.code[512]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (248 : BitVec 12))) := by rw [root_getElem?_eq 512 (by unfold codeLen; omega)]; rfl
theorem dec_513 : (image.code[513]?).bind decodeInstruction = some (.base (.ADDI .x13 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 513 (by unfold codeLen; omega)]; rfl
theorem dec_514 : (image.code[514]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 514 (by unfold codeLen; omega)]; rfl
theorem dec_515 : (image.code[515]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 515 (by unfold codeLen; omega)]; rfl
theorem dec_516 : (image.code[516]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 516 (by unfold codeLen; omega)]; rfl
theorem dec_517 : (image.code[517]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 517 (by unfold codeLen; omega)]; rfl
theorem dec_518 : (image.code[518]?).bind decodeInstruction = some (.base (.JAL .x1 (2096792 : BitVec 21))) := by rw [root_getElem?_eq 518 (by unfold codeLen; omega)]; rfl
theorem dec_519 : (image.code[519]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 519 (by unfold codeLen; omega)]; rfl
theorem dec_520 : (image.code[520]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 520 (by unfold codeLen; omega)]; rfl
theorem dec_521 : (image.code[521]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 521 (by unfold codeLen; omega)]; rfl
theorem dec_522 : (image.code[522]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 522 (by unfold codeLen; omega)]; rfl
theorem dec_523 : (image.code[523]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 523 (by unfold codeLen; omega)]; rfl
theorem dec_524 : (image.code[524]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 524 (by unfold codeLen; omega)]; rfl
theorem dec_525 : (image.code[525]?).bind decodeInstruction = some (.base (.BGE .x5 .x0 (60 : BitVec 13))) := by rw [root_getElem?_eq 525 (by unfold codeLen; omega)]; rfl
theorem dec_526 : (image.code[526]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 526 (by unfold codeLen; omega)]; rfl
theorem dec_527 : (image.code[527]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 527 (by unfold codeLen; omega)]; rfl
theorem dec_528 : (image.code[528]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 528 (by unfold codeLen; omega)]; rfl
theorem dec_529 : (image.code[529]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 529 (by unfold codeLen; omega)]; rfl
theorem dec_530 : (image.code[530]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (40 : BitVec 13))) := by rw [root_getElem?_eq 530 (by unfold codeLen; omega)]; rfl
theorem dec_531 : (image.code[531]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 531 (by unfold codeLen; omega)]; rfl
theorem dec_532 : (image.code[532]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 532 (by unfold codeLen; omega)]; rfl
theorem dec_533 : (image.code[533]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 533 (by unfold codeLen; omega)]; rfl
theorem dec_534 : (image.code[534]?).bind decodeInstruction = some (.base (.SLTU .x31 .x30 .x7)) := by rw [root_getElem?_eq 534 (by unfold codeLen; omega)]; rfl
theorem dec_535 : (image.code[535]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 535 (by unfold codeLen; omega)]; rfl
theorem dec_536 : (image.code[536]?).bind decodeInstruction = some (.base (.ADDI .x7 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 536 (by unfold codeLen; omega)]; rfl
theorem dec_537 : (image.code[537]?).bind decodeInstruction = some (.base (.SD .x29 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 537 (by unfold codeLen; omega)]; rfl
theorem dec_538 : (image.code[538]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 538 (by unfold codeLen; omega)]; rfl
theorem dec_539 : (image.code[539]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116 : BitVec 21))) := by rw [root_getElem?_eq 539 (by unfold codeLen; omega)]; rfl
theorem dec_540 : (image.code[540]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (56 : BitVec 12))) := by rw [root_getElem?_eq 540 (by unfold codeLen; omega)]; rfl
theorem dec_541 : (image.code[541]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 541 (by unfold codeLen; omega)]; rfl
theorem dec_542 : (image.code[542]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (56 : BitVec 12))) := by rw [root_getElem?_eq 542 (by unfold codeLen; omega)]; rfl
theorem dec_543 : (image.code[543]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (248 : BitVec 12))) := by rw [root_getElem?_eq 543 (by unfold codeLen; omega)]; rfl
theorem dec_544 : (image.code[544]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (232 : BitVec 12))) := by rw [root_getElem?_eq 544 (by unfold codeLen; omega)]; rfl
theorem dec_545 : (image.code[545]?).bind decodeInstruction = some (.base (.ADDI .x5 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 545 (by unfold codeLen; omega)]; rfl
theorem dec_546 : (image.code[546]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 546 (by unfold codeLen; omega)]; rfl
theorem dec_547 : (image.code[547]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 547 (by unfold codeLen; omega)]; rfl
theorem dec_548 : (image.code[548]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 548 (by unfold codeLen; omega)]; rfl
theorem dec_549 : (image.code[549]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 549 (by unfold codeLen; omega)]; rfl
theorem dec_550 : (image.code[550]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 550 (by unfold codeLen; omega)]; rfl
theorem dec_551 : (image.code[551]?).bind decodeInstruction = some (.base (.JAL .x1 (2095344 : BitVec 21))) := by rw [root_getElem?_eq 551 (by unfold codeLen; omega)]; rfl
theorem dec_552 : (image.code[552]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 552 (by unfold codeLen; omega)]; rfl
theorem dec_553 : (image.code[553]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 553 (by unfold codeLen; omega)]; rfl
theorem dec_554 : (image.code[554]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 554 (by unfold codeLen; omega)]; rfl
theorem dec_555 : (image.code[555]?).bind decodeInstruction = some (.base (.ADDI .x6 .x9 (4095 : BitVec 12))) := by rw [root_getElem?_eq 555 (by unfold codeLen; omega)]; rfl
theorem dec_556 : (image.code[556]?).bind decodeInstruction = some (.base (.SLLI .x6 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 556 (by unfold codeLen; omega)]; rfl
theorem dec_557 : (image.code[557]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)) := by rw [root_getElem?_eq 557 (by unfold codeLen; omega)]; rfl
theorem dec_558 : (image.code[558]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 558 (by unfold codeLen; omega)]; rfl
theorem dec_559 : (image.code[559]?).bind decodeInstruction = some (.base (.SRAI .x6 .x6 (63 : BitVec 6))) := by rw [root_getElem?_eq 559 (by unfold codeLen; omega)]; rfl
theorem dec_560 : (image.code[560]?).bind decodeInstruction = some (.base (.ADDI .x7 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 560 (by unfold codeLen; omega)]; rfl
theorem dec_561 : (image.code[561]?).bind decodeInstruction = some (.base (.SLLI .x28 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 561 (by unfold codeLen; omega)]; rfl
theorem dec_562 : (image.code[562]?).bind decodeInstruction = some (.base (.BGE .x7 .x28 (24 : BitVec 13))) := by rw [root_getElem?_eq 562 (by unfold codeLen; omega)]; rfl
theorem dec_563 : (image.code[563]?).bind decodeInstruction = some (.base (.SLLI .x29 .x7 (3 : BitVec 6))) := by rw [root_getElem?_eq 563 (by unfold codeLen; omega)]; rfl
theorem dec_564 : (image.code[564]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 564 (by unfold codeLen; omega)]; rfl
theorem dec_565 : (image.code[565]?).bind decodeInstruction = some (.base (.SD .x29 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 565 (by unfold codeLen; omega)]; rfl
theorem dec_566 : (image.code[566]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 566 (by unfold codeLen; omega)]; rfl
theorem dec_567 : (image.code[567]?).bind decodeInstruction = some (.base (.JAL .x0 (2097132 : BitVec 21))) := by rw [root_getElem?_eq 567 (by unfold codeLen; omega)]; rfl
theorem dec_568 : (image.code[568]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 568 (by unfold codeLen; omega)]; rfl
theorem dec_569 : (image.code[569]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 569 (by unfold codeLen; omega)]; rfl
theorem dec_570 : (image.code[570]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 570 (by unfold codeLen; omega)]; rfl
theorem dec_571 : (image.code[571]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 571 (by unfold codeLen; omega)]; rfl
theorem dec_572 : (image.code[572]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 572 (by unfold codeLen; omega)]; rfl
theorem dec_573 : (image.code[573]?).bind decodeInstruction = some (.base (.JAL .x1 (2095256 : BitVec 21))) := by rw [root_getElem?_eq 573 (by unfold codeLen; omega)]; rfl
theorem dec_574 : (image.code[574]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 574 (by unfold codeLen; omega)]; rfl
theorem dec_575 : (image.code[575]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 575 (by unfold codeLen; omega)]; rfl
theorem dec_576 : (image.code[576]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 576 (by unfold codeLen; omega)]; rfl
theorem dec_577 : (image.code[577]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 577 (by unfold codeLen; omega)]; rfl
theorem dec_578 : (image.code[578]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (43 : BitVec 12))) := by rw [root_getElem?_eq 578 (by unfold codeLen; omega)]; rfl
theorem dec_579 : (image.code[579]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 579 (by unfold codeLen; omega)]; rfl
theorem dec_580 : (image.code[580]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 580 (by unfold codeLen; omega)]; rfl
theorem dec_581 : (image.code[581]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 581 (by unfold codeLen; omega)]; rfl
theorem dec_582 : (image.code[582]?).bind decodeInstruction = some (.base (.MUL .x13 .x13 .x18)) := by rw [root_getElem?_eq 582 (by unfold codeLen; omega)]; rfl
theorem dec_583 : (image.code[583]?).bind decodeInstruction = some (.base (.ADD .x13 .x22 .x13)) := by rw [root_getElem?_eq 583 (by unfold codeLen; omega)]; rfl
theorem dec_584 : (image.code[584]?).bind decodeInstruction = some (.base (.JAL .x1 (2096528 : BitVec 21))) := by rw [root_getElem?_eq 584 (by unfold codeLen; omega)]; rfl
theorem dec_585 : (image.code[585]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 585 (by unfold codeLen; omega)]; rfl
theorem dec_586 : (image.code[586]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 586 (by unfold codeLen; omega)]; rfl
theorem dec_587 : (image.code[587]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 587 (by unfold codeLen; omega)]; rfl
theorem dec_588 : (image.code[588]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 588 (by unfold codeLen; omega)]; rfl
theorem dec_589 : (image.code[589]?).bind decodeInstruction = some (.base (.JAL .x1 (2095472 : BitVec 21))) := by rw [root_getElem?_eq 589 (by unfold codeLen; omega)]; rfl
theorem dec_590 : (image.code[590]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (424 : BitVec 13))) := by rw [root_getElem?_eq 590 (by unfold codeLen; omega)]; rfl
theorem dec_591 : (image.code[591]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 591 (by unfold codeLen; omega)]; rfl
theorem dec_592 : (image.code[592]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 592 (by unfold codeLen; omega)]; rfl
theorem dec_593 : (image.code[593]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 593 (by unfold codeLen; omega)]; rfl
theorem dec_594 : (image.code[594]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 594 (by unfold codeLen; omega)]; rfl
theorem dec_595 : (image.code[595]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 595 (by unfold codeLen; omega)]; rfl
theorem dec_596 : (image.code[596]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 596 (by unfold codeLen; omega)]; rfl
theorem dec_597 : (image.code[597]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (184 : BitVec 13))) := by rw [root_getElem?_eq 597 (by unfold codeLen; omega)]; rfl
theorem dec_598 : (image.code[598]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 598 (by unfold codeLen; omega)]; rfl
theorem dec_599 : (image.code[599]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 599 (by unfold codeLen; omega)]; rfl
theorem dec_600 : (image.code[600]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 600 (by unfold codeLen; omega)]; rfl
theorem dec_601 : (image.code[601]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6 : BitVec 12))) := by rw [root_getElem?_eq 601 (by unfold codeLen; omega)]; rfl
theorem dec_602 : (image.code[602]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 602 (by unfold codeLen; omega)]; rfl
theorem dec_603 : (image.code[603]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 603 (by unfold codeLen; omega)]; rfl
theorem dec_604 : (image.code[604]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 604 (by unfold codeLen; omega)]; rfl
theorem dec_605 : (image.code[605]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 605 (by unfold codeLen; omega)]; rfl
theorem dec_606 : (image.code[606]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 606 (by unfold codeLen; omega)]; rfl
theorem dec_607 : (image.code[607]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 607 (by unfold codeLen; omega)]; rfl
theorem dec_608 : (image.code[608]?).bind decodeInstruction = some (.base (.BGE .x5 .x13 (48 : BitVec 13))) := by rw [root_getElem?_eq 608 (by unfold codeLen; omega)]; rfl
theorem dec_609 : (image.code[609]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 (3 : BitVec 6))) := by rw [root_getElem?_eq 609 (by unfold codeLen; omega)]; rfl
theorem dec_610 : (image.code[610]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x6)) := by rw [root_getElem?_eq 610 (by unfold codeLen; omega)]; rfl
theorem dec_611 : (image.code[611]?).bind decodeInstruction = some (.base (.LD .x28 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 611 (by unfold codeLen; omega)]; rfl
theorem dec_612 : (image.code[612]?).bind decodeInstruction = some (.base (.SRLI .x30 .x28 (63 : BitVec 6))) := by rw [root_getElem?_eq 612 (by unfold codeLen; omega)]; rfl
theorem dec_613 : (image.code[613]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (1 : BitVec 6))) := by rw [root_getElem?_eq 613 (by unfold codeLen; omega)]; rfl
theorem dec_614 : (image.code[614]?).bind decodeInstruction = some (.base (.OR .x29 .x29 .x7)) := by rw [root_getElem?_eq 614 (by unfold codeLen; omega)]; rfl
theorem dec_615 : (image.code[615]?).bind decodeInstruction = some (.base (.ADDI .x7 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 615 (by unfold codeLen; omega)]; rfl
theorem dec_616 : (image.code[616]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x6)) := by rw [root_getElem?_eq 616 (by unfold codeLen; omega)]; rfl
theorem dec_617 : (image.code[617]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 617 (by unfold codeLen; omega)]; rfl
theorem dec_618 : (image.code[618]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 618 (by unfold codeLen; omega)]; rfl
theorem dec_619 : (image.code[619]?).bind decodeInstruction = some (.base (.JAL .x0 (2097108 : BitVec 21))) := by rw [root_getElem?_eq 619 (by unfold codeLen; omega)]; rfl
theorem dec_620 : (image.code[620]?).bind decodeInstruction = some (.base (.BNE .x7 .x0 (40 : BitVec 13))) := by rw [root_getElem?_eq 620 (by unfold codeLen; omega)]; rfl
theorem dec_621 : (image.code[621]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 621 (by unfold codeLen; omega)]; rfl
theorem dec_622 : (image.code[622]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 622 (by unfold codeLen; omega)]; rfl
theorem dec_623 : (image.code[623]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 623 (by unfold codeLen; omega)]; rfl
theorem dec_624 : (image.code[624]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (42 : BitVec 12))) := by rw [root_getElem?_eq 624 (by unfold codeLen; omega)]; rfl
theorem dec_625 : (image.code[625]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 625 (by unfold codeLen; omega)]; rfl
theorem dec_626 : (image.code[626]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 626 (by unfold codeLen; omega)]; rfl
theorem dec_627 : (image.code[627]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 627 (by unfold codeLen; omega)]; rfl
theorem dec_628 : (image.code[628]?).bind decodeInstruction = some (.base (.JAL .x1 (2095468 : BitVec 21))) := by rw [root_getElem?_eq 628 (by unfold codeLen; omega)]; rfl
theorem dec_629 : (image.code[629]?).bind decodeInstruction = some (.base (.BLT .x10 .x0 (268 : BitVec 13))) := by rw [root_getElem?_eq 629 (by unfold codeLen; omega)]; rfl
theorem dec_630 : (image.code[630]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (248 : BitVec 12))) := by rw [root_getElem?_eq 630 (by unfold codeLen; omega)]; rfl
theorem dec_631 : (image.code[631]?).bind decodeInstruction = some (.base (.SLLI .x6 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 631 (by unfold codeLen; omega)]; rfl
theorem dec_632 : (image.code[632]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 632 (by unfold codeLen; omega)]; rfl
theorem dec_633 : (image.code[633]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 633 (by unfold codeLen; omega)]; rfl
theorem dec_634 : (image.code[634]?).bind decodeInstruction = some (.base (.BGE .x28 .x6 (248 : BitVec 13))) := by rw [root_getElem?_eq 634 (by unfold codeLen; omega)]; rfl
theorem dec_635 : (image.code[635]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 635 (by unfold codeLen; omega)]; rfl
theorem dec_636 : (image.code[636]?).bind decodeInstruction = some (.base (.ADD .x29 .x5 .x29)) := by rw [root_getElem?_eq 636 (by unfold codeLen; omega)]; rfl
theorem dec_637 : (image.code[637]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 637 (by unfold codeLen; omega)]; rfl
theorem dec_638 : (image.code[638]?).bind decodeInstruction = some (.base (.ADD .x31 .x30 .x7)) := by rw [root_getElem?_eq 638 (by unfold codeLen; omega)]; rfl
theorem dec_639 : (image.code[639]?).bind decodeInstruction = some (.base (.SLTU .x7 .x31 .x7)) := by rw [root_getElem?_eq 639 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
