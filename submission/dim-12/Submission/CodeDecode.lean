import Submission.CodeLookup

namespace HermiteSVP.LLL12
open Riscv RiscvZkvm.Rv64

theorem dec_0 : (RiscvArtifact.image.code[0]?).bind decodeInstruction = some (.base (.ADDI .x3 .x0 (160#12))) := decode_at 0 167772563 _ (by decide) rfl rfl
theorem dec_1 : (RiscvArtifact.image.code[1]?).bind decodeInstruction = some (.base (.ADDI .x4 .x0 (12#12))) := decode_at 1 12583443 _ (by decide) rfl rfl
theorem dec_2 : (RiscvArtifact.image.code[2]?).bind decodeInstruction = some (.base (.ADDI .x19 .x10 (0#12))) := decode_at 2 330131 _ (by decide) rfl rfl
theorem dec_3 : (RiscvArtifact.image.code[3]?).bind decodeInstruction = some (.base (.ADDI .x18 .x11 (0#12))) := decode_at 3 362771 _ (by decide) rfl rfl
theorem dec_4 : (RiscvArtifact.image.code[4]?).bind decodeInstruction = some (.base (.ADDI .x9 .x12 (0#12))) := decode_at 4 394387 _ (by decide) rfl rfl
theorem dec_5 : (RiscvArtifact.image.code[5]?).bind decodeInstruction = some (.base (.ADDI .x8 .x15 (0#12))) := decode_at 5 492563 _ (by decide) rfl rfl
theorem dec_6 : (RiscvArtifact.image.code[6]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0#12))) := decode_at 6 2707 _ (by decide) rfl rfl
theorem dec_7 : (RiscvArtifact.image.code[7]?).bind decodeInstruction = some (.base (.BGE .x21 .x9 (72#13))) := decode_at 7 77255779 _ (by decide) rfl rfl
theorem dec_8 : (RiscvArtifact.image.code[8]?).bind decodeInstruction = some (.base (.ADDI .x22 .x0 (0#12))) := decode_at 8 2835 _ (by decide) rfl rfl
theorem dec_9 : (RiscvArtifact.image.code[9]?).bind decodeInstruction = some (.base (.BGE .x22 .x9 (56#13))) := decode_at 9 43736163 _ (by decide) rfl rfl
theorem dec_10 : (RiscvArtifact.image.code[10]?).bind decodeInstruction = some (.base (.MUL .x5 .x9 .x22)) := decode_at 10 56918707 _ (by decide) rfl rfl
theorem dec_11 : (RiscvArtifact.image.code[11]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x21)) := decode_at 11 22184627 _ (by decide) rfl rfl
theorem dec_12 : (RiscvArtifact.image.code[12]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1#12))) := decode_at 12 1213075 _ (by decide) rfl rfl
theorem dec_13 : (RiscvArtifact.image.code[13]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 (3#6))) := decode_at 13 3314323 _ (by decide) rfl rfl
theorem dec_14 : (RiscvArtifact.image.code[14]?).bind decodeInstruction = some (.base (.ADD .x5 .x19 .x5)) := decode_at 14 5866163 _ (by decide) rfl rfl
theorem dec_15 : (RiscvArtifact.image.code[15]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (0#12))) := decode_at 15 177539 _ (by decide) rfl rfl
theorem dec_16 : (RiscvArtifact.image.code[16]?).bind decodeInstruction = some (.base (.MUL .x10 .x21 .x4)) := decode_at 16 38438195 _ (by decide) rfl rfl
theorem dec_17 : (RiscvArtifact.image.code[17]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x22)) := decode_at 17 23397683 _ (by decide) rfl rfl
theorem dec_18 : (RiscvArtifact.image.code[18]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 18 37029171 _ (by decide) rfl rfl
theorem dec_19 : (RiscvArtifact.image.code[19]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 19 10749235 _ (by decide) rfl rfl
theorem dec_20 : (RiscvArtifact.image.code[20]?).bind decodeInstruction = some (.base (.JAL .x1 (2056#21))) := decode_at 20 9437423 _ (by decide) rfl rfl
theorem dec_21 : (RiscvArtifact.image.code[21]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (1#12))) := decode_at 21 1772307 _ (by decide) rfl rfl
theorem dec_22 : (RiscvArtifact.image.code[22]?).bind decodeInstruction = some (.base (.JAL .x0 (2097100#21))) := decode_at 22 4242534511 _ (by decide) rfl rfl
theorem dec_23 : (RiscvArtifact.image.code[23]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1#12))) := decode_at 23 1739411 _ (by decide) rfl rfl
theorem dec_24 : (RiscvArtifact.image.code[24]?).bind decodeInstruction = some (.base (.JAL .x0 (2097084#21))) := decode_at 24 4225757295 _ (by decide) rfl rfl
theorem dec_25 : (RiscvArtifact.image.code[25]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (288#12))) := decode_at 25 301991187 _ (by decide) rfl rfl
theorem dec_26 : (RiscvArtifact.image.code[26]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 26 37029171 _ (by decide) rfl rfl
theorem dec_27 : (RiscvArtifact.image.code[27]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 27 10749235 _ (by decide) rfl rfl
theorem dec_28 : (RiscvArtifact.image.code[28]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1#12))) := decode_at 28 1050003 _ (by decide) rfl rfl
theorem dec_29 : (RiscvArtifact.image.code[29]?).bind decodeInstruction = some (.base (.JAL .x1 (2020#21))) := decode_at 29 2118123759 _ (by decide) rfl rfl
theorem dec_30 : (RiscvArtifact.image.code[30]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0#12))) := decode_at 30 2707 _ (by decide) rfl rfl
theorem dec_31 : (RiscvArtifact.image.code[31]?).bind decodeInstruction = some (.base (.BGE .x21 .x9 (420#13))) := decode_at 31 446354019 _ (by decide) rfl rfl
theorem dec_32 : (RiscvArtifact.image.code[32]?).bind decodeInstruction = some (.base (.ADDI .x22 .x0 (0#12))) := decode_at 32 2835 _ (by decide) rfl rfl
theorem dec_33 : (RiscvArtifact.image.code[33]?).bind decodeInstruction = some (.base (.BLT .x21 .x22 (404#13))) := decode_at 33 426429027 _ (by decide) rfl rfl
theorem dec_34 : (RiscvArtifact.image.code[34]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 34 315622675 _ (by decide) rfl rfl
theorem dec_35 : (RiscvArtifact.image.code[35]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 35 37029171 _ (by decide) rfl rfl
theorem dec_36 : (RiscvArtifact.image.code[36]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 36 10749235 _ (by decide) rfl rfl
theorem dec_37 : (RiscvArtifact.image.code[37]?).bind decodeInstruction = some (.base (.JAL .x1 (1964#21))) := decode_at 37 2059403503 _ (by decide) rfl rfl
theorem dec_38 : (RiscvArtifact.image.code[38]?).bind decodeInstruction = some (.base (.ADDI .x23 .x0 (0#12))) := decode_at 38 2963 _ (by decide) rfl rfl
theorem dec_39 : (RiscvArtifact.image.code[39]?).bind decodeInstruction = some (.base (.BGE .x23 .x9 (100#13))) := decode_at 39 110875235 _ (by decide) rfl rfl
theorem dec_40 : (RiscvArtifact.image.code[40]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 40 316671251 _ (by decide) rfl rfl
theorem dec_41 : (RiscvArtifact.image.code[41]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 41 37029171 _ (by decide) rfl rfl
theorem dec_42 : (RiscvArtifact.image.code[42]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 42 10749235 _ (by decide) rfl rfl
theorem dec_43 : (RiscvArtifact.image.code[43]?).bind decodeInstruction = some (.base (.MUL .x11 .x21 .x4)) := decode_at 43 38438323 _ (by decide) rfl rfl
theorem dec_44 : (RiscvArtifact.image.code[44]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x23)) := decode_at 44 24479155 _ (by decide) rfl rfl
theorem dec_45 : (RiscvArtifact.image.code[45]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 45 37062067 _ (by decide) rfl rfl
theorem dec_46 : (RiscvArtifact.image.code[46]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 46 11797939 _ (by decide) rfl rfl
theorem dec_47 : (RiscvArtifact.image.code[47]?).bind decodeInstruction = some (.base (.MUL .x12 .x22 .x4)) := decode_at 47 38471219 _ (by decide) rfl rfl
theorem dec_48 : (RiscvArtifact.image.code[48]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x23)) := decode_at 48 24512051 _ (by decide) rfl rfl
theorem dec_49 : (RiscvArtifact.image.code[49]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 49 37094963 _ (by decide) rfl rfl
theorem dec_50 : (RiscvArtifact.image.code[50]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 50 12846643 _ (by decide) rfl rfl
theorem dec_51 : (RiscvArtifact.image.code[51]?).bind decodeInstruction = some (.base (.JAL .x1 (2252#21))) := decode_at 51 214958319 _ (by decide) rfl rfl
theorem dec_52 : (RiscvArtifact.image.code[52]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 52 315622675 _ (by decide) rfl rfl
theorem dec_53 : (RiscvArtifact.image.code[53]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 53 37029171 _ (by decide) rfl rfl
theorem dec_54 : (RiscvArtifact.image.code[54]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 54 10749235 _ (by decide) rfl rfl
theorem dec_55 : (RiscvArtifact.image.code[55]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 55 315622803 _ (by decide) rfl rfl
theorem dec_56 : (RiscvArtifact.image.code[56]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 56 37062067 _ (by decide) rfl rfl
theorem dec_57 : (RiscvArtifact.image.code[57]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 57 11797939 _ (by decide) rfl rfl
theorem dec_58 : (RiscvArtifact.image.code[58]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (302#12))) := decode_at 58 316671507 _ (by decide) rfl rfl
theorem dec_59 : (RiscvArtifact.image.code[59]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 59 37094963 _ (by decide) rfl rfl
theorem dec_60 : (RiscvArtifact.image.code[60]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 60 12846643 _ (by decide) rfl rfl
theorem dec_61 : (RiscvArtifact.image.code[61]?).bind decodeInstruction = some (.base (.JAL .x1 (1956#21))) := decode_at 61 2051014895 _ (by decide) rfl rfl
theorem dec_62 : (RiscvArtifact.image.code[62]?).bind decodeInstruction = some (.base (.ADDI .x23 .x23 (1#12))) := decode_at 62 1805203 _ (by decide) rfl rfl
theorem dec_63 : (RiscvArtifact.image.code[63]?).bind decodeInstruction = some (.base (.JAL .x0 (2097056#21))) := decode_at 63 4196397167 _ (by decide) rfl rfl
theorem dec_64 : (RiscvArtifact.image.code[64]?).bind decodeInstruction = some (.base (.ADDI .x23 .x0 (0#12))) := decode_at 64 2963 _ (by decide) rfl rfl
theorem dec_65 : (RiscvArtifact.image.code[65]?).bind decodeInstruction = some (.base (.BGE .x23 .x22 (192#13))) := decode_at 65 225169507 _ (by decide) rfl rfl
theorem dec_66 : (RiscvArtifact.image.code[66]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 66 316671251 _ (by decide) rfl rfl
theorem dec_67 : (RiscvArtifact.image.code[67]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 67 37029171 _ (by decide) rfl rfl
theorem dec_68 : (RiscvArtifact.image.code[68]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 68 10749235 _ (by decide) rfl rfl
theorem dec_69 : (RiscvArtifact.image.code[69]?).bind decodeInstruction = some (.base (.ADDI .x6 .x23 (1#12))) := decode_at 69 1803027 _ (by decide) rfl rfl
theorem dec_70 : (RiscvArtifact.image.code[70]?).bind decodeInstruction = some (.base (.ADDI .x11 .x6 (288#12))) := decode_at 70 302187923 _ (by decide) rfl rfl
theorem dec_71 : (RiscvArtifact.image.code[71]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 71 37062067 _ (by decide) rfl rfl
theorem dec_72 : (RiscvArtifact.image.code[72]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 72 11797939 _ (by decide) rfl rfl
theorem dec_73 : (RiscvArtifact.image.code[73]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (301#12))) := decode_at 73 315622931 _ (by decide) rfl rfl
theorem dec_74 : (RiscvArtifact.image.code[74]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 74 37094963 _ (by decide) rfl rfl
theorem dec_75 : (RiscvArtifact.image.code[75]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 75 12846643 _ (by decide) rfl rfl
theorem dec_76 : (RiscvArtifact.image.code[76]?).bind decodeInstruction = some (.base (.JAL .x1 (2152#21))) := decode_at 76 110100719 _ (by decide) rfl rfl
theorem dec_77 : (RiscvArtifact.image.code[77]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (303#12))) := decode_at 77 317719827 _ (by decide) rfl rfl
theorem dec_78 : (RiscvArtifact.image.code[78]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 78 37029171 _ (by decide) rfl rfl
theorem dec_79 : (RiscvArtifact.image.code[79]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 79 10749235 _ (by decide) rfl rfl
theorem dec_80 : (RiscvArtifact.image.code[80]?).bind decodeInstruction = some (.base (.MUL .x11 .x21 .x4)) := decode_at 80 38438323 _ (by decide) rfl rfl
theorem dec_81 : (RiscvArtifact.image.code[81]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x23)) := decode_at 81 24479155 _ (by decide) rfl rfl
theorem dec_82 : (RiscvArtifact.image.code[82]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (144#12))) := decode_at 82 151356819 _ (by decide) rfl rfl
theorem dec_83 : (RiscvArtifact.image.code[83]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 83 37062067 _ (by decide) rfl rfl
theorem dec_84 : (RiscvArtifact.image.code[84]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 84 11797939 _ (by decide) rfl rfl
theorem dec_85 : (RiscvArtifact.image.code[85]?).bind decodeInstruction = some (.base (.MUL .x12 .x22 .x4)) := decode_at 85 38471219 _ (by decide) rfl rfl
theorem dec_86 : (RiscvArtifact.image.code[86]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x23)) := decode_at 86 24512051 _ (by decide) rfl rfl
theorem dec_87 : (RiscvArtifact.image.code[87]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (144#12))) := decode_at 87 151389715 _ (by decide) rfl rfl
theorem dec_88 : (RiscvArtifact.image.code[88]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 88 37094963 _ (by decide) rfl rfl
theorem dec_89 : (RiscvArtifact.image.code[89]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 89 12846643 _ (by decide) rfl rfl
theorem dec_90 : (RiscvArtifact.image.code[90]?).bind decodeInstruction = some (.base (.JAL .x1 (2096#21))) := decode_at 90 51380463 _ (by decide) rfl rfl
theorem dec_91 : (RiscvArtifact.image.code[91]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 91 316671251 _ (by decide) rfl rfl
theorem dec_92 : (RiscvArtifact.image.code[92]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 92 37029171 _ (by decide) rfl rfl
theorem dec_93 : (RiscvArtifact.image.code[93]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 93 10749235 _ (by decide) rfl rfl
theorem dec_94 : (RiscvArtifact.image.code[94]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (302#12))) := decode_at 94 316671379 _ (by decide) rfl rfl
theorem dec_95 : (RiscvArtifact.image.code[95]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 95 37062067 _ (by decide) rfl rfl
theorem dec_96 : (RiscvArtifact.image.code[96]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 96 11797939 _ (by decide) rfl rfl
theorem dec_97 : (RiscvArtifact.image.code[97]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (303#12))) := decode_at 97 317720083 _ (by decide) rfl rfl
theorem dec_98 : (RiscvArtifact.image.code[98]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 98 37094963 _ (by decide) rfl rfl
theorem dec_99 : (RiscvArtifact.image.code[99]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 99 12846643 _ (by decide) rfl rfl
theorem dec_100 : (RiscvArtifact.image.code[100]?).bind decodeInstruction = some (.base (.JAL .x1 (1864#21))) := decode_at 100 1954545903 _ (by decide) rfl rfl
theorem dec_101 : (RiscvArtifact.image.code[101]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 101 315622675 _ (by decide) rfl rfl
theorem dec_102 : (RiscvArtifact.image.code[102]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 102 37029171 _ (by decide) rfl rfl
theorem dec_103 : (RiscvArtifact.image.code[103]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 103 10749235 _ (by decide) rfl rfl
theorem dec_104 : (RiscvArtifact.image.code[104]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (302#12))) := decode_at 104 316671379 _ (by decide) rfl rfl
theorem dec_105 : (RiscvArtifact.image.code[105]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 105 37062067 _ (by decide) rfl rfl
theorem dec_106 : (RiscvArtifact.image.code[106]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 106 11797939 _ (by decide) rfl rfl
theorem dec_107 : (RiscvArtifact.image.code[107]?).bind decodeInstruction = some (.base (.ADDI .x12 .x23 (288#12))) := decode_at 107 302745107 _ (by decide) rfl rfl
theorem dec_108 : (RiscvArtifact.image.code[108]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 108 37094963 _ (by decide) rfl rfl
theorem dec_109 : (RiscvArtifact.image.code[109]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 109 12846643 _ (by decide) rfl rfl
theorem dec_110 : (RiscvArtifact.image.code[110]?).bind decodeInstruction = some (.base (.JAL .x25 (2416#21))) := decode_at 110 386927855 _ (by decide) rfl rfl
theorem dec_111 : (RiscvArtifact.image.code[111]?).bind decodeInstruction = some (.base (.ADDI .x23 .x23 (1#12))) := decode_at 111 1805203 _ (by decide) rfl rfl
theorem dec_112 : (RiscvArtifact.image.code[112]?).bind decodeInstruction = some (.base (.JAL .x0 (2096964#21))) := decode_at 112 4099928175 _ (by decide) rfl rfl
theorem dec_113 : (RiscvArtifact.image.code[113]?).bind decodeInstruction = some (.base (.BEQ .x22 .x21 (44#13))) := decode_at 113 56297059 _ (by decide) rfl rfl
theorem dec_114 : (RiscvArtifact.image.code[114]?).bind decodeInstruction = some (.base (.MUL .x10 .x21 .x4)) := decode_at 114 38438195 _ (by decide) rfl rfl
theorem dec_115 : (RiscvArtifact.image.code[115]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x22)) := decode_at 115 23397683 _ (by decide) rfl rfl
theorem dec_116 : (RiscvArtifact.image.code[116]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (144#12))) := decode_at 116 151323923 _ (by decide) rfl rfl
theorem dec_117 : (RiscvArtifact.image.code[117]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 117 37029171 _ (by decide) rfl rfl
theorem dec_118 : (RiscvArtifact.image.code[118]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 118 10749235 _ (by decide) rfl rfl
theorem dec_119 : (RiscvArtifact.image.code[119]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 119 315622803 _ (by decide) rfl rfl
theorem dec_120 : (RiscvArtifact.image.code[120]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 120 37062067 _ (by decide) rfl rfl
theorem dec_121 : (RiscvArtifact.image.code[121]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 121 11797939 _ (by decide) rfl rfl
theorem dec_122 : (RiscvArtifact.image.code[122]?).bind decodeInstruction = some (.base (.JAL .x1 (1680#21))) := decode_at 122 1761607919 _ (by decide) rfl rfl
theorem dec_123 : (RiscvArtifact.image.code[123]?).bind decodeInstruction = some (.base (.JAL .x0 (36#21))) := decode_at 123 37748847 _ (by decide) rfl rfl
theorem dec_124 : (RiscvArtifact.image.code[124]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (1#12))) := decode_at 124 1737491 _ (by decide) rfl rfl
theorem dec_125 : (RiscvArtifact.image.code[125]?).bind decodeInstruction = some (.base (.ADDI .x10 .x6 (288#12))) := decode_at 125 302187795 _ (by decide) rfl rfl
theorem dec_126 : (RiscvArtifact.image.code[126]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 126 37029171 _ (by decide) rfl rfl
theorem dec_127 : (RiscvArtifact.image.code[127]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 127 10749235 _ (by decide) rfl rfl
theorem dec_128 : (RiscvArtifact.image.code[128]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 128 315622803 _ (by decide) rfl rfl
theorem dec_129 : (RiscvArtifact.image.code[129]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 129 37062067 _ (by decide) rfl rfl
theorem dec_130 : (RiscvArtifact.image.code[130]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 130 11797939 _ (by decide) rfl rfl
theorem dec_131 : (RiscvArtifact.image.code[131]?).bind decodeInstruction = some (.base (.JAL .x1 (1644#21))) := decode_at 131 1723859183 _ (by decide) rfl rfl
theorem dec_132 : (RiscvArtifact.image.code[132]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (1#12))) := decode_at 132 1772307 _ (by decide) rfl rfl
theorem dec_133 : (RiscvArtifact.image.code[133]?).bind decodeInstruction = some (.base (.JAL .x0 (2096752#21))) := decode_at 133 3877630063 _ (by decide) rfl rfl
theorem dec_134 : (RiscvArtifact.image.code[134]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1#12))) := decode_at 134 1739411 _ (by decide) rfl rfl
theorem dec_135 : (RiscvArtifact.image.code[135]?).bind decodeInstruction = some (.base (.JAL .x0 (2096736#21))) := decode_at 135 3860852847 _ (by decide) rfl rfl
theorem dec_136 : (RiscvArtifact.image.code[136]?).bind decodeInstruction = some (.base (.ADDI .x20 .x0 (1#12))) := decode_at 136 1051155 _ (by decide) rfl rfl
theorem dec_137 : (RiscvArtifact.image.code[137]?).bind decodeInstruction = some (.base (.BGE .x20 .x9 (1120#13))) := decode_at 137 1184518243 _ (by decide) rfl rfl
theorem dec_138 : (RiscvArtifact.image.code[138]?).bind decodeInstruction = some (.base (.ADDI .x22 .x20 (4095#12))) := decode_at 138 4294576915 _ (by decide) rfl rfl
theorem dec_139 : (RiscvArtifact.image.code[139]?).bind decodeInstruction = some (.base (.JAL .x26 (1172#21))) := decode_at 139 1228934511 _ (by decide) rfl rfl
theorem dec_140 : (RiscvArtifact.image.code[140]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 140 315622675 _ (by decide) rfl rfl
theorem dec_141 : (RiscvArtifact.image.code[141]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 141 37029171 _ (by decide) rfl rfl
theorem dec_142 : (RiscvArtifact.image.code[142]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 142 10749235 _ (by decide) rfl rfl
theorem dec_143 : (RiscvArtifact.image.code[143]?).bind decodeInstruction = some (.base (.ADDI .x11 .x20 (288#12))) := decode_at 143 302646675 _ (by decide) rfl rfl
theorem dec_144 : (RiscvArtifact.image.code[144]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 144 37062067 _ (by decide) rfl rfl
theorem dec_145 : (RiscvArtifact.image.code[145]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 145 11797939 _ (by decide) rfl rfl
theorem dec_146 : (RiscvArtifact.image.code[146]?).bind decodeInstruction = some (.base (.ADDI .x12 .x20 (288#12))) := decode_at 146 302646803 _ (by decide) rfl rfl
theorem dec_147 : (RiscvArtifact.image.code[147]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 147 37094963 _ (by decide) rfl rfl
theorem dec_148 : (RiscvArtifact.image.code[148]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 148 12846643 _ (by decide) rfl rfl
theorem dec_149 : (RiscvArtifact.image.code[149]?).bind decodeInstruction = some (.base (.JAL .x1 (1860#21))) := decode_at 149 1950351599 _ (by decide) rfl rfl
theorem dec_150 : (RiscvArtifact.image.code[150]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 150 316671251 _ (by decide) rfl rfl
theorem dec_151 : (RiscvArtifact.image.code[151]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 151 37029171 _ (by decide) rfl rfl
theorem dec_152 : (RiscvArtifact.image.code[152]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 152 10749235 _ (by decide) rfl rfl
theorem dec_153 : (RiscvArtifact.image.code[153]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (999#12))) := decode_at 153 1047528851 _ (by decide) rfl rfl
theorem dec_154 : (RiscvArtifact.image.code[154]?).bind decodeInstruction = some (.base (.JAL .x1 (1520#21))) := decode_at 154 1593835759 _ (by decide) rfl rfl
theorem dec_155 : (RiscvArtifact.image.code[155]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (303#12))) := decode_at 155 317719827 _ (by decide) rfl rfl
theorem dec_156 : (RiscvArtifact.image.code[156]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 156 37029171 _ (by decide) rfl rfl
theorem dec_157 : (RiscvArtifact.image.code[157]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 157 10749235 _ (by decide) rfl rfl
theorem dec_158 : (RiscvArtifact.image.code[158]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (302#12))) := decode_at 158 316671379 _ (by decide) rfl rfl
theorem dec_159 : (RiscvArtifact.image.code[159]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 159 37062067 _ (by decide) rfl rfl
theorem dec_160 : (RiscvArtifact.image.code[160]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 160 11797939 _ (by decide) rfl rfl
theorem dec_161 : (RiscvArtifact.image.code[161]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (301#12))) := decode_at 161 315622931 _ (by decide) rfl rfl
theorem dec_162 : (RiscvArtifact.image.code[162]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 162 37094963 _ (by decide) rfl rfl
theorem dec_163 : (RiscvArtifact.image.code[163]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 163 12846643 _ (by decide) rfl rfl
theorem dec_164 : (RiscvArtifact.image.code[164]?).bind decodeInstruction = some (.base (.JAL .x1 (1800#21))) := decode_at 164 1887437039 _ (by decide) rfl rfl
theorem dec_165 : (RiscvArtifact.image.code[165]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 165 315622675 _ (by decide) rfl rfl
theorem dec_166 : (RiscvArtifact.image.code[166]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 166 37029171 _ (by decide) rfl rfl
theorem dec_167 : (RiscvArtifact.image.code[167]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 167 10749235 _ (by decide) rfl rfl
theorem dec_168 : (RiscvArtifact.image.code[168]?).bind decodeInstruction = some (.base (.ADDI .x6 .x20 (4095#12))) := decode_at 168 4294574867 _ (by decide) rfl rfl
theorem dec_169 : (RiscvArtifact.image.code[169]?).bind decodeInstruction = some (.base (.ADDI .x11 .x6 (288#12))) := decode_at 169 302187923 _ (by decide) rfl rfl
theorem dec_170 : (RiscvArtifact.image.code[170]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 170 37062067 _ (by decide) rfl rfl
theorem dec_171 : (RiscvArtifact.image.code[171]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 171 11797939 _ (by decide) rfl rfl
theorem dec_172 : (RiscvArtifact.image.code[172]?).bind decodeInstruction = some (.base (.ADDI .x6 .x20 (1#12))) := decode_at 172 1704723 _ (by decide) rfl rfl
theorem dec_173 : (RiscvArtifact.image.code[173]?).bind decodeInstruction = some (.base (.ADDI .x12 .x6 (288#12))) := decode_at 173 302188051 _ (by decide) rfl rfl
theorem dec_174 : (RiscvArtifact.image.code[174]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 174 37094963 _ (by decide) rfl rfl
theorem dec_175 : (RiscvArtifact.image.code[175]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 175 12846643 _ (by decide) rfl rfl
theorem dec_176 : (RiscvArtifact.image.code[176]?).bind decodeInstruction = some (.base (.JAL .x1 (1752#21))) := decode_at 176 1837105391 _ (by decide) rfl rfl
theorem dec_177 : (RiscvArtifact.image.code[177]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 177 316671251 _ (by decide) rfl rfl
theorem dec_178 : (RiscvArtifact.image.code[178]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 178 37029171 _ (by decide) rfl rfl
theorem dec_179 : (RiscvArtifact.image.code[179]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 179 10749235 _ (by decide) rfl rfl
theorem dec_180 : (RiscvArtifact.image.code[180]?).bind decodeInstruction = some (.base (.ADDI .x6 .x20 (4095#12))) := decode_at 180 4294574867 _ (by decide) rfl rfl
theorem dec_181 : (RiscvArtifact.image.code[181]?).bind decodeInstruction = some (.base (.MUL .x11 .x20 .x4)) := decode_at 181 38405555 _ (by decide) rfl rfl
theorem dec_182 : (RiscvArtifact.image.code[182]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x6)) := decode_at 182 6653363 _ (by decide) rfl rfl
theorem dec_183 : (RiscvArtifact.image.code[183]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (144#12))) := decode_at 183 151356819 _ (by decide) rfl rfl
theorem dec_184 : (RiscvArtifact.image.code[184]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 184 37062067 _ (by decide) rfl rfl
theorem dec_185 : (RiscvArtifact.image.code[185]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 185 11797939 _ (by decide) rfl rfl
theorem dec_186 : (RiscvArtifact.image.code[186]?).bind decodeInstruction = some (.base (.MUL .x12 .x20 .x4)) := decode_at 186 38405683 _ (by decide) rfl rfl
theorem dec_187 : (RiscvArtifact.image.code[187]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x6)) := decode_at 187 6686259 _ (by decide) rfl rfl
theorem dec_188 : (RiscvArtifact.image.code[188]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (144#12))) := decode_at 188 151389715 _ (by decide) rfl rfl
theorem dec_189 : (RiscvArtifact.image.code[189]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 189 37094963 _ (by decide) rfl rfl
theorem dec_190 : (RiscvArtifact.image.code[190]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 190 12846643 _ (by decide) rfl rfl
theorem dec_191 : (RiscvArtifact.image.code[191]?).bind decodeInstruction = some (.base (.JAL .x1 (1692#21))) := decode_at 191 1774190831 _ (by decide) rfl rfl
theorem dec_192 : (RiscvArtifact.image.code[192]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (304#12))) := decode_at 192 318768403 _ (by decide) rfl rfl
theorem dec_193 : (RiscvArtifact.image.code[193]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 193 37029171 _ (by decide) rfl rfl
theorem dec_194 : (RiscvArtifact.image.code[194]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 194 10749235 _ (by decide) rfl rfl
theorem dec_195 : (RiscvArtifact.image.code[195]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 195 315622803 _ (by decide) rfl rfl
theorem dec_196 : (RiscvArtifact.image.code[196]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 196 37062067 _ (by decide) rfl rfl
theorem dec_197 : (RiscvArtifact.image.code[197]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 197 11797939 _ (by decide) rfl rfl
theorem dec_198 : (RiscvArtifact.image.code[198]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (302#12))) := decode_at 198 316671507 _ (by decide) rfl rfl
theorem dec_199 : (RiscvArtifact.image.code[199]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 199 37094963 _ (by decide) rfl rfl
theorem dec_200 : (RiscvArtifact.image.code[200]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 200 12846643 _ (by decide) rfl rfl
theorem dec_201 : (RiscvArtifact.image.code[201]?).bind decodeInstruction = some (.base (.JAL .x1 (1396#21))) := decode_at 201 1463812335 _ (by decide) rfl rfl
theorem dec_202 : (RiscvArtifact.image.code[202]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 202 316671251 _ (by decide) rfl rfl
theorem dec_203 : (RiscvArtifact.image.code[203]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 203 37029171 _ (by decide) rfl rfl
theorem dec_204 : (RiscvArtifact.image.code[204]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 204 10749235 _ (by decide) rfl rfl
theorem dec_205 : (RiscvArtifact.image.code[205]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1000#12))) := decode_at 205 1048577427 _ (by decide) rfl rfl
theorem dec_206 : (RiscvArtifact.image.code[206]?).bind decodeInstruction = some (.base (.JAL .x1 (1312#21))) := decode_at 206 1375731951 _ (by decide) rfl rfl
theorem dec_207 : (RiscvArtifact.image.code[207]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (305#12))) := decode_at 207 319816979 _ (by decide) rfl rfl
theorem dec_208 : (RiscvArtifact.image.code[208]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 208 37029171 _ (by decide) rfl rfl
theorem dec_209 : (RiscvArtifact.image.code[209]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 209 10749235 _ (by decide) rfl rfl
theorem dec_210 : (RiscvArtifact.image.code[210]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (302#12))) := decode_at 210 316671379 _ (by decide) rfl rfl
theorem dec_211 : (RiscvArtifact.image.code[211]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 211 37062067 _ (by decide) rfl rfl
theorem dec_212 : (RiscvArtifact.image.code[212]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 212 11797939 _ (by decide) rfl rfl
theorem dec_213 : (RiscvArtifact.image.code[213]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (304#12))) := decode_at 213 318768659 _ (by decide) rfl rfl
theorem dec_214 : (RiscvArtifact.image.code[214]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 214 37094963 _ (by decide) rfl rfl
theorem dec_215 : (RiscvArtifact.image.code[215]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 215 12846643 _ (by decide) rfl rfl
theorem dec_216 : (RiscvArtifact.image.code[216]?).bind decodeInstruction = some (.base (.JAL .x1 (1592#21))) := decode_at 216 1669333231 _ (by decide) rfl rfl
theorem dec_217 : (RiscvArtifact.image.code[217]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (305#12))) := decode_at 217 319816979 _ (by decide) rfl rfl
theorem dec_218 : (RiscvArtifact.image.code[218]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 218 37029171 _ (by decide) rfl rfl
theorem dec_219 : (RiscvArtifact.image.code[219]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 219 10749235 _ (by decide) rfl rfl
theorem dec_220 : (RiscvArtifact.image.code[220]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (303#12))) := decode_at 220 317719955 _ (by decide) rfl rfl
theorem dec_221 : (RiscvArtifact.image.code[221]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 221 37062067 _ (by decide) rfl rfl
theorem dec_222 : (RiscvArtifact.image.code[222]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 222 11797939 _ (by decide) rfl rfl
theorem dec_223 : (RiscvArtifact.image.code[223]?).bind decodeInstruction = some (.base (.JAL .x1 (1492#21))) := decode_at 223 1564475631 _ (by decide) rfl rfl
theorem dec_224 : (RiscvArtifact.image.code[224]?).bind decodeInstruction = some (.base (.BEQ .x10 .x0 (744#13))) := decode_at 224 772080739 _ (by decide) rfl rfl
theorem dec_225 : (RiscvArtifact.image.code[225]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0#12))) := decode_at 225 2707 _ (by decide) rfl rfl
theorem dec_226 : (RiscvArtifact.image.code[226]?).bind decodeInstruction = some (.base (.ADDI .x22 .x20 (4095#12))) := decode_at 226 4294576915 _ (by decide) rfl rfl
theorem dec_227 : (RiscvArtifact.image.code[227]?).bind decodeInstruction = some (.base (.BGE .x21 .x9 (112#13))) := decode_at 227 110811235 _ (by decide) rfl rfl
theorem dec_228 : (RiscvArtifact.image.code[228]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 228 315622675 _ (by decide) rfl rfl
theorem dec_229 : (RiscvArtifact.image.code[229]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 229 37029171 _ (by decide) rfl rfl
theorem dec_230 : (RiscvArtifact.image.code[230]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 230 10749235 _ (by decide) rfl rfl
theorem dec_231 : (RiscvArtifact.image.code[231]?).bind decodeInstruction = some (.base (.MUL .x11 .x22 .x4)) := decode_at 231 38471091 _ (by decide) rfl rfl
theorem dec_232 : (RiscvArtifact.image.code[232]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x21)) := decode_at 232 22382003 _ (by decide) rfl rfl
theorem dec_233 : (RiscvArtifact.image.code[233]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 233 37062067 _ (by decide) rfl rfl
theorem dec_234 : (RiscvArtifact.image.code[234]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 234 11797939 _ (by decide) rfl rfl
theorem dec_235 : (RiscvArtifact.image.code[235]?).bind decodeInstruction = some (.base (.JAL .x1 (1228#21))) := decode_at 235 1287651567 _ (by decide) rfl rfl
theorem dec_236 : (RiscvArtifact.image.code[236]?).bind decodeInstruction = some (.base (.MUL .x10 .x22 .x4)) := decode_at 236 38470963 _ (by decide) rfl rfl
theorem dec_237 : (RiscvArtifact.image.code[237]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x21)) := decode_at 237 22349107 _ (by decide) rfl rfl
theorem dec_238 : (RiscvArtifact.image.code[238]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 238 37029171 _ (by decide) rfl rfl
theorem dec_239 : (RiscvArtifact.image.code[239]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 239 10749235 _ (by decide) rfl rfl
theorem dec_240 : (RiscvArtifact.image.code[240]?).bind decodeInstruction = some (.base (.MUL .x11 .x20 .x4)) := decode_at 240 38405555 _ (by decide) rfl rfl
theorem dec_241 : (RiscvArtifact.image.code[241]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x21)) := decode_at 241 22382003 _ (by decide) rfl rfl
theorem dec_242 : (RiscvArtifact.image.code[242]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 242 37062067 _ (by decide) rfl rfl
theorem dec_243 : (RiscvArtifact.image.code[243]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 243 11797939 _ (by decide) rfl rfl
theorem dec_244 : (RiscvArtifact.image.code[244]?).bind decodeInstruction = some (.base (.JAL .x1 (1192#21))) := decode_at 244 1249902831 _ (by decide) rfl rfl
theorem dec_245 : (RiscvArtifact.image.code[245]?).bind decodeInstruction = some (.base (.MUL .x10 .x20 .x4)) := decode_at 245 38405427 _ (by decide) rfl rfl
theorem dec_246 : (RiscvArtifact.image.code[246]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x21)) := decode_at 246 22349107 _ (by decide) rfl rfl
theorem dec_247 : (RiscvArtifact.image.code[247]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 247 37029171 _ (by decide) rfl rfl
theorem dec_248 : (RiscvArtifact.image.code[248]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 248 10749235 _ (by decide) rfl rfl
theorem dec_249 : (RiscvArtifact.image.code[249]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 249 315622803 _ (by decide) rfl rfl
theorem dec_250 : (RiscvArtifact.image.code[250]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 250 37062067 _ (by decide) rfl rfl
theorem dec_251 : (RiscvArtifact.image.code[251]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 251 11797939 _ (by decide) rfl rfl
theorem dec_252 : (RiscvArtifact.image.code[252]?).bind decodeInstruction = some (.base (.JAL .x1 (1160#21))) := decode_at 252 1216348399 _ (by decide) rfl rfl
theorem dec_253 : (RiscvArtifact.image.code[253]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1#12))) := decode_at 253 1739411 _ (by decide) rfl rfl
theorem dec_254 : (RiscvArtifact.image.code[254]?).bind decodeInstruction = some (.base (.JAL .x0 (2097044#21))) := decode_at 254 4183814255 _ (by decide) rfl rfl
theorem dec_255 : (RiscvArtifact.image.code[255]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0#12))) := decode_at 255 2707 _ (by decide) rfl rfl
theorem dec_256 : (RiscvArtifact.image.code[256]?).bind decodeInstruction = some (.base (.BGE .x21 .x22 (128#13))) := decode_at 256 157995107 _ (by decide) rfl rfl
theorem dec_257 : (RiscvArtifact.image.code[257]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 257 315622675 _ (by decide) rfl rfl
theorem dec_258 : (RiscvArtifact.image.code[258]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 258 37029171 _ (by decide) rfl rfl
theorem dec_259 : (RiscvArtifact.image.code[259]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 259 10749235 _ (by decide) rfl rfl
theorem dec_260 : (RiscvArtifact.image.code[260]?).bind decodeInstruction = some (.base (.MUL .x11 .x22 .x4)) := decode_at 260 38471091 _ (by decide) rfl rfl
theorem dec_261 : (RiscvArtifact.image.code[261]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x21)) := decode_at 261 22382003 _ (by decide) rfl rfl
theorem dec_262 : (RiscvArtifact.image.code[262]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (144#12))) := decode_at 262 151356819 _ (by decide) rfl rfl
theorem dec_263 : (RiscvArtifact.image.code[263]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 263 37062067 _ (by decide) rfl rfl
theorem dec_264 : (RiscvArtifact.image.code[264]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 264 11797939 _ (by decide) rfl rfl
theorem dec_265 : (RiscvArtifact.image.code[265]?).bind decodeInstruction = some (.base (.JAL .x1 (1108#21))) := decode_at 265 1161822447 _ (by decide) rfl rfl
theorem dec_266 : (RiscvArtifact.image.code[266]?).bind decodeInstruction = some (.base (.MUL .x10 .x22 .x4)) := decode_at 266 38470963 _ (by decide) rfl rfl
theorem dec_267 : (RiscvArtifact.image.code[267]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x21)) := decode_at 267 22349107 _ (by decide) rfl rfl
theorem dec_268 : (RiscvArtifact.image.code[268]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (144#12))) := decode_at 268 151323923 _ (by decide) rfl rfl
theorem dec_269 : (RiscvArtifact.image.code[269]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 269 37029171 _ (by decide) rfl rfl
theorem dec_270 : (RiscvArtifact.image.code[270]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 270 10749235 _ (by decide) rfl rfl
theorem dec_271 : (RiscvArtifact.image.code[271]?).bind decodeInstruction = some (.base (.MUL .x11 .x20 .x4)) := decode_at 271 38405555 _ (by decide) rfl rfl
theorem dec_272 : (RiscvArtifact.image.code[272]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x21)) := decode_at 272 22382003 _ (by decide) rfl rfl
theorem dec_273 : (RiscvArtifact.image.code[273]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (144#12))) := decode_at 273 151356819 _ (by decide) rfl rfl
theorem dec_274 : (RiscvArtifact.image.code[274]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 274 37062067 _ (by decide) rfl rfl
theorem dec_275 : (RiscvArtifact.image.code[275]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 275 11797939 _ (by decide) rfl rfl
theorem dec_276 : (RiscvArtifact.image.code[276]?).bind decodeInstruction = some (.base (.JAL .x1 (1064#21))) := decode_at 276 1115685103 _ (by decide) rfl rfl
theorem dec_277 : (RiscvArtifact.image.code[277]?).bind decodeInstruction = some (.base (.MUL .x10 .x20 .x4)) := decode_at 277 38405427 _ (by decide) rfl rfl
theorem dec_278 : (RiscvArtifact.image.code[278]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x21)) := decode_at 278 22349107 _ (by decide) rfl rfl
theorem dec_279 : (RiscvArtifact.image.code[279]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (144#12))) := decode_at 279 151323923 _ (by decide) rfl rfl
theorem dec_280 : (RiscvArtifact.image.code[280]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 280 37029171 _ (by decide) rfl rfl
theorem dec_281 : (RiscvArtifact.image.code[281]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 281 10749235 _ (by decide) rfl rfl
theorem dec_282 : (RiscvArtifact.image.code[282]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 282 315622803 _ (by decide) rfl rfl
theorem dec_283 : (RiscvArtifact.image.code[283]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 283 37062067 _ (by decide) rfl rfl
theorem dec_284 : (RiscvArtifact.image.code[284]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 284 11797939 _ (by decide) rfl rfl
theorem dec_285 : (RiscvArtifact.image.code[285]?).bind decodeInstruction = some (.base (.JAL .x1 (1028#21))) := decode_at 285 1077936367 _ (by decide) rfl rfl
theorem dec_286 : (RiscvArtifact.image.code[286]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1#12))) := decode_at 286 1739411 _ (by decide) rfl rfl
theorem dec_287 : (RiscvArtifact.image.code[287]?).bind decodeInstruction = some (.base (.JAL .x0 (2097028#21))) := decode_at 287 4167037039 _ (by decide) rfl rfl
theorem dec_288 : (RiscvArtifact.image.code[288]?).bind decodeInstruction = some (.base (.ADDI .x21 .x20 (1#12))) := decode_at 288 1706643 _ (by decide) rfl rfl
theorem dec_289 : (RiscvArtifact.image.code[289]?).bind decodeInstruction = some (.base (.BGE .x21 .x9 (400#13))) := decode_at 289 412801123 _ (by decide) rfl rfl
theorem dec_290 : (RiscvArtifact.image.code[290]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 290 315622675 _ (by decide) rfl rfl
theorem dec_291 : (RiscvArtifact.image.code[291]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 291 37029171 _ (by decide) rfl rfl
theorem dec_292 : (RiscvArtifact.image.code[292]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 292 10749235 _ (by decide) rfl rfl
theorem dec_293 : (RiscvArtifact.image.code[293]?).bind decodeInstruction = some (.base (.MUL .x11 .x20 .x4)) := decode_at 293 38405555 _ (by decide) rfl rfl
theorem dec_294 : (RiscvArtifact.image.code[294]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x22)) := decode_at 294 23430579 _ (by decide) rfl rfl
theorem dec_295 : (RiscvArtifact.image.code[295]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (144#12))) := decode_at 295 151356819 _ (by decide) rfl rfl
theorem dec_296 : (RiscvArtifact.image.code[296]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 296 37062067 _ (by decide) rfl rfl
theorem dec_297 : (RiscvArtifact.image.code[297]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 297 11797939 _ (by decide) rfl rfl
theorem dec_298 : (RiscvArtifact.image.code[298]?).bind decodeInstruction = some (.base (.MUL .x12 .x21 .x4)) := decode_at 298 38438451 _ (by decide) rfl rfl
theorem dec_299 : (RiscvArtifact.image.code[299]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x22)) := decode_at 299 23463475 _ (by decide) rfl rfl
theorem dec_300 : (RiscvArtifact.image.code[300]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (144#12))) := decode_at 300 151389715 _ (by decide) rfl rfl
theorem dec_301 : (RiscvArtifact.image.code[301]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 301 37094963 _ (by decide) rfl rfl
theorem dec_302 : (RiscvArtifact.image.code[302]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 302 12846643 _ (by decide) rfl rfl
theorem dec_303 : (RiscvArtifact.image.code[303]?).bind decodeInstruction = some (.base (.JAL .x1 (1244#21))) := decode_at 303 1304428783 _ (by decide) rfl rfl
theorem dec_304 : (RiscvArtifact.image.code[304]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 304 316671251 _ (by decide) rfl rfl
theorem dec_305 : (RiscvArtifact.image.code[305]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 305 37029171 _ (by decide) rfl rfl
theorem dec_306 : (RiscvArtifact.image.code[306]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 306 10749235 _ (by decide) rfl rfl
theorem dec_307 : (RiscvArtifact.image.code[307]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (288#12))) := decode_at 307 302712211 _ (by decide) rfl rfl
theorem dec_308 : (RiscvArtifact.image.code[308]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 308 37062067 _ (by decide) rfl rfl
theorem dec_309 : (RiscvArtifact.image.code[309]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 309 11797939 _ (by decide) rfl rfl
theorem dec_310 : (RiscvArtifact.image.code[310]?).bind decodeInstruction = some (.base (.MUL .x12 .x21 .x4)) := decode_at 310 38438451 _ (by decide) rfl rfl
theorem dec_311 : (RiscvArtifact.image.code[311]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x20)) := decode_at 311 21366323 _ (by decide) rfl rfl
theorem dec_312 : (RiscvArtifact.image.code[312]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (144#12))) := decode_at 312 151389715 _ (by decide) rfl rfl
theorem dec_313 : (RiscvArtifact.image.code[313]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 313 37094963 _ (by decide) rfl rfl
theorem dec_314 : (RiscvArtifact.image.code[314]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 314 12846643 _ (by decide) rfl rfl
theorem dec_315 : (RiscvArtifact.image.code[315]?).bind decodeInstruction = some (.base (.JAL .x1 (1196#21))) := decode_at 315 1254097135 _ (by decide) rfl rfl
theorem dec_316 : (RiscvArtifact.image.code[316]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (303#12))) := decode_at 316 317719827 _ (by decide) rfl rfl
theorem dec_317 : (RiscvArtifact.image.code[317]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 317 37029171 _ (by decide) rfl rfl
theorem dec_318 : (RiscvArtifact.image.code[318]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 318 10749235 _ (by decide) rfl rfl
theorem dec_319 : (RiscvArtifact.image.code[319]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 319 315622803 _ (by decide) rfl rfl
theorem dec_320 : (RiscvArtifact.image.code[320]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 320 37062067 _ (by decide) rfl rfl
theorem dec_321 : (RiscvArtifact.image.code[321]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 321 11797939 _ (by decide) rfl rfl
theorem dec_322 : (RiscvArtifact.image.code[322]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (302#12))) := decode_at 322 316671507 _ (by decide) rfl rfl
theorem dec_323 : (RiscvArtifact.image.code[323]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 323 37094963 _ (by decide) rfl rfl
theorem dec_324 : (RiscvArtifact.image.code[324]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 324 12846643 _ (by decide) rfl rfl
theorem dec_325 : (RiscvArtifact.image.code[325]?).bind decodeInstruction = some (.base (.JAL .x1 (900#21))) := decode_at 325 943718639 _ (by decide) rfl rfl
theorem dec_326 : (RiscvArtifact.image.code[326]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 326 315622675 _ (by decide) rfl rfl
theorem dec_327 : (RiscvArtifact.image.code[327]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 327 37029171 _ (by decide) rfl rfl
theorem dec_328 : (RiscvArtifact.image.code[328]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 328 10749235 _ (by decide) rfl rfl
theorem dec_329 : (RiscvArtifact.image.code[329]?).bind decodeInstruction = some (.base (.ADDI .x6 .x20 (1#12))) := decode_at 329 1704723 _ (by decide) rfl rfl
theorem dec_330 : (RiscvArtifact.image.code[330]?).bind decodeInstruction = some (.base (.ADDI .x11 .x6 (288#12))) := decode_at 330 302187923 _ (by decide) rfl rfl
theorem dec_331 : (RiscvArtifact.image.code[331]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 331 37062067 _ (by decide) rfl rfl
theorem dec_332 : (RiscvArtifact.image.code[332]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 332 11797939 _ (by decide) rfl rfl
theorem dec_333 : (RiscvArtifact.image.code[333]?).bind decodeInstruction = some (.base (.MUL .x12 .x21 .x4)) := decode_at 333 38438451 _ (by decide) rfl rfl
theorem dec_334 : (RiscvArtifact.image.code[334]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x22)) := decode_at 334 23463475 _ (by decide) rfl rfl
theorem dec_335 : (RiscvArtifact.image.code[335]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (144#12))) := decode_at 335 151389715 _ (by decide) rfl rfl
theorem dec_336 : (RiscvArtifact.image.code[336]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 336 37094963 _ (by decide) rfl rfl
theorem dec_337 : (RiscvArtifact.image.code[337]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 337 12846643 _ (by decide) rfl rfl
theorem dec_338 : (RiscvArtifact.image.code[338]?).bind decodeInstruction = some (.base (.JAL .x1 (1104#21))) := decode_at 338 1157628143 _ (by decide) rfl rfl
theorem dec_339 : (RiscvArtifact.image.code[339]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 339 316671251 _ (by decide) rfl rfl
theorem dec_340 : (RiscvArtifact.image.code[340]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 340 37029171 _ (by decide) rfl rfl
theorem dec_341 : (RiscvArtifact.image.code[341]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 341 10749235 _ (by decide) rfl rfl
theorem dec_342 : (RiscvArtifact.image.code[342]?).bind decodeInstruction = some (.base (.MUL .x11 .x20 .x4)) := decode_at 342 38405555 _ (by decide) rfl rfl
theorem dec_343 : (RiscvArtifact.image.code[343]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x22)) := decode_at 343 23430579 _ (by decide) rfl rfl
theorem dec_344 : (RiscvArtifact.image.code[344]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (144#12))) := decode_at 344 151356819 _ (by decide) rfl rfl
theorem dec_345 : (RiscvArtifact.image.code[345]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 345 37062067 _ (by decide) rfl rfl
theorem dec_346 : (RiscvArtifact.image.code[346]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 346 11797939 _ (by decide) rfl rfl
theorem dec_347 : (RiscvArtifact.image.code[347]?).bind decodeInstruction = some (.base (.MUL .x12 .x21 .x4)) := decode_at 347 38438451 _ (by decide) rfl rfl
theorem dec_348 : (RiscvArtifact.image.code[348]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x20)) := decode_at 348 21366323 _ (by decide) rfl rfl
theorem dec_349 : (RiscvArtifact.image.code[349]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (144#12))) := decode_at 349 151389715 _ (by decide) rfl rfl
theorem dec_350 : (RiscvArtifact.image.code[350]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 350 37094963 _ (by decide) rfl rfl
theorem dec_351 : (RiscvArtifact.image.code[351]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 351 12846643 _ (by decide) rfl rfl
theorem dec_352 : (RiscvArtifact.image.code[352]?).bind decodeInstruction = some (.base (.JAL .x1 (1048#21))) := decode_at 352 1098907887 _ (by decide) rfl rfl
theorem dec_353 : (RiscvArtifact.image.code[353]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (305#12))) := decode_at 353 319816979 _ (by decide) rfl rfl
theorem dec_354 : (RiscvArtifact.image.code[354]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 354 37029171 _ (by decide) rfl rfl
theorem dec_355 : (RiscvArtifact.image.code[355]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 355 10749235 _ (by decide) rfl rfl
theorem dec_356 : (RiscvArtifact.image.code[356]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 356 315622803 _ (by decide) rfl rfl
theorem dec_357 : (RiscvArtifact.image.code[357]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 357 37062067 _ (by decide) rfl rfl
theorem dec_358 : (RiscvArtifact.image.code[358]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 358 11797939 _ (by decide) rfl rfl
theorem dec_359 : (RiscvArtifact.image.code[359]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (302#12))) := decode_at 359 316671507 _ (by decide) rfl rfl
theorem dec_360 : (RiscvArtifact.image.code[360]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 360 37094963 _ (by decide) rfl rfl
theorem dec_361 : (RiscvArtifact.image.code[361]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 361 12846643 _ (by decide) rfl rfl
theorem dec_362 : (RiscvArtifact.image.code[362]?).bind decodeInstruction = some (.base (.JAL .x1 (816#21))) := decode_at 362 855638255 _ (by decide) rfl rfl
theorem dec_363 : (RiscvArtifact.image.code[363]?).bind decodeInstruction = some (.base (.MUL .x10 .x21 .x4)) := decode_at 363 38438195 _ (by decide) rfl rfl
theorem dec_364 : (RiscvArtifact.image.code[364]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x22)) := decode_at 364 23397683 _ (by decide) rfl rfl
theorem dec_365 : (RiscvArtifact.image.code[365]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (144#12))) := decode_at 365 151323923 _ (by decide) rfl rfl
theorem dec_366 : (RiscvArtifact.image.code[366]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 366 37029171 _ (by decide) rfl rfl
theorem dec_367 : (RiscvArtifact.image.code[367]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 367 10749235 _ (by decide) rfl rfl
theorem dec_368 : (RiscvArtifact.image.code[368]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (303#12))) := decode_at 368 317719955 _ (by decide) rfl rfl
theorem dec_369 : (RiscvArtifact.image.code[369]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 369 37062067 _ (by decide) rfl rfl
theorem dec_370 : (RiscvArtifact.image.code[370]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 370 11797939 _ (by decide) rfl rfl
theorem dec_371 : (RiscvArtifact.image.code[371]?).bind decodeInstruction = some (.base (.ADDI .x12 .x20 (288#12))) := decode_at 371 302646803 _ (by decide) rfl rfl
theorem dec_372 : (RiscvArtifact.image.code[372]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 372 37094963 _ (by decide) rfl rfl
theorem dec_373 : (RiscvArtifact.image.code[373]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 373 12846643 _ (by decide) rfl rfl
theorem dec_374 : (RiscvArtifact.image.code[374]?).bind decodeInstruction = some (.base (.JAL .x25 (1360#21))) := decode_at 374 1426066671 _ (by decide) rfl rfl
theorem dec_375 : (RiscvArtifact.image.code[375]?).bind decodeInstruction = some (.base (.MUL .x10 .x21 .x4)) := decode_at 375 38438195 _ (by decide) rfl rfl
theorem dec_376 : (RiscvArtifact.image.code[376]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x20)) := decode_at 376 21300531 _ (by decide) rfl rfl
theorem dec_377 : (RiscvArtifact.image.code[377]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (144#12))) := decode_at 377 151323923 _ (by decide) rfl rfl
theorem dec_378 : (RiscvArtifact.image.code[378]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 378 37029171 _ (by decide) rfl rfl
theorem dec_379 : (RiscvArtifact.image.code[379]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 379 10749235 _ (by decide) rfl rfl
theorem dec_380 : (RiscvArtifact.image.code[380]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (305#12))) := decode_at 380 319817107 _ (by decide) rfl rfl
theorem dec_381 : (RiscvArtifact.image.code[381]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 381 37062067 _ (by decide) rfl rfl
theorem dec_382 : (RiscvArtifact.image.code[382]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 382 11797939 _ (by decide) rfl rfl
theorem dec_383 : (RiscvArtifact.image.code[383]?).bind decodeInstruction = some (.base (.ADDI .x12 .x20 (288#12))) := decode_at 383 302646803 _ (by decide) rfl rfl
theorem dec_384 : (RiscvArtifact.image.code[384]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 384 37094963 _ (by decide) rfl rfl
theorem dec_385 : (RiscvArtifact.image.code[385]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 385 12846643 _ (by decide) rfl rfl
theorem dec_386 : (RiscvArtifact.image.code[386]?).bind decodeInstruction = some (.base (.JAL .x25 (1312#21))) := decode_at 386 1375735023 _ (by decide) rfl rfl
theorem dec_387 : (RiscvArtifact.image.code[387]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1#12))) := decode_at 387 1739411 _ (by decide) rfl rfl
theorem dec_388 : (RiscvArtifact.image.code[388]?).bind decodeInstruction = some (.base (.JAL .x0 (2096756#21))) := decode_at 388 3881824367 _ (by decide) rfl rfl
theorem dec_389 : (RiscvArtifact.image.code[389]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 389 315622675 _ (by decide) rfl rfl
theorem dec_390 : (RiscvArtifact.image.code[390]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 390 37029171 _ (by decide) rfl rfl
theorem dec_391 : (RiscvArtifact.image.code[391]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 391 10749235 _ (by decide) rfl rfl
theorem dec_392 : (RiscvArtifact.image.code[392]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (304#12))) := decode_at 392 318768531 _ (by decide) rfl rfl
theorem dec_393 : (RiscvArtifact.image.code[393]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 393 37062067 _ (by decide) rfl rfl
theorem dec_394 : (RiscvArtifact.image.code[394]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 394 11797939 _ (by decide) rfl rfl
theorem dec_395 : (RiscvArtifact.image.code[395]?).bind decodeInstruction = some (.base (.ADDI .x12 .x20 (288#12))) := decode_at 395 302646803 _ (by decide) rfl rfl
theorem dec_396 : (RiscvArtifact.image.code[396]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 396 37094963 _ (by decide) rfl rfl
theorem dec_397 : (RiscvArtifact.image.code[397]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 397 12846643 _ (by decide) rfl rfl
theorem dec_398 : (RiscvArtifact.image.code[398]?).bind decodeInstruction = some (.base (.JAL .x25 (1264#21))) := decode_at 398 1325403375 _ (by decide) rfl rfl
theorem dec_399 : (RiscvArtifact.image.code[399]?).bind decodeInstruction = some (.base (.ADDI .x10 .x20 (288#12))) := decode_at 399 302646547 _ (by decide) rfl rfl
theorem dec_400 : (RiscvArtifact.image.code[400]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 400 37029171 _ (by decide) rfl rfl
theorem dec_401 : (RiscvArtifact.image.code[401]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 401 10749235 _ (by decide) rfl rfl
theorem dec_402 : (RiscvArtifact.image.code[402]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 402 315622803 _ (by decide) rfl rfl
theorem dec_403 : (RiscvArtifact.image.code[403]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 403 37062067 _ (by decide) rfl rfl
theorem dec_404 : (RiscvArtifact.image.code[404]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 404 11797939 _ (by decide) rfl rfl
theorem dec_405 : (RiscvArtifact.image.code[405]?).bind decodeInstruction = some (.base (.JAL .x1 (548#21))) := decode_at 405 574619887 _ (by decide) rfl rfl
theorem dec_406 : (RiscvArtifact.image.code[406]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1#12))) := decode_at 406 1049235 _ (by decide) rfl rfl
theorem dec_407 : (RiscvArtifact.image.code[407]?).bind decodeInstruction = some (.base (.BEQ .x20 .x5 (7112#13))) := decode_at 407 3160016099 _ (by decide) rfl rfl
theorem dec_408 : (RiscvArtifact.image.code[408]?).bind decodeInstruction = some (.base (.ADDI .x20 .x20 (4095#12))) := decode_at 408 4294576659 _ (by decide) rfl rfl
theorem dec_409 : (RiscvArtifact.image.code[409]?).bind decodeInstruction = some (.base (.JAL .x0 (2096064#21))) := decode_at 409 3156209775 _ (by decide) rfl rfl
theorem dec_410 : (RiscvArtifact.image.code[410]?).bind decodeInstruction = some (.base (.ADDI .x22 .x20 (4094#12))) := decode_at 410 4293528339 _ (by decide) rfl rfl
theorem dec_411 : (RiscvArtifact.image.code[411]?).bind decodeInstruction = some (.base (.BLT .x22 .x0 (16#13))) := decode_at 411 739427 _ (by decide) rfl rfl
theorem dec_412 : (RiscvArtifact.image.code[412]?).bind decodeInstruction = some (.base (.JAL .x26 (80#21))) := decode_at 412 83889519 _ (by decide) rfl rfl
theorem dec_413 : (RiscvArtifact.image.code[413]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (4095#12))) := decode_at 413 4294642451 _ (by decide) rfl rfl
theorem dec_414 : (RiscvArtifact.image.code[414]?).bind decodeInstruction = some (.base (.JAL .x0 (2097140#21))) := decode_at 414 4284477551 _ (by decide) rfl rfl
theorem dec_415 : (RiscvArtifact.image.code[415]?).bind decodeInstruction = some (.base (.ADDI .x20 .x20 (1#12))) := decode_at 415 1706515 _ (by decide) rfl rfl
theorem dec_416 : (RiscvArtifact.image.code[416]?).bind decodeInstruction = some (.base (.JAL .x0 (2096036#21))) := decode_at 416 3126849647 _ (by decide) rfl rfl
theorem dec_417 : (RiscvArtifact.image.code[417]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0#12))) := decode_at 417 2707 _ (by decide) rfl rfl
theorem dec_418 : (RiscvArtifact.image.code[418]?).bind decodeInstruction = some (.base (.BGE .x21 .x9 (44#13))) := decode_at 418 43701859 _ (by decide) rfl rfl
theorem dec_419 : (RiscvArtifact.image.code[419]?).bind decodeInstruction = some (.base (.MUL .x5 .x0 .x4)) := decode_at 419 37749427 _ (by decide) rfl rfl
theorem dec_420 : (RiscvArtifact.image.code[420]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x21)) := decode_at 420 22184627 _ (by decide) rfl rfl
theorem dec_421 : (RiscvArtifact.image.code[421]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x3)) := decode_at 421 36864691 _ (by decide) rfl rfl
theorem dec_422 : (RiscvArtifact.image.code[422]?).bind decodeInstruction = some (.base (.ADD .x5 .x8 .x5)) := decode_at 422 5505715 _ (by decide) rfl rfl
theorem dec_423 : (RiscvArtifact.image.code[423]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (0#12))) := decode_at 423 177027 _ (by decide) rfl rfl
theorem dec_424 : (RiscvArtifact.image.code[424]?).bind decodeInstruction = some (.base (.SLLI .x6 .x21 (3#6))) := decode_at 424 3838739 _ (by decide) rfl rfl
theorem dec_425 : (RiscvArtifact.image.code[425]?).bind decodeInstruction = some (.base (.ADD .x6 .x18 .x6)) := decode_at 425 6882099 _ (by decide) rfl rfl
theorem dec_426 : (RiscvArtifact.image.code[426]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (0#12))) := decode_at 426 7548963 _ (by decide) rfl rfl
theorem dec_427 : (RiscvArtifact.image.code[427]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1#12))) := decode_at 427 1739411 _ (by decide) rfl rfl
theorem dec_428 : (RiscvArtifact.image.code[428]?).bind decodeInstruction = some (.base (.JAL .x0 (2097112#21))) := decode_at 428 4255117423 _ (by decide) rfl rfl
theorem dec_429 : (RiscvArtifact.image.code[429]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1#12))) := decode_at 429 1049235 _ (by decide) rfl rfl
theorem dec_430 : (RiscvArtifact.image.code[430]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0#12))) := decode_at 430 1299 _ (by decide) rfl rfl
theorem dec_431 : (RiscvArtifact.image.code[431]?).bind decodeInstruction = some (.base .ECALL) := decode_at 431 115 _ (by decide) rfl rfl
theorem dec_432 : (RiscvArtifact.image.code[432]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (301#12))) := decode_at 432 315622675 _ (by decide) rfl rfl
theorem dec_433 : (RiscvArtifact.image.code[433]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 433 37029171 _ (by decide) rfl rfl
theorem dec_434 : (RiscvArtifact.image.code[434]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 434 10749235 _ (by decide) rfl rfl
theorem dec_435 : (RiscvArtifact.image.code[435]?).bind decodeInstruction = some (.base (.MUL .x11 .x20 .x4)) := decode_at 435 38405555 _ (by decide) rfl rfl
theorem dec_436 : (RiscvArtifact.image.code[436]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x22)) := decode_at 436 23430579 _ (by decide) rfl rfl
theorem dec_437 : (RiscvArtifact.image.code[437]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (144#12))) := decode_at 437 151356819 _ (by decide) rfl rfl
theorem dec_438 : (RiscvArtifact.image.code[438]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 438 37062067 _ (by decide) rfl rfl
theorem dec_439 : (RiscvArtifact.image.code[439]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 439 11797939 _ (by decide) rfl rfl
theorem dec_440 : (RiscvArtifact.image.code[440]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (1#12))) := decode_at 440 1770259 _ (by decide) rfl rfl
theorem dec_441 : (RiscvArtifact.image.code[441]?).bind decodeInstruction = some (.base (.ADDI .x12 .x6 (288#12))) := decode_at 441 302188051 _ (by decide) rfl rfl
theorem dec_442 : (RiscvArtifact.image.code[442]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 442 37094963 _ (by decide) rfl rfl
theorem dec_443 : (RiscvArtifact.image.code[443]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 443 12846643 _ (by decide) rfl rfl
theorem dec_444 : (RiscvArtifact.image.code[444]?).bind decodeInstruction = some (.base (.JAL .x25 (1196#21))) := decode_at 444 1254100207 _ (by decide) rfl rfl
theorem dec_445 : (RiscvArtifact.image.code[445]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0#12))) := decode_at 445 2707 _ (by decide) rfl rfl
theorem dec_446 : (RiscvArtifact.image.code[446]?).bind decodeInstruction = some (.base (.BGE .x21 .x9 (104#13))) := decode_at 446 110810211 _ (by decide) rfl rfl
theorem dec_447 : (RiscvArtifact.image.code[447]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 447 316671251 _ (by decide) rfl rfl
theorem dec_448 : (RiscvArtifact.image.code[448]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 448 37029171 _ (by decide) rfl rfl
theorem dec_449 : (RiscvArtifact.image.code[449]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 449 10749235 _ (by decide) rfl rfl
theorem dec_450 : (RiscvArtifact.image.code[450]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 450 315622803 _ (by decide) rfl rfl
theorem dec_451 : (RiscvArtifact.image.code[451]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 451 37062067 _ (by decide) rfl rfl
theorem dec_452 : (RiscvArtifact.image.code[452]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 452 11797939 _ (by decide) rfl rfl
theorem dec_453 : (RiscvArtifact.image.code[453]?).bind decodeInstruction = some (.base (.MUL .x12 .x22 .x4)) := decode_at 453 38471219 _ (by decide) rfl rfl
theorem dec_454 : (RiscvArtifact.image.code[454]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x21)) := decode_at 454 22414899 _ (by decide) rfl rfl
theorem dec_455 : (RiscvArtifact.image.code[455]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 455 37094963 _ (by decide) rfl rfl
theorem dec_456 : (RiscvArtifact.image.code[456]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 456 12846643 _ (by decide) rfl rfl
theorem dec_457 : (RiscvArtifact.image.code[457]?).bind decodeInstruction = some (.base (.JAL .x1 (628#21))) := decode_at 457 658505967 _ (by decide) rfl rfl
theorem dec_458 : (RiscvArtifact.image.code[458]?).bind decodeInstruction = some (.base (.MUL .x10 .x20 .x4)) := decode_at 458 38405427 _ (by decide) rfl rfl
theorem dec_459 : (RiscvArtifact.image.code[459]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x21)) := decode_at 459 22349107 _ (by decide) rfl rfl
theorem dec_460 : (RiscvArtifact.image.code[460]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 460 37029171 _ (by decide) rfl rfl
theorem dec_461 : (RiscvArtifact.image.code[461]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 461 10749235 _ (by decide) rfl rfl
theorem dec_462 : (RiscvArtifact.image.code[462]?).bind decodeInstruction = some (.base (.MUL .x11 .x20 .x4)) := decode_at 462 38405555 _ (by decide) rfl rfl
theorem dec_463 : (RiscvArtifact.image.code[463]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x21)) := decode_at 463 22382003 _ (by decide) rfl rfl
theorem dec_464 : (RiscvArtifact.image.code[464]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 464 37062067 _ (by decide) rfl rfl
theorem dec_465 : (RiscvArtifact.image.code[465]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 465 11797939 _ (by decide) rfl rfl
theorem dec_466 : (RiscvArtifact.image.code[466]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (302#12))) := decode_at 466 316671507 _ (by decide) rfl rfl
theorem dec_467 : (RiscvArtifact.image.code[467]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 467 37094963 _ (by decide) rfl rfl
theorem dec_468 : (RiscvArtifact.image.code[468]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 468 12846643 _ (by decide) rfl rfl
theorem dec_469 : (RiscvArtifact.image.code[469]?).bind decodeInstruction = some (.base (.JAL .x1 (388#21))) := decode_at 469 406847727 _ (by decide) rfl rfl
theorem dec_470 : (RiscvArtifact.image.code[470]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1#12))) := decode_at 470 1739411 _ (by decide) rfl rfl
theorem dec_471 : (RiscvArtifact.image.code[471]?).bind decodeInstruction = some (.base (.JAL .x0 (2097052#21))) := decode_at 471 4192202863 _ (by decide) rfl rfl
theorem dec_472 : (RiscvArtifact.image.code[472]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 472 316671251 _ (by decide) rfl rfl
theorem dec_473 : (RiscvArtifact.image.code[473]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 473 37029171 _ (by decide) rfl rfl
theorem dec_474 : (RiscvArtifact.image.code[474]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 474 10749235 _ (by decide) rfl rfl
theorem dec_475 : (RiscvArtifact.image.code[475]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 475 315622803 _ (by decide) rfl rfl
theorem dec_476 : (RiscvArtifact.image.code[476]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 476 37062067 _ (by decide) rfl rfl
theorem dec_477 : (RiscvArtifact.image.code[477]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 477 11797939 _ (by decide) rfl rfl
theorem dec_478 : (RiscvArtifact.image.code[478]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (1#12))) := decode_at 478 1770259 _ (by decide) rfl rfl
theorem dec_479 : (RiscvArtifact.image.code[479]?).bind decodeInstruction = some (.base (.ADDI .x12 .x6 (288#12))) := decode_at 479 302188051 _ (by decide) rfl rfl
theorem dec_480 : (RiscvArtifact.image.code[480]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 480 37094963 _ (by decide) rfl rfl
theorem dec_481 : (RiscvArtifact.image.code[481]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 481 12846643 _ (by decide) rfl rfl
theorem dec_482 : (RiscvArtifact.image.code[482]?).bind decodeInstruction = some (.base (.JAL .x1 (528#21))) := decode_at 482 553648367 _ (by decide) rfl rfl
theorem dec_483 : (RiscvArtifact.image.code[483]?).bind decodeInstruction = some (.base (.MUL .x10 .x20 .x4)) := decode_at 483 38405427 _ (by decide) rfl rfl
theorem dec_484 : (RiscvArtifact.image.code[484]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x22)) := decode_at 484 23397683 _ (by decide) rfl rfl
theorem dec_485 : (RiscvArtifact.image.code[485]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (144#12))) := decode_at 485 151323923 _ (by decide) rfl rfl
theorem dec_486 : (RiscvArtifact.image.code[486]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 486 37029171 _ (by decide) rfl rfl
theorem dec_487 : (RiscvArtifact.image.code[487]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 487 10749235 _ (by decide) rfl rfl
theorem dec_488 : (RiscvArtifact.image.code[488]?).bind decodeInstruction = some (.base (.MUL .x11 .x20 .x4)) := decode_at 488 38405555 _ (by decide) rfl rfl
theorem dec_489 : (RiscvArtifact.image.code[489]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x22)) := decode_at 489 23430579 _ (by decide) rfl rfl
theorem dec_490 : (RiscvArtifact.image.code[490]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (144#12))) := decode_at 490 151356819 _ (by decide) rfl rfl
theorem dec_491 : (RiscvArtifact.image.code[491]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 491 37062067 _ (by decide) rfl rfl
theorem dec_492 : (RiscvArtifact.image.code[492]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 492 11797939 _ (by decide) rfl rfl
theorem dec_493 : (RiscvArtifact.image.code[493]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (302#12))) := decode_at 493 316671507 _ (by decide) rfl rfl
theorem dec_494 : (RiscvArtifact.image.code[494]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 494 37094963 _ (by decide) rfl rfl
theorem dec_495 : (RiscvArtifact.image.code[495]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 495 12846643 _ (by decide) rfl rfl
theorem dec_496 : (RiscvArtifact.image.code[496]?).bind decodeInstruction = some (.base (.JAL .x1 (280#21))) := decode_at 496 293601519 _ (by decide) rfl rfl
theorem dec_497 : (RiscvArtifact.image.code[497]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0#12))) := decode_at 497 2707 _ (by decide) rfl rfl
theorem dec_498 : (RiscvArtifact.image.code[498]?).bind decodeInstruction = some (.base (.BGE .x21 .x22 (116#13))) := decode_at 498 124443235 _ (by decide) rfl rfl
theorem dec_499 : (RiscvArtifact.image.code[499]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (302#12))) := decode_at 499 316671251 _ (by decide) rfl rfl
theorem dec_500 : (RiscvArtifact.image.code[500]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 500 37029171 _ (by decide) rfl rfl
theorem dec_501 : (RiscvArtifact.image.code[501]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 501 10749235 _ (by decide) rfl rfl
theorem dec_502 : (RiscvArtifact.image.code[502]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (301#12))) := decode_at 502 315622803 _ (by decide) rfl rfl
theorem dec_503 : (RiscvArtifact.image.code[503]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 503 37062067 _ (by decide) rfl rfl
theorem dec_504 : (RiscvArtifact.image.code[504]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 504 11797939 _ (by decide) rfl rfl
theorem dec_505 : (RiscvArtifact.image.code[505]?).bind decodeInstruction = some (.base (.MUL .x12 .x22 .x4)) := decode_at 505 38471219 _ (by decide) rfl rfl
theorem dec_506 : (RiscvArtifact.image.code[506]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x21)) := decode_at 506 22414899 _ (by decide) rfl rfl
theorem dec_507 : (RiscvArtifact.image.code[507]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (144#12))) := decode_at 507 151389715 _ (by decide) rfl rfl
theorem dec_508 : (RiscvArtifact.image.code[508]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 508 37094963 _ (by decide) rfl rfl
theorem dec_509 : (RiscvArtifact.image.code[509]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 509 12846643 _ (by decide) rfl rfl
theorem dec_510 : (RiscvArtifact.image.code[510]?).bind decodeInstruction = some (.base (.JAL .x1 (416#21))) := decode_at 510 436207855 _ (by decide) rfl rfl
theorem dec_511 : (RiscvArtifact.image.code[511]?).bind decodeInstruction = some (.base (.MUL .x10 .x20 .x4)) := decode_at 511 38405427 _ (by decide) rfl rfl
theorem dec_512 : (RiscvArtifact.image.code[512]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x21)) := decode_at 512 22349107 _ (by decide) rfl rfl
theorem dec_513 : (RiscvArtifact.image.code[513]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (144#12))) := decode_at 513 151323923 _ (by decide) rfl rfl
theorem dec_514 : (RiscvArtifact.image.code[514]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 514 37029171 _ (by decide) rfl rfl
theorem dec_515 : (RiscvArtifact.image.code[515]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 515 10749235 _ (by decide) rfl rfl
theorem dec_516 : (RiscvArtifact.image.code[516]?).bind decodeInstruction = some (.base (.MUL .x11 .x20 .x4)) := decode_at 516 38405555 _ (by decide) rfl rfl
theorem dec_517 : (RiscvArtifact.image.code[517]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x21)) := decode_at 517 22382003 _ (by decide) rfl rfl
theorem dec_518 : (RiscvArtifact.image.code[518]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (144#12))) := decode_at 518 151356819 _ (by decide) rfl rfl
theorem dec_519 : (RiscvArtifact.image.code[519]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 519 37062067 _ (by decide) rfl rfl
theorem dec_520 : (RiscvArtifact.image.code[520]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 520 11797939 _ (by decide) rfl rfl
theorem dec_521 : (RiscvArtifact.image.code[521]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (302#12))) := decode_at 521 316671507 _ (by decide) rfl rfl
theorem dec_522 : (RiscvArtifact.image.code[522]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 522 37094963 _ (by decide) rfl rfl
theorem dec_523 : (RiscvArtifact.image.code[523]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 523 12846643 _ (by decide) rfl rfl
theorem dec_524 : (RiscvArtifact.image.code[524]?).bind decodeInstruction = some (.base (.JAL .x1 (168#21))) := decode_at 524 176161007 _ (by decide) rfl rfl
theorem dec_525 : (RiscvArtifact.image.code[525]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1#12))) := decode_at 525 1739411 _ (by decide) rfl rfl
theorem dec_526 : (RiscvArtifact.image.code[526]?).bind decodeInstruction = some (.base (.JAL .x0 (2097040#21))) := decode_at 526 4179619951 _ (by decide) rfl rfl
theorem dec_527 : (RiscvArtifact.image.code[527]?).bind decodeInstruction = some (.base (.JALR .x0 .x26 (0#12))) := decode_at 527 852071 _ (by decide) rfl rfl
theorem dec_528 : (RiscvArtifact.image.code[528]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 528 659 _ (by decide) rfl rfl
theorem dec_529 : (RiscvArtifact.image.code[529]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x5)) := decode_at 529 5571507 _ (by decide) rfl rfl
theorem dec_530 : (RiscvArtifact.image.code[530]?).bind decodeInstruction = some (.base (.SD .x7 .x0 (0#12))) := decode_at 530 241699 _ (by decide) rfl rfl
theorem dec_531 : (RiscvArtifact.image.code[531]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 531 8553107 _ (by decide) rfl rfl
theorem dec_532 : (RiscvArtifact.image.code[532]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8180#13))) := decode_at 532 4264729315 _ (by decide) rfl rfl
theorem dec_533 : (RiscvArtifact.image.code[533]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 533 32871 _ (by decide) rfl rfl
theorem dec_534 : (RiscvArtifact.image.code[534]?).bind decodeInstruction = some (.base (.SD .x10 .x11 (0#12))) := decode_at 534 11874339 _ (by decide) rfl rfl
theorem dec_535 : (RiscvArtifact.image.code[535]?).bind decodeInstruction = some (.base (.SRAI .x28 .x11 (63#6))) := decode_at 535 1140186643 _ (by decide) rfl rfl
theorem dec_536 : (RiscvArtifact.image.code[536]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (8#12))) := decode_at 536 8389267 _ (by decide) rfl rfl
theorem dec_537 : (RiscvArtifact.image.code[537]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x5)) := decode_at 537 5571507 _ (by decide) rfl rfl
theorem dec_538 : (RiscvArtifact.image.code[538]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0#12))) := decode_at 538 29601827 _ (by decide) rfl rfl
theorem dec_539 : (RiscvArtifact.image.code[539]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 539 8553107 _ (by decide) rfl rfl
theorem dec_540 : (RiscvArtifact.image.code[540]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8180#13))) := decode_at 540 4264729315 _ (by decide) rfl rfl
theorem dec_541 : (RiscvArtifact.image.code[541]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 541 32871 _ (by decide) rfl rfl
theorem dec_542 : (RiscvArtifact.image.code[542]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 542 659 _ (by decide) rfl rfl
theorem dec_543 : (RiscvArtifact.image.code[543]?).bind decodeInstruction = some (.base (.ADD .x7 .x11 .x5)) := decode_at 543 5604275 _ (by decide) rfl rfl
theorem dec_544 : (RiscvArtifact.image.code[544]?).bind decodeInstruction = some (.base (.LD .x28 .x7 (0#12))) := decode_at 544 245251 _ (by decide) rfl rfl
theorem dec_545 : (RiscvArtifact.image.code[545]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x5)) := decode_at 545 5571507 _ (by decide) rfl rfl
theorem dec_546 : (RiscvArtifact.image.code[546]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0#12))) := decode_at 546 29601827 _ (by decide) rfl rfl
theorem dec_547 : (RiscvArtifact.image.code[547]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 547 8553107 _ (by decide) rfl rfl
theorem dec_548 : (RiscvArtifact.image.code[548]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8172#13))) := decode_at 548 4264728291 _ (by decide) rfl rfl
theorem dec_549 : (RiscvArtifact.image.code[549]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 549 32871 _ (by decide) rfl rfl
theorem dec_550 : (RiscvArtifact.image.code[550]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 550 659 _ (by decide) rfl rfl
theorem dec_551 : (RiscvArtifact.image.code[551]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0#12))) := decode_at 551 915 _ (by decide) rfl rfl
theorem dec_552 : (RiscvArtifact.image.code[552]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x5)) := decode_at 552 5606963 _ (by decide) rfl rfl
theorem dec_553 : (RiscvArtifact.image.code[553]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (0#12))) := decode_at 553 933507 _ (by decide) rfl rfl
theorem dec_554 : (RiscvArtifact.image.code[554]?).bind decodeInstruction = some (.base (.ADD .x28 .x12 .x5)) := decode_at 554 5639731 _ (by decide) rfl rfl
theorem dec_555 : (RiscvArtifact.image.code[555]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0#12))) := decode_at 555 933635 _ (by decide) rfl rfl
theorem dec_556 : (RiscvArtifact.image.code[556]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x30)) := decode_at 556 32411571 _ (by decide) rfl rfl
theorem dec_557 : (RiscvArtifact.image.code[557]?).bind decodeInstruction = some (.base (.SLTU .x14 .x31 .x29)) := decode_at 557 31438643 _ (by decide) rfl rfl
theorem dec_558 : (RiscvArtifact.image.code[558]?).bind decodeInstruction = some (.base (.ADD .x15 .x31 .x7)) := decode_at 558 8357811 _ (by decide) rfl rfl
theorem dec_559 : (RiscvArtifact.image.code[559]?).bind decodeInstruction = some (.base (.SLTU .x16 .x15 .x31)) := decode_at 559 33011763 _ (by decide) rfl rfl
theorem dec_560 : (RiscvArtifact.image.code[560]?).bind decodeInstruction = some (.base (.OR .x7 .x14 .x16)) := decode_at 560 17261491 _ (by decide) rfl rfl
theorem dec_561 : (RiscvArtifact.image.code[561]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x5)) := decode_at 561 5574195 _ (by decide) rfl rfl
theorem dec_562 : (RiscvArtifact.image.code[562]?).bind decodeInstruction = some (.base (.SD .x28 .x15 (0#12))) := decode_at 562 16658467 _ (by decide) rfl rfl
theorem dec_563 : (RiscvArtifact.image.code[563]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 563 8553107 _ (by decide) rfl rfl
theorem dec_564 : (RiscvArtifact.image.code[564]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8144#13))) := decode_at 564 4231174371 _ (by decide) rfl rfl
theorem dec_565 : (RiscvArtifact.image.code[565]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 565 32871 _ (by decide) rfl rfl
theorem dec_566 : (RiscvArtifact.image.code[566]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 566 659 _ (by decide) rfl rfl
theorem dec_567 : (RiscvArtifact.image.code[567]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0#12))) := decode_at 567 915 _ (by decide) rfl rfl
theorem dec_568 : (RiscvArtifact.image.code[568]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x5)) := decode_at 568 5606963 _ (by decide) rfl rfl
theorem dec_569 : (RiscvArtifact.image.code[569]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (0#12))) := decode_at 569 933507 _ (by decide) rfl rfl
theorem dec_570 : (RiscvArtifact.image.code[570]?).bind decodeInstruction = some (.base (.ADD .x28 .x12 .x5)) := decode_at 570 5639731 _ (by decide) rfl rfl
theorem dec_571 : (RiscvArtifact.image.code[571]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0#12))) := decode_at 571 933635 _ (by decide) rfl rfl
theorem dec_572 : (RiscvArtifact.image.code[572]?).bind decodeInstruction = some (.base (.SLTU .x14 .x29 .x30)) := decode_at 572 32421683 _ (by decide) rfl rfl
theorem dec_573 : (RiscvArtifact.image.code[573]?).bind decodeInstruction = some (.base (.SUB .x31 .x29 .x30)) := decode_at 573 1106153395 _ (by decide) rfl rfl
theorem dec_574 : (RiscvArtifact.image.code[574]?).bind decodeInstruction = some (.base (.SLTU .x15 .x31 .x7)) := decode_at 574 8370099 _ (by decide) rfl rfl
theorem dec_575 : (RiscvArtifact.image.code[575]?).bind decodeInstruction = some (.base (.SUB .x16 .x31 .x7)) := decode_at 575 1082099763 _ (by decide) rfl rfl
theorem dec_576 : (RiscvArtifact.image.code[576]?).bind decodeInstruction = some (.base (.OR .x7 .x14 .x15)) := decode_at 576 16212915 _ (by decide) rfl rfl
theorem dec_577 : (RiscvArtifact.image.code[577]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x5)) := decode_at 577 5574195 _ (by decide) rfl rfl
theorem dec_578 : (RiscvArtifact.image.code[578]?).bind decodeInstruction = some (.base (.SD .x28 .x16 (0#12))) := decode_at 578 17707043 _ (by decide) rfl rfl
theorem dec_579 : (RiscvArtifact.image.code[579]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 579 8553107 _ (by decide) rfl rfl
theorem dec_580 : (RiscvArtifact.image.code[580]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8144#13))) := decode_at 580 4231174371 _ (by decide) rfl rfl
theorem dec_581 : (RiscvArtifact.image.code[581]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 581 32871 _ (by decide) rfl rfl
theorem dec_582 : (RiscvArtifact.image.code[582]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 582 659 _ (by decide) rfl rfl
theorem dec_583 : (RiscvArtifact.image.code[583]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0#12))) := decode_at 583 915 _ (by decide) rfl rfl
theorem dec_584 : (RiscvArtifact.image.code[584]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x5)) := decode_at 584 5606963 _ (by decide) rfl rfl
theorem dec_585 : (RiscvArtifact.image.code[585]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (0#12))) := decode_at 585 933507 _ (by decide) rfl rfl
theorem dec_586 : (RiscvArtifact.image.code[586]?).bind decodeInstruction = some (.base (.SLTU .x14 .x0 .x29)) := decode_at 586 30422835 _ (by decide) rfl rfl
theorem dec_587 : (RiscvArtifact.image.code[587]?).bind decodeInstruction = some (.base (.SUB .x31 .x0 .x29)) := decode_at 587 1104154547 _ (by decide) rfl rfl
theorem dec_588 : (RiscvArtifact.image.code[588]?).bind decodeInstruction = some (.base (.SLTU .x15 .x31 .x7)) := decode_at 588 8370099 _ (by decide) rfl rfl
theorem dec_589 : (RiscvArtifact.image.code[589]?).bind decodeInstruction = some (.base (.SUB .x16 .x31 .x7)) := decode_at 589 1082099763 _ (by decide) rfl rfl
theorem dec_590 : (RiscvArtifact.image.code[590]?).bind decodeInstruction = some (.base (.OR .x7 .x14 .x15)) := decode_at 590 16212915 _ (by decide) rfl rfl
theorem dec_591 : (RiscvArtifact.image.code[591]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x5)) := decode_at 591 5574195 _ (by decide) rfl rfl
theorem dec_592 : (RiscvArtifact.image.code[592]?).bind decodeInstruction = some (.base (.SD .x28 .x16 (0#12))) := decode_at 592 17707043 _ (by decide) rfl rfl
theorem dec_593 : (RiscvArtifact.image.code[593]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 593 8553107 _ (by decide) rfl rfl
theorem dec_594 : (RiscvArtifact.image.code[594]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8152#13))) := decode_at 594 4231175395 _ (by decide) rfl rfl
theorem dec_595 : (RiscvArtifact.image.code[595]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 595 32871 _ (by decide) rfl rfl
theorem dec_596 : (RiscvArtifact.image.code[596]?).bind decodeInstruction = some (.base (.LD .x28 .x10 (152#12))) := decode_at 596 159727107 _ (by decide) rfl rfl
theorem dec_597 : (RiscvArtifact.image.code[597]?).bind decodeInstruction = some (.base (.LD .x29 .x11 (152#12))) := decode_at 597 159760003 _ (by decide) rfl rfl
theorem dec_598 : (RiscvArtifact.image.code[598]?).bind decodeInstruction = some (.base (.BEQ .x28 .x29 (12#13))) := decode_at 598 31327843 _ (by decide) rfl rfl
theorem dec_599 : (RiscvArtifact.image.code[599]?).bind decodeInstruction = some (.base (.SLT .x10 .x28 .x29)) := decode_at 599 31335731 _ (by decide) rfl rfl
theorem dec_600 : (RiscvArtifact.image.code[600]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 600 32871 _ (by decide) rfl rfl
theorem dec_601 : (RiscvArtifact.image.code[601]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (144#12))) := decode_at 601 150995603 _ (by decide) rfl rfl
theorem dec_602 : (RiscvArtifact.image.code[602]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (40#13))) := decode_at 602 33735779 _ (by decide) rfl rfl
theorem dec_603 : (RiscvArtifact.image.code[603]?).bind decodeInstruction = some (.base (.ADD .x6 .x10 .x5)) := decode_at 603 5571379 _ (by decide) rfl rfl
theorem dec_604 : (RiscvArtifact.image.code[604]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (0#12))) := decode_at 604 212483 _ (by decide) rfl rfl
theorem dec_605 : (RiscvArtifact.image.code[605]?).bind decodeInstruction = some (.base (.ADD .x6 .x11 .x5)) := decode_at 605 5604147 _ (by decide) rfl rfl
theorem dec_606 : (RiscvArtifact.image.code[606]?).bind decodeInstruction = some (.base (.LD .x29 .x6 (0#12))) := decode_at 606 212611 _ (by decide) rfl rfl
theorem dec_607 : (RiscvArtifact.image.code[607]?).bind decodeInstruction = some (.base (.BEQ .x28 .x29 (12#13))) := decode_at 607 31327843 _ (by decide) rfl rfl
theorem dec_608 : (RiscvArtifact.image.code[608]?).bind decodeInstruction = some (.base (.SLTU .x10 .x28 .x29)) := decode_at 608 31339827 _ (by decide) rfl rfl
theorem dec_609 : (RiscvArtifact.image.code[609]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 609 32871 _ (by decide) rfl rfl
theorem dec_610 : (RiscvArtifact.image.code[610]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4088#12))) := decode_at 610 4286743187 _ (by decide) rfl rfl
theorem dec_611 : (RiscvArtifact.image.code[611]?).bind decodeInstruction = some (.base (.JAL .x0 (2097116#21))) := decode_at 611 4259311727 _ (by decide) rfl rfl
theorem dec_612 : (RiscvArtifact.image.code[612]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0#12))) := decode_at 612 1299 _ (by decide) rfl rfl
theorem dec_613 : (RiscvArtifact.image.code[613]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 613 32871 _ (by decide) rfl rfl
theorem dec_614 : (RiscvArtifact.image.code[614]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 614 659 _ (by decide) rfl rfl
theorem dec_615 : (RiscvArtifact.image.code[615]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x5)) := decode_at 615 5571507 _ (by decide) rfl rfl
theorem dec_616 : (RiscvArtifact.image.code[616]?).bind decodeInstruction = some (.base (.SD .x7 .x0 (0#12))) := decode_at 616 241699 _ (by decide) rfl rfl
theorem dec_617 : (RiscvArtifact.image.code[617]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 617 8553107 _ (by decide) rfl rfl
theorem dec_618 : (RiscvArtifact.image.code[618]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8180#13))) := decode_at 618 4264729315 _ (by decide) rfl rfl
theorem dec_619 : (RiscvArtifact.image.code[619]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 619 659 _ (by decide) rfl rfl
theorem dec_620 : (RiscvArtifact.image.code[620]?).bind decodeInstruction = some (.base (.BGE .x5 .x3 (100#13))) := decode_at 620 103993955 _ (by decide) rfl rfl
theorem dec_621 : (RiscvArtifact.image.code[621]?).bind decodeInstruction = some (.base (.ADD .x7 .x11 .x5)) := decode_at 621 5604275 _ (by decide) rfl rfl
theorem dec_622 : (RiscvArtifact.image.code[622]?).bind decodeInstruction = some (.base (.LD .x28 .x7 (0#12))) := decode_at 622 245251 _ (by decide) rfl rfl
theorem dec_623 : (RiscvArtifact.image.code[623]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (0#12))) := decode_at 623 3731 _ (by decide) rfl rfl
theorem dec_624 : (RiscvArtifact.image.code[624]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (0#12))) := decode_at 624 3859 _ (by decide) rfl rfl
theorem dec_625 : (RiscvArtifact.image.code[625]?).bind decodeInstruction = some (.base (.SUB .x31 .x3 .x5)) := decode_at 625 1079087027 _ (by decide) rfl rfl
theorem dec_626 : (RiscvArtifact.image.code[626]?).bind decodeInstruction = some (.base (.BGE .x30 .x31 (68#13))) := decode_at 626 100618851 _ (by decide) rfl rfl
theorem dec_627 : (RiscvArtifact.image.code[627]?).bind decodeInstruction = some (.base (.ADD .x7 .x12 .x30)) := decode_at 627 31851443 _ (by decide) rfl rfl
theorem dec_628 : (RiscvArtifact.image.code[628]?).bind decodeInstruction = some (.base (.LD .x13 .x7 (0#12))) := decode_at 628 243331 _ (by decide) rfl rfl
theorem dec_629 : (RiscvArtifact.image.code[629]?).bind decodeInstruction = some (.base (.MUL .x14 .x28 .x13)) := decode_at 629 48105267 _ (by decide) rfl rfl
theorem dec_630 : (RiscvArtifact.image.code[630]?).bind decodeInstruction = some (.base (.MULHU .x15 .x28 .x13)) := decode_at 630 48117683 _ (by decide) rfl rfl
theorem dec_631 : (RiscvArtifact.image.code[631]?).bind decodeInstruction = some (.base (.ADD .x16 .x5 .x30)) := decode_at 631 31623219 _ (by decide) rfl rfl
theorem dec_632 : (RiscvArtifact.image.code[632]?).bind decodeInstruction = some (.base (.ADD .x16 .x10 .x16)) := decode_at 632 17106995 _ (by decide) rfl rfl
theorem dec_633 : (RiscvArtifact.image.code[633]?).bind decodeInstruction = some (.base (.LD .x17 .x16 (0#12))) := decode_at 633 538755 _ (by decide) rfl rfl
theorem dec_634 : (RiscvArtifact.image.code[634]?).bind decodeInstruction = some (.base (.ADD .x7 .x17 .x14)) := decode_at 634 15238067 _ (by decide) rfl rfl
theorem dec_635 : (RiscvArtifact.image.code[635]?).bind decodeInstruction = some (.base (.SLTU .x13 .x7 .x17)) := decode_at 635 18069171 _ (by decide) rfl rfl
theorem dec_636 : (RiscvArtifact.image.code[636]?).bind decodeInstruction = some (.base (.ADD .x17 .x7 .x29)) := decode_at 636 30640307 _ (by decide) rfl rfl
theorem dec_637 : (RiscvArtifact.image.code[637]?).bind decodeInstruction = some (.base (.SLTU .x14 .x17 .x7)) := decode_at 637 7911219 _ (by decide) rfl rfl
theorem dec_638 : (RiscvArtifact.image.code[638]?).bind decodeInstruction = some (.base (.SD .x16 .x17 (0#12))) := decode_at 638 18362403 _ (by decide) rfl rfl
theorem dec_639 : (RiscvArtifact.image.code[639]?).bind decodeInstruction = some (.base (.ADD .x29 .x15 .x13)) := decode_at 639 14126771 _ (by decide) rfl rfl
theorem dec_640 : (RiscvArtifact.image.code[640]?).bind decodeInstruction = some (.base (.ADD .x29 .x29 .x14)) := decode_at 640 15634099 _ (by decide) rfl rfl
theorem dec_641 : (RiscvArtifact.image.code[641]?).bind decodeInstruction = some (.base (.ADDI .x30 .x30 (8#12))) := decode_at 641 9375507 _ (by decide) rfl rfl
theorem dec_642 : (RiscvArtifact.image.code[642]?).bind decodeInstruction = some (.base (.JAL .x0 (2097088#21))) := decode_at 642 4229951599 _ (by decide) rfl rfl
theorem dec_643 : (RiscvArtifact.image.code[643]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 643 8553107 _ (by decide) rfl rfl
theorem dec_644 : (RiscvArtifact.image.code[644]?).bind decodeInstruction = some (.base (.JAL .x0 (2097056#21))) := decode_at 644 4196397167 _ (by decide) rfl rfl
theorem dec_645 : (RiscvArtifact.image.code[645]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 645 32871 _ (by decide) rfl rfl
theorem dec_646 : (RiscvArtifact.image.code[646]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 646 659 _ (by decide) rfl rfl
theorem dec_647 : (RiscvArtifact.image.code[647]?).bind decodeInstruction = some (.base (.ADD .x7 .x10 .x5)) := decode_at 647 5571507 _ (by decide) rfl rfl
theorem dec_648 : (RiscvArtifact.image.code[648]?).bind decodeInstruction = some (.base (.SD .x7 .x0 (0#12))) := decode_at 648 241699 _ (by decide) rfl rfl
theorem dec_649 : (RiscvArtifact.image.code[649]?).bind decodeInstruction = some (.base (.ADD .x7 .x11 .x5)) := decode_at 649 5604275 _ (by decide) rfl rfl
theorem dec_650 : (RiscvArtifact.image.code[650]?).bind decodeInstruction = some (.base (.SD .x7 .x0 (0#12))) := decode_at 650 241699 _ (by decide) rfl rfl
theorem dec_651 : (RiscvArtifact.image.code[651]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 651 8553107 _ (by decide) rfl rfl
theorem dec_652 : (RiscvArtifact.image.code[652]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8172#13))) := decode_at 652 4264728291 _ (by decide) rfl rfl
theorem dec_653 : (RiscvArtifact.image.code[653]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (1279#12))) := decode_at 653 1341130515 _ (by decide) rfl rfl
theorem dec_654 : (RiscvArtifact.image.code[654]?).bind decodeInstruction = some (.base (.BLT .x14 .x0 (236#13))) := decode_at 654 235357795 _ (by decide) rfl rfl
theorem dec_655 : (RiscvArtifact.image.code[655]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 655 659 _ (by decide) rfl rfl
theorem dec_656 : (RiscvArtifact.image.code[656]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0#12))) := decode_at 656 915 _ (by decide) rfl rfl
theorem dec_657 : (RiscvArtifact.image.code[657]?).bind decodeInstruction = some (.base (.ADD .x28 .x10 .x5)) := decode_at 657 5574195 _ (by decide) rfl rfl
theorem dec_658 : (RiscvArtifact.image.code[658]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (0#12))) := decode_at 658 933507 _ (by decide) rfl rfl
theorem dec_659 : (RiscvArtifact.image.code[659]?).bind decodeInstruction = some (.base (.SRLI .x30 .x29 (63#6))) := decode_at 659 67034899 _ (by decide) rfl rfl
theorem dec_660 : (RiscvArtifact.image.code[660]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (1#6))) := decode_at 660 2006675 _ (by decide) rfl rfl
theorem dec_661 : (RiscvArtifact.image.code[661]?).bind decodeInstruction = some (.base (.OR .x29 .x29 .x7)) := decode_at 661 8318643 _ (by decide) rfl rfl
theorem dec_662 : (RiscvArtifact.image.code[662]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0#12))) := decode_at 662 31338531 _ (by decide) rfl rfl
theorem dec_663 : (RiscvArtifact.image.code[663]?).bind decodeInstruction = some (.base (.ADDI .x7 .x30 (0#12))) := decode_at 663 983955 _ (by decide) rfl rfl
theorem dec_664 : (RiscvArtifact.image.code[664]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 664 8553107 _ (by decide) rfl rfl
theorem dec_665 : (RiscvArtifact.image.code[665]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8160#13))) := decode_at 665 4264726755 _ (by decide) rfl rfl
theorem dec_666 : (RiscvArtifact.image.code[666]?).bind decodeInstruction = some (.base (.SRLI .x28 .x14 (6#6))) := decode_at 666 6774291 _ (by decide) rfl rfl
theorem dec_667 : (RiscvArtifact.image.code[667]?).bind decodeInstruction = some (.base (.SLLI .x28 .x28 (3#6))) := decode_at 667 4070931 _ (by decide) rfl rfl
theorem dec_668 : (RiscvArtifact.image.code[668]?).bind decodeInstruction = some (.base (.ADD .x28 .x12 .x28)) := decode_at 668 29756979 _ (by decide) rfl rfl
theorem dec_669 : (RiscvArtifact.image.code[669]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (0#12))) := decode_at 669 933507 _ (by decide) rfl rfl
theorem dec_670 : (RiscvArtifact.image.code[670]?).bind decodeInstruction = some (.base (.ANDI .x30 .x14 (63#12))) := decode_at 670 66551571 _ (by decide) rfl rfl
theorem dec_671 : (RiscvArtifact.image.code[671]?).bind decodeInstruction = some (.base (.SRL .x7 .x29 .x30)) := decode_at 671 32428979 _ (by decide) rfl rfl
theorem dec_672 : (RiscvArtifact.image.code[672]?).bind decodeInstruction = some (.base (.ANDI .x7 .x7 (1#12))) := decode_at 672 1307539 _ (by decide) rfl rfl
theorem dec_673 : (RiscvArtifact.image.code[673]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 673 659 _ (by decide) rfl rfl
theorem dec_674 : (RiscvArtifact.image.code[674]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x5)) := decode_at 674 5606963 _ (by decide) rfl rfl
theorem dec_675 : (RiscvArtifact.image.code[675]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (0#12))) := decode_at 675 933507 _ (by decide) rfl rfl
theorem dec_676 : (RiscvArtifact.image.code[676]?).bind decodeInstruction = some (.base (.SRLI .x30 .x29 (63#6))) := decode_at 676 67034899 _ (by decide) rfl rfl
theorem dec_677 : (RiscvArtifact.image.code[677]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (1#6))) := decode_at 677 2006675 _ (by decide) rfl rfl
theorem dec_678 : (RiscvArtifact.image.code[678]?).bind decodeInstruction = some (.base (.OR .x29 .x29 .x7)) := decode_at 678 8318643 _ (by decide) rfl rfl
theorem dec_679 : (RiscvArtifact.image.code[679]?).bind decodeInstruction = some (.base (.SD .x28 .x29 (0#12))) := decode_at 679 31338531 _ (by decide) rfl rfl
theorem dec_680 : (RiscvArtifact.image.code[680]?).bind decodeInstruction = some (.base (.ADDI .x7 .x30 (0#12))) := decode_at 680 983955 _ (by decide) rfl rfl
theorem dec_681 : (RiscvArtifact.image.code[681]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 681 8553107 _ (by decide) rfl rfl
theorem dec_682 : (RiscvArtifact.image.code[682]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8160#13))) := decode_at 682 4264726755 _ (by decide) rfl rfl
theorem dec_683 : (RiscvArtifact.image.code[683]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (152#12))) := decode_at 683 159384211 _ (by decide) rfl rfl
theorem dec_684 : (RiscvArtifact.image.code[684]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (36#13))) := decode_at 684 33735267 _ (by decide) rfl rfl
theorem dec_685 : (RiscvArtifact.image.code[685]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x5)) := decode_at 685 5606963 _ (by decide) rfl rfl
theorem dec_686 : (RiscvArtifact.image.code[686]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (0#12))) := decode_at 686 933507 _ (by decide) rfl rfl
theorem dec_687 : (RiscvArtifact.image.code[687]?).bind decodeInstruction = some (.base (.ADD .x28 .x13 .x5)) := decode_at 687 5672499 _ (by decide) rfl rfl
theorem dec_688 : (RiscvArtifact.image.code[688]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0#12))) := decode_at 688 933635 _ (by decide) rfl rfl
theorem dec_689 : (RiscvArtifact.image.code[689]?).bind decodeInstruction = some (.base (.BLTU .x29 .x30 (88#13))) := decode_at 689 99544163 _ (by decide) rfl rfl
theorem dec_690 : (RiscvArtifact.image.code[690]?).bind decodeInstruction = some (.base (.BNE .x29 .x30 (12#13))) := decode_at 690 32413283 _ (by decide) rfl rfl
theorem dec_691 : (RiscvArtifact.image.code[691]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4088#12))) := decode_at 691 4286743187 _ (by decide) rfl rfl
theorem dec_692 : (RiscvArtifact.image.code[692]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120#21))) := decode_at 692 4263506031 _ (by decide) rfl rfl
theorem dec_693 : (RiscvArtifact.image.code[693]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 693 659 _ (by decide) rfl rfl
theorem dec_694 : (RiscvArtifact.image.code[694]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0#12))) := decode_at 694 915 _ (by decide) rfl rfl
theorem dec_695 : (RiscvArtifact.image.code[695]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x5)) := decode_at 695 5606963 _ (by decide) rfl rfl
theorem dec_696 : (RiscvArtifact.image.code[696]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (0#12))) := decode_at 696 933507 _ (by decide) rfl rfl
theorem dec_697 : (RiscvArtifact.image.code[697]?).bind decodeInstruction = some (.base (.ADD .x28 .x13 .x5)) := decode_at 697 5672499 _ (by decide) rfl rfl
theorem dec_698 : (RiscvArtifact.image.code[698]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0#12))) := decode_at 698 933635 _ (by decide) rfl rfl
theorem dec_699 : (RiscvArtifact.image.code[699]?).bind decodeInstruction = some (.base (.SLTU .x15 .x29 .x30)) := decode_at 699 32421811 _ (by decide) rfl rfl
theorem dec_700 : (RiscvArtifact.image.code[700]?).bind decodeInstruction = some (.base (.SUB .x31 .x29 .x30)) := decode_at 700 1106153395 _ (by decide) rfl rfl
theorem dec_701 : (RiscvArtifact.image.code[701]?).bind decodeInstruction = some (.base (.SLTU .x16 .x31 .x7)) := decode_at 701 8370227 _ (by decide) rfl rfl
theorem dec_702 : (RiscvArtifact.image.code[702]?).bind decodeInstruction = some (.base (.SUB .x17 .x31 .x7)) := decode_at 702 1082099891 _ (by decide) rfl rfl
theorem dec_703 : (RiscvArtifact.image.code[703]?).bind decodeInstruction = some (.base (.OR .x7 .x15 .x16)) := decode_at 703 17294259 _ (by decide) rfl rfl
theorem dec_704 : (RiscvArtifact.image.code[704]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x5)) := decode_at 704 5606963 _ (by decide) rfl rfl
theorem dec_705 : (RiscvArtifact.image.code[705]?).bind decodeInstruction = some (.base (.SD .x28 .x17 (0#12))) := decode_at 705 18755619 _ (by decide) rfl rfl
theorem dec_706 : (RiscvArtifact.image.code[706]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 706 8553107 _ (by decide) rfl rfl
theorem dec_707 : (RiscvArtifact.image.code[707]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8144#13))) := decode_at 707 4231174371 _ (by decide) rfl rfl
theorem dec_708 : (RiscvArtifact.image.code[708]?).bind decodeInstruction = some (.base (.LD .x29 .x10 (0#12))) := decode_at 708 343683 _ (by decide) rfl rfl
theorem dec_709 : (RiscvArtifact.image.code[709]?).bind decodeInstruction = some (.base (.ORI .x29 .x29 (1#12))) := decode_at 709 2027155 _ (by decide) rfl rfl
theorem dec_710 : (RiscvArtifact.image.code[710]?).bind decodeInstruction = some (.base (.SD .x10 .x29 (0#12))) := decode_at 710 30748707 _ (by decide) rfl rfl
theorem dec_711 : (RiscvArtifact.image.code[711]?).bind decodeInstruction = some (.base (.ADDI .x14 .x14 (4095#12))) := decode_at 711 4294379283 _ (by decide) rfl rfl
theorem dec_712 : (RiscvArtifact.image.code[712]?).bind decodeInstruction = some (.base (.JAL .x0 (2096920#21))) := decode_at 712 4053790831 _ (by decide) rfl rfl
theorem dec_713 : (RiscvArtifact.image.code[713]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0#12))) := decode_at 713 32871 _ (by decide) rfl rfl
theorem dec_714 : (RiscvArtifact.image.code[714]?).bind decodeInstruction = some (.base (.ADDI .x24 .x10 (0#12))) := decode_at 714 330771 _ (by decide) rfl rfl
theorem dec_715 : (RiscvArtifact.image.code[715]?).bind decodeInstruction = some (.base (.ADDI .x27 .x12 (0#12))) := decode_at 715 396691 _ (by decide) rfl rfl
theorem dec_716 : (RiscvArtifact.image.code[716]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (152#12))) := decode_at 716 159756931 _ (by decide) rfl rfl
theorem dec_717 : (RiscvArtifact.image.code[717]?).bind decodeInstruction = some (.base (.BGE .x5 .x0 (72#13))) := decode_at 717 67294307 _ (by decide) rfl rfl
theorem dec_718 : (RiscvArtifact.image.code[718]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (309#12))) := decode_at 718 324011283 _ (by decide) rfl rfl
theorem dec_719 : (RiscvArtifact.image.code[719]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 719 37029171 _ (by decide) rfl rfl
theorem dec_720 : (RiscvArtifact.image.code[720]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 720 10749235 _ (by decide) rfl rfl
theorem dec_721 : (RiscvArtifact.image.code[721]?).bind decodeInstruction = some (.base (.JAL .x1 (2096596#21))) := decode_at 721 3714052335 _ (by decide) rfl rfl
theorem dec_722 : (RiscvArtifact.image.code[722]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0#12))) := decode_at 722 787731 _ (by decide) rfl rfl
theorem dec_723 : (RiscvArtifact.image.code[723]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (311#12))) := decode_at 723 326108563 _ (by decide) rfl rfl
theorem dec_724 : (RiscvArtifact.image.code[724]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 724 37062067 _ (by decide) rfl rfl
theorem dec_725 : (RiscvArtifact.image.code[725]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 725 11797939 _ (by decide) rfl rfl
theorem dec_726 : (RiscvArtifact.image.code[726]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (309#12))) := decode_at 726 324011539 _ (by decide) rfl rfl
theorem dec_727 : (RiscvArtifact.image.code[727]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 727 37094963 _ (by decide) rfl rfl
theorem dec_728 : (RiscvArtifact.image.code[728]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 728 12846643 _ (by decide) rfl rfl
theorem dec_729 : (RiscvArtifact.image.code[729]?).bind decodeInstruction = some (.base (.ADDI .x13 .x27 (0#12))) := decode_at 729 886419 _ (by decide) rfl rfl
theorem dec_730 : (RiscvArtifact.image.code[730]?).bind decodeInstruction = some (.base (.JAL .x1 (2096816#21))) := decode_at 730 3944739055 _ (by decide) rfl rfl
theorem dec_731 : (RiscvArtifact.image.code[731]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0#12))) := decode_at 731 787731 _ (by decide) rfl rfl
theorem dec_732 : (RiscvArtifact.image.code[732]?).bind decodeInstruction = some (.base (.ADDI .x11 .x24 (0#12))) := decode_at 732 787859 _ (by decide) rfl rfl
theorem dec_733 : (RiscvArtifact.image.code[733]?).bind decodeInstruction = some (.base (.JAL .x1 (2096548#21))) := decode_at 733 3663720687 _ (by decide) rfl rfl
theorem dec_734 : (RiscvArtifact.image.code[734]?).bind decodeInstruction = some (.base (.JALR .x0 .x25 (0#12))) := decode_at 734 819303 _ (by decide) rfl rfl
theorem dec_735 : (RiscvArtifact.image.code[735]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0#12))) := decode_at 735 362003 _ (by decide) rfl rfl
theorem dec_736 : (RiscvArtifact.image.code[736]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0#12))) := decode_at 736 787731 _ (by decide) rfl rfl
theorem dec_737 : (RiscvArtifact.image.code[737]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (311#12))) := decode_at 737 326108563 _ (by decide) rfl rfl
theorem dec_738 : (RiscvArtifact.image.code[738]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 738 37062067 _ (by decide) rfl rfl
theorem dec_739 : (RiscvArtifact.image.code[739]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 739 11797939 _ (by decide) rfl rfl
theorem dec_740 : (RiscvArtifact.image.code[740]?).bind decodeInstruction = some (.base (.ADDI .x13 .x27 (0#12))) := decode_at 740 886419 _ (by decide) rfl rfl
theorem dec_741 : (RiscvArtifact.image.code[741]?).bind decodeInstruction = some (.base (.JAL .x1 (2096772#21))) := decode_at 741 3898601711 _ (by decide) rfl rfl
theorem dec_742 : (RiscvArtifact.image.code[742]?).bind decodeInstruction = some (.base (.JALR .x0 .x25 (0#12))) := decode_at 742 819303 _ (by decide) rfl rfl
theorem dec_743 : (RiscvArtifact.image.code[743]?).bind decodeInstruction = some (.base (.ADDI .x24 .x10 (0#12))) := decode_at 743 330771 _ (by decide) rfl rfl
theorem dec_744 : (RiscvArtifact.image.code[744]?).bind decodeInstruction = some (.base (.ADDI .x27 .x12 (0#12))) := decode_at 744 396691 _ (by decide) rfl rfl
theorem dec_745 : (RiscvArtifact.image.code[745]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (309#12))) := decode_at 745 324011283 _ (by decide) rfl rfl
theorem dec_746 : (RiscvArtifact.image.code[746]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 746 37029171 _ (by decide) rfl rfl
theorem dec_747 : (RiscvArtifact.image.code[747]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 747 10749235 _ (by decide) rfl rfl
theorem dec_748 : (RiscvArtifact.image.code[748]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0#12))) := decode_at 748 362003 _ (by decide) rfl rfl
theorem dec_749 : (RiscvArtifact.image.code[749]?).bind decodeInstruction = some (.base (.JAL .x1 (2096356#21))) := decode_at 749 3462394095 _ (by decide) rfl rfl
theorem dec_750 : (RiscvArtifact.image.code[750]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (309#12))) := decode_at 750 324011283 _ (by decide) rfl rfl
theorem dec_751 : (RiscvArtifact.image.code[751]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 751 37029171 _ (by decide) rfl rfl
theorem dec_752 : (RiscvArtifact.image.code[752]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 752 10749235 _ (by decide) rfl rfl
theorem dec_753 : (RiscvArtifact.image.code[753]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (309#12))) := decode_at 753 324011411 _ (by decide) rfl rfl
theorem dec_754 : (RiscvArtifact.image.code[754]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 754 37062067 _ (by decide) rfl rfl
theorem dec_755 : (RiscvArtifact.image.code[755]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 755 11797939 _ (by decide) rfl rfl
theorem dec_756 : (RiscvArtifact.image.code[756]?).bind decodeInstruction = some (.base (.ADDI .x12 .x27 (0#12))) := decode_at 756 886291 _ (by decide) rfl rfl
theorem dec_757 : (RiscvArtifact.image.code[757]?).bind decodeInstruction = some (.base (.JAL .x1 (2096324#21))) := decode_at 757 3428839663 _ (by decide) rfl rfl
theorem dec_758 : (RiscvArtifact.image.code[758]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (310#12))) := decode_at 758 325059859 _ (by decide) rfl rfl
theorem dec_759 : (RiscvArtifact.image.code[759]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 759 37029171 _ (by decide) rfl rfl
theorem dec_760 : (RiscvArtifact.image.code[760]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 760 10749235 _ (by decide) rfl rfl
theorem dec_761 : (RiscvArtifact.image.code[761]?).bind decodeInstruction = some (.base (.ADDI .x11 .x27 (0#12))) := decode_at 761 886163 _ (by decide) rfl rfl
theorem dec_762 : (RiscvArtifact.image.code[762]?).bind decodeInstruction = some (.base (.ADDI .x12 .x27 (0#12))) := decode_at 762 886291 _ (by decide) rfl rfl
theorem dec_763 : (RiscvArtifact.image.code[763]?).bind decodeInstruction = some (.base (.JAL .x1 (2096300#21))) := decode_at 763 3403673839 _ (by decide) rfl rfl
theorem dec_764 : (RiscvArtifact.image.code[764]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (309#12))) := decode_at 764 324010771 _ (by decide) rfl rfl
theorem dec_765 : (RiscvArtifact.image.code[765]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x3)) := decode_at 765 36897587 _ (by decide) rfl rfl
theorem dec_766 : (RiscvArtifact.image.code[766]?).bind decodeInstruction = some (.base (.ADD .x6 .x8 .x6)) := decode_at 766 6554419 _ (by decide) rfl rfl
theorem dec_767 : (RiscvArtifact.image.code[767]?).bind decodeInstruction = some (.base (.LD .x5 .x6 (152#12))) := decode_at 767 159593091 _ (by decide) rfl rfl
theorem dec_768 : (RiscvArtifact.image.code[768]?).bind decodeInstruction = some (.base (.BGE .x5 .x0 (180#13))) := decode_at 768 167959139 _ (by decide) rfl rfl
theorem dec_769 : (RiscvArtifact.image.code[769]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (309#12))) := decode_at 769 324011283 _ (by decide) rfl rfl
theorem dec_770 : (RiscvArtifact.image.code[770]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 770 37029171 _ (by decide) rfl rfl
theorem dec_771 : (RiscvArtifact.image.code[771]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 771 10749235 _ (by decide) rfl rfl
theorem dec_772 : (RiscvArtifact.image.code[772]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (309#12))) := decode_at 772 324011411 _ (by decide) rfl rfl
theorem dec_773 : (RiscvArtifact.image.code[773]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 773 37062067 _ (by decide) rfl rfl
theorem dec_774 : (RiscvArtifact.image.code[774]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 774 11797939 _ (by decide) rfl rfl
theorem dec_775 : (RiscvArtifact.image.code[775]?).bind decodeInstruction = some (.base (.JAL .x1 (2096380#21))) := decode_at 775 3487559919 _ (by decide) rfl rfl
theorem dec_776 : (RiscvArtifact.image.code[776]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0#12))) := decode_at 776 787731 _ (by decide) rfl rfl
theorem dec_777 : (RiscvArtifact.image.code[777]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (311#12))) := decode_at 777 326108563 _ (by decide) rfl rfl
theorem dec_778 : (RiscvArtifact.image.code[778]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 778 37062067 _ (by decide) rfl rfl
theorem dec_779 : (RiscvArtifact.image.code[779]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 779 11797939 _ (by decide) rfl rfl
theorem dec_780 : (RiscvArtifact.image.code[780]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (309#12))) := decode_at 780 324011539 _ (by decide) rfl rfl
theorem dec_781 : (RiscvArtifact.image.code[781]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 781 37094963 _ (by decide) rfl rfl
theorem dec_782 : (RiscvArtifact.image.code[782]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 782 12846643 _ (by decide) rfl rfl
theorem dec_783 : (RiscvArtifact.image.code[783]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (310#12))) := decode_at 783 325060243 _ (by decide) rfl rfl
theorem dec_784 : (RiscvArtifact.image.code[784]?).bind decodeInstruction = some (.base (.MUL .x13 .x13 .x3)) := decode_at 784 37127859 _ (by decide) rfl rfl
theorem dec_785 : (RiscvArtifact.image.code[785]?).bind decodeInstruction = some (.base (.ADD .x13 .x8 .x13)) := decode_at 785 13895347 _ (by decide) rfl rfl
theorem dec_786 : (RiscvArtifact.image.code[786]?).bind decodeInstruction = some (.base (.JAL .x1 (2096592#21))) := decode_at 786 3709858031 _ (by decide) rfl rfl
theorem dec_787 : (RiscvArtifact.image.code[787]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (311#12))) := decode_at 787 326108563 _ (by decide) rfl rfl
theorem dec_788 : (RiscvArtifact.image.code[788]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 788 37062067 _ (by decide) rfl rfl
theorem dec_789 : (RiscvArtifact.image.code[789]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 789 11797939 _ (by decide) rfl rfl
theorem dec_790 : (RiscvArtifact.image.code[790]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0#12))) := decode_at 790 659 _ (by decide) rfl rfl
theorem dec_791 : (RiscvArtifact.image.code[791]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (0#12))) := decode_at 791 915 _ (by decide) rfl rfl
theorem dec_792 : (RiscvArtifact.image.code[792]?).bind decodeInstruction = some (.base (.ADD .x28 .x11 .x5)) := decode_at 792 5606963 _ (by decide) rfl rfl
theorem dec_793 : (RiscvArtifact.image.code[793]?).bind decodeInstruction = some (.base (.LD .x29 .x28 (0#12))) := decode_at 793 933507 _ (by decide) rfl rfl
theorem dec_794 : (RiscvArtifact.image.code[794]?).bind decodeInstruction = some (.base (.OR .x7 .x7 .x29)) := decode_at 794 30663603 _ (by decide) rfl rfl
theorem dec_795 : (RiscvArtifact.image.code[795]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8#12))) := decode_at 795 8553107 _ (by decide) rfl rfl
theorem dec_796 : (RiscvArtifact.image.code[796]?).bind decodeInstruction = some (.base (.BNE .x5 .x3 (8176#13))) := decode_at 796 4264728803 _ (by decide) rfl rfl
theorem dec_797 : (RiscvArtifact.image.code[797]?).bind decodeInstruction = some (.base (.BEQ .x7 .x0 (48#13))) := decode_at 797 33785955 _ (by decide) rfl rfl
theorem dec_798 : (RiscvArtifact.image.code[798]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (312#12))) := decode_at 798 327157011 _ (by decide) rfl rfl
theorem dec_799 : (RiscvArtifact.image.code[799]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x3)) := decode_at 799 37029171 _ (by decide) rfl rfl
theorem dec_800 : (RiscvArtifact.image.code[800]?).bind decodeInstruction = some (.base (.ADD .x10 .x8 .x10)) := decode_at 800 10749235 _ (by decide) rfl rfl
theorem dec_801 : (RiscvArtifact.image.code[801]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1#12))) := decode_at 801 1050003 _ (by decide) rfl rfl
theorem dec_802 : (RiscvArtifact.image.code[802]?).bind decodeInstruction = some (.base (.JAL .x1 (2096080#21))) := decode_at 802 3172987119 _ (by decide) rfl rfl
theorem dec_803 : (RiscvArtifact.image.code[803]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0#12))) := decode_at 803 787731 _ (by decide) rfl rfl
theorem dec_804 : (RiscvArtifact.image.code[804]?).bind decodeInstruction = some (.base (.ADDI .x11 .x24 (0#12))) := decode_at 804 787859 _ (by decide) rfl rfl
theorem dec_805 : (RiscvArtifact.image.code[805]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (312#12))) := decode_at 805 327157267 _ (by decide) rfl rfl
theorem dec_806 : (RiscvArtifact.image.code[806]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 806 37094963 _ (by decide) rfl rfl
theorem dec_807 : (RiscvArtifact.image.code[807]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 807 12846643 _ (by decide) rfl rfl
theorem dec_808 : (RiscvArtifact.image.code[808]?).bind decodeInstruction = some (.base (.JAL .x1 (2096120#21))) := decode_at 808 3214930159 _ (by decide) rfl rfl
theorem dec_809 : (RiscvArtifact.image.code[809]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0#12))) := decode_at 809 787731 _ (by decide) rfl rfl
theorem dec_810 : (RiscvArtifact.image.code[810]?).bind decodeInstruction = some (.base (.ADDI .x11 .x24 (0#12))) := decode_at 810 787859 _ (by decide) rfl rfl
theorem dec_811 : (RiscvArtifact.image.code[811]?).bind decodeInstruction = some (.base (.JAL .x1 (2096236#21))) := decode_at 811 3336564975 _ (by decide) rfl rfl
theorem dec_812 : (RiscvArtifact.image.code[812]?).bind decodeInstruction = some (.base (.JALR .x0 .x25 (0#12))) := decode_at 812 819303 _ (by decide) rfl rfl
theorem dec_813 : (RiscvArtifact.image.code[813]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0#12))) := decode_at 813 787731 _ (by decide) rfl rfl
theorem dec_814 : (RiscvArtifact.image.code[814]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (311#12))) := decode_at 814 326108563 _ (by decide) rfl rfl
theorem dec_815 : (RiscvArtifact.image.code[815]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x3)) := decode_at 815 37062067 _ (by decide) rfl rfl
theorem dec_816 : (RiscvArtifact.image.code[816]?).bind decodeInstruction = some (.base (.ADD .x11 .x8 .x11)) := decode_at 816 11797939 _ (by decide) rfl rfl
theorem dec_817 : (RiscvArtifact.image.code[817]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (309#12))) := decode_at 817 324011539 _ (by decide) rfl rfl
theorem dec_818 : (RiscvArtifact.image.code[818]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x3)) := decode_at 818 37094963 _ (by decide) rfl rfl
theorem dec_819 : (RiscvArtifact.image.code[819]?).bind decodeInstruction = some (.base (.ADD .x12 .x8 .x12)) := decode_at 819 12846643 _ (by decide) rfl rfl
theorem dec_820 : (RiscvArtifact.image.code[820]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (310#12))) := decode_at 820 325060243 _ (by decide) rfl rfl
theorem dec_821 : (RiscvArtifact.image.code[821]?).bind decodeInstruction = some (.base (.MUL .x13 .x13 .x3)) := decode_at 821 37127859 _ (by decide) rfl rfl
theorem dec_822 : (RiscvArtifact.image.code[822]?).bind decodeInstruction = some (.base (.ADD .x13 .x8 .x13)) := decode_at 822 13895347 _ (by decide) rfl rfl
theorem dec_823 : (RiscvArtifact.image.code[823]?).bind decodeInstruction = some (.base (.JAL .x1 (2096444#21))) := decode_at 823 3554668783 _ (by decide) rfl rfl
theorem dec_824 : (RiscvArtifact.image.code[824]?).bind decodeInstruction = some (.base (.JALR .x0 .x25 (0#12))) := decode_at 824 819303 _ (by decide) rfl rfl

end HermiteSVP.LLL12
