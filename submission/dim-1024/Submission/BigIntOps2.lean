import Submission.BigIntMul

section Submission_Fetch2

/-! Decoded RV64IM instruction lemmas [1000..1499]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_1000 : (image.code[1000]?).bind decodeInstruction = some (.base (.ADD .x11 .x7 .x28)) := by rw [root_getElem?_eq 1000 (by unfold codeLen; omega)]; rfl
theorem dec_1001 : (image.code[1001]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1001 (by unfold codeLen; omega)]; rfl
theorem dec_1002 : (image.code[1002]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (33 : BitVec 12))) := by rw [root_getElem?_eq 1002 (by unfold codeLen; omega)]; rfl
theorem dec_1003 : (image.code[1003]?).bind decodeInstruction = some (.base (.JAL .x1 (2096232 : BitVec 21))) := by rw [root_getElem?_eq 1003 (by unfold codeLen; omega)]; rfl
theorem dec_1004 : (image.code[1004]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1004 (by unfold codeLen; omega)]; rfl
theorem dec_1005 : (image.code[1005]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1005 (by unfold codeLen; omega)]; rfl
theorem dec_1006 : (image.code[1006]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1006 (by unfold codeLen; omega)]; rfl
theorem dec_1007 : (image.code[1007]?).bind decodeInstruction = some (.base (.JAL .x0 (2097084 : BitVec 21))) := by rw [root_getElem?_eq 1007 (by unfold codeLen; omega)]; rfl
theorem dec_1008 : (image.code[1008]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1008 (by unfold codeLen; omega)]; rfl
theorem dec_1009 : (image.code[1009]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1009 (by unfold codeLen; omega)]; rfl
theorem dec_1010 : (image.code[1010]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 1010 (by unfold codeLen; omega)]; rfl
theorem dec_1011 : (image.code[1011]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1011 (by unfold codeLen; omega)]; rfl
theorem dec_1012 : (image.code[1012]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (520 : BitVec 13))) := by rw [root_getElem?_eq 1012 (by unfold codeLen; omega)]; rfl
theorem dec_1013 : (image.code[1013]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x18)) := by rw [root_getElem?_eq 1013 (by unfold codeLen; omega)]; rfl
theorem dec_1014 : (image.code[1014]?).bind decodeInstruction = some (.base (.ADD .x6 .x25 .x6)) := by rw [root_getElem?_eq 1014 (by unfold codeLen; omega)]; rfl
theorem dec_1015 : (image.code[1015]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1015 (by unfold codeLen; omega)]; rfl
theorem dec_1016 : (image.code[1016]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1016 (by unfold codeLen; omega)]; rfl
theorem dec_1017 : (image.code[1017]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1017 (by unfold codeLen; omega)]; rfl
theorem dec_1018 : (image.code[1018]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (496 : BitVec 12))) := by rw [root_getElem?_eq 1018 (by unfold codeLen; omega)]; rfl
theorem dec_1019 : (image.code[1019]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x7)) := by rw [root_getElem?_eq 1019 (by unfold codeLen; omega)]; rfl
theorem dec_1020 : (image.code[1020]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (29 : BitVec 12))) := by rw [root_getElem?_eq 1020 (by unfold codeLen; omega)]; rfl
theorem dec_1021 : (image.code[1021]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1021 (by unfold codeLen; omega)]; rfl
theorem dec_1022 : (image.code[1022]?).bind decodeInstruction = some (.base (.JAL .x1 (2096156 : BitVec 21))) := by rw [root_getElem?_eq 1022 (by unfold codeLen; omega)]; rfl
theorem dec_1023 : (image.code[1023]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1023 (by unfold codeLen; omega)]; rfl
theorem dec_1024 : (image.code[1024]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x18)) := by rw [root_getElem?_eq 1024 (by unfold codeLen; omega)]; rfl
theorem dec_1025 : (image.code[1025]?).bind decodeInstruction = some (.base (.ADD .x6 .x25 .x6)) := by rw [root_getElem?_eq 1025 (by unfold codeLen; omega)]; rfl
theorem dec_1026 : (image.code[1026]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (488 : BitVec 12))) := by rw [root_getElem?_eq 1026 (by unfold codeLen; omega)]; rfl
theorem dec_1027 : (image.code[1027]?).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x7)) := by rw [root_getElem?_eq 1027 (by unfold codeLen; omega)]; rfl
theorem dec_1028 : (image.code[1028]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 1028 (by unfold codeLen; omega)]; rfl
theorem dec_1029 : (image.code[1029]?).bind decodeInstruction = some (.base (.BGE .x7 .x0 (40 : BitVec 13))) := by rw [root_getElem?_eq 1029 (by unfold codeLen; omega)]; rfl
theorem dec_1030 : (image.code[1030]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1030 (by unfold codeLen; omega)]; rfl
theorem dec_1031 : (image.code[1031]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1031 (by unfold codeLen; omega)]; rfl
theorem dec_1032 : (image.code[1032]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1032 (by unfold codeLen; omega)]; rfl
theorem dec_1033 : (image.code[1033]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1033 (by unfold codeLen; omega)]; rfl
theorem dec_1034 : (image.code[1034]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1034 (by unfold codeLen; omega)]; rfl
theorem dec_1035 : (image.code[1035]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1035 (by unfold codeLen; omega)]; rfl
theorem dec_1036 : (image.code[1036]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1036 (by unfold codeLen; omega)]; rfl
theorem dec_1037 : (image.code[1037]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1037 (by unfold codeLen; omega)]; rfl
theorem dec_1038 : (image.code[1038]?).bind decodeInstruction = some (.base (.JAL .x1 (2093532 : BitVec 21))) := by rw [root_getElem?_eq 1038 (by unfold codeLen; omega)]; rfl
theorem dec_1039 : (image.code[1039]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1039 (by unfold codeLen; omega)]; rfl
theorem dec_1040 : (image.code[1040]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1040 (by unfold codeLen; omega)]; rfl
theorem dec_1041 : (image.code[1041]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1041 (by unfold codeLen; omega)]; rfl
theorem dec_1042 : (image.code[1042]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1042 (by unfold codeLen; omega)]; rfl
theorem dec_1043 : (image.code[1043]?).bind decodeInstruction = some (.base (.JAL .x1 (2093656 : BitVec 21))) := by rw [root_getElem?_eq 1043 (by unfold codeLen; omega)]; rfl
theorem dec_1044 : (image.code[1044]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (376 : BitVec 13))) := by rw [root_getElem?_eq 1044 (by unfold codeLen; omega)]; rfl
theorem dec_1045 : (image.code[1045]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 1045 (by unfold codeLen; omega)]; rfl
theorem dec_1046 : (image.code[1046]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1046 (by unfold codeLen; omega)]; rfl
theorem dec_1047 : (image.code[1047]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1047 (by unfold codeLen; omega)]; rfl
theorem dec_1048 : (image.code[1048]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1048 (by unfold codeLen; omega)]; rfl
theorem dec_1049 : (image.code[1049]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1049 (by unfold codeLen; omega)]; rfl
theorem dec_1050 : (image.code[1050]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1050 (by unfold codeLen; omega)]; rfl
theorem dec_1051 : (image.code[1051]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (33 : BitVec 12))) := by rw [root_getElem?_eq 1051 (by unfold codeLen; omega)]; rfl
theorem dec_1052 : (image.code[1052]?).bind decodeInstruction = some (.base (.JAL .x1 (2093340 : BitVec 21))) := by rw [root_getElem?_eq 1052 (by unfold codeLen; omega)]; rfl
theorem dec_1053 : (image.code[1053]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1053 (by unfold codeLen; omega)]; rfl
theorem dec_1054 : (image.code[1054]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1054 (by unfold codeLen; omega)]; rfl
theorem dec_1055 : (image.code[1055]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1055 (by unfold codeLen; omega)]; rfl
theorem dec_1056 : (image.code[1056]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (160 : BitVec 13))) := by rw [root_getElem?_eq 1056 (by unfold codeLen; omega)]; rfl
theorem dec_1057 : (image.code[1057]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1057 (by unfold codeLen; omega)]; rfl
theorem dec_1058 : (image.code[1058]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x27)) := by rw [root_getElem?_eq 1058 (by unfold codeLen; omega)]; rfl
theorem dec_1059 : (image.code[1059]?).bind decodeInstruction = some (.base (.ADD .x6 .x19 .x6)) := by rw [root_getElem?_eq 1059 (by unfold codeLen; omega)]; rfl
theorem dec_1060 : (image.code[1060]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 1060 (by unfold codeLen; omega)]; rfl
theorem dec_1061 : (image.code[1061]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x7)) := by rw [root_getElem?_eq 1061 (by unfold codeLen; omega)]; rfl
theorem dec_1062 : (image.code[1062]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x7)) := by rw [root_getElem?_eq 1062 (by unfold codeLen; omega)]; rfl
theorem dec_1063 : (image.code[1063]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1063 (by unfold codeLen; omega)]; rfl
theorem dec_1064 : (image.code[1064]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1064 (by unfold codeLen; omega)]; rfl
theorem dec_1065 : (image.code[1065]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1065 (by unfold codeLen; omega)]; rfl
theorem dec_1066 : (image.code[1066]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1066 (by unfold codeLen; omega)]; rfl
theorem dec_1067 : (image.code[1067]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (33 : BitVec 12))) := by rw [root_getElem?_eq 1067 (by unfold codeLen; omega)]; rfl
theorem dec_1068 : (image.code[1068]?).bind decodeInstruction = some (.base (.JAL .x1 (2095972 : BitVec 21))) := by rw [root_getElem?_eq 1068 (by unfold codeLen; omega)]; rfl
theorem dec_1069 : (image.code[1069]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1069 (by unfold codeLen; omega)]; rfl
theorem dec_1070 : (image.code[1070]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1070 (by unfold codeLen; omega)]; rfl
theorem dec_1071 : (image.code[1071]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1071 (by unfold codeLen; omega)]; rfl
theorem dec_1072 : (image.code[1072]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 1072 (by unfold codeLen; omega)]; rfl
theorem dec_1073 : (image.code[1073]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1073 (by unfold codeLen; omega)]; rfl
theorem dec_1074 : (image.code[1074]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1074 (by unfold codeLen; omega)]; rfl
theorem dec_1075 : (image.code[1075]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1075 (by unfold codeLen; omega)]; rfl
theorem dec_1076 : (image.code[1076]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1076 (by unfold codeLen; omega)]; rfl
theorem dec_1077 : (image.code[1077]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1077 (by unfold codeLen; omega)]; rfl
theorem dec_1078 : (image.code[1078]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (33 : BitVec 12))) := by rw [root_getElem?_eq 1078 (by unfold codeLen; omega)]; rfl
theorem dec_1079 : (image.code[1079]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (264 : BitVec 12))) := by rw [root_getElem?_eq 1079 (by unfold codeLen; omega)]; rfl
theorem dec_1080 : (image.code[1080]?).bind decodeInstruction = some (.base (.JAL .x1 (2093908 : BitVec 21))) := by rw [root_getElem?_eq 1080 (by unfold codeLen; omega)]; rfl
theorem dec_1081 : (image.code[1081]?).bind decodeInstruction = some (.base (.SLLI .x18 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 1081 (by unfold codeLen; omega)]; rfl
theorem dec_1082 : (image.code[1082]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1082 (by unfold codeLen; omega)]; rfl
theorem dec_1083 : (image.code[1083]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (264 : BitVec 12))) := by rw [root_getElem?_eq 1083 (by unfold codeLen; omega)]; rfl
theorem dec_1084 : (image.code[1084]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 1084 (by unfold codeLen; omega)]; rfl
theorem dec_1085 : (image.code[1085]?).bind decodeInstruction = some (.base (.ADD .x10 .x20 .x6)) := by rw [root_getElem?_eq 1085 (by unfold codeLen; omega)]; rfl
theorem dec_1086 : (image.code[1086]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1086 (by unfold codeLen; omega)]; rfl
theorem dec_1087 : (image.code[1087]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1087 (by unfold codeLen; omega)]; rfl
theorem dec_1088 : (image.code[1088]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1088 (by unfold codeLen; omega)]; rfl
theorem dec_1089 : (image.code[1089]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1089 (by unfold codeLen; omega)]; rfl
theorem dec_1090 : (image.code[1090]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (33 : BitVec 12))) := by rw [root_getElem?_eq 1090 (by unfold codeLen; omega)]; rfl
theorem dec_1091 : (image.code[1091]?).bind decodeInstruction = some (.base (.JAL .x1 (2093392 : BitVec 21))) := by rw [root_getElem?_eq 1091 (by unfold codeLen; omega)]; rfl
theorem dec_1092 : (image.code[1092]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1092 (by unfold codeLen; omega)]; rfl
theorem dec_1093 : (image.code[1093]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1093 (by unfold codeLen; omega)]; rfl
theorem dec_1094 : (image.code[1094]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1094 (by unfold codeLen; omega)]; rfl
theorem dec_1095 : (image.code[1095]?).bind decodeInstruction = some (.base (.JAL .x0 (2096992 : BitVec 21))) := by rw [root_getElem?_eq 1095 (by unfold codeLen; omega)]; rfl
theorem dec_1096 : (image.code[1096]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1096 (by unfold codeLen; omega)]; rfl
theorem dec_1097 : (image.code[1097]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1097 (by unfold codeLen; omega)]; rfl
theorem dec_1098 : (image.code[1098]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1098 (by unfold codeLen; omega)]; rfl
theorem dec_1099 : (image.code[1099]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1099 (by unfold codeLen; omega)]; rfl
theorem dec_1100 : (image.code[1100]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (152 : BitVec 13))) := by rw [root_getElem?_eq 1100 (by unfold codeLen; omega)]; rfl
theorem dec_1101 : (image.code[1101]?).bind decodeInstruction = some (.base (.ADDI .x7 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1101 (by unfold codeLen; omega)]; rfl
theorem dec_1102 : (image.code[1102]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x7)) := by rw [root_getElem?_eq 1102 (by unfold codeLen; omega)]; rfl
theorem dec_1103 : (image.code[1103]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (1 : BitVec 6))) := by rw [root_getElem?_eq 1103 (by unfold codeLen; omega)]; rfl
theorem dec_1104 : (image.code[1104]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x5)) := by rw [root_getElem?_eq 1104 (by unfold codeLen; omega)]; rfl
theorem dec_1105 : (image.code[1105]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 1105 (by unfold codeLen; omega)]; rfl
theorem dec_1106 : (image.code[1106]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x11)) := by rw [root_getElem?_eq 1106 (by unfold codeLen; omega)]; rfl
theorem dec_1107 : (image.code[1107]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x7)) := by rw [root_getElem?_eq 1107 (by unfold codeLen; omega)]; rfl
theorem dec_1108 : (image.code[1108]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1108 (by unfold codeLen; omega)]; rfl
theorem dec_1109 : (image.code[1109]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1109 (by unfold codeLen; omega)]; rfl
theorem dec_1110 : (image.code[1110]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1110 (by unfold codeLen; omega)]; rfl
theorem dec_1111 : (image.code[1111]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (63 : BitVec 12))) := by rw [root_getElem?_eq 1111 (by unfold codeLen; omega)]; rfl
theorem dec_1112 : (image.code[1112]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1112 (by unfold codeLen; omega)]; rfl
theorem dec_1113 : (image.code[1113]?).bind decodeInstruction = some (.base (.JAL .x1 (2095792 : BitVec 21))) := by rw [root_getElem?_eq 1113 (by unfold codeLen; omega)]; rfl
theorem dec_1114 : (image.code[1114]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1114 (by unfold codeLen; omega)]; rfl
theorem dec_1115 : (image.code[1115]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1115 (by unfold codeLen; omega)]; rfl
theorem dec_1116 : (image.code[1116]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1116 (by unfold codeLen; omega)]; rfl
theorem dec_1117 : (image.code[1117]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1117 (by unfold codeLen; omega)]; rfl
theorem dec_1118 : (image.code[1118]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1118 (by unfold codeLen; omega)]; rfl
theorem dec_1119 : (image.code[1119]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1119 (by unfold codeLen; omega)]; rfl
theorem dec_1120 : (image.code[1120]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1120 (by unfold codeLen; omega)]; rfl
theorem dec_1121 : (image.code[1121]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1121 (by unfold codeLen; omega)]; rfl
theorem dec_1122 : (image.code[1122]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1122 (by unfold codeLen; omega)]; rfl
theorem dec_1123 : (image.code[1123]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (63 : BitVec 12))) := by rw [root_getElem?_eq 1123 (by unfold codeLen; omega)]; rfl
theorem dec_1124 : (image.code[1124]?).bind decodeInstruction = some (.base (.JAL .x1 (2093732 : BitVec 21))) := by rw [root_getElem?_eq 1124 (by unfold codeLen; omega)]; rfl
theorem dec_1125 : (image.code[1125]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1125 (by unfold codeLen; omega)]; rfl
theorem dec_1126 : (image.code[1126]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1126 (by unfold codeLen; omega)]; rfl
theorem dec_1127 : (image.code[1127]?).bind decodeInstruction = some (.base (.ADD .x10 .x25 .x5)) := by rw [root_getElem?_eq 1127 (by unfold codeLen; omega)]; rfl
theorem dec_1128 : (image.code[1128]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1128 (by unfold codeLen; omega)]; rfl
theorem dec_1129 : (image.code[1129]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1129 (by unfold codeLen; omega)]; rfl
theorem dec_1130 : (image.code[1130]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1130 (by unfold codeLen; omega)]; rfl
theorem dec_1131 : (image.code[1131]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1131 (by unfold codeLen; omega)]; rfl
theorem dec_1132 : (image.code[1132]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1132 (by unfold codeLen; omega)]; rfl
theorem dec_1133 : (image.code[1133]?).bind decodeInstruction = some (.base (.JAL .x1 (2093224 : BitVec 21))) := by rw [root_getElem?_eq 1133 (by unfold codeLen; omega)]; rfl
theorem dec_1134 : (image.code[1134]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1134 (by unfold codeLen; omega)]; rfl
theorem dec_1135 : (image.code[1135]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1135 (by unfold codeLen; omega)]; rfl
theorem dec_1136 : (image.code[1136]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1136 (by unfold codeLen; omega)]; rfl
theorem dec_1137 : (image.code[1137]?).bind decodeInstruction = some (.base (.JAL .x0 (2096996 : BitVec 21))) := by rw [root_getElem?_eq 1137 (by unfold codeLen; omega)]; rfl
theorem dec_1138 : (image.code[1138]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1138 (by unfold codeLen; omega)]; rfl
theorem dec_1139 : (image.code[1139]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1139 (by unfold codeLen; omega)]; rfl
theorem dec_1140 : (image.code[1140]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 1140 (by unfold codeLen; omega)]; rfl
theorem dec_1141 : (image.code[1141]?).bind decodeInstruction = some (.base (.JAL .x0 (2096632 : BitVec 21))) := by rw [root_getElem?_eq 1141 (by unfold codeLen; omega)]; rfl
theorem dec_1142 : (image.code[1142]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1142 (by unfold codeLen; omega)]; rfl
theorem dec_1143 : (image.code[1143]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1143 (by unfold codeLen; omega)]; rfl
theorem dec_1144 : (image.code[1144]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1144 (by unfold codeLen; omega)]; rfl
theorem dec_1145 : (image.code[1145]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (68 : BitVec 13))) := by rw [root_getElem?_eq 1145 (by unfold codeLen; omega)]; rfl
theorem dec_1146 : (image.code[1146]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1146 (by unfold codeLen; omega)]; rfl
theorem dec_1147 : (image.code[1147]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x27)) := by rw [root_getElem?_eq 1147 (by unfold codeLen; omega)]; rfl
theorem dec_1148 : (image.code[1148]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x7)) := by rw [root_getElem?_eq 1148 (by unfold codeLen; omega)]; rfl
theorem dec_1149 : (image.code[1149]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 1149 (by unfold codeLen; omega)]; rfl
theorem dec_1150 : (image.code[1150]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x28)) := by rw [root_getElem?_eq 1150 (by unfold codeLen; omega)]; rfl
theorem dec_1151 : (image.code[1151]?).bind decodeInstruction = some (.base (.ADD .x10 .x7 .x28)) := by rw [root_getElem?_eq 1151 (by unfold codeLen; omega)]; rfl
theorem dec_1152 : (image.code[1152]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (264 : BitVec 12))) := by rw [root_getElem?_eq 1152 (by unfold codeLen; omega)]; rfl
theorem dec_1153 : (image.code[1153]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 1153 (by unfold codeLen; omega)]; rfl
theorem dec_1154 : (image.code[1154]?).bind decodeInstruction = some (.base (.ADD .x11 .x20 .x6)) := by rw [root_getElem?_eq 1154 (by unfold codeLen; omega)]; rfl
theorem dec_1155 : (image.code[1155]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (33 : BitVec 12))) := by rw [root_getElem?_eq 1155 (by unfold codeLen; omega)]; rfl
theorem dec_1156 : (image.code[1156]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1156 (by unfold codeLen; omega)]; rfl
theorem dec_1157 : (image.code[1157]?).bind decodeInstruction = some (.base (.JAL .x1 (2095616 : BitVec 21))) := by rw [root_getElem?_eq 1157 (by unfold codeLen; omega)]; rfl
theorem dec_1158 : (image.code[1158]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1158 (by unfold codeLen; omega)]; rfl
theorem dec_1159 : (image.code[1159]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1159 (by unfold codeLen; omega)]; rfl
theorem dec_1160 : (image.code[1160]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1160 (by unfold codeLen; omega)]; rfl
theorem dec_1161 : (image.code[1161]?).bind decodeInstruction = some (.base (.JAL .x0 (2097084 : BitVec 21))) := by rw [root_getElem?_eq 1161 (by unfold codeLen; omega)]; rfl
theorem dec_1162 : (image.code[1162]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1162 (by unfold codeLen; omega)]; rfl
theorem dec_1163 : (image.code[1163]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 1163 (by unfold codeLen; omega)]; rfl
theorem dec_1164 : (image.code[1164]?).bind decodeInstruction = some (.base (.JAL .x1 (2095896 : BitVec 21))) := by rw [root_getElem?_eq 1164 (by unfold codeLen; omega)]; rfl
theorem dec_1165 : (image.code[1165]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1165 (by unfold codeLen; omega)]; rfl
theorem dec_1166 : (image.code[1166]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1166 (by unfold codeLen; omega)]; rfl
theorem dec_1167 : (image.code[1167]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1167 (by unfold codeLen; omega)]; rfl
theorem dec_1168 : (image.code[1168]?).bind decodeInstruction = some (.base (.ADD .x11 .x25 .x5)) := by rw [root_getElem?_eq 1168 (by unfold codeLen; omega)]; rfl
theorem dec_1169 : (image.code[1169]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0 : BitVec 12))) := by rw [root_getElem?_eq 1169 (by unfold codeLen; omega)]; rfl
theorem dec_1170 : (image.code[1170]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1170 (by unfold codeLen; omega)]; rfl
theorem dec_1171 : (image.code[1171]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1171 (by unfold codeLen; omega)]; rfl
theorem dec_1172 : (image.code[1172]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1172 (by unfold codeLen; omega)]; rfl
theorem dec_1173 : (image.code[1173]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1173 (by unfold codeLen; omega)]; rfl
theorem dec_1174 : (image.code[1174]?).bind decodeInstruction = some (.base (.JAL .x1 (2093532 : BitVec 21))) := by rw [root_getElem?_eq 1174 (by unfold codeLen; omega)]; rfl
theorem dec_1175 : (image.code[1175]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1175 (by unfold codeLen; omega)]; rfl
theorem dec_1176 : (image.code[1176]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1176 (by unfold codeLen; omega)]; rfl
theorem dec_1177 : (image.code[1177]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1177 (by unfold codeLen; omega)]; rfl
theorem dec_1178 : (image.code[1178]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1178 (by unfold codeLen; omega)]; rfl
theorem dec_1179 : (image.code[1179]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1179 (by unfold codeLen; omega)]; rfl
theorem dec_1180 : (image.code[1180]?).bind decodeInstruction = some (.base (.ADD .x6 .x22 .x6)) := by rw [root_getElem?_eq 1180 (by unfold codeLen; omega)]; rfl
theorem dec_1181 : (image.code[1181]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (496 : BitVec 12))) := by rw [root_getElem?_eq 1181 (by unfold codeLen; omega)]; rfl
theorem dec_1182 : (image.code[1182]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x7)) := by rw [root_getElem?_eq 1182 (by unfold codeLen; omega)]; rfl
theorem dec_1183 : (image.code[1183]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1183 (by unfold codeLen; omega)]; rfl
theorem dec_1184 : (image.code[1184]?).bind decodeInstruction = some (.base (.JAL .x1 (2092812 : BitVec 21))) := by rw [root_getElem?_eq 1184 (by unfold codeLen; omega)]; rfl
theorem dec_1185 : (image.code[1185]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1185 (by unfold codeLen; omega)]; rfl
theorem dec_1186 : (image.code[1186]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1186 (by unfold codeLen; omega)]; rfl
theorem dec_1187 : (image.code[1187]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1187 (by unfold codeLen; omega)]; rfl
theorem dec_1188 : (image.code[1188]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x5)) := by rw [root_getElem?_eq 1188 (by unfold codeLen; omega)]; rfl
theorem dec_1189 : (image.code[1189]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1189 (by unfold codeLen; omega)]; rfl
theorem dec_1190 : (image.code[1190]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1190 (by unfold codeLen; omega)]; rfl
theorem dec_1191 : (image.code[1191]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1191 (by unfold codeLen; omega)]; rfl
theorem dec_1192 : (image.code[1192]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1192 (by unfold codeLen; omega)]; rfl
theorem dec_1193 : (image.code[1193]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1193 (by unfold codeLen; omega)]; rfl
theorem dec_1194 : (image.code[1194]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1194 (by unfold codeLen; omega)]; rfl
theorem dec_1195 : (image.code[1195]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1195 (by unfold codeLen; omega)]; rfl
theorem dec_1196 : (image.code[1196]?).bind decodeInstruction = some (.base (.JAL .x1 (2093444 : BitVec 21))) := by rw [root_getElem?_eq 1196 (by unfold codeLen; omega)]; rfl
theorem dec_1197 : (image.code[1197]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1197 (by unfold codeLen; omega)]; rfl
theorem dec_1198 : (image.code[1198]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1198 (by unfold codeLen; omega)]; rfl
theorem dec_1199 : (image.code[1199]?).bind decodeInstruction = some (.base (.ADD .x11 .x24 .x5)) := by rw [root_getElem?_eq 1199 (by unfold codeLen; omega)]; rfl
theorem dec_1200 : (image.code[1200]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1200 (by unfold codeLen; omega)]; rfl
theorem dec_1201 : (image.code[1201]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1201 (by unfold codeLen; omega)]; rfl
theorem dec_1202 : (image.code[1202]?).bind decodeInstruction = some (.base (.ADD .x6 .x22 .x6)) := by rw [root_getElem?_eq 1202 (by unfold codeLen; omega)]; rfl
theorem dec_1203 : (image.code[1203]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (496 : BitVec 12))) := by rw [root_getElem?_eq 1203 (by unfold codeLen; omega)]; rfl
theorem dec_1204 : (image.code[1204]?).bind decodeInstruction = some (.base (.ADD .x12 .x6 .x7)) := by rw [root_getElem?_eq 1204 (by unfold codeLen; omega)]; rfl
theorem dec_1205 : (image.code[1205]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1205 (by unfold codeLen; omega)]; rfl
theorem dec_1206 : (image.code[1206]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1206 (by unfold codeLen; omega)]; rfl
theorem dec_1207 : (image.code[1207]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1207 (by unfold codeLen; omega)]; rfl
theorem dec_1208 : (image.code[1208]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1208 (by unfold codeLen; omega)]; rfl
theorem dec_1209 : (image.code[1209]?).bind decodeInstruction = some (.base (.JAL .x1 (2092848 : BitVec 21))) := by rw [root_getElem?_eq 1209 (by unfold codeLen; omega)]; rfl
theorem dec_1210 : (image.code[1210]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1210 (by unfold codeLen; omega)]; rfl
theorem dec_1211 : (image.code[1211]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1211 (by unfold codeLen; omega)]; rfl
theorem dec_1212 : (image.code[1212]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1212 (by unfold codeLen; omega)]; rfl
theorem dec_1213 : (image.code[1213]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (2000 : BitVec 12))) := by rw [root_getElem?_eq 1213 (by unfold codeLen; omega)]; rfl
theorem dec_1214 : (image.code[1214]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1214 (by unfold codeLen; omega)]; rfl
theorem dec_1215 : (image.code[1215]?).bind decodeInstruction = some (.base (.JAL .x1 (2092728 : BitVec 21))) := by rw [root_getElem?_eq 1215 (by unfold codeLen; omega)]; rfl
theorem dec_1216 : (image.code[1216]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1216 (by unfold codeLen; omega)]; rfl
theorem dec_1217 : (image.code[1217]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1217 (by unfold codeLen; omega)]; rfl
theorem dec_1218 : (image.code[1218]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1218 (by unfold codeLen; omega)]; rfl
theorem dec_1219 : (image.code[1219]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1219 (by unfold codeLen; omega)]; rfl
theorem dec_1220 : (image.code[1220]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1220 (by unfold codeLen; omega)]; rfl
theorem dec_1221 : (image.code[1221]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1221 (by unfold codeLen; omega)]; rfl
theorem dec_1222 : (image.code[1222]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1222 (by unfold codeLen; omega)]; rfl
theorem dec_1223 : (image.code[1223]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1223 (by unfold codeLen; omega)]; rfl
theorem dec_1224 : (image.code[1224]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1224 (by unfold codeLen; omega)]; rfl
theorem dec_1225 : (image.code[1225]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1225 (by unfold codeLen; omega)]; rfl
theorem dec_1226 : (image.code[1226]?).bind decodeInstruction = some (.base (.JAL .x1 (2093324 : BitVec 21))) := by rw [root_getElem?_eq 1226 (by unfold codeLen; omega)]; rfl
theorem dec_1227 : (image.code[1227]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1227 (by unfold codeLen; omega)]; rfl
theorem dec_1228 : (image.code[1228]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1228 (by unfold codeLen; omega)]; rfl
theorem dec_1229 : (image.code[1229]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1229 (by unfold codeLen; omega)]; rfl
theorem dec_1230 : (image.code[1230]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1955 : BitVec 12))) := by rw [root_getElem?_eq 1230 (by unfold codeLen; omega)]; rfl
theorem dec_1231 : (image.code[1231]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1231 (by unfold codeLen; omega)]; rfl
theorem dec_1232 : (image.code[1232]?).bind decodeInstruction = some (.base (.JAL .x1 (2092660 : BitVec 21))) := by rw [root_getElem?_eq 1232 (by unfold codeLen; omega)]; rfl
theorem dec_1233 : (image.code[1233]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1233 (by unfold codeLen; omega)]; rfl
theorem dec_1234 : (image.code[1234]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1234 (by unfold codeLen; omega)]; rfl
theorem dec_1235 : (image.code[1235]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1235 (by unfold codeLen; omega)]; rfl
theorem dec_1236 : (image.code[1236]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x5)) := by rw [root_getElem?_eq 1236 (by unfold codeLen; omega)]; rfl
theorem dec_1237 : (image.code[1237]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1237 (by unfold codeLen; omega)]; rfl
theorem dec_1238 : (image.code[1238]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1238 (by unfold codeLen; omega)]; rfl
theorem dec_1239 : (image.code[1239]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1239 (by unfold codeLen; omega)]; rfl
theorem dec_1240 : (image.code[1240]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1240 (by unfold codeLen; omega)]; rfl
theorem dec_1241 : (image.code[1241]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1241 (by unfold codeLen; omega)]; rfl
theorem dec_1242 : (image.code[1242]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1242 (by unfold codeLen; omega)]; rfl
theorem dec_1243 : (image.code[1243]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1243 (by unfold codeLen; omega)]; rfl
theorem dec_1244 : (image.code[1244]?).bind decodeInstruction = some (.base (.JAL .x1 (2093252 : BitVec 21))) := by rw [root_getElem?_eq 1244 (by unfold codeLen; omega)]; rfl
theorem dec_1245 : (image.code[1245]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1245 (by unfold codeLen; omega)]; rfl
theorem dec_1246 : (image.code[1246]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1246 (by unfold codeLen; omega)]; rfl
theorem dec_1247 : (image.code[1247]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1247 (by unfold codeLen; omega)]; rfl
theorem dec_1248 : (image.code[1248]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1248 (by unfold codeLen; omega)]; rfl
theorem dec_1249 : (image.code[1249]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1249 (by unfold codeLen; omega)]; rfl
theorem dec_1250 : (image.code[1250]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1250 (by unfold codeLen; omega)]; rfl
theorem dec_1251 : (image.code[1251]?).bind decodeInstruction = some (.base (.SLLI .x12 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 1251 (by unfold codeLen; omega)]; rfl
theorem dec_1252 : (image.code[1252]?).bind decodeInstruction = some (.base (.JAL .x1 (2092868 : BitVec 21))) := by rw [root_getElem?_eq 1252 (by unfold codeLen; omega)]; rfl
theorem dec_1253 : (image.code[1253]?).bind decodeInstruction = some (.base (.BGE .x10 .x0 (140 : BitVec 13))) := by rw [root_getElem?_eq 1253 (by unfold codeLen; omega)]; rfl
theorem dec_1254 : (image.code[1254]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1254 (by unfold codeLen; omega)]; rfl
theorem dec_1255 : (image.code[1255]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x27)) := by rw [root_getElem?_eq 1255 (by unfold codeLen; omega)]; rfl
theorem dec_1256 : (image.code[1256]?).bind decodeInstruction = some (.base (.ADD .x6 .x19 .x6)) := by rw [root_getElem?_eq 1256 (by unfold codeLen; omega)]; rfl
theorem dec_1257 : (image.code[1257]?).bind decodeInstruction = some (.base (.SUB .x7 .x6 .x27)) := by rw [root_getElem?_eq 1257 (by unfold codeLen; omega)]; rfl
theorem dec_1258 : (image.code[1258]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1258 (by unfold codeLen; omega)]; rfl
theorem dec_1259 : (image.code[1259]?).bind decodeInstruction = some (.base (.BGE .x28 .x27 (36 : BitVec 13))) := by rw [root_getElem?_eq 1259 (by unfold codeLen; omega)]; rfl
theorem dec_1260 : (image.code[1260]?).bind decodeInstruction = some (.base (.ADD .x29 .x6 .x28)) := by rw [root_getElem?_eq 1260 (by unfold codeLen; omega)]; rfl
theorem dec_1261 : (image.code[1261]?).bind decodeInstruction = some (.base (.LD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 1261 (by unfold codeLen; omega)]; rfl
theorem dec_1262 : (image.code[1262]?).bind decodeInstruction = some (.base (.ADD .x31 .x7 .x28)) := by rw [root_getElem?_eq 1262 (by unfold codeLen; omega)]; rfl
theorem dec_1263 : (image.code[1263]?).bind decodeInstruction = some (.base (.LD .x10 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 1263 (by unfold codeLen; omega)]; rfl
theorem dec_1264 : (image.code[1264]?).bind decodeInstruction = some (.base (.SD .x29 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1264 (by unfold codeLen; omega)]; rfl
theorem dec_1265 : (image.code[1265]?).bind decodeInstruction = some (.base (.SD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1265 (by unfold codeLen; omega)]; rfl
theorem dec_1266 : (image.code[1266]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (8 : BitVec 12))) := by rw [root_getElem?_eq 1266 (by unfold codeLen; omega)]; rfl
theorem dec_1267 : (image.code[1267]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 1267 (by unfold codeLen; omega)]; rfl
theorem dec_1268 : (image.code[1268]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1268 (by unfold codeLen; omega)]; rfl
theorem dec_1269 : (image.code[1269]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1269 (by unfold codeLen; omega)]; rfl
theorem dec_1270 : (image.code[1270]?).bind decodeInstruction = some (.base (.BEQ .x5 .x6 (16 : BitVec 13))) := by rw [root_getElem?_eq 1270 (by unfold codeLen; omega)]; rfl
theorem dec_1271 : (image.code[1271]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1271 (by unfold codeLen; omega)]; rfl
theorem dec_1272 : (image.code[1272]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1272 (by unfold codeLen; omega)]; rfl
theorem dec_1273 : (image.code[1273]?).bind decodeInstruction = some (.base (.JAL .x0 (2095992 : BitVec 21))) := by rw [root_getElem?_eq 1273 (by unfold codeLen; omega)]; rfl
theorem dec_1274 : (image.code[1274]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1274 (by unfold codeLen; omega)]; rfl
theorem dec_1275 : (image.code[1275]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1275 (by unfold codeLen; omega)]; rfl
theorem dec_1276 : (image.code[1276]?).bind decodeInstruction = some (.base (.JAL .x1 (2095216 : BitVec 21))) := by rw [root_getElem?_eq 1276 (by unfold codeLen; omega)]; rfl
theorem dec_1277 : (image.code[1277]?).bind decodeInstruction = some (.base (.ADDI .x10 .x23 (0 : BitVec 12))) := by rw [root_getElem?_eq 1277 (by unfold codeLen; omega)]; rfl
theorem dec_1278 : (image.code[1278]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (62 : BitVec 12))) := by rw [root_getElem?_eq 1278 (by unfold codeLen; omega)]; rfl
theorem dec_1279 : (image.code[1279]?).bind decodeInstruction = some (.base (.JAL .x1 (2092400 : BitVec 21))) := by rw [root_getElem?_eq 1279 (by unfold codeLen; omega)]; rfl
theorem dec_1280 : (image.code[1280]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (496 : BitVec 12))) := by rw [root_getElem?_eq 1280 (by unfold codeLen; omega)]; rfl
theorem dec_1281 : (image.code[1281]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 1281 (by unfold codeLen; omega)]; rfl
theorem dec_1282 : (image.code[1282]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1282 (by unfold codeLen; omega)]; rfl
theorem dec_1283 : (image.code[1283]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1283 (by unfold codeLen; omega)]; rfl
theorem dec_1284 : (image.code[1284]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1284 (by unfold codeLen; omega)]; rfl
theorem dec_1285 : (image.code[1285]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (29 : BitVec 12))) := by rw [root_getElem?_eq 1285 (by unfold codeLen; omega)]; rfl
theorem dec_1286 : (image.code[1286]?).bind decodeInstruction = some (.base (.JAL .x1 (2092404 : BitVec 21))) := by rw [root_getElem?_eq 1286 (by unfold codeLen; omega)]; rfl
theorem dec_1287 : (image.code[1287]?).bind decodeInstruction = some (.base (.JAL .x0 (2095936 : BitVec 21))) := by rw [root_getElem?_eq 1287 (by unfold codeLen; omega)]; rfl
theorem dec_1288 : (image.code[1288]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1288 (by unfold codeLen; omega)]; rfl
theorem dec_1289 : (image.code[1289]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1289 (by unfold codeLen; omega)]; rfl
theorem dec_1290 : (image.code[1290]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1290 (by unfold codeLen; omega)]; rfl
theorem dec_1291 : (image.code[1291]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1291 (by unfold codeLen; omega)]; rfl
theorem dec_1292 : (image.code[1292]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (68 : BitVec 13))) := by rw [root_getElem?_eq 1292 (by unfold codeLen; omega)]; rfl
theorem dec_1293 : (image.code[1293]?).bind decodeInstruction = some (.base (.ADDI .x7 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1293 (by unfold codeLen; omega)]; rfl
theorem dec_1294 : (image.code[1294]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x7)) := by rw [root_getElem?_eq 1294 (by unfold codeLen; omega)]; rfl
theorem dec_1295 : (image.code[1295]?).bind decodeInstruction = some (.base (.SRLI .x7 .x7 (1 : BitVec 6))) := by rw [root_getElem?_eq 1295 (by unfold codeLen; omega)]; rfl
theorem dec_1296 : (image.code[1296]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x5)) := by rw [root_getElem?_eq 1296 (by unfold codeLen; omega)]; rfl
theorem dec_1297 : (image.code[1297]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 1297 (by unfold codeLen; omega)]; rfl
theorem dec_1298 : (image.code[1298]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x10)) := by rw [root_getElem?_eq 1298 (by unfold codeLen; omega)]; rfl
theorem dec_1299 : (image.code[1299]?).bind decodeInstruction = some (.base (.ADD .x10 .x26 .x7)) := by rw [root_getElem?_eq 1299 (by unfold codeLen; omega)]; rfl
theorem dec_1300 : (image.code[1300]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x18)) := by rw [root_getElem?_eq 1300 (by unfold codeLen; omega)]; rfl
theorem dec_1301 : (image.code[1301]?).bind decodeInstruction = some (.base (.ADD .x11 .x25 .x28)) := by rw [root_getElem?_eq 1301 (by unfold codeLen; omega)]; rfl
theorem dec_1302 : (image.code[1302]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (91 : BitVec 12))) := by rw [root_getElem?_eq 1302 (by unfold codeLen; omega)]; rfl
theorem dec_1303 : (image.code[1303]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (63 : BitVec 12))) := by rw [root_getElem?_eq 1303 (by unfold codeLen; omega)]; rfl
theorem dec_1304 : (image.code[1304]?).bind decodeInstruction = some (.base (.JAL .x1 (2095028 : BitVec 21))) := by rw [root_getElem?_eq 1304 (by unfold codeLen; omega)]; rfl
theorem dec_1305 : (image.code[1305]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1305 (by unfold codeLen; omega)]; rfl
theorem dec_1306 : (image.code[1306]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1306 (by unfold codeLen; omega)]; rfl
theorem dec_1307 : (image.code[1307]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1307 (by unfold codeLen; omega)]; rfl
theorem dec_1308 : (image.code[1308]?).bind decodeInstruction = some (.base (.JAL .x0 (2097080 : BitVec 21))) := by rw [root_getElem?_eq 1308 (by unfold codeLen; omega)]; rfl
theorem dec_1309 : (image.code[1309]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1309 (by unfold codeLen; omega)]; rfl
theorem dec_1310 : (image.code[1310]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1310 (by unfold codeLen; omega)]; rfl
theorem dec_1311 : (image.code[1311]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 1311 (by unfold codeLen; omega)]; rfl
theorem dec_1312 : (image.code[1312]?).bind decodeInstruction = some (.base (.ADD .x11 .x24 .x5)) := by rw [root_getElem?_eq 1312 (by unfold codeLen; omega)]; rfl
theorem dec_1313 : (image.code[1313]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1313 (by unfold codeLen; omega)]; rfl
theorem dec_1314 : (image.code[1314]?).bind decodeInstruction = some (.base (.JAL .x1 (2092292 : BitVec 21))) := by rw [root_getElem?_eq 1314 (by unfold codeLen; omega)]; rfl
theorem dec_1315 : (image.code[1315]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1315 (by unfold codeLen; omega)]; rfl
theorem dec_1316 : (image.code[1316]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1316 (by unfold codeLen; omega)]; rfl
theorem dec_1317 : (image.code[1317]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1317 (by unfold codeLen; omega)]; rfl
theorem dec_1318 : (image.code[1318]?).bind decodeInstruction = some (.base (.JAL .x0 (2095812 : BitVec 21))) := by rw [root_getElem?_eq 1318 (by unfold codeLen; omega)]; rfl
theorem dec_1319 : (image.code[1319]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (0 : BitVec 12))) := by rw [root_getElem?_eq 1319 (by unfold codeLen; omega)]; rfl
theorem dec_1320 : (image.code[1320]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1320 (by unfold codeLen; omega)]; rfl
theorem dec_1321 : (image.code[1321]?).bind decodeInstruction = some (.base (.ADDI .x5 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1321 (by unfold codeLen; omega)]; rfl
theorem dec_1322 : (image.code[1322]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x5)) := by rw [root_getElem?_eq 1322 (by unfold codeLen; omega)]; rfl
theorem dec_1323 : (image.code[1323]?).bind decodeInstruction = some (.base (.SRLI .x5 .x5 (1 : BitVec 6))) := by rw [root_getElem?_eq 1323 (by unfold codeLen; omega)]; rfl
theorem dec_1324 : (image.code[1324]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 1324 (by unfold codeLen; omega)]; rfl
theorem dec_1325 : (image.code[1325]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x6)) := by rw [root_getElem?_eq 1325 (by unfold codeLen; omega)]; rfl
theorem dec_1326 : (image.code[1326]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x5)) := by rw [root_getElem?_eq 1326 (by unfold codeLen; omega)]; rfl
theorem dec_1327 : (image.code[1327]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (240 : BitVec 12))) := by rw [root_getElem?_eq 1327 (by unfold codeLen; omega)]; rfl
theorem dec_1328 : (image.code[1328]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1328 (by unfold codeLen; omega)]; rfl
theorem dec_1329 : (image.code[1329]?).bind decodeInstruction = some (.base (.SD .x5 .x10 (8 : BitVec 12))) := by rw [root_getElem?_eq 1329 (by unfold codeLen; omega)]; rfl
theorem dec_1330 : (image.code[1330]?).bind decodeInstruction = some (.base (.SD .x5 .x11 (16 : BitVec 12))) := by rw [root_getElem?_eq 1330 (by unfold codeLen; omega)]; rfl
theorem dec_1331 : (image.code[1331]?).bind decodeInstruction = some (.base (.SUB .x6 .x11 .x10)) := by rw [root_getElem?_eq 1331 (by unfold codeLen; omega)]; rfl
theorem dec_1332 : (image.code[1332]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (48 : BitVec 12))) := by rw [root_getElem?_eq 1332 (by unfold codeLen; omega)]; rfl
theorem dec_1333 : (image.code[1333]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 1333 (by unfold codeLen; omega)]; rfl
theorem dec_1334 : (image.code[1334]?).bind decodeInstruction = some (.base (.ADDI .x7 .x5 (128 : BitVec 12))) := by rw [root_getElem?_eq 1334 (by unfold codeLen; omega)]; rfl
theorem dec_1335 : (image.code[1335]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (64 : BitVec 12))) := by rw [root_getElem?_eq 1335 (by unfold codeLen; omega)]; rfl
theorem dec_1336 : (image.code[1336]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (128 : BitVec 12))) := by rw [root_getElem?_eq 1336 (by unfold codeLen; omega)]; rfl
theorem dec_1337 : (image.code[1337]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1337 (by unfold codeLen; omega)]; rfl
theorem dec_1338 : (image.code[1338]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (72 : BitVec 12))) := by rw [root_getElem?_eq 1338 (by unfold codeLen; omega)]; rfl
theorem dec_1339 : (image.code[1339]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1339 (by unfold codeLen; omega)]; rfl
theorem dec_1340 : (image.code[1340]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (80 : BitVec 12))) := by rw [root_getElem?_eq 1340 (by unfold codeLen; omega)]; rfl
theorem dec_1341 : (image.code[1341]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1341 (by unfold codeLen; omega)]; rfl
theorem dec_1342 : (image.code[1342]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (88 : BitVec 12))) := by rw [root_getElem?_eq 1342 (by unfold codeLen; omega)]; rfl
theorem dec_1343 : (image.code[1343]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1343 (by unfold codeLen; omega)]; rfl
theorem dec_1344 : (image.code[1344]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (96 : BitVec 12))) := by rw [root_getElem?_eq 1344 (by unfold codeLen; omega)]; rfl
theorem dec_1345 : (image.code[1345]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (17 : BitVec 12))) := by rw [root_getElem?_eq 1345 (by unfold codeLen; omega)]; rfl
theorem dec_1346 : (image.code[1346]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x18)) := by rw [root_getElem?_eq 1346 (by unfold codeLen; omega)]; rfl
theorem dec_1347 : (image.code[1347]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1347 (by unfold codeLen; omega)]; rfl
theorem dec_1348 : (image.code[1348]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (104 : BitVec 12))) := by rw [root_getElem?_eq 1348 (by unfold codeLen; omega)]; rfl
theorem dec_1349 : (image.code[1349]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x18)) := by rw [root_getElem?_eq 1349 (by unfold codeLen; omega)]; rfl
theorem dec_1350 : (image.code[1350]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (112 : BitVec 12))) := by rw [root_getElem?_eq 1350 (by unfold codeLen; omega)]; rfl
theorem dec_1351 : (image.code[1351]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x18)) := by rw [root_getElem?_eq 1351 (by unfold codeLen; omega)]; rfl
theorem dec_1352 : (image.code[1352]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (120 : BitVec 12))) := by rw [root_getElem?_eq 1352 (by unfold codeLen; omega)]; rfl
theorem dec_1353 : (image.code[1353]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 1353 (by unfold codeLen; omega)]; rfl
theorem dec_1354 : (image.code[1354]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1354 (by unfold codeLen; omega)]; rfl
theorem dec_1355 : (image.code[1355]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1355 (by unfold codeLen; omega)]; rfl
theorem dec_1356 : (image.code[1356]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1356 (by unfold codeLen; omega)]; rfl
theorem dec_1357 : (image.code[1357]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1357 (by unfold codeLen; omega)]; rfl
theorem dec_1358 : (image.code[1358]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1358 (by unfold codeLen; omega)]; rfl
theorem dec_1359 : (image.code[1359]?).bind decodeInstruction = some (.base (.BGE .x29 .x6 (28 : BitVec 13))) := by rw [root_getElem?_eq 1359 (by unfold codeLen; omega)]; rfl
theorem dec_1360 : (image.code[1360]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 1360 (by unfold codeLen; omega)]; rfl
theorem dec_1361 : (image.code[1361]?).bind decodeInstruction = some (.base (.SLLI .x28 .x29 (3 : BitVec 6))) := by rw [root_getElem?_eq 1361 (by unfold codeLen; omega)]; rfl
theorem dec_1362 : (image.code[1362]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1362 (by unfold codeLen; omega)]; rfl
theorem dec_1363 : (image.code[1363]?).bind decodeInstruction = some (.base (.SD .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1363 (by unfold codeLen; omega)]; rfl
theorem dec_1364 : (image.code[1364]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (1 : BitVec 12))) := by rw [root_getElem?_eq 1364 (by unfold codeLen; omega)]; rfl
theorem dec_1365 : (image.code[1365]?).bind decodeInstruction = some (.base (.JAL .x0 (2097120 : BitVec 21))) := by rw [root_getElem?_eq 1365 (by unfold codeLen; omega)]; rfl
theorem dec_1366 : (image.code[1366]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1366 (by unfold codeLen; omega)]; rfl
theorem dec_1367 : (image.code[1367]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1367 (by unfold codeLen; omega)]; rfl
theorem dec_1368 : (image.code[1368]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1368 (by unfold codeLen; omega)]; rfl
theorem dec_1369 : (image.code[1369]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x6)) := by rw [root_getElem?_eq 1369 (by unfold codeLen; omega)]; rfl
theorem dec_1370 : (image.code[1370]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1370 (by unfold codeLen; omega)]; rfl
theorem dec_1371 : (image.code[1371]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1371 (by unfold codeLen; omega)]; rfl
theorem dec_1372 : (image.code[1372]?).bind decodeInstruction = some (.base (.SLLI .x13 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 1372 (by unfold codeLen; omega)]; rfl
theorem dec_1373 : (image.code[1373]?).bind decodeInstruction = some (.base (.JAL .x1 (2094752 : BitVec 21))) := by rw [root_getElem?_eq 1373 (by unfold codeLen; omega)]; rfl
theorem dec_1374 : (image.code[1374]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1374 (by unfold codeLen; omega)]; rfl
theorem dec_1375 : (image.code[1375]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1375 (by unfold codeLen; omega)]; rfl
theorem dec_1376 : (image.code[1376]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (1001 : BitVec 12))) := by rw [root_getElem?_eq 1376 (by unfold codeLen; omega)]; rfl
theorem dec_1377 : (image.code[1377]?).bind decodeInstruction = some (.base (.SLLI .x13 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 1377 (by unfold codeLen; omega)]; rfl
theorem dec_1378 : (image.code[1378]?).bind decodeInstruction = some (.base (.JAL .x1 (2094668 : BitVec 21))) := by rw [root_getElem?_eq 1378 (by unfold codeLen; omega)]; rfl
theorem dec_1379 : (image.code[1379]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1379 (by unfold codeLen; omega)]; rfl
theorem dec_1380 : (image.code[1380]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1380 (by unfold codeLen; omega)]; rfl
theorem dec_1381 : (image.code[1381]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1381 (by unfold codeLen; omega)]; rfl
theorem dec_1382 : (image.code[1382]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1000 : BitVec 12))) := by rw [root_getElem?_eq 1382 (by unfold codeLen; omega)]; rfl
theorem dec_1383 : (image.code[1383]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1383 (by unfold codeLen; omega)]; rfl
theorem dec_1384 : (image.code[1384]?).bind decodeInstruction = some (.base (.JAL .x1 (2092052 : BitVec 21))) := by rw [root_getElem?_eq 1384 (by unfold codeLen; omega)]; rfl
theorem dec_1385 : (image.code[1385]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1385 (by unfold codeLen; omega)]; rfl
theorem dec_1386 : (image.code[1386]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1386 (by unfold codeLen; omega)]; rfl
theorem dec_1387 : (image.code[1387]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1387 (by unfold codeLen; omega)]; rfl
theorem dec_1388 : (image.code[1388]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1388 (by unfold codeLen; omega)]; rfl
theorem dec_1389 : (image.code[1389]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1389 (by unfold codeLen; omega)]; rfl
theorem dec_1390 : (image.code[1390]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1390 (by unfold codeLen; omega)]; rfl
theorem dec_1391 : (image.code[1391]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1391 (by unfold codeLen; omega)]; rfl
theorem dec_1392 : (image.code[1392]?).bind decodeInstruction = some (.base (.JAL .x1 (2093628 : BitVec 21))) := by rw [root_getElem?_eq 1392 (by unfold codeLen; omega)]; rfl
theorem dec_1393 : (image.code[1393]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1393 (by unfold codeLen; omega)]; rfl
theorem dec_1394 : (image.code[1394]?).bind decodeInstruction = some (.base (.LD .x10 .x10 (112 : BitVec 12))) := by rw [root_getElem?_eq 1394 (by unfold codeLen; omega)]; rfl
theorem dec_1395 : (image.code[1395]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1395 (by unfold codeLen; omega)]; rfl
theorem dec_1396 : (image.code[1396]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1396 (by unfold codeLen; omega)]; rfl
theorem dec_1397 : (image.code[1397]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1397 (by unfold codeLen; omega)]; rfl
theorem dec_1398 : (image.code[1398]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1398 (by unfold codeLen; omega)]; rfl
theorem dec_1399 : (image.code[1399]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1399 (by unfold codeLen; omega)]; rfl
theorem dec_1400 : (image.code[1400]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1400 (by unfold codeLen; omega)]; rfl
theorem dec_1401 : (image.code[1401]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1401 (by unfold codeLen; omega)]; rfl
theorem dec_1402 : (image.code[1402]?).bind decodeInstruction = some (.base (.JAL .x1 (2092076 : BitVec 21))) := by rw [root_getElem?_eq 1402 (by unfold codeLen; omega)]; rfl
theorem dec_1403 : (image.code[1403]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1403 (by unfold codeLen; omega)]; rfl
theorem dec_1404 : (image.code[1404]?).bind decodeInstruction = some (.base (.LD .x10 .x10 (104 : BitVec 12))) := by rw [root_getElem?_eq 1404 (by unfold codeLen; omega)]; rfl
theorem dec_1405 : (image.code[1405]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1405 (by unfold codeLen; omega)]; rfl
theorem dec_1406 : (image.code[1406]?).bind decodeInstruction = some (.base (.LD .x11 .x11 (112 : BitVec 12))) := by rw [root_getElem?_eq 1406 (by unfold codeLen; omega)]; rfl
theorem dec_1407 : (image.code[1407]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1407 (by unfold codeLen; omega)]; rfl
theorem dec_1408 : (image.code[1408]?).bind decodeInstruction = some (.base (.JAL .x1 (2091916 : BitVec 21))) := by rw [root_getElem?_eq 1408 (by unfold codeLen; omega)]; rfl
theorem dec_1409 : (image.code[1409]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1409 (by unfold codeLen; omega)]; rfl
theorem dec_1410 : (image.code[1410]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1410 (by unfold codeLen; omega)]; rfl
theorem dec_1411 : (image.code[1411]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1411 (by unfold codeLen; omega)]; rfl
theorem dec_1412 : (image.code[1412]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1412 (by unfold codeLen; omega)]; rfl
theorem dec_1413 : (image.code[1413]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by rw [root_getElem?_eq 1413 (by unfold codeLen; omega)]; rfl
theorem dec_1414 : (image.code[1414]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (112 : BitVec 12))) := by rw [root_getElem?_eq 1414 (by unfold codeLen; omega)]; rfl
theorem dec_1415 : (image.code[1415]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1415 (by unfold codeLen; omega)]; rfl
theorem dec_1416 : (image.code[1416]?).bind decodeInstruction = some (.base (.JAL .x1 (2091884 : BitVec 21))) := by rw [root_getElem?_eq 1416 (by unfold codeLen; omega)]; rfl
theorem dec_1417 : (image.code[1417]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1417 (by unfold codeLen; omega)]; rfl
theorem dec_1418 : (image.code[1418]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1418 (by unfold codeLen; omega)]; rfl
theorem dec_1419 : (image.code[1419]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1419 (by unfold codeLen; omega)]; rfl
theorem dec_1420 : (image.code[1420]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 1420 (by unfold codeLen; omega)]; rfl
theorem dec_1421 : (image.code[1421]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 1421 (by unfold codeLen; omega)]; rfl
theorem dec_1422 : (image.code[1422]?).bind decodeInstruction = some (.base (.SLLI .x28 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1422 (by unfold codeLen; omega)]; rfl
theorem dec_1423 : (image.code[1423]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x28)) := by rw [root_getElem?_eq 1423 (by unfold codeLen; omega)]; rfl
theorem dec_1424 : (image.code[1424]?).bind decodeInstruction = some (.base (.SD .x7 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1424 (by unfold codeLen; omega)]; rfl
theorem dec_1425 : (image.code[1425]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1425 (by unfold codeLen; omega)]; rfl
theorem dec_1426 : (image.code[1426]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1426 (by unfold codeLen; omega)]; rfl
theorem dec_1427 : (image.code[1427]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1427 (by unfold codeLen; omega)]; rfl
theorem dec_1428 : (image.code[1428]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 1428 (by unfold codeLen; omega)]; rfl
theorem dec_1429 : (image.code[1429]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1429 (by unfold codeLen; omega)]; rfl
theorem dec_1430 : (image.code[1430]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1430 (by unfold codeLen; omega)]; rfl
theorem dec_1431 : (image.code[1431]?).bind decodeInstruction = some (.base (.JAL .x1 (2091792 : BitVec 21))) := by rw [root_getElem?_eq 1431 (by unfold codeLen; omega)]; rfl
theorem dec_1432 : (image.code[1432]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1432 (by unfold codeLen; omega)]; rfl
theorem dec_1433 : (image.code[1433]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1433 (by unfold codeLen; omega)]; rfl
theorem dec_1434 : (image.code[1434]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1434 (by unfold codeLen; omega)]; rfl
theorem dec_1435 : (image.code[1435]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (32 : BitVec 12))) := by rw [root_getElem?_eq 1435 (by unfold codeLen; omega)]; rfl
theorem dec_1436 : (image.code[1436]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1436 (by unfold codeLen; omega)]; rfl
theorem dec_1437 : (image.code[1437]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 1437 (by unfold codeLen; omega)]; rfl
theorem dec_1438 : (image.code[1438]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1438 (by unfold codeLen; omega)]; rfl
theorem dec_1439 : (image.code[1439]?).bind decodeInstruction = some (.base (.BGE .x6 .x7 (304 : BitVec 13))) := by rw [root_getElem?_eq 1439 (by unfold codeLen; omega)]; rfl
theorem dec_1440 : (image.code[1440]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1440 (by unfold codeLen; omega)]; rfl
theorem dec_1441 : (image.code[1441]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1441 (by unfold codeLen; omega)]; rfl
theorem dec_1442 : (image.code[1442]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := by rw [root_getElem?_eq 1442 (by unfold codeLen; omega)]; rfl
theorem dec_1443 : (image.code[1443]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1443 (by unfold codeLen; omega)]; rfl
theorem dec_1444 : (image.code[1444]?).bind decodeInstruction = some (.base (.BEQ .x30 .x0 (264 : BitVec 13))) := by rw [root_getElem?_eq 1444 (by unfold codeLen; omega)]; rfl
theorem dec_1445 : (image.code[1445]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1445 (by unfold codeLen; omega)]; rfl
theorem dec_1446 : (image.code[1446]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1446 (by unfold codeLen; omega)]; rfl
theorem dec_1447 : (image.code[1447]?).bind decodeInstruction = some (.base (.ADD .x29 .x7 .x6)) := by rw [root_getElem?_eq 1447 (by unfold codeLen; omega)]; rfl
theorem dec_1448 : (image.code[1448]?).bind decodeInstruction = some (.base (.ADD .x28 .x7 .x28)) := by rw [root_getElem?_eq 1448 (by unfold codeLen; omega)]; rfl
theorem dec_1449 : (image.code[1449]?).bind decodeInstruction = some (.base (.ADDI .x31 .x29 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1449 (by unfold codeLen; omega)]; rfl
theorem dec_1450 : (image.code[1450]?).bind decodeInstruction = some (.base (.MUL .x31 .x29 .x31)) := by rw [root_getElem?_eq 1450 (by unfold codeLen; omega)]; rfl
theorem dec_1451 : (image.code[1451]?).bind decodeInstruction = some (.base (.SRLI .x31 .x31 (1 : BitVec 6))) := by rw [root_getElem?_eq 1451 (by unfold codeLen; omega)]; rfl
theorem dec_1452 : (image.code[1452]?).bind decodeInstruction = some (.base (.ADD .x31 .x31 .x28)) := by rw [root_getElem?_eq 1452 (by unfold codeLen; omega)]; rfl
theorem dec_1453 : (image.code[1453]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 1453 (by unfold codeLen; omega)]; rfl
theorem dec_1454 : (image.code[1454]?).bind decodeInstruction = some (.base (.MUL .x31 .x31 .x11)) := by rw [root_getElem?_eq 1454 (by unfold codeLen; omega)]; rfl
theorem dec_1455 : (image.code[1455]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x31)) := by rw [root_getElem?_eq 1455 (by unfold codeLen; omega)]; rfl
theorem dec_1456 : (image.code[1456]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1456 (by unfold codeLen; omega)]; rfl
theorem dec_1457 : (image.code[1457]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1457 (by unfold codeLen; omega)]; rfl
theorem dec_1458 : (image.code[1458]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1458 (by unfold codeLen; omega)]; rfl
theorem dec_1459 : (image.code[1459]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (63 : BitVec 12))) := by rw [root_getElem?_eq 1459 (by unfold codeLen; omega)]; rfl
theorem dec_1460 : (image.code[1460]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1460 (by unfold codeLen; omega)]; rfl
theorem dec_1461 : (image.code[1461]?).bind decodeInstruction = some (.base (.JAL .x1 (2094400 : BitVec 21))) := by rw [root_getElem?_eq 1461 (by unfold codeLen; omega)]; rfl
theorem dec_1462 : (image.code[1462]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1462 (by unfold codeLen; omega)]; rfl
theorem dec_1463 : (image.code[1463]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 1463 (by unfold codeLen; omega)]; rfl
theorem dec_1464 : (image.code[1464]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1464 (by unfold codeLen; omega)]; rfl
theorem dec_1465 : (image.code[1465]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1465 (by unfold codeLen; omega)]; rfl
theorem dec_1466 : (image.code[1466]?).bind decodeInstruction = some (.base (.ADD .x28 .x28 .x29)) := by rw [root_getElem?_eq 1466 (by unfold codeLen; omega)]; rfl
theorem dec_1467 : (image.code[1467]?).bind decodeInstruction = some (.base (.LD .x30 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1467 (by unfold codeLen; omega)]; rfl
theorem dec_1468 : (image.code[1468]?).bind decodeInstruction = some (.base (.BLT .x30 .x0 (88 : BitVec 13))) := by rw [root_getElem?_eq 1468 (by unfold codeLen; omega)]; rfl
theorem dec_1469 : (image.code[1469]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1469 (by unfold codeLen; omega)]; rfl
theorem dec_1470 : (image.code[1470]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1470 (by unfold codeLen; omega)]; rfl
theorem dec_1471 : (image.code[1471]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1471 (by unfold codeLen; omega)]; rfl
theorem dec_1472 : (image.code[1472]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1472 (by unfold codeLen; omega)]; rfl
theorem dec_1473 : (image.code[1473]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1473 (by unfold codeLen; omega)]; rfl
theorem dec_1474 : (image.code[1474]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1474 (by unfold codeLen; omega)]; rfl
theorem dec_1475 : (image.code[1475]?).bind decodeInstruction = some (.base (.ADDI .x12 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1475 (by unfold codeLen; omega)]; rfl
theorem dec_1476 : (image.code[1476]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1476 (by unfold codeLen; omega)]; rfl
theorem dec_1477 : (image.code[1477]?).bind decodeInstruction = some (.base (.JAL .x1 (2094272 : BitVec 21))) := by rw [root_getElem?_eq 1477 (by unfold codeLen; omega)]; rfl
theorem dec_1478 : (image.code[1478]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1478 (by unfold codeLen; omega)]; rfl
theorem dec_1479 : (image.code[1479]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1479 (by unfold codeLen; omega)]; rfl
theorem dec_1480 : (image.code[1480]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1480 (by unfold codeLen; omega)]; rfl
theorem dec_1481 : (image.code[1481]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 1481 (by unfold codeLen; omega)]; rfl
theorem dec_1482 : (image.code[1482]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1482 (by unfold codeLen; omega)]; rfl
theorem dec_1483 : (image.code[1483]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1483 (by unfold codeLen; omega)]; rfl
theorem dec_1484 : (image.code[1484]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1484 (by unfold codeLen; omega)]; rfl
theorem dec_1485 : (image.code[1485]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1485 (by unfold codeLen; omega)]; rfl
theorem dec_1486 : (image.code[1486]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1486 (by unfold codeLen; omega)]; rfl
theorem dec_1487 : (image.code[1487]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1487 (by unfold codeLen; omega)]; rfl
theorem dec_1488 : (image.code[1488]?).bind decodeInstruction = some (.base (.JAL .x1 (2091732 : BitVec 21))) := by rw [root_getElem?_eq 1488 (by unfold codeLen; omega)]; rfl
theorem dec_1489 : (image.code[1489]?).bind decodeInstruction = some (.base (.JAL .x0 (84 : BitVec 21))) := by rw [root_getElem?_eq 1489 (by unfold codeLen; omega)]; rfl
theorem dec_1490 : (image.code[1490]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x30)) := by rw [root_getElem?_eq 1490 (by unfold codeLen; omega)]; rfl
theorem dec_1491 : (image.code[1491]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1491 (by unfold codeLen; omega)]; rfl
theorem dec_1492 : (image.code[1492]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1492 (by unfold codeLen; omega)]; rfl
theorem dec_1493 : (image.code[1493]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1493 (by unfold codeLen; omega)]; rfl
theorem dec_1494 : (image.code[1494]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1494 (by unfold codeLen; omega)]; rfl
theorem dec_1495 : (image.code[1495]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1495 (by unfold codeLen; omega)]; rfl
theorem dec_1496 : (image.code[1496]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1496 (by unfold codeLen; omega)]; rfl
theorem dec_1497 : (image.code[1497]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1497 (by unfold codeLen; omega)]; rfl
theorem dec_1498 : (image.code[1498]?).bind decodeInstruction = some (.base (.JAL .x1 (2094188 : BitVec 21))) := by rw [root_getElem?_eq 1498 (by unfold codeLen; omega)]; rfl
theorem dec_1499 : (image.code[1499]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1499 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
end Submission_Fetch2

section Submission_Fetch3

/-! Decoded RV64IM instruction lemmas [1500..1999]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_1500 : (image.code[1500]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1500 (by unfold codeLen; omega)]; rfl
theorem dec_1501 : (image.code[1501]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1501 (by unfold codeLen; omega)]; rfl
theorem dec_1502 : (image.code[1502]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 1502 (by unfold codeLen; omega)]; rfl
theorem dec_1503 : (image.code[1503]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1503 (by unfold codeLen; omega)]; rfl
theorem dec_1504 : (image.code[1504]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1504 (by unfold codeLen; omega)]; rfl
theorem dec_1505 : (image.code[1505]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1505 (by unfold codeLen; omega)]; rfl
theorem dec_1506 : (image.code[1506]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1506 (by unfold codeLen; omega)]; rfl
theorem dec_1507 : (image.code[1507]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1507 (by unfold codeLen; omega)]; rfl
theorem dec_1508 : (image.code[1508]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1508 (by unfold codeLen; omega)]; rfl
theorem dec_1509 : (image.code[1509]?).bind decodeInstruction = some (.base (.JAL .x1 (2091720 : BitVec 21))) := by rw [root_getElem?_eq 1509 (by unfold codeLen; omega)]; rfl
theorem dec_1510 : (image.code[1510]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1510 (by unfold codeLen; omega)]; rfl
theorem dec_1511 : (image.code[1511]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (32 : BitVec 12))) := by rw [root_getElem?_eq 1511 (by unfold codeLen; omega)]; rfl
theorem dec_1512 : (image.code[1512]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1512 (by unfold codeLen; omega)]; rfl
theorem dec_1513 : (image.code[1513]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (32 : BitVec 12))) := by rw [root_getElem?_eq 1513 (by unfold codeLen; omega)]; rfl
theorem dec_1514 : (image.code[1514]?).bind decodeInstruction = some (.base (.JAL .x0 (2096840 : BitVec 21))) := by rw [root_getElem?_eq 1514 (by unfold codeLen; omega)]; rfl
theorem dec_1515 : (image.code[1515]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1515 (by unfold codeLen; omega)]; rfl
theorem dec_1516 : (image.code[1516]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1516 (by unfold codeLen; omega)]; rfl
theorem dec_1517 : (image.code[1517]?).bind decodeInstruction = some (.base (.JAL .x1 (2091448 : BitVec 21))) := by rw [root_getElem?_eq 1517 (by unfold codeLen; omega)]; rfl
theorem dec_1518 : (image.code[1518]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1518 (by unfold codeLen; omega)]; rfl
theorem dec_1519 : (image.code[1519]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1519 (by unfold codeLen; omega)]; rfl
theorem dec_1520 : (image.code[1520]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1520 (by unfold codeLen; omega)]; rfl
theorem dec_1521 : (image.code[1521]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1521 (by unfold codeLen; omega)]; rfl
theorem dec_1522 : (image.code[1522]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1522 (by unfold codeLen; omega)]; rfl
theorem dec_1523 : (image.code[1523]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x6)) := by rw [root_getElem?_eq 1523 (by unfold codeLen; omega)]; rfl
theorem dec_1524 : (image.code[1524]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1524 (by unfold codeLen; omega)]; rfl
theorem dec_1525 : (image.code[1525]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (16 : BitVec 12))) := by rw [root_getElem?_eq 1525 (by unfold codeLen; omega)]; rfl
theorem dec_1526 : (image.code[1526]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1526 (by unfold codeLen; omega)]; rfl
theorem dec_1527 : (image.code[1527]?).bind decodeInstruction = some (.base (.SLLI .x13 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 1527 (by unfold codeLen; omega)]; rfl
theorem dec_1528 : (image.code[1528]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (4094 : BitVec 12))) := by rw [root_getElem?_eq 1528 (by unfold codeLen; omega)]; rfl
theorem dec_1529 : (image.code[1529]?).bind decodeInstruction = some (.base (.JAL .x1 (2094128 : BitVec 21))) := by rw [root_getElem?_eq 1529 (by unfold codeLen; omega)]; rfl
theorem dec_1530 : (image.code[1530]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1530 (by unfold codeLen; omega)]; rfl
theorem dec_1531 : (image.code[1531]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1531 (by unfold codeLen; omega)]; rfl
theorem dec_1532 : (image.code[1532]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1532 (by unfold codeLen; omega)]; rfl
theorem dec_1533 : (image.code[1533]?).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x7)) := by rw [root_getElem?_eq 1533 (by unfold codeLen; omega)]; rfl
theorem dec_1534 : (image.code[1534]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1534 (by unfold codeLen; omega)]; rfl
theorem dec_1535 : (image.code[1535]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x6)) := by rw [root_getElem?_eq 1535 (by unfold codeLen; omega)]; rfl
theorem dec_1536 : (image.code[1536]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1536 (by unfold codeLen; omega)]; rfl
theorem dec_1537 : (image.code[1537]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1537 (by unfold codeLen; omega)]; rfl
theorem dec_1538 : (image.code[1538]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1538 (by unfold codeLen; omega)]; rfl
theorem dec_1539 : (image.code[1539]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1539 (by unfold codeLen; omega)]; rfl
theorem dec_1540 : (image.code[1540]?).bind decodeInstruction = some (.base (.JAL .x1 (2093036 : BitVec 21))) := by rw [root_getElem?_eq 1540 (by unfold codeLen; omega)]; rfl
theorem dec_1541 : (image.code[1541]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1541 (by unfold codeLen; omega)]; rfl
theorem dec_1542 : (image.code[1542]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1542 (by unfold codeLen; omega)]; rfl
theorem dec_1543 : (image.code[1543]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1543 (by unfold codeLen; omega)]; rfl
theorem dec_1544 : (image.code[1544]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1544 (by unfold codeLen; omega)]; rfl
theorem dec_1545 : (image.code[1545]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1545 (by unfold codeLen; omega)]; rfl
theorem dec_1546 : (image.code[1546]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1546 (by unfold codeLen; omega)]; rfl
theorem dec_1547 : (image.code[1547]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1547 (by unfold codeLen; omega)]; rfl
theorem dec_1548 : (image.code[1548]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1548 (by unfold codeLen; omega)]; rfl
theorem dec_1549 : (image.code[1549]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1549 (by unfold codeLen; omega)]; rfl
theorem dec_1550 : (image.code[1550]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 1550 (by unfold codeLen; omega)]; rfl
theorem dec_1551 : (image.code[1551]?).bind decodeInstruction = some (.base (.JAL .x1 (2091480 : BitVec 21))) := by rw [root_getElem?_eq 1551 (by unfold codeLen; omega)]; rfl
theorem dec_1552 : (image.code[1552]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1552 (by unfold codeLen; omega)]; rfl
theorem dec_1553 : (image.code[1553]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1553 (by unfold codeLen; omega)]; rfl
theorem dec_1554 : (image.code[1554]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1554 (by unfold codeLen; omega)]; rfl
theorem dec_1555 : (image.code[1555]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1555 (by unfold codeLen; omega)]; rfl
theorem dec_1556 : (image.code[1556]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1556 (by unfold codeLen; omega)]; rfl
theorem dec_1557 : (image.code[1557]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1557 (by unfold codeLen; omega)]; rfl
theorem dec_1558 : (image.code[1558]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1558 (by unfold codeLen; omega)]; rfl
theorem dec_1559 : (image.code[1559]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1559 (by unfold codeLen; omega)]; rfl
theorem dec_1560 : (image.code[1560]?).bind decodeInstruction = some (.base (.JAL .x1 (2093704 : BitVec 21))) := by rw [root_getElem?_eq 1560 (by unfold codeLen; omega)]; rfl
theorem dec_1561 : (image.code[1561]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (91 : BitVec 12))) := by rw [root_getElem?_eq 1561 (by unfold codeLen; omega)]; rfl
theorem dec_1562 : (image.code[1562]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (728 : BitVec 12))) := by rw [root_getElem?_eq 1562 (by unfold codeLen; omega)]; rfl
theorem dec_1563 : (image.code[1563]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1563 (by unfold codeLen; omega)]; rfl
theorem dec_1564 : (image.code[1564]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1564 (by unfold codeLen; omega)]; rfl
theorem dec_1565 : (image.code[1565]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1565 (by unfold codeLen; omega)]; rfl
theorem dec_1566 : (image.code[1566]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1566 (by unfold codeLen; omega)]; rfl
theorem dec_1567 : (image.code[1567]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1567 (by unfold codeLen; omega)]; rfl
theorem dec_1568 : (image.code[1568]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1568 (by unfold codeLen; omega)]; rfl
theorem dec_1569 : (image.code[1569]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1569 (by unfold codeLen; omega)]; rfl
theorem dec_1570 : (image.code[1570]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1570 (by unfold codeLen; omega)]; rfl
theorem dec_1571 : (image.code[1571]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1571 (by unfold codeLen; omega)]; rfl
theorem dec_1572 : (image.code[1572]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1572 (by unfold codeLen; omega)]; rfl
theorem dec_1573 : (image.code[1573]?).bind decodeInstruction = some (.base (.JAL .x1 (2091392 : BitVec 21))) := by rw [root_getElem?_eq 1573 (by unfold codeLen; omega)]; rfl
theorem dec_1574 : (image.code[1574]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1574 (by unfold codeLen; omega)]; rfl
theorem dec_1575 : (image.code[1575]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1575 (by unfold codeLen; omega)]; rfl
theorem dec_1576 : (image.code[1576]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1576 (by unfold codeLen; omega)]; rfl
theorem dec_1577 : (image.code[1577]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (18 : BitVec 12))) := by rw [root_getElem?_eq 1577 (by unfold codeLen; omega)]; rfl
theorem dec_1578 : (image.code[1578]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1578 (by unfold codeLen; omega)]; rfl
theorem dec_1579 : (image.code[1579]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1579 (by unfold codeLen; omega)]; rfl
theorem dec_1580 : (image.code[1580]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1580 (by unfold codeLen; omega)]; rfl
theorem dec_1581 : (image.code[1581]?).bind decodeInstruction = some (.base (.JAL .x1 (2091224 : BitVec 21))) := by rw [root_getElem?_eq 1581 (by unfold codeLen; omega)]; rfl
theorem dec_1582 : (image.code[1582]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1582 (by unfold codeLen; omega)]; rfl
theorem dec_1583 : (image.code[1583]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1583 (by unfold codeLen; omega)]; rfl
theorem dec_1584 : (image.code[1584]?).bind decodeInstruction = some (.base (.ADD .x5 .x22 .x5)) := by rw [root_getElem?_eq 1584 (by unfold codeLen; omega)]; rfl
theorem dec_1585 : (image.code[1585]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1585 (by unfold codeLen; omega)]; rfl
theorem dec_1586 : (image.code[1586]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1586 (by unfold codeLen; omega)]; rfl
theorem dec_1587 : (image.code[1587]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1587 (by unfold codeLen; omega)]; rfl
theorem dec_1588 : (image.code[1588]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1588 (by unfold codeLen; omega)]; rfl
theorem dec_1589 : (image.code[1589]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 1589 (by unfold codeLen; omega)]; rfl
theorem dec_1590 : (image.code[1590]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x6)) := by rw [root_getElem?_eq 1590 (by unfold codeLen; omega)]; rfl
theorem dec_1591 : (image.code[1591]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (488 : BitVec 12))) := by rw [root_getElem?_eq 1591 (by unfold codeLen; omega)]; rfl
theorem dec_1592 : (image.code[1592]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x7)) := by rw [root_getElem?_eq 1592 (by unfold codeLen; omega)]; rfl
theorem dec_1593 : (image.code[1593]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1593 (by unfold codeLen; omega)]; rfl
theorem dec_1594 : (image.code[1594]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1594 (by unfold codeLen; omega)]; rfl
theorem dec_1595 : (image.code[1595]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1595 (by unfold codeLen; omega)]; rfl
theorem dec_1596 : (image.code[1596]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1596 (by unfold codeLen; omega)]; rfl
theorem dec_1597 : (image.code[1597]?).bind decodeInstruction = some (.base (.JAL .x1 (2091160 : BitVec 21))) := by rw [root_getElem?_eq 1597 (by unfold codeLen; omega)]; rfl
theorem dec_1598 : (image.code[1598]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1598 (by unfold codeLen; omega)]; rfl
theorem dec_1599 : (image.code[1599]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1599 (by unfold codeLen; omega)]; rfl
theorem dec_1600 : (image.code[1600]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1600 (by unfold codeLen; omega)]; rfl
theorem dec_1601 : (image.code[1601]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1601 (by unfold codeLen; omega)]; rfl
theorem dec_1602 : (image.code[1602]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1602 (by unfold codeLen; omega)]; rfl
theorem dec_1603 : (image.code[1603]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1603 (by unfold codeLen; omega)]; rfl
theorem dec_1604 : (image.code[1604]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1604 (by unfold codeLen; omega)]; rfl
theorem dec_1605 : (image.code[1605]?).bind decodeInstruction = some (.base (.JAL .x1 (2091208 : BitVec 21))) := by rw [root_getElem?_eq 1605 (by unfold codeLen; omega)]; rfl
theorem dec_1606 : (image.code[1606]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1606 (by unfold codeLen; omega)]; rfl
theorem dec_1607 : (image.code[1607]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1607 (by unfold codeLen; omega)]; rfl
theorem dec_1608 : (image.code[1608]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1608 (by unfold codeLen; omega)]; rfl
theorem dec_1609 : (image.code[1609]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1609 (by unfold codeLen; omega)]; rfl
theorem dec_1610 : (image.code[1610]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1610 (by unfold codeLen; omega)]; rfl
theorem dec_1611 : (image.code[1611]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1611 (by unfold codeLen; omega)]; rfl
theorem dec_1612 : (image.code[1612]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1612 (by unfold codeLen; omega)]; rfl
theorem dec_1613 : (image.code[1613]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1613 (by unfold codeLen; omega)]; rfl
theorem dec_1614 : (image.code[1614]?).bind decodeInstruction = some (.base (.JAL .x1 (2091228 : BitVec 21))) := by rw [root_getElem?_eq 1614 (by unfold codeLen; omega)]; rfl
theorem dec_1615 : (image.code[1615]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1615 (by unfold codeLen; omega)]; rfl
theorem dec_1616 : (image.code[1616]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1616 (by unfold codeLen; omega)]; rfl
theorem dec_1617 : (image.code[1617]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1617 (by unfold codeLen; omega)]; rfl
theorem dec_1618 : (image.code[1618]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1618 (by unfold codeLen; omega)]; rfl
theorem dec_1619 : (image.code[1619]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1619 (by unfold codeLen; omega)]; rfl
theorem dec_1620 : (image.code[1620]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1620 (by unfold codeLen; omega)]; rfl
theorem dec_1621 : (image.code[1621]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1621 (by unfold codeLen; omega)]; rfl
theorem dec_1622 : (image.code[1622]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1622 (by unfold codeLen; omega)]; rfl
theorem dec_1623 : (image.code[1623]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1623 (by unfold codeLen; omega)]; rfl
theorem dec_1624 : (image.code[1624]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1624 (by unfold codeLen; omega)]; rfl
theorem dec_1625 : (image.code[1625]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1625 (by unfold codeLen; omega)]; rfl
theorem dec_1626 : (image.code[1626]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1626 (by unfold codeLen; omega)]; rfl
theorem dec_1627 : (image.code[1627]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1627 (by unfold codeLen; omega)]; rfl
theorem dec_1628 : (image.code[1628]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1628 (by unfold codeLen; omega)]; rfl
theorem dec_1629 : (image.code[1629]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1629 (by unfold codeLen; omega)]; rfl
theorem dec_1630 : (image.code[1630]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1630 (by unfold codeLen; omega)]; rfl
theorem dec_1631 : (image.code[1631]?).bind decodeInstruction = some (.base (.JAL .x1 (2091232 : BitVec 21))) := by rw [root_getElem?_eq 1631 (by unfold codeLen; omega)]; rfl
theorem dec_1632 : (image.code[1632]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1632 (by unfold codeLen; omega)]; rfl
theorem dec_1633 : (image.code[1633]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1633 (by unfold codeLen; omega)]; rfl
theorem dec_1634 : (image.code[1634]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1634 (by unfold codeLen; omega)]; rfl
theorem dec_1635 : (image.code[1635]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1635 (by unfold codeLen; omega)]; rfl
theorem dec_1636 : (image.code[1636]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1636 (by unfold codeLen; omega)]; rfl
theorem dec_1637 : (image.code[1637]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (3 : BitVec 12))) := by rw [root_getElem?_eq 1637 (by unfold codeLen; omega)]; rfl
theorem dec_1638 : (image.code[1638]?).bind decodeInstruction = some (.base (.JAL .x1 (2091204 : BitVec 21))) := by rw [root_getElem?_eq 1638 (by unfold codeLen; omega)]; rfl
theorem dec_1639 : (image.code[1639]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1639 (by unfold codeLen; omega)]; rfl
theorem dec_1640 : (image.code[1640]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1640 (by unfold codeLen; omega)]; rfl
theorem dec_1641 : (image.code[1641]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1641 (by unfold codeLen; omega)]; rfl
theorem dec_1642 : (image.code[1642]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1642 (by unfold codeLen; omega)]; rfl
theorem dec_1643 : (image.code[1643]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1643 (by unfold codeLen; omega)]; rfl
theorem dec_1644 : (image.code[1644]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1644 (by unfold codeLen; omega)]; rfl
theorem dec_1645 : (image.code[1645]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1645 (by unfold codeLen; omega)]; rfl
theorem dec_1646 : (image.code[1646]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1646 (by unfold codeLen; omega)]; rfl
theorem dec_1647 : (image.code[1647]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1647 (by unfold codeLen; omega)]; rfl
theorem dec_1648 : (image.code[1648]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1648 (by unfold codeLen; omega)]; rfl
theorem dec_1649 : (image.code[1649]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1649 (by unfold codeLen; omega)]; rfl
theorem dec_1650 : (image.code[1650]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1650 (by unfold codeLen; omega)]; rfl
theorem dec_1651 : (image.code[1651]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1651 (by unfold codeLen; omega)]; rfl
theorem dec_1652 : (image.code[1652]?).bind decodeInstruction = some (.base (.LD .x28 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1652 (by unfold codeLen; omega)]; rfl
theorem dec_1653 : (image.code[1653]?).bind decodeInstruction = some (.base (.LD .x30 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 1653 (by unfold codeLen; omega)]; rfl
theorem dec_1654 : (image.code[1654]?).bind decodeInstruction = some (.base (.ADD .x30 .x30 .x29)) := by rw [root_getElem?_eq 1654 (by unfold codeLen; omega)]; rfl
theorem dec_1655 : (image.code[1655]?).bind decodeInstruction = some (.base (.LD .x30 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1655 (by unfold codeLen; omega)]; rfl
theorem dec_1656 : (image.code[1656]?).bind decodeInstruction = some (.base (.BLT .x30 .x28 (624 : BitVec 13))) := by rw [root_getElem?_eq 1656 (by unfold codeLen; omega)]; rfl
theorem dec_1657 : (image.code[1657]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1657 (by unfold codeLen; omega)]; rfl
theorem dec_1658 : (image.code[1658]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (120 : BitVec 12))) := by rw [root_getElem?_eq 1658 (by unfold codeLen; omega)]; rfl
theorem dec_1659 : (image.code[1659]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x7)) := by rw [root_getElem?_eq 1659 (by unfold codeLen; omega)]; rfl
theorem dec_1660 : (image.code[1660]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1660 (by unfold codeLen; omega)]; rfl
theorem dec_1661 : (image.code[1661]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1661 (by unfold codeLen; omega)]; rfl
theorem dec_1662 : (image.code[1662]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1662 (by unfold codeLen; omega)]; rfl
theorem dec_1663 : (image.code[1663]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1663 (by unfold codeLen; omega)]; rfl
theorem dec_1664 : (image.code[1664]?).bind decodeInstruction = some (.base (.JAL .x1 (2090892 : BitVec 21))) := by rw [root_getElem?_eq 1664 (by unfold codeLen; omega)]; rfl
theorem dec_1665 : (image.code[1665]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1665 (by unfold codeLen; omega)]; rfl
theorem dec_1666 : (image.code[1666]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1666 (by unfold codeLen; omega)]; rfl
theorem dec_1667 : (image.code[1667]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1667 (by unfold codeLen; omega)]; rfl
theorem dec_1668 : (image.code[1668]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1668 (by unfold codeLen; omega)]; rfl
theorem dec_1669 : (image.code[1669]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1669 (by unfold codeLen; omega)]; rfl
theorem dec_1670 : (image.code[1670]?).bind decodeInstruction = some (.base (.LD .x11 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1670 (by unfold codeLen; omega)]; rfl
theorem dec_1671 : (image.code[1671]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1671 (by unfold codeLen; omega)]; rfl
theorem dec_1672 : (image.code[1672]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1672 (by unfold codeLen; omega)]; rfl
theorem dec_1673 : (image.code[1673]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1673 (by unfold codeLen; omega)]; rfl
theorem dec_1674 : (image.code[1674]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (29 : BitVec 12))) := by rw [root_getElem?_eq 1674 (by unfold codeLen; omega)]; rfl
theorem dec_1675 : (image.code[1675]?).bind decodeInstruction = some (.base (.JAL .x1 (2090888 : BitVec 21))) := by rw [root_getElem?_eq 1675 (by unfold codeLen; omega)]; rfl
theorem dec_1676 : (image.code[1676]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1676 (by unfold codeLen; omega)]; rfl
theorem dec_1677 : (image.code[1677]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1677 (by unfold codeLen; omega)]; rfl
theorem dec_1678 : (image.code[1678]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1678 (by unfold codeLen; omega)]; rfl
theorem dec_1679 : (image.code[1679]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (496 : BitVec 12))) := by rw [root_getElem?_eq 1679 (by unfold codeLen; omega)]; rfl
theorem dec_1680 : (image.code[1680]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1680 (by unfold codeLen; omega)]; rfl
theorem dec_1681 : (image.code[1681]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1681 (by unfold codeLen; omega)]; rfl
theorem dec_1682 : (image.code[1682]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1682 (by unfold codeLen; omega)]; rfl
theorem dec_1683 : (image.code[1683]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1683 (by unfold codeLen; omega)]; rfl
theorem dec_1684 : (image.code[1684]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1684 (by unfold codeLen; omega)]; rfl
theorem dec_1685 : (image.code[1685]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (29 : BitVec 12))) := by rw [root_getElem?_eq 1685 (by unfold codeLen; omega)]; rfl
theorem dec_1686 : (image.code[1686]?).bind decodeInstruction = some (.base (.JAL .x1 (2090940 : BitVec 21))) := by rw [root_getElem?_eq 1686 (by unfold codeLen; omega)]; rfl
theorem dec_1687 : (image.code[1687]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1687 (by unfold codeLen; omega)]; rfl
theorem dec_1688 : (image.code[1688]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1688 (by unfold codeLen; omega)]; rfl
theorem dec_1689 : (image.code[1689]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1689 (by unfold codeLen; omega)]; rfl
theorem dec_1690 : (image.code[1690]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1690 (by unfold codeLen; omega)]; rfl
theorem dec_1691 : (image.code[1691]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1691 (by unfold codeLen; omega)]; rfl
theorem dec_1692 : (image.code[1692]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1692 (by unfold codeLen; omega)]; rfl
theorem dec_1693 : (image.code[1693]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1693 (by unfold codeLen; omega)]; rfl
theorem dec_1694 : (image.code[1694]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1694 (by unfold codeLen; omega)]; rfl
theorem dec_1695 : (image.code[1695]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1695 (by unfold codeLen; omega)]; rfl
theorem dec_1696 : (image.code[1696]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1696 (by unfold codeLen; omega)]; rfl
theorem dec_1697 : (image.code[1697]?).bind decodeInstruction = some (.base (.JAL .x1 (2091440 : BitVec 21))) := by rw [root_getElem?_eq 1697 (by unfold codeLen; omega)]; rfl
theorem dec_1698 : (image.code[1698]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1698 (by unfold codeLen; omega)]; rfl
theorem dec_1699 : (image.code[1699]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1699 (by unfold codeLen; omega)]; rfl
theorem dec_1700 : (image.code[1700]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1700 (by unfold codeLen; omega)]; rfl
theorem dec_1701 : (image.code[1701]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1701 (by unfold codeLen; omega)]; rfl
theorem dec_1702 : (image.code[1702]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1702 (by unfold codeLen; omega)]; rfl
theorem dec_1703 : (image.code[1703]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1703 (by unfold codeLen; omega)]; rfl
theorem dec_1704 : (image.code[1704]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (496 : BitVec 12))) := by rw [root_getElem?_eq 1704 (by unfold codeLen; omega)]; rfl
theorem dec_1705 : (image.code[1705]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x7)) := by rw [root_getElem?_eq 1705 (by unfold codeLen; omega)]; rfl
theorem dec_1706 : (image.code[1706]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1706 (by unfold codeLen; omega)]; rfl
theorem dec_1707 : (image.code[1707]?).bind decodeInstruction = some (.base (.JAL .x1 (2090720 : BitVec 21))) := by rw [root_getElem?_eq 1707 (by unfold codeLen; omega)]; rfl
theorem dec_1708 : (image.code[1708]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1708 (by unfold codeLen; omega)]; rfl
theorem dec_1709 : (image.code[1709]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1709 (by unfold codeLen; omega)]; rfl
theorem dec_1710 : (image.code[1710]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1710 (by unfold codeLen; omega)]; rfl
theorem dec_1711 : (image.code[1711]?).bind decodeInstruction = some (.base (.ADD .x6 .x6 .x7)) := by rw [root_getElem?_eq 1711 (by unfold codeLen; omega)]; rfl
theorem dec_1712 : (image.code[1712]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1712 (by unfold codeLen; omega)]; rfl
theorem dec_1713 : (image.code[1713]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x6)) := by rw [root_getElem?_eq 1713 (by unfold codeLen; omega)]; rfl
theorem dec_1714 : (image.code[1714]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1714 (by unfold codeLen; omega)]; rfl
theorem dec_1715 : (image.code[1715]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1715 (by unfold codeLen; omega)]; rfl
theorem dec_1716 : (image.code[1716]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1716 (by unfold codeLen; omega)]; rfl
theorem dec_1717 : (image.code[1717]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1717 (by unfold codeLen; omega)]; rfl
theorem dec_1718 : (image.code[1718]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1718 (by unfold codeLen; omega)]; rfl
theorem dec_1719 : (image.code[1719]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1719 (by unfold codeLen; omega)]; rfl
theorem dec_1720 : (image.code[1720]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1720 (by unfold codeLen; omega)]; rfl
theorem dec_1721 : (image.code[1721]?).bind decodeInstruction = some (.base (.JAL .x1 (2091344 : BitVec 21))) := by rw [root_getElem?_eq 1721 (by unfold codeLen; omega)]; rfl
theorem dec_1722 : (image.code[1722]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1722 (by unfold codeLen; omega)]; rfl
theorem dec_1723 : (image.code[1723]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1723 (by unfold codeLen; omega)]; rfl
theorem dec_1724 : (image.code[1724]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1724 (by unfold codeLen; omega)]; rfl
theorem dec_1725 : (image.code[1725]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1725 (by unfold codeLen; omega)]; rfl
theorem dec_1726 : (image.code[1726]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1726 (by unfold codeLen; omega)]; rfl
theorem dec_1727 : (image.code[1727]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1727 (by unfold codeLen; omega)]; rfl
theorem dec_1728 : (image.code[1728]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (496 : BitVec 12))) := by rw [root_getElem?_eq 1728 (by unfold codeLen; omega)]; rfl
theorem dec_1729 : (image.code[1729]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x7)) := by rw [root_getElem?_eq 1729 (by unfold codeLen; omega)]; rfl
theorem dec_1730 : (image.code[1730]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1730 (by unfold codeLen; omega)]; rfl
theorem dec_1731 : (image.code[1731]?).bind decodeInstruction = some (.base (.JAL .x1 (2090624 : BitVec 21))) := by rw [root_getElem?_eq 1731 (by unfold codeLen; omega)]; rfl
theorem dec_1732 : (image.code[1732]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1732 (by unfold codeLen; omega)]; rfl
theorem dec_1733 : (image.code[1733]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1733 (by unfold codeLen; omega)]; rfl
theorem dec_1734 : (image.code[1734]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1734 (by unfold codeLen; omega)]; rfl
theorem dec_1735 : (image.code[1735]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1735 (by unfold codeLen; omega)]; rfl
theorem dec_1736 : (image.code[1736]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1736 (by unfold codeLen; omega)]; rfl
theorem dec_1737 : (image.code[1737]?).bind decodeInstruction = some (.base (.ADD .x11 .x10 .x18)) := by rw [root_getElem?_eq 1737 (by unfold codeLen; omega)]; rfl
theorem dec_1738 : (image.code[1738]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1738 (by unfold codeLen; omega)]; rfl
theorem dec_1739 : (image.code[1739]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1739 (by unfold codeLen; omega)]; rfl
theorem dec_1740 : (image.code[1740]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1740 (by unfold codeLen; omega)]; rfl
theorem dec_1741 : (image.code[1741]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1741 (by unfold codeLen; omega)]; rfl
theorem dec_1742 : (image.code[1742]?).bind decodeInstruction = some (.base (.JAL .x1 (2090788 : BitVec 21))) := by rw [root_getElem?_eq 1742 (by unfold codeLen; omega)]; rfl
theorem dec_1743 : (image.code[1743]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1743 (by unfold codeLen; omega)]; rfl
theorem dec_1744 : (image.code[1744]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1744 (by unfold codeLen; omega)]; rfl
theorem dec_1745 : (image.code[1745]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x18)) := by rw [root_getElem?_eq 1745 (by unfold codeLen; omega)]; rfl
theorem dec_1746 : (image.code[1746]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1746 (by unfold codeLen; omega)]; rfl
theorem dec_1747 : (image.code[1747]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1747 (by unfold codeLen; omega)]; rfl
theorem dec_1748 : (image.code[1748]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1748 (by unfold codeLen; omega)]; rfl
theorem dec_1749 : (image.code[1749]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1749 (by unfold codeLen; omega)]; rfl
theorem dec_1750 : (image.code[1750]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1750 (by unfold codeLen; omega)]; rfl
theorem dec_1751 : (image.code[1751]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1751 (by unfold codeLen; omega)]; rfl
theorem dec_1752 : (image.code[1752]?).bind decodeInstruction = some (.base (.JAL .x1 (2090868 : BitVec 21))) := by rw [root_getElem?_eq 1752 (by unfold codeLen; omega)]; rfl
theorem dec_1753 : (image.code[1753]?).bind decodeInstruction = some (.base (.BLT .x10 .x0 (200 : BitVec 13))) := by rw [root_getElem?_eq 1753 (by unfold codeLen; omega)]; rfl
theorem dec_1754 : (image.code[1754]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1754 (by unfold codeLen; omega)]; rfl
theorem dec_1755 : (image.code[1755]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1755 (by unfold codeLen; omega)]; rfl
theorem dec_1756 : (image.code[1756]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1756 (by unfold codeLen; omega)]; rfl
theorem dec_1757 : (image.code[1757]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1757 (by unfold codeLen; omega)]; rfl
theorem dec_1758 : (image.code[1758]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1758 (by unfold codeLen; omega)]; rfl
theorem dec_1759 : (image.code[1759]?).bind decodeInstruction = some (.base (.LD .x28 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1759 (by unfold codeLen; omega)]; rfl
theorem dec_1760 : (image.code[1760]?).bind decodeInstruction = some (.base (.SLTU .x28 .x0 .x28)) := by rw [root_getElem?_eq 1760 (by unfold codeLen; omega)]; rfl
theorem dec_1761 : (image.code[1761]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 1761 (by unfold codeLen; omega)]; rfl
theorem dec_1762 : (image.code[1762]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1762 (by unfold codeLen; omega)]; rfl
theorem dec_1763 : (image.code[1763]?).bind decodeInstruction = some (.base (.LD .x30 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1763 (by unfold codeLen; omega)]; rfl
theorem dec_1764 : (image.code[1764]?).bind decodeInstruction = some (.base (.OR .x28 .x28 .x30)) := by rw [root_getElem?_eq 1764 (by unfold codeLen; omega)]; rfl
theorem dec_1765 : (image.code[1765]?).bind decodeInstruction = some (.base (.BEQ .x6 .x0 (32 : BitVec 13))) := by rw [root_getElem?_eq 1765 (by unfold codeLen; omega)]; rfl
theorem dec_1766 : (image.code[1766]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1766 (by unfold codeLen; omega)]; rfl
theorem dec_1767 : (image.code[1767]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 1767 (by unfold codeLen; omega)]; rfl
theorem dec_1768 : (image.code[1768]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 1768 (by unfold codeLen; omega)]; rfl
theorem dec_1769 : (image.code[1769]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1769 (by unfold codeLen; omega)]; rfl
theorem dec_1770 : (image.code[1770]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1770 (by unfold codeLen; omega)]; rfl
theorem dec_1771 : (image.code[1771]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1771 (by unfold codeLen; omega)]; rfl
theorem dec_1772 : (image.code[1772]?).bind decodeInstruction = some (.base (.JAL .x0 (2095764 : BitVec 21))) := by rw [root_getElem?_eq 1772 (by unfold codeLen; omega)]; rfl
theorem dec_1773 : (image.code[1773]?).bind decodeInstruction = some (.base (.BEQ .x28 .x0 (120 : BitVec 13))) := by rw [root_getElem?_eq 1773 (by unfold codeLen; omega)]; rfl
theorem dec_1774 : (image.code[1774]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1774 (by unfold codeLen; omega)]; rfl
theorem dec_1775 : (image.code[1775]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1775 (by unfold codeLen; omega)]; rfl
theorem dec_1776 : (image.code[1776]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1776 (by unfold codeLen; omega)]; rfl
theorem dec_1777 : (image.code[1777]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (112 : BitVec 12))) := by rw [root_getElem?_eq 1777 (by unfold codeLen; omega)]; rfl
theorem dec_1778 : (image.code[1778]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 1778 (by unfold codeLen; omega)]; rfl
theorem dec_1779 : (image.code[1779]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1779 (by unfold codeLen; omega)]; rfl
theorem dec_1780 : (image.code[1780]?).bind decodeInstruction = some (.base (.JAL .x1 (2090636 : BitVec 21))) := by rw [root_getElem?_eq 1780 (by unfold codeLen; omega)]; rfl
theorem dec_1781 : (image.code[1781]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1781 (by unfold codeLen; omega)]; rfl
theorem dec_1782 : (image.code[1782]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1782 (by unfold codeLen; omega)]; rfl
theorem dec_1783 : (image.code[1783]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1783 (by unfold codeLen; omega)]; rfl
theorem dec_1784 : (image.code[1784]?).bind decodeInstruction = some (.base (.LD .x11 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1784 (by unfold codeLen; omega)]; rfl
theorem dec_1785 : (image.code[1785]?).bind decodeInstruction = some (.base (.LD .x11 .x11 (104 : BitVec 12))) := by rw [root_getElem?_eq 1785 (by unfold codeLen; omega)]; rfl
theorem dec_1786 : (image.code[1786]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1786 (by unfold codeLen; omega)]; rfl
theorem dec_1787 : (image.code[1787]?).bind decodeInstruction = some (.base (.JAL .x1 (2090728 : BitVec 21))) := by rw [root_getElem?_eq 1787 (by unfold codeLen; omega)]; rfl
theorem dec_1788 : (image.code[1788]?).bind decodeInstruction = some (.base (.BGE .x10 .x0 (60 : BitVec 13))) := by rw [root_getElem?_eq 1788 (by unfold codeLen; omega)]; rfl
theorem dec_1789 : (image.code[1789]?).bind decodeInstruction = some (.base (.LD .x10 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1789 (by unfold codeLen; omega)]; rfl
theorem dec_1790 : (image.code[1790]?).bind decodeInstruction = some (.base (.LD .x10 .x10 (104 : BitVec 12))) := by rw [root_getElem?_eq 1790 (by unfold codeLen; omega)]; rfl
theorem dec_1791 : (image.code[1791]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1791 (by unfold codeLen; omega)]; rfl
theorem dec_1792 : (image.code[1792]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1792 (by unfold codeLen; omega)]; rfl
theorem dec_1793 : (image.code[1793]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1793 (by unfold codeLen; omega)]; rfl
theorem dec_1794 : (image.code[1794]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1794 (by unfold codeLen; omega)]; rfl
theorem dec_1795 : (image.code[1795]?).bind decodeInstruction = some (.base (.JAL .x1 (2090368 : BitVec 21))) := by rw [root_getElem?_eq 1795 (by unfold codeLen; omega)]; rfl
theorem dec_1796 : (image.code[1796]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1796 (by unfold codeLen; omega)]; rfl
theorem dec_1797 : (image.code[1797]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1797 (by unfold codeLen; omega)]; rfl
theorem dec_1798 : (image.code[1798]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (40 : BitVec 12))) := by rw [root_getElem?_eq 1798 (by unfold codeLen; omega)]; rfl
theorem dec_1799 : (image.code[1799]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (72 : BitVec 12))) := by rw [root_getElem?_eq 1799 (by unfold codeLen; omega)]; rfl
theorem dec_1800 : (image.code[1800]?).bind decodeInstruction = some (.base (.LD .x11 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1800 (by unfold codeLen; omega)]; rfl
theorem dec_1801 : (image.code[1801]?).bind decodeInstruction = some (.base (.LD .x12 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1801 (by unfold codeLen; omega)]; rfl
theorem dec_1802 : (image.code[1802]?).bind decodeInstruction = some (.base (.JAL .x1 (2090340 : BitVec 21))) := by rw [root_getElem?_eq 1802 (by unfold codeLen; omega)]; rfl
theorem dec_1803 : (image.code[1803]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1803 (by unfold codeLen; omega)]; rfl
theorem dec_1804 : (image.code[1804]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1804 (by unfold codeLen; omega)]; rfl
theorem dec_1805 : (image.code[1805]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1805 (by unfold codeLen; omega)]; rfl
theorem dec_1806 : (image.code[1806]?).bind decodeInstruction = some (.base (.SLLI .x29 .x6 (3 : BitVec 6))) := by rw [root_getElem?_eq 1806 (by unfold codeLen; omega)]; rfl
theorem dec_1807 : (image.code[1807]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x29)) := by rw [root_getElem?_eq 1807 (by unfold codeLen; omega)]; rfl
theorem dec_1808 : (image.code[1808]?).bind decodeInstruction = some (.base (.LD .x28 .x7 (0 : BitVec 12))) := by rw [root_getElem?_eq 1808 (by unfold codeLen; omega)]; rfl
theorem dec_1809 : (image.code[1809]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 1809 (by unfold codeLen; omega)]; rfl
theorem dec_1810 : (image.code[1810]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1810 (by unfold codeLen; omega)]; rfl
theorem dec_1811 : (image.code[1811]?).bind decodeInstruction = some (.base (.JAL .x0 (2096496 : BitVec 21))) := by rw [root_getElem?_eq 1811 (by unfold codeLen; omega)]; rfl
theorem dec_1812 : (image.code[1812]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1812 (by unfold codeLen; omega)]; rfl
theorem dec_1813 : (image.code[1813]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1813 (by unfold codeLen; omega)]; rfl
theorem dec_1814 : (image.code[1814]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1814 (by unfold codeLen; omega)]; rfl
theorem dec_1815 : (image.code[1815]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1815 (by unfold codeLen; omega)]; rfl
theorem dec_1816 : (image.code[1816]?).bind decodeInstruction = some (.base (.BGE .x6 .x7 (12 : BitVec 13))) := by rw [root_getElem?_eq 1816 (by unfold codeLen; omega)]; rfl
theorem dec_1817 : (image.code[1817]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (24 : BitVec 12))) := by rw [root_getElem?_eq 1817 (by unfold codeLen; omega)]; rfl
theorem dec_1818 : (image.code[1818]?).bind decodeInstruction = some (.base (.JAL .x0 (2097092 : BitVec 21))) := by rw [root_getElem?_eq 1818 (by unfold codeLen; omega)]; rfl
theorem dec_1819 : (image.code[1819]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (240 : BitVec 12))) := by rw [root_getElem?_eq 1819 (by unfold codeLen; omega)]; rfl
theorem dec_1820 : (image.code[1820]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 1820 (by unfold codeLen; omega)]; rfl
theorem dec_1821 : (image.code[1821]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1821 (by unfold codeLen; omega)]; rfl
theorem dec_1822 : (image.code[1822]?).bind decodeInstruction = some (.base (.MUL .x5 .x10 .x27)) := by rw [root_getElem?_eq 1822 (by unfold codeLen; omega)]; rfl
theorem dec_1823 : (image.code[1823]?).bind decodeInstruction = some (.base (.ADD .x5 .x19 .x5)) := by rw [root_getElem?_eq 1823 (by unfold codeLen; omega)]; rfl
theorem dec_1824 : (image.code[1824]?).bind decodeInstruction = some (.base (.MUL .x6 .x11 .x27)) := by rw [root_getElem?_eq 1824 (by unfold codeLen; omega)]; rfl
theorem dec_1825 : (image.code[1825]?).bind decodeInstruction = some (.base (.ADD .x6 .x19 .x6)) := by rw [root_getElem?_eq 1825 (by unfold codeLen; omega)]; rfl
theorem dec_1826 : (image.code[1826]?).bind decodeInstruction = some (.base (.ADD .x7 .x5 .x27)) := by rw [root_getElem?_eq 1826 (by unfold codeLen; omega)]; rfl
theorem dec_1827 : (image.code[1827]?).bind decodeInstruction = some (.base (.BGE .x5 .x7 (32 : BitVec 13))) := by rw [root_getElem?_eq 1827 (by unfold codeLen; omega)]; rfl
theorem dec_1828 : (image.code[1828]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 1828 (by unfold codeLen; omega)]; rfl
theorem dec_1829 : (image.code[1829]?).bind decodeInstruction = some (.base (.LD .x29 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 1829 (by unfold codeLen; omega)]; rfl
theorem dec_1830 : (image.code[1830]?).bind decodeInstruction = some (.base (.SD .x5 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 1830 (by unfold codeLen; omega)]; rfl
theorem dec_1831 : (image.code[1831]?).bind decodeInstruction = some (.base (.SD .x6 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1831 (by unfold codeLen; omega)]; rfl
theorem dec_1832 : (image.code[1832]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8 : BitVec 12))) := by rw [root_getElem?_eq 1832 (by unfold codeLen; omega)]; rfl
theorem dec_1833 : (image.code[1833]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (8 : BitVec 12))) := by rw [root_getElem?_eq 1833 (by unfold codeLen; omega)]; rfl
theorem dec_1834 : (image.code[1834]?).bind decodeInstruction = some (.base (.JAL .x0 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 1834 (by unfold codeLen; omega)]; rfl
theorem dec_1835 : (image.code[1835]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1835 (by unfold codeLen; omega)]; rfl
theorem dec_1836 : (image.code[1836]?).bind decodeInstruction = some (.base (.SD .x21 .x1 (8 : BitVec 12))) := by rw [root_getElem?_eq 1836 (by unfold codeLen; omega)]; rfl
theorem dec_1837 : (image.code[1837]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (64 : BitVec 12))) := by rw [root_getElem?_eq 1837 (by unfold codeLen; omega)]; rfl
theorem dec_1838 : (image.code[1838]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (72 : BitVec 12))) := by rw [root_getElem?_eq 1838 (by unfold codeLen; omega)]; rfl
theorem dec_1839 : (image.code[1839]?).bind decodeInstruction = some (.base (.SD .x21 .x12 (80 : BitVec 12))) := by rw [root_getElem?_eq 1839 (by unfold codeLen; omega)]; rfl
theorem dec_1840 : (image.code[1840]?).bind decodeInstruction = some (.base (.SD .x21 .x0 (88 : BitVec 12))) := by rw [root_getElem?_eq 1840 (by unfold codeLen; omega)]; rfl
theorem dec_1841 : (image.code[1841]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 1841 (by unfold codeLen; omega)]; rfl
theorem dec_1842 : (image.code[1842]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (252 : BitVec 13))) := by rw [root_getElem?_eq 1842 (by unfold codeLen; omega)]; rfl
theorem dec_1843 : (image.code[1843]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1843 (by unfold codeLen; omega)]; rfl
theorem dec_1844 : (image.code[1844]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x27)) := by rw [root_getElem?_eq 1844 (by unfold codeLen; omega)]; rfl
theorem dec_1845 : (image.code[1845]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 1845 (by unfold codeLen; omega)]; rfl
theorem dec_1846 : (image.code[1846]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x7)) := by rw [root_getElem?_eq 1846 (by unfold codeLen; omega)]; rfl
theorem dec_1847 : (image.code[1847]?).bind decodeInstruction = some (.base (.ADD .x11 .x19 .x6)) := by rw [root_getElem?_eq 1847 (by unfold codeLen; omega)]; rfl
theorem dec_1848 : (image.code[1848]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x7)) := by rw [root_getElem?_eq 1848 (by unfold codeLen; omega)]; rfl
theorem dec_1849 : (image.code[1849]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1849 (by unfold codeLen; omega)]; rfl
theorem dec_1850 : (image.code[1850]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1850 (by unfold codeLen; omega)]; rfl
theorem dec_1851 : (image.code[1851]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1851 (by unfold codeLen; omega)]; rfl
theorem dec_1852 : (image.code[1852]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1852 (by unfold codeLen; omega)]; rfl
theorem dec_1853 : (image.code[1853]?).bind decodeInstruction = some (.base (.JAL .x1 (2090136 : BitVec 21))) := by rw [root_getElem?_eq 1853 (by unfold codeLen; omega)]; rfl
theorem dec_1854 : (image.code[1854]?).bind decodeInstruction = some (.base (.LD .x28 .x21 (80 : BitVec 12))) := by rw [root_getElem?_eq 1854 (by unfold codeLen; omega)]; rfl
theorem dec_1855 : (image.code[1855]?).bind decodeInstruction = some (.base (.BLT .x28 .x0 (96 : BitVec 13))) := by rw [root_getElem?_eq 1855 (by unfold codeLen; omega)]; rfl
theorem dec_1856 : (image.code[1856]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1856 (by unfold codeLen; omega)]; rfl
theorem dec_1857 : (image.code[1857]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1857 (by unfold codeLen; omega)]; rfl
theorem dec_1858 : (image.code[1858]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1858 (by unfold codeLen; omega)]; rfl
theorem dec_1859 : (image.code[1859]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1859 (by unfold codeLen; omega)]; rfl
theorem dec_1860 : (image.code[1860]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1860 (by unfold codeLen; omega)]; rfl
theorem dec_1861 : (image.code[1861]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1861 (by unfold codeLen; omega)]; rfl
theorem dec_1862 : (image.code[1862]?).bind decodeInstruction = some (.base (.ADDI .x12 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1862 (by unfold codeLen; omega)]; rfl
theorem dec_1863 : (image.code[1863]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1863 (by unfold codeLen; omega)]; rfl
theorem dec_1864 : (image.code[1864]?).bind decodeInstruction = some (.base (.JAL .x1 (2092724 : BitVec 21))) := by rw [root_getElem?_eq 1864 (by unfold codeLen; omega)]; rfl
theorem dec_1865 : (image.code[1865]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 1865 (by unfold codeLen; omega)]; rfl
theorem dec_1866 : (image.code[1866]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1866 (by unfold codeLen; omega)]; rfl
theorem dec_1867 : (image.code[1867]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x27)) := by rw [root_getElem?_eq 1867 (by unfold codeLen; omega)]; rfl
theorem dec_1868 : (image.code[1868]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 1868 (by unfold codeLen; omega)]; rfl
theorem dec_1869 : (image.code[1869]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x7)) := by rw [root_getElem?_eq 1869 (by unfold codeLen; omega)]; rfl
theorem dec_1870 : (image.code[1870]?).bind decodeInstruction = some (.base (.ADD .x10 .x19 .x6)) := by rw [root_getElem?_eq 1870 (by unfold codeLen; omega)]; rfl
theorem dec_1871 : (image.code[1871]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1871 (by unfold codeLen; omega)]; rfl
theorem dec_1872 : (image.code[1872]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1872 (by unfold codeLen; omega)]; rfl
theorem dec_1873 : (image.code[1873]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1873 (by unfold codeLen; omega)]; rfl
theorem dec_1874 : (image.code[1874]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1874 (by unfold codeLen; omega)]; rfl
theorem dec_1875 : (image.code[1875]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1875 (by unfold codeLen; omega)]; rfl
theorem dec_1876 : (image.code[1876]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1876 (by unfold codeLen; omega)]; rfl
theorem dec_1877 : (image.code[1877]?).bind decodeInstruction = some (.base (.JAL .x1 (2090176 : BitVec 21))) := by rw [root_getElem?_eq 1877 (by unfold codeLen; omega)]; rfl
theorem dec_1878 : (image.code[1878]?).bind decodeInstruction = some (.base (.JAL .x0 (92 : BitVec 21))) := by rw [root_getElem?_eq 1878 (by unfold codeLen; omega)]; rfl
theorem dec_1879 : (image.code[1879]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x28)) := by rw [root_getElem?_eq 1879 (by unfold codeLen; omega)]; rfl
theorem dec_1880 : (image.code[1880]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1880 (by unfold codeLen; omega)]; rfl
theorem dec_1881 : (image.code[1881]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1881 (by unfold codeLen; omega)]; rfl
theorem dec_1882 : (image.code[1882]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1882 (by unfold codeLen; omega)]; rfl
theorem dec_1883 : (image.code[1883]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1883 (by unfold codeLen; omega)]; rfl
theorem dec_1884 : (image.code[1884]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1884 (by unfold codeLen; omega)]; rfl
theorem dec_1885 : (image.code[1885]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1885 (by unfold codeLen; omega)]; rfl
theorem dec_1886 : (image.code[1886]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1886 (by unfold codeLen; omega)]; rfl
theorem dec_1887 : (image.code[1887]?).bind decodeInstruction = some (.base (.JAL .x1 (2092632 : BitVec 21))) := by rw [root_getElem?_eq 1887 (by unfold codeLen; omega)]; rfl
theorem dec_1888 : (image.code[1888]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 1888 (by unfold codeLen; omega)]; rfl
theorem dec_1889 : (image.code[1889]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1889 (by unfold codeLen; omega)]; rfl
theorem dec_1890 : (image.code[1890]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x27)) := by rw [root_getElem?_eq 1890 (by unfold codeLen; omega)]; rfl
theorem dec_1891 : (image.code[1891]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 1891 (by unfold codeLen; omega)]; rfl
theorem dec_1892 : (image.code[1892]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x7)) := by rw [root_getElem?_eq 1892 (by unfold codeLen; omega)]; rfl
theorem dec_1893 : (image.code[1893]?).bind decodeInstruction = some (.base (.ADD .x10 .x19 .x6)) := by rw [root_getElem?_eq 1893 (by unfold codeLen; omega)]; rfl
theorem dec_1894 : (image.code[1894]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 1894 (by unfold codeLen; omega)]; rfl
theorem dec_1895 : (image.code[1895]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1895 (by unfold codeLen; omega)]; rfl
theorem dec_1896 : (image.code[1896]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1896 (by unfold codeLen; omega)]; rfl
theorem dec_1897 : (image.code[1897]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1897 (by unfold codeLen; omega)]; rfl
theorem dec_1898 : (image.code[1898]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1898 (by unfold codeLen; omega)]; rfl
theorem dec_1899 : (image.code[1899]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1899 (by unfold codeLen; omega)]; rfl
theorem dec_1900 : (image.code[1900]?).bind decodeInstruction = some (.base (.JAL .x1 (2090156 : BitVec 21))) := by rw [root_getElem?_eq 1900 (by unfold codeLen; omega)]; rfl
theorem dec_1901 : (image.code[1901]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (88 : BitVec 12))) := by rw [root_getElem?_eq 1901 (by unfold codeLen; omega)]; rfl
theorem dec_1902 : (image.code[1902]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1902 (by unfold codeLen; omega)]; rfl
theorem dec_1903 : (image.code[1903]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 1903 (by unfold codeLen; omega)]; rfl
theorem dec_1904 : (image.code[1904]?).bind decodeInstruction = some (.base (.JAL .x0 (2096900 : BitVec 21))) := by rw [root_getElem?_eq 1904 (by unfold codeLen; omega)]; rfl
theorem dec_1905 : (image.code[1905]?).bind decodeInstruction = some (.base (.LD .x1 .x21 (8 : BitVec 12))) := by rw [root_getElem?_eq 1905 (by unfold codeLen; omega)]; rfl
theorem dec_1906 : (image.code[1906]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1906 (by unfold codeLen; omega)]; rfl
theorem dec_1907 : (image.code[1907]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1907 (by unfold codeLen; omega)]; rfl
theorem dec_1908 : (image.code[1908]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 1908 (by unfold codeLen; omega)]; rfl
theorem dec_1909 : (image.code[1909]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 1909 (by unfold codeLen; omega)]; rfl
theorem dec_1910 : (image.code[1910]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 1910 (by unfold codeLen; omega)]; rfl
theorem dec_1911 : (image.code[1911]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 1911 (by unfold codeLen; omega)]; rfl
theorem dec_1912 : (image.code[1912]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 1912 (by unfold codeLen; omega)]; rfl
theorem dec_1913 : (image.code[1913]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 1913 (by unfold codeLen; omega)]; rfl
theorem dec_1914 : (image.code[1914]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1914 (by unfold codeLen; omega)]; rfl
theorem dec_1915 : (image.code[1915]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 1915 (by unfold codeLen; omega)]; rfl
theorem dec_1916 : (image.code[1916]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 1916 (by unfold codeLen; omega)]; rfl
theorem dec_1917 : (image.code[1917]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1917 (by unfold codeLen; omega)]; rfl
theorem dec_1918 : (image.code[1918]?).bind decodeInstruction = some (.base (.SD .x5 .x10 (24 : BitVec 12))) := by rw [root_getElem?_eq 1918 (by unfold codeLen; omega)]; rfl
theorem dec_1919 : (image.code[1919]?).bind decodeInstruction = some (.base (.SD .x5 .x11 (32 : BitVec 12))) := by rw [root_getElem?_eq 1919 (by unfold codeLen; omega)]; rfl
theorem dec_1920 : (image.code[1920]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (104 : BitVec 12))) := by rw [root_getElem?_eq 1920 (by unfold codeLen; omega)]; rfl
theorem dec_1921 : (image.code[1921]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (72 : BitVec 12))) := by rw [root_getElem?_eq 1921 (by unfold codeLen; omega)]; rfl
theorem dec_1922 : (image.code[1922]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1922 (by unfold codeLen; omega)]; rfl
theorem dec_1923 : (image.code[1923]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1923 (by unfold codeLen; omega)]; rfl
theorem dec_1924 : (image.code[1924]?).bind decodeInstruction = some (.base (.BGE .x28 .x11 (32 : BitVec 13))) := by rw [root_getElem?_eq 1924 (by unfold codeLen; omega)]; rfl
theorem dec_1925 : (image.code[1925]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 1925 (by unfold codeLen; omega)]; rfl
theorem dec_1926 : (image.code[1926]?).bind decodeInstruction = some (.base (.ADD .x30 .x6 .x29)) := by rw [root_getElem?_eq 1926 (by unfold codeLen; omega)]; rfl
theorem dec_1927 : (image.code[1927]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1927 (by unfold codeLen; omega)]; rfl
theorem dec_1928 : (image.code[1928]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 1928 (by unfold codeLen; omega)]; rfl
theorem dec_1929 : (image.code[1929]?).bind decodeInstruction = some (.base (.SD .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 1929 (by unfold codeLen; omega)]; rfl
theorem dec_1930 : (image.code[1930]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 1930 (by unfold codeLen; omega)]; rfl
theorem dec_1931 : (image.code[1931]?).bind decodeInstruction = some (.base (.JAL .x0 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 1931 (by unfold codeLen; omega)]; rfl
theorem dec_1932 : (image.code[1932]?).bind decodeInstruction = some (.base (.ADDI .x28 .x11 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1932 (by unfold codeLen; omega)]; rfl
theorem dec_1933 : (image.code[1933]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (40 : BitVec 12))) := by rw [root_getElem?_eq 1933 (by unfold codeLen; omega)]; rfl
theorem dec_1934 : (image.code[1934]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1934 (by unfold codeLen; omega)]; rfl
theorem dec_1935 : (image.code[1935]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 1935 (by unfold codeLen; omega)]; rfl
theorem dec_1936 : (image.code[1936]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 1936 (by unfold codeLen; omega)]; rfl
theorem dec_1937 : (image.code[1937]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 1937 (by unfold codeLen; omega)]; rfl
theorem dec_1938 : (image.code[1938]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 1938 (by unfold codeLen; omega)]; rfl
theorem dec_1939 : (image.code[1939]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 1939 (by unfold codeLen; omega)]; rfl
theorem dec_1940 : (image.code[1940]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 1940 (by unfold codeLen; omega)]; rfl
theorem dec_1941 : (image.code[1941]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1941 (by unfold codeLen; omega)]; rfl
theorem dec_1942 : (image.code[1942]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 1942 (by unfold codeLen; omega)]; rfl
theorem dec_1943 : (image.code[1943]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 1943 (by unfold codeLen; omega)]; rfl
theorem dec_1944 : (image.code[1944]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 1944 (by unfold codeLen; omega)]; rfl
theorem dec_1945 : (image.code[1945]?).bind decodeInstruction = some (.base (.BGE .x0 .x28 (236 : BitVec 13))) := by rw [root_getElem?_eq 1945 (by unfold codeLen; omega)]; rfl
theorem dec_1946 : (image.code[1946]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1946 (by unfold codeLen; omega)]; rfl
theorem dec_1947 : (image.code[1947]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 1947 (by unfold codeLen; omega)]; rfl
theorem dec_1948 : (image.code[1948]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 1948 (by unfold codeLen; omega)]; rfl
theorem dec_1949 : (image.code[1949]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 1949 (by unfold codeLen; omega)]; rfl
theorem dec_1950 : (image.code[1950]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 1950 (by unfold codeLen; omega)]; rfl
theorem dec_1951 : (image.code[1951]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 1951 (by unfold codeLen; omega)]; rfl
theorem dec_1952 : (image.code[1952]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 1952 (by unfold codeLen; omega)]; rfl
theorem dec_1953 : (image.code[1953]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1953 (by unfold codeLen; omega)]; rfl
theorem dec_1954 : (image.code[1954]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 1954 (by unfold codeLen; omega)]; rfl
theorem dec_1955 : (image.code[1955]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 1955 (by unfold codeLen; omega)]; rfl
theorem dec_1956 : (image.code[1956]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 1956 (by unfold codeLen; omega)]; rfl
theorem dec_1957 : (image.code[1957]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1957 (by unfold codeLen; omega)]; rfl
theorem dec_1958 : (image.code[1958]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 1958 (by unfold codeLen; omega)]; rfl
theorem dec_1959 : (image.code[1959]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 1959 (by unfold codeLen; omega)]; rfl
theorem dec_1960 : (image.code[1960]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1960 (by unfold codeLen; omega)]; rfl
theorem dec_1961 : (image.code[1961]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (116 : BitVec 13))) := by rw [root_getElem?_eq 1961 (by unfold codeLen; omega)]; rfl
theorem dec_1962 : (image.code[1962]?).bind decodeInstruction = some (.base (.LD .x29 .x30 (4088 : BitVec 12))) := by rw [root_getElem?_eq 1962 (by unfold codeLen; omega)]; rfl
theorem dec_1963 : (image.code[1963]?).bind decodeInstruction = some (.base (.BEQ .x29 .x0 (80 : BitVec 13))) := by rw [root_getElem?_eq 1963 (by unfold codeLen; omega)]; rfl
theorem dec_1964 : (image.code[1964]?).bind decodeInstruction = some (.base (.ADDI .x13 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 1964 (by unfold codeLen; omega)]; rfl
theorem dec_1965 : (image.code[1965]?).bind decodeInstruction = some (.base (.BGE .x13 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 1965 (by unfold codeLen; omega)]; rfl
theorem dec_1966 : (image.code[1966]?).bind decodeInstruction = some (.base (.SUB .x13 .x0 .x13)) := by rw [root_getElem?_eq 1966 (by unfold codeLen; omega)]; rfl
theorem dec_1967 : (image.code[1967]?).bind decodeInstruction = some (.base (.ADDI .x14 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 1967 (by unfold codeLen; omega)]; rfl
theorem dec_1968 : (image.code[1968]?).bind decodeInstruction = some (.base (.BGE .x14 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 1968 (by unfold codeLen; omega)]; rfl
theorem dec_1969 : (image.code[1969]?).bind decodeInstruction = some (.base (.SUB .x14 .x0 .x14)) := by rw [root_getElem?_eq 1969 (by unfold codeLen; omega)]; rfl
theorem dec_1970 : (image.code[1970]?).bind decodeInstruction = some (.base (.BLT .x14 .x13 (52 : BitVec 13))) := by rw [root_getElem?_eq 1970 (by unfold codeLen; omega)]; rfl
theorem dec_1971 : (image.code[1971]?).bind decodeInstruction = some (.base (.DIVU .x12 .x14 .x13)) := by rw [root_getElem?_eq 1971 (by unfold codeLen; omega)]; rfl
theorem dec_1972 : (image.code[1972]?).bind decodeInstruction = some (.base (.XOR .x15 .x31 .x29)) := by rw [root_getElem?_eq 1972 (by unfold codeLen; omega)]; rfl
theorem dec_1973 : (image.code[1973]?).bind decodeInstruction = some (.base (.BGE .x15 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 1973 (by unfold codeLen; omega)]; rfl
theorem dec_1974 : (image.code[1974]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x12)) := by rw [root_getElem?_eq 1974 (by unfold codeLen; omega)]; rfl
theorem dec_1975 : (image.code[1975]?).bind decodeInstruction = some (.base (.MUL .x15 .x12 .x29)) := by rw [root_getElem?_eq 1975 (by unfold codeLen; omega)]; rfl
theorem dec_1976 : (image.code[1976]?).bind decodeInstruction = some (.base (.SUB .x31 .x31 .x15)) := by rw [root_getElem?_eq 1976 (by unfold codeLen; omega)]; rfl
theorem dec_1977 : (image.code[1977]?).bind decodeInstruction = some (.base (.SD .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 1977 (by unfold codeLen; omega)]; rfl
theorem dec_1978 : (image.code[1978]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1978 (by unfold codeLen; omega)]; rfl
theorem dec_1979 : (image.code[1979]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x28)) := by rw [root_getElem?_eq 1979 (by unfold codeLen; omega)]; rfl
theorem dec_1980 : (image.code[1980]?).bind decodeInstruction = some (.base (.ADDI .x10 .x11 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1980 (by unfold codeLen; omega)]; rfl
theorem dec_1981 : (image.code[1981]?).bind decodeInstruction = some (.base (.JAL .x1 (2096572 : BitVec 21))) := by rw [root_getElem?_eq 1981 (by unfold codeLen; omega)]; rfl
theorem dec_1982 : (image.code[1982]?).bind decodeInstruction = some (.base (.JAL .x0 (2097008 : BitVec 21))) := by rw [root_getElem?_eq 1982 (by unfold codeLen; omega)]; rfl
theorem dec_1983 : (image.code[1983]?).bind decodeInstruction = some (.base (.SD .x30 .x31 (4088 : BitVec 12))) := by rw [root_getElem?_eq 1983 (by unfold codeLen; omega)]; rfl
theorem dec_1984 : (image.code[1984]?).bind decodeInstruction = some (.base (.SD .x30 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 1984 (by unfold codeLen; omega)]; rfl
theorem dec_1985 : (image.code[1985]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1985 (by unfold codeLen; omega)]; rfl
theorem dec_1986 : (image.code[1986]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x28)) := by rw [root_getElem?_eq 1986 (by unfold codeLen; omega)]; rfl
theorem dec_1987 : (image.code[1987]?).bind decodeInstruction = some (.base (.ADDI .x10 .x11 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1987 (by unfold codeLen; omega)]; rfl
theorem dec_1988 : (image.code[1988]?).bind decodeInstruction = some (.base (.JAL .x1 (2096488 : BitVec 21))) := by rw [root_getElem?_eq 1988 (by unfold codeLen; omega)]; rfl
theorem dec_1989 : (image.code[1989]?).bind decodeInstruction = some (.base (.JAL .x0 (2096980 : BitVec 21))) := by rw [root_getElem?_eq 1989 (by unfold codeLen; omega)]; rfl
theorem dec_1990 : (image.code[1990]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1990 (by unfold codeLen; omega)]; rfl
theorem dec_1991 : (image.code[1991]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 1991 (by unfold codeLen; omega)]; rfl
theorem dec_1992 : (image.code[1992]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 1992 (by unfold codeLen; omega)]; rfl
theorem dec_1993 : (image.code[1993]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 1993 (by unfold codeLen; omega)]; rfl
theorem dec_1994 : (image.code[1994]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 1994 (by unfold codeLen; omega)]; rfl
theorem dec_1995 : (image.code[1995]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 1995 (by unfold codeLen; omega)]; rfl
theorem dec_1996 : (image.code[1996]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 1996 (by unfold codeLen; omega)]; rfl
theorem dec_1997 : (image.code[1997]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 1997 (by unfold codeLen; omega)]; rfl
theorem dec_1998 : (image.code[1998]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 1998 (by unfold codeLen; omega)]; rfl
theorem dec_1999 : (image.code[1999]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 1999 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
end Submission_Fetch3

section Submission_Fetch4

/-! Decoded RV64IM instruction lemmas [2000..2499]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_2000 : (image.code[2000]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2000 (by unfold codeLen; omega)]; rfl
theorem dec_2001 : (image.code[2001]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2001 (by unfold codeLen; omega)]; rfl
theorem dec_2002 : (image.code[2002]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (40 : BitVec 12))) := by rw [root_getElem?_eq 2002 (by unfold codeLen; omega)]; rfl
theorem dec_2003 : (image.code[2003]?).bind decodeInstruction = some (.base (.JAL .x0 (2096876 : BitVec 21))) := by rw [root_getElem?_eq 2003 (by unfold codeLen; omega)]; rfl
theorem dec_2004 : (image.code[2004]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2004 (by unfold codeLen; omega)]; rfl
theorem dec_2005 : (image.code[2005]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2005 (by unfold codeLen; omega)]; rfl
theorem dec_2006 : (image.code[2006]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2006 (by unfold codeLen; omega)]; rfl
theorem dec_2007 : (image.code[2007]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2007 (by unfold codeLen; omega)]; rfl
theorem dec_2008 : (image.code[2008]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2008 (by unfold codeLen; omega)]; rfl
theorem dec_2009 : (image.code[2009]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2009 (by unfold codeLen; omega)]; rfl
theorem dec_2010 : (image.code[2010]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2010 (by unfold codeLen; omega)]; rfl
theorem dec_2011 : (image.code[2011]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2011 (by unfold codeLen; omega)]; rfl
theorem dec_2012 : (image.code[2012]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2012 (by unfold codeLen; omega)]; rfl
theorem dec_2013 : (image.code[2013]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2013 (by unfold codeLen; omega)]; rfl
theorem dec_2014 : (image.code[2014]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2014 (by unfold codeLen; omega)]; rfl
theorem dec_2015 : (image.code[2015]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2015 (by unfold codeLen; omega)]; rfl
theorem dec_2016 : (image.code[2016]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2016 (by unfold codeLen; omega)]; rfl
theorem dec_2017 : (image.code[2017]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2017 (by unfold codeLen; omega)]; rfl
theorem dec_2018 : (image.code[2018]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2018 (by unfold codeLen; omega)]; rfl
theorem dec_2019 : (image.code[2019]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2019 (by unfold codeLen; omega)]; rfl
theorem dec_2020 : (image.code[2020]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2020 (by unfold codeLen; omega)]; rfl
theorem dec_2021 : (image.code[2021]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2021 (by unfold codeLen; omega)]; rfl
theorem dec_2022 : (image.code[2022]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2022 (by unfold codeLen; omega)]; rfl
theorem dec_2023 : (image.code[2023]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2023 (by unfold codeLen; omega)]; rfl
theorem dec_2024 : (image.code[2024]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2024 (by unfold codeLen; omega)]; rfl
theorem dec_2025 : (image.code[2025]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2025 (by unfold codeLen; omega)]; rfl
theorem dec_2026 : (image.code[2026]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2026 (by unfold codeLen; omega)]; rfl
theorem dec_2027 : (image.code[2027]?).bind decodeInstruction = some (.base (.SD .x5 .x10 (24 : BitVec 12))) := by rw [root_getElem?_eq 2027 (by unfold codeLen; omega)]; rfl
theorem dec_2028 : (image.code[2028]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2028 (by unfold codeLen; omega)]; rfl
theorem dec_2029 : (image.code[2029]?).bind decodeInstruction = some (.base (.SD .x5 .x6 (40 : BitVec 12))) := by rw [root_getElem?_eq 2029 (by unfold codeLen; omega)]; rfl
theorem dec_2030 : (image.code[2030]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2030 (by unfold codeLen; omega)]; rfl
theorem dec_2031 : (image.code[2031]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2031 (by unfold codeLen; omega)]; rfl
theorem dec_2032 : (image.code[2032]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2032 (by unfold codeLen; omega)]; rfl
theorem dec_2033 : (image.code[2033]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2033 (by unfold codeLen; omega)]; rfl
theorem dec_2034 : (image.code[2034]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2034 (by unfold codeLen; omega)]; rfl
theorem dec_2035 : (image.code[2035]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2035 (by unfold codeLen; omega)]; rfl
theorem dec_2036 : (image.code[2036]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2036 (by unfold codeLen; omega)]; rfl
theorem dec_2037 : (image.code[2037]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2037 (by unfold codeLen; omega)]; rfl
theorem dec_2038 : (image.code[2038]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2038 (by unfold codeLen; omega)]; rfl
theorem dec_2039 : (image.code[2039]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2039 (by unfold codeLen; omega)]; rfl
theorem dec_2040 : (image.code[2040]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2040 (by unfold codeLen; omega)]; rfl
theorem dec_2041 : (image.code[2041]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2041 (by unfold codeLen; omega)]; rfl
theorem dec_2042 : (image.code[2042]?).bind decodeInstruction = some (.base (.BGE .x7 .x28 (816 : BitVec 13))) := by rw [root_getElem?_eq 2042 (by unfold codeLen; omega)]; rfl
theorem dec_2043 : (image.code[2043]?).bind decodeInstruction = some (.base (.ADDI .x28 .x7 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2043 (by unfold codeLen; omega)]; rfl
theorem dec_2044 : (image.code[2044]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (48 : BitVec 12))) := by rw [root_getElem?_eq 2044 (by unfold codeLen; omega)]; rfl
theorem dec_2045 : (image.code[2045]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2045 (by unfold codeLen; omega)]; rfl
theorem dec_2046 : (image.code[2046]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2046 (by unfold codeLen; omega)]; rfl
theorem dec_2047 : (image.code[2047]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2047 (by unfold codeLen; omega)]; rfl
theorem dec_2048 : (image.code[2048]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2048 (by unfold codeLen; omega)]; rfl
theorem dec_2049 : (image.code[2049]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2049 (by unfold codeLen; omega)]; rfl
theorem dec_2050 : (image.code[2050]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2050 (by unfold codeLen; omega)]; rfl
theorem dec_2051 : (image.code[2051]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2051 (by unfold codeLen; omega)]; rfl
theorem dec_2052 : (image.code[2052]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2052 (by unfold codeLen; omega)]; rfl
theorem dec_2053 : (image.code[2053]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2053 (by unfold codeLen; omega)]; rfl
theorem dec_2054 : (image.code[2054]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2054 (by unfold codeLen; omega)]; rfl
theorem dec_2055 : (image.code[2055]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2055 (by unfold codeLen; omega)]; rfl
theorem dec_2056 : (image.code[2056]?).bind decodeInstruction = some (.base (.BLT .x28 .x0 (704 : BitVec 13))) := by rw [root_getElem?_eq 2056 (by unfold codeLen; omega)]; rfl
theorem dec_2057 : (image.code[2057]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2057 (by unfold codeLen; omega)]; rfl
theorem dec_2058 : (image.code[2058]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2058 (by unfold codeLen; omega)]; rfl
theorem dec_2059 : (image.code[2059]?).bind decodeInstruction = some (.base (.ADD .x30 .x29 .x7)) := by rw [root_getElem?_eq 2059 (by unfold codeLen; omega)]; rfl
theorem dec_2060 : (image.code[2060]?).bind decodeInstruction = some (.base (.ADD .x31 .x29 .x28)) := by rw [root_getElem?_eq 2060 (by unfold codeLen; omega)]; rfl
theorem dec_2061 : (image.code[2061]?).bind decodeInstruction = some (.base (.ADDI .x14 .x30 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2061 (by unfold codeLen; omega)]; rfl
theorem dec_2062 : (image.code[2062]?).bind decodeInstruction = some (.base (.MUL .x14 .x30 .x14)) := by rw [root_getElem?_eq 2062 (by unfold codeLen; omega)]; rfl
theorem dec_2063 : (image.code[2063]?).bind decodeInstruction = some (.base (.SRLI .x14 .x14 (1 : BitVec 6))) := by rw [root_getElem?_eq 2063 (by unfold codeLen; omega)]; rfl
theorem dec_2064 : (image.code[2064]?).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x31)) := by rw [root_getElem?_eq 2064 (by unfold codeLen; omega)]; rfl
theorem dec_2065 : (image.code[2065]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2065 (by unfold codeLen; omega)]; rfl
theorem dec_2066 : (image.code[2066]?).bind decodeInstruction = some (.base (.MUL .x14 .x14 .x11)) := by rw [root_getElem?_eq 2066 (by unfold codeLen; omega)]; rfl
theorem dec_2067 : (image.code[2067]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x14)) := by rw [root_getElem?_eq 2067 (by unfold codeLen; omega)]; rfl
theorem dec_2068 : (image.code[2068]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2068 (by unfold codeLen; omega)]; rfl
theorem dec_2069 : (image.code[2069]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2069 (by unfold codeLen; omega)]; rfl
theorem dec_2070 : (image.code[2070]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2070 (by unfold codeLen; omega)]; rfl
theorem dec_2071 : (image.code[2071]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (63 : BitVec 12))) := by rw [root_getElem?_eq 2071 (by unfold codeLen; omega)]; rfl
theorem dec_2072 : (image.code[2072]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2072 (by unfold codeLen; omega)]; rfl
theorem dec_2073 : (image.code[2073]?).bind decodeInstruction = some (.base (.JAL .x1 (2091952 : BitVec 21))) := by rw [root_getElem?_eq 2073 (by unfold codeLen; omega)]; rfl
theorem dec_2074 : (image.code[2074]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2074 (by unfold codeLen; omega)]; rfl
theorem dec_2075 : (image.code[2075]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2075 (by unfold codeLen; omega)]; rfl
theorem dec_2076 : (image.code[2076]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2076 (by unfold codeLen; omega)]; rfl
theorem dec_2077 : (image.code[2077]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2077 (by unfold codeLen; omega)]; rfl
theorem dec_2078 : (image.code[2078]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2078 (by unfold codeLen; omega)]; rfl
theorem dec_2079 : (image.code[2079]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2079 (by unfold codeLen; omega)]; rfl
theorem dec_2080 : (image.code[2080]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2080 (by unfold codeLen; omega)]; rfl
theorem dec_2081 : (image.code[2081]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2081 (by unfold codeLen; omega)]; rfl
theorem dec_2082 : (image.code[2082]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2082 (by unfold codeLen; omega)]; rfl
theorem dec_2083 : (image.code[2083]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2083 (by unfold codeLen; omega)]; rfl
theorem dec_2084 : (image.code[2084]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2084 (by unfold codeLen; omega)]; rfl
theorem dec_2085 : (image.code[2085]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 2085 (by unfold codeLen; omega)]; rfl
theorem dec_2086 : (image.code[2086]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (56 : BitVec 12))) := by rw [root_getElem?_eq 2086 (by unfold codeLen; omega)]; rfl
theorem dec_2087 : (image.code[2087]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2087 (by unfold codeLen; omega)]; rfl
theorem dec_2088 : (image.code[2088]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2088 (by unfold codeLen; omega)]; rfl
theorem dec_2089 : (image.code[2089]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2089 (by unfold codeLen; omega)]; rfl
theorem dec_2090 : (image.code[2090]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2090 (by unfold codeLen; omega)]; rfl
theorem dec_2091 : (image.code[2091]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2091 (by unfold codeLen; omega)]; rfl
theorem dec_2092 : (image.code[2092]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2092 (by unfold codeLen; omega)]; rfl
theorem dec_2093 : (image.code[2093]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2093 (by unfold codeLen; omega)]; rfl
theorem dec_2094 : (image.code[2094]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2094 (by unfold codeLen; omega)]; rfl
theorem dec_2095 : (image.code[2095]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2095 (by unfold codeLen; omega)]; rfl
theorem dec_2096 : (image.code[2096]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2096 (by unfold codeLen; omega)]; rfl
theorem dec_2097 : (image.code[2097]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (56 : BitVec 12))) := by rw [root_getElem?_eq 2097 (by unfold codeLen; omega)]; rfl
theorem dec_2098 : (image.code[2098]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2098 (by unfold codeLen; omega)]; rfl
theorem dec_2099 : (image.code[2099]?).bind decodeInstruction = some (.base (.BGE .x29 .x7 (332 : BitVec 13))) := by rw [root_getElem?_eq 2099 (by unfold codeLen; omega)]; rfl
theorem dec_2100 : (image.code[2100]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2100 (by unfold codeLen; omega)]; rfl
theorem dec_2101 : (image.code[2101]?).bind decodeInstruction = some (.base (.SUB .x31 .x30 .x29)) := by rw [root_getElem?_eq 2101 (by unfold codeLen; omega)]; rfl
theorem dec_2102 : (image.code[2102]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 2102 (by unfold codeLen; omega)]; rfl
theorem dec_2103 : (image.code[2103]?).bind decodeInstruction = some (.base (.LD .x15 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 2103 (by unfold codeLen; omega)]; rfl
theorem dec_2104 : (image.code[2104]?).bind decodeInstruction = some (.base (.ADDI .x14 .x31 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2104 (by unfold codeLen; omega)]; rfl
theorem dec_2105 : (image.code[2105]?).bind decodeInstruction = some (.base (.MUL .x14 .x31 .x14)) := by rw [root_getElem?_eq 2105 (by unfold codeLen; omega)]; rfl
theorem dec_2106 : (image.code[2106]?).bind decodeInstruction = some (.base (.SRLI .x14 .x14 (1 : BitVec 6))) := by rw [root_getElem?_eq 2106 (by unfold codeLen; omega)]; rfl
theorem dec_2107 : (image.code[2107]?).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x30)) := by rw [root_getElem?_eq 2107 (by unfold codeLen; omega)]; rfl
theorem dec_2108 : (image.code[2108]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2108 (by unfold codeLen; omega)]; rfl
theorem dec_2109 : (image.code[2109]?).bind decodeInstruction = some (.base (.MUL .x14 .x14 .x11)) := by rw [root_getElem?_eq 2109 (by unfold codeLen; omega)]; rfl
theorem dec_2110 : (image.code[2110]?).bind decodeInstruction = some (.base (.ADD .x11 .x15 .x14)) := by rw [root_getElem?_eq 2110 (by unfold codeLen; omega)]; rfl
theorem dec_2111 : (image.code[2111]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 2111 (by unfold codeLen; omega)]; rfl
theorem dec_2112 : (image.code[2112]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2112 (by unfold codeLen; omega)]; rfl
theorem dec_2113 : (image.code[2113]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2113 (by unfold codeLen; omega)]; rfl
theorem dec_2114 : (image.code[2114]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (63 : BitVec 12))) := by rw [root_getElem?_eq 2114 (by unfold codeLen; omega)]; rfl
theorem dec_2115 : (image.code[2115]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2115 (by unfold codeLen; omega)]; rfl
theorem dec_2116 : (image.code[2116]?).bind decodeInstruction = some (.base (.JAL .x1 (2091780 : BitVec 21))) := by rw [root_getElem?_eq 2116 (by unfold codeLen; omega)]; rfl
theorem dec_2117 : (image.code[2117]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2117 (by unfold codeLen; omega)]; rfl
theorem dec_2118 : (image.code[2118]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2118 (by unfold codeLen; omega)]; rfl
theorem dec_2119 : (image.code[2119]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2119 (by unfold codeLen; omega)]; rfl
theorem dec_2120 : (image.code[2120]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2120 (by unfold codeLen; omega)]; rfl
theorem dec_2121 : (image.code[2121]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2121 (by unfold codeLen; omega)]; rfl
theorem dec_2122 : (image.code[2122]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2122 (by unfold codeLen; omega)]; rfl
theorem dec_2123 : (image.code[2123]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2123 (by unfold codeLen; omega)]; rfl
theorem dec_2124 : (image.code[2124]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2124 (by unfold codeLen; omega)]; rfl
theorem dec_2125 : (image.code[2125]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2125 (by unfold codeLen; omega)]; rfl
theorem dec_2126 : (image.code[2126]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2126 (by unfold codeLen; omega)]; rfl
theorem dec_2127 : (image.code[2127]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2127 (by unfold codeLen; omega)]; rfl
theorem dec_2128 : (image.code[2128]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (56 : BitVec 12))) := by rw [root_getElem?_eq 2128 (by unfold codeLen; omega)]; rfl
theorem dec_2129 : (image.code[2129]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2129 (by unfold codeLen; omega)]; rfl
theorem dec_2130 : (image.code[2130]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 2130 (by unfold codeLen; omega)]; rfl
theorem dec_2131 : (image.code[2131]?).bind decodeInstruction = some (.base (.ADD .x31 .x7 .x28)) := by rw [root_getElem?_eq 2131 (by unfold codeLen; omega)]; rfl
theorem dec_2132 : (image.code[2132]?).bind decodeInstruction = some (.base (.ADDI .x14 .x30 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2132 (by unfold codeLen; omega)]; rfl
theorem dec_2133 : (image.code[2133]?).bind decodeInstruction = some (.base (.MUL .x14 .x30 .x14)) := by rw [root_getElem?_eq 2133 (by unfold codeLen; omega)]; rfl
theorem dec_2134 : (image.code[2134]?).bind decodeInstruction = some (.base (.SRLI .x14 .x14 (1 : BitVec 6))) := by rw [root_getElem?_eq 2134 (by unfold codeLen; omega)]; rfl
theorem dec_2135 : (image.code[2135]?).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x31)) := by rw [root_getElem?_eq 2135 (by unfold codeLen; omega)]; rfl
theorem dec_2136 : (image.code[2136]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2136 (by unfold codeLen; omega)]; rfl
theorem dec_2137 : (image.code[2137]?).bind decodeInstruction = some (.base (.MUL .x14 .x14 .x11)) := by rw [root_getElem?_eq 2137 (by unfold codeLen; omega)]; rfl
theorem dec_2138 : (image.code[2138]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x14)) := by rw [root_getElem?_eq 2138 (by unfold codeLen; omega)]; rfl
theorem dec_2139 : (image.code[2139]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2139 (by unfold codeLen; omega)]; rfl
theorem dec_2140 : (image.code[2140]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2140 (by unfold codeLen; omega)]; rfl
theorem dec_2141 : (image.code[2141]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2141 (by unfold codeLen; omega)]; rfl
theorem dec_2142 : (image.code[2142]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (63 : BitVec 12))) := by rw [root_getElem?_eq 2142 (by unfold codeLen; omega)]; rfl
theorem dec_2143 : (image.code[2143]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2143 (by unfold codeLen; omega)]; rfl
theorem dec_2144 : (image.code[2144]?).bind decodeInstruction = some (.base (.JAL .x1 (2091668 : BitVec 21))) := by rw [root_getElem?_eq 2144 (by unfold codeLen; omega)]; rfl
theorem dec_2145 : (image.code[2145]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2145 (by unfold codeLen; omega)]; rfl
theorem dec_2146 : (image.code[2146]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2146 (by unfold codeLen; omega)]; rfl
theorem dec_2147 : (image.code[2147]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2147 (by unfold codeLen; omega)]; rfl
theorem dec_2148 : (image.code[2148]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (13 : BitVec 12))) := by rw [root_getElem?_eq 2148 (by unfold codeLen; omega)]; rfl
theorem dec_2149 : (image.code[2149]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2149 (by unfold codeLen; omega)]; rfl
theorem dec_2150 : (image.code[2150]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2150 (by unfold codeLen; omega)]; rfl
theorem dec_2151 : (image.code[2151]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 2151 (by unfold codeLen; omega)]; rfl
theorem dec_2152 : (image.code[2152]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 2152 (by unfold codeLen; omega)]; rfl
theorem dec_2153 : (image.code[2153]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 2153 (by unfold codeLen; omega)]; rfl
theorem dec_2154 : (image.code[2154]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2154 (by unfold codeLen; omega)]; rfl
theorem dec_2155 : (image.code[2155]?).bind decodeInstruction = some (.base (.JAL .x1 (2089608 : BitVec 21))) := by rw [root_getElem?_eq 2155 (by unfold codeLen; omega)]; rfl
theorem dec_2156 : (image.code[2156]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2156 (by unfold codeLen; omega)]; rfl
theorem dec_2157 : (image.code[2157]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 2157 (by unfold codeLen; omega)]; rfl
theorem dec_2158 : (image.code[2158]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 2158 (by unfold codeLen; omega)]; rfl
theorem dec_2159 : (image.code[2159]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (496 : BitVec 12))) := by rw [root_getElem?_eq 2159 (by unfold codeLen; omega)]; rfl
theorem dec_2160 : (image.code[2160]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2160 (by unfold codeLen; omega)]; rfl
theorem dec_2161 : (image.code[2161]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2161 (by unfold codeLen; omega)]; rfl
theorem dec_2162 : (image.code[2162]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2162 (by unfold codeLen; omega)]; rfl
theorem dec_2163 : (image.code[2163]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2163 (by unfold codeLen; omega)]; rfl
theorem dec_2164 : (image.code[2164]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2164 (by unfold codeLen; omega)]; rfl
theorem dec_2165 : (image.code[2165]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2165 (by unfold codeLen; omega)]; rfl
theorem dec_2166 : (image.code[2166]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2166 (by unfold codeLen; omega)]; rfl
theorem dec_2167 : (image.code[2167]?).bind decodeInstruction = some (.base (.JAL .x1 (2089016 : BitVec 21))) := by rw [root_getElem?_eq 2167 (by unfold codeLen; omega)]; rfl
theorem dec_2168 : (image.code[2168]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2168 (by unfold codeLen; omega)]; rfl
theorem dec_2169 : (image.code[2169]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2169 (by unfold codeLen; omega)]; rfl
theorem dec_2170 : (image.code[2170]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2170 (by unfold codeLen; omega)]; rfl
theorem dec_2171 : (image.code[2171]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2171 (by unfold codeLen; omega)]; rfl
theorem dec_2172 : (image.code[2172]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2172 (by unfold codeLen; omega)]; rfl
theorem dec_2173 : (image.code[2173]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2173 (by unfold codeLen; omega)]; rfl
theorem dec_2174 : (image.code[2174]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2174 (by unfold codeLen; omega)]; rfl
theorem dec_2175 : (image.code[2175]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2175 (by unfold codeLen; omega)]; rfl
theorem dec_2176 : (image.code[2176]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2176 (by unfold codeLen; omega)]; rfl
theorem dec_2177 : (image.code[2177]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2177 (by unfold codeLen; omega)]; rfl
theorem dec_2178 : (image.code[2178]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (56 : BitVec 12))) := by rw [root_getElem?_eq 2178 (by unfold codeLen; omega)]; rfl
theorem dec_2179 : (image.code[2179]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (1 : BitVec 12))) := by rw [root_getElem?_eq 2179 (by unfold codeLen; omega)]; rfl
theorem dec_2180 : (image.code[2180]?).bind decodeInstruction = some (.base (.SD .x5 .x29 (56 : BitVec 12))) := by rw [root_getElem?_eq 2180 (by unfold codeLen; omega)]; rfl
theorem dec_2181 : (image.code[2181]?).bind decodeInstruction = some (.base (.JAL .x0 (2096776 : BitVec 21))) := by rw [root_getElem?_eq 2181 (by unfold codeLen; omega)]; rfl
theorem dec_2182 : (image.code[2182]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2182 (by unfold codeLen; omega)]; rfl
theorem dec_2183 : (image.code[2183]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2183 (by unfold codeLen; omega)]; rfl
theorem dec_2184 : (image.code[2184]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2184 (by unfold codeLen; omega)]; rfl
theorem dec_2185 : (image.code[2185]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2185 (by unfold codeLen; omega)]; rfl
theorem dec_2186 : (image.code[2186]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2186 (by unfold codeLen; omega)]; rfl
theorem dec_2187 : (image.code[2187]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2187 (by unfold codeLen; omega)]; rfl
theorem dec_2188 : (image.code[2188]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2188 (by unfold codeLen; omega)]; rfl
theorem dec_2189 : (image.code[2189]?).bind decodeInstruction = some (.base (.JAL .x1 (2088872 : BitVec 21))) := by rw [root_getElem?_eq 2189 (by unfold codeLen; omega)]; rfl
theorem dec_2190 : (image.code[2190]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2190 (by unfold codeLen; omega)]; rfl
theorem dec_2191 : (image.code[2191]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2191 (by unfold codeLen; omega)]; rfl
theorem dec_2192 : (image.code[2192]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2192 (by unfold codeLen; omega)]; rfl
theorem dec_2193 : (image.code[2193]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2193 (by unfold codeLen; omega)]; rfl
theorem dec_2194 : (image.code[2194]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2194 (by unfold codeLen; omega)]; rfl
theorem dec_2195 : (image.code[2195]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2195 (by unfold codeLen; omega)]; rfl
theorem dec_2196 : (image.code[2196]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2196 (by unfold codeLen; omega)]; rfl
theorem dec_2197 : (image.code[2197]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2197 (by unfold codeLen; omega)]; rfl
theorem dec_2198 : (image.code[2198]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2198 (by unfold codeLen; omega)]; rfl
theorem dec_2199 : (image.code[2199]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2199 (by unfold codeLen; omega)]; rfl
theorem dec_2200 : (image.code[2200]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2200 (by unfold codeLen; omega)]; rfl
theorem dec_2201 : (image.code[2201]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2201 (by unfold codeLen; omega)]; rfl
theorem dec_2202 : (image.code[2202]?).bind decodeInstruction = some (.base (.ADDI .x30 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2202 (by unfold codeLen; omega)]; rfl
theorem dec_2203 : (image.code[2203]?).bind decodeInstruction = some (.base (.SUB .x31 .x30 .x28)) := by rw [root_getElem?_eq 2203 (by unfold codeLen; omega)]; rfl
theorem dec_2204 : (image.code[2204]?).bind decodeInstruction = some (.base (.SUB .x30 .x30 .x7)) := by rw [root_getElem?_eq 2204 (by unfold codeLen; omega)]; rfl
theorem dec_2205 : (image.code[2205]?).bind decodeInstruction = some (.base (.LD .x15 .x5 (88 : BitVec 12))) := by rw [root_getElem?_eq 2205 (by unfold codeLen; omega)]; rfl
theorem dec_2206 : (image.code[2206]?).bind decodeInstruction = some (.base (.ADDI .x14 .x31 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2206 (by unfold codeLen; omega)]; rfl
theorem dec_2207 : (image.code[2207]?).bind decodeInstruction = some (.base (.MUL .x14 .x31 .x14)) := by rw [root_getElem?_eq 2207 (by unfold codeLen; omega)]; rfl
theorem dec_2208 : (image.code[2208]?).bind decodeInstruction = some (.base (.SRLI .x14 .x14 (1 : BitVec 6))) := by rw [root_getElem?_eq 2208 (by unfold codeLen; omega)]; rfl
theorem dec_2209 : (image.code[2209]?).bind decodeInstruction = some (.base (.ADD .x14 .x14 .x30)) := by rw [root_getElem?_eq 2209 (by unfold codeLen; omega)]; rfl
theorem dec_2210 : (image.code[2210]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2210 (by unfold codeLen; omega)]; rfl
theorem dec_2211 : (image.code[2211]?).bind decodeInstruction = some (.base (.MUL .x14 .x14 .x10)) := by rw [root_getElem?_eq 2211 (by unfold codeLen; omega)]; rfl
theorem dec_2212 : (image.code[2212]?).bind decodeInstruction = some (.base (.ADD .x10 .x15 .x14)) := by rw [root_getElem?_eq 2212 (by unfold codeLen; omega)]; rfl
theorem dec_2213 : (image.code[2213]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2213 (by unfold codeLen; omega)]; rfl
theorem dec_2214 : (image.code[2214]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2214 (by unfold codeLen; omega)]; rfl
theorem dec_2215 : (image.code[2215]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2215 (by unfold codeLen; omega)]; rfl
theorem dec_2216 : (image.code[2216]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (63 : BitVec 12))) := by rw [root_getElem?_eq 2216 (by unfold codeLen; omega)]; rfl
theorem dec_2217 : (image.code[2217]?).bind decodeInstruction = some (.base (.JAL .x1 (2088680 : BitVec 21))) := by rw [root_getElem?_eq 2217 (by unfold codeLen; omega)]; rfl
theorem dec_2218 : (image.code[2218]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2218 (by unfold codeLen; omega)]; rfl
theorem dec_2219 : (image.code[2219]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2219 (by unfold codeLen; omega)]; rfl
theorem dec_2220 : (image.code[2220]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2220 (by unfold codeLen; omega)]; rfl
theorem dec_2221 : (image.code[2221]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2221 (by unfold codeLen; omega)]; rfl
theorem dec_2222 : (image.code[2222]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2222 (by unfold codeLen; omega)]; rfl
theorem dec_2223 : (image.code[2223]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2223 (by unfold codeLen; omega)]; rfl
theorem dec_2224 : (image.code[2224]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2224 (by unfold codeLen; omega)]; rfl
theorem dec_2225 : (image.code[2225]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2225 (by unfold codeLen; omega)]; rfl
theorem dec_2226 : (image.code[2226]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2226 (by unfold codeLen; omega)]; rfl
theorem dec_2227 : (image.code[2227]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2227 (by unfold codeLen; omega)]; rfl
theorem dec_2228 : (image.code[2228]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2228 (by unfold codeLen; omega)]; rfl
theorem dec_2229 : (image.code[2229]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2229 (by unfold codeLen; omega)]; rfl
theorem dec_2230 : (image.code[2230]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (48 : BitVec 12))) := by rw [root_getElem?_eq 2230 (by unfold codeLen; omega)]; rfl
theorem dec_2231 : (image.code[2231]?).bind decodeInstruction = some (.base (.JAL .x0 (2096408 : BitVec 21))) := by rw [root_getElem?_eq 2231 (by unfold codeLen; omega)]; rfl
theorem dec_2232 : (image.code[2232]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2232 (by unfold codeLen; omega)]; rfl
theorem dec_2233 : (image.code[2233]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2233 (by unfold codeLen; omega)]; rfl
theorem dec_2234 : (image.code[2234]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2234 (by unfold codeLen; omega)]; rfl
theorem dec_2235 : (image.code[2235]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2235 (by unfold codeLen; omega)]; rfl
theorem dec_2236 : (image.code[2236]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2236 (by unfold codeLen; omega)]; rfl
theorem dec_2237 : (image.code[2237]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2237 (by unfold codeLen; omega)]; rfl
theorem dec_2238 : (image.code[2238]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2238 (by unfold codeLen; omega)]; rfl
theorem dec_2239 : (image.code[2239]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2239 (by unfold codeLen; omega)]; rfl
theorem dec_2240 : (image.code[2240]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2240 (by unfold codeLen; omega)]; rfl
theorem dec_2241 : (image.code[2241]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2241 (by unfold codeLen; omega)]; rfl
theorem dec_2242 : (image.code[2242]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2242 (by unfold codeLen; omega)]; rfl
theorem dec_2243 : (image.code[2243]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 2243 (by unfold codeLen; omega)]; rfl
theorem dec_2244 : (image.code[2244]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (40 : BitVec 12))) := by rw [root_getElem?_eq 2244 (by unfold codeLen; omega)]; rfl
theorem dec_2245 : (image.code[2245]?).bind decodeInstruction = some (.base (.JAL .x0 (2096292 : BitVec 21))) := by rw [root_getElem?_eq 2245 (by unfold codeLen; omega)]; rfl
theorem dec_2246 : (image.code[2246]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2246 (by unfold codeLen; omega)]; rfl
theorem dec_2247 : (image.code[2247]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2247 (by unfold codeLen; omega)]; rfl
theorem dec_2248 : (image.code[2248]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2248 (by unfold codeLen; omega)]; rfl
theorem dec_2249 : (image.code[2249]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2249 (by unfold codeLen; omega)]; rfl
theorem dec_2250 : (image.code[2250]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2250 (by unfold codeLen; omega)]; rfl
theorem dec_2251 : (image.code[2251]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2251 (by unfold codeLen; omega)]; rfl
theorem dec_2252 : (image.code[2252]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2252 (by unfold codeLen; omega)]; rfl
theorem dec_2253 : (image.code[2253]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2253 (by unfold codeLen; omega)]; rfl
theorem dec_2254 : (image.code[2254]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2254 (by unfold codeLen; omega)]; rfl
theorem dec_2255 : (image.code[2255]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2255 (by unfold codeLen; omega)]; rfl
theorem dec_2256 : (image.code[2256]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 2256 (by unfold codeLen; omega)]; rfl
theorem dec_2257 : (image.code[2257]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2257 (by unfold codeLen; omega)]; rfl
theorem dec_2258 : (image.code[2258]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2258 (by unfold codeLen; omega)]; rfl
theorem dec_2259 : (image.code[2259]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2259 (by unfold codeLen; omega)]; rfl
theorem dec_2260 : (image.code[2260]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2260 (by unfold codeLen; omega)]; rfl
theorem dec_2261 : (image.code[2261]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2261 (by unfold codeLen; omega)]; rfl
theorem dec_2262 : (image.code[2262]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2262 (by unfold codeLen; omega)]; rfl
theorem dec_2263 : (image.code[2263]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2263 (by unfold codeLen; omega)]; rfl
theorem dec_2264 : (image.code[2264]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2264 (by unfold codeLen; omega)]; rfl
theorem dec_2265 : (image.code[2265]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2265 (by unfold codeLen; omega)]; rfl
theorem dec_2266 : (image.code[2266]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2266 (by unfold codeLen; omega)]; rfl
theorem dec_2267 : (image.code[2267]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2267 (by unfold codeLen; omega)]; rfl
theorem dec_2268 : (image.code[2268]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2268 (by unfold codeLen; omega)]; rfl
theorem dec_2269 : (image.code[2269]?).bind decodeInstruction = some (.base (.BGE .x7 .x28 (304 : BitVec 13))) := by rw [root_getElem?_eq 2269 (by unfold codeLen; omega)]; rfl
theorem dec_2270 : (image.code[2270]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 2270 (by unfold codeLen; omega)]; rfl
theorem dec_2271 : (image.code[2271]?).bind decodeInstruction = some (.base (.SLLI .x11 .x9 (1 : BitVec 6))) := by rw [root_getElem?_eq 2271 (by unfold codeLen; omega)]; rfl
theorem dec_2272 : (image.code[2272]?).bind decodeInstruction = some (.base (.JAL .x1 (2088428 : BitVec 21))) := by rw [root_getElem?_eq 2272 (by unfold codeLen; omega)]; rfl
theorem dec_2273 : (image.code[2273]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2273 (by unfold codeLen; omega)]; rfl
theorem dec_2274 : (image.code[2274]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2274 (by unfold codeLen; omega)]; rfl
theorem dec_2275 : (image.code[2275]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2275 (by unfold codeLen; omega)]; rfl
theorem dec_2276 : (image.code[2276]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2276 (by unfold codeLen; omega)]; rfl
theorem dec_2277 : (image.code[2277]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2277 (by unfold codeLen; omega)]; rfl
theorem dec_2278 : (image.code[2278]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2278 (by unfold codeLen; omega)]; rfl
theorem dec_2279 : (image.code[2279]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2279 (by unfold codeLen; omega)]; rfl
theorem dec_2280 : (image.code[2280]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2280 (by unfold codeLen; omega)]; rfl
theorem dec_2281 : (image.code[2281]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2281 (by unfold codeLen; omega)]; rfl
theorem dec_2282 : (image.code[2282]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2282 (by unfold codeLen; omega)]; rfl
theorem dec_2283 : (image.code[2283]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2283 (by unfold codeLen; omega)]; rfl
theorem dec_2284 : (image.code[2284]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (15 : BitVec 12))) := by rw [root_getElem?_eq 2284 (by unfold codeLen; omega)]; rfl
theorem dec_2285 : (image.code[2285]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x18)) := by rw [root_getElem?_eq 2285 (by unfold codeLen; omega)]; rfl
theorem dec_2286 : (image.code[2286]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x29)) := by rw [root_getElem?_eq 2286 (by unfold codeLen; omega)]; rfl
theorem dec_2287 : (image.code[2287]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 2287 (by unfold codeLen; omega)]; rfl
theorem dec_2288 : (image.code[2288]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (496 : BitVec 12))) := by rw [root_getElem?_eq 2288 (by unfold codeLen; omega)]; rfl
theorem dec_2289 : (image.code[2289]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2289 (by unfold codeLen; omega)]; rfl
theorem dec_2290 : (image.code[2290]?).bind decodeInstruction = some (.base (.JAL .x1 (2088388 : BitVec 21))) := by rw [root_getElem?_eq 2290 (by unfold codeLen; omega)]; rfl
theorem dec_2291 : (image.code[2291]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2291 (by unfold codeLen; omega)]; rfl
theorem dec_2292 : (image.code[2292]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2292 (by unfold codeLen; omega)]; rfl
theorem dec_2293 : (image.code[2293]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2293 (by unfold codeLen; omega)]; rfl
theorem dec_2294 : (image.code[2294]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2294 (by unfold codeLen; omega)]; rfl
theorem dec_2295 : (image.code[2295]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2295 (by unfold codeLen; omega)]; rfl
theorem dec_2296 : (image.code[2296]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2296 (by unfold codeLen; omega)]; rfl
theorem dec_2297 : (image.code[2297]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2297 (by unfold codeLen; omega)]; rfl
theorem dec_2298 : (image.code[2298]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2298 (by unfold codeLen; omega)]; rfl
theorem dec_2299 : (image.code[2299]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2299 (by unfold codeLen; omega)]; rfl
theorem dec_2300 : (image.code[2300]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2300 (by unfold codeLen; omega)]; rfl
theorem dec_2301 : (image.code[2301]?).bind decodeInstruction = some (.base (.LD .x29 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2301 (by unfold codeLen; omega)]; rfl
theorem dec_2302 : (image.code[2302]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2302 (by unfold codeLen; omega)]; rfl
theorem dec_2303 : (image.code[2303]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (15 : BitVec 12))) := by rw [root_getElem?_eq 2303 (by unfold codeLen; omega)]; rfl
theorem dec_2304 : (image.code[2304]?).bind decodeInstruction = some (.base (.SUB .x29 .x29 .x7)) := by rw [root_getElem?_eq 2304 (by unfold codeLen; omega)]; rfl
theorem dec_2305 : (image.code[2305]?).bind decodeInstruction = some (.base (.MUL .x29 .x29 .x18)) := by rw [root_getElem?_eq 2305 (by unfold codeLen; omega)]; rfl
theorem dec_2306 : (image.code[2306]?).bind decodeInstruction = some (.base (.ADD .x12 .x23 .x29)) := by rw [root_getElem?_eq 2306 (by unfold codeLen; omega)]; rfl
theorem dec_2307 : (image.code[2307]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2307 (by unfold codeLen; omega)]; rfl
theorem dec_2308 : (image.code[2308]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 2308 (by unfold codeLen; omega)]; rfl
theorem dec_2309 : (image.code[2309]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 2309 (by unfold codeLen; omega)]; rfl
theorem dec_2310 : (image.code[2310]?).bind decodeInstruction = some (.base (.ADDI .x11 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 2310 (by unfold codeLen; omega)]; rfl
theorem dec_2311 : (image.code[2311]?).bind decodeInstruction = some (.base (.JAL .x1 (2089952 : BitVec 21))) := by rw [root_getElem?_eq 2311 (by unfold codeLen; omega)]; rfl
theorem dec_2312 : (image.code[2312]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2312 (by unfold codeLen; omega)]; rfl
theorem dec_2313 : (image.code[2313]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2313 (by unfold codeLen; omega)]; rfl
theorem dec_2314 : (image.code[2314]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2314 (by unfold codeLen; omega)]; rfl
theorem dec_2315 : (image.code[2315]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2315 (by unfold codeLen; omega)]; rfl
theorem dec_2316 : (image.code[2316]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2316 (by unfold codeLen; omega)]; rfl
theorem dec_2317 : (image.code[2317]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2317 (by unfold codeLen; omega)]; rfl
theorem dec_2318 : (image.code[2318]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2318 (by unfold codeLen; omega)]; rfl
theorem dec_2319 : (image.code[2319]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2319 (by unfold codeLen; omega)]; rfl
theorem dec_2320 : (image.code[2320]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2320 (by unfold codeLen; omega)]; rfl
theorem dec_2321 : (image.code[2321]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2321 (by unfold codeLen; omega)]; rfl
theorem dec_2322 : (image.code[2322]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2322 (by unfold codeLen; omega)]; rfl
theorem dec_2323 : (image.code[2323]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x18)) := by rw [root_getElem?_eq 2323 (by unfold codeLen; omega)]; rfl
theorem dec_2324 : (image.code[2324]?).bind decodeInstruction = some (.base (.LD .x10 .x5 (80 : BitVec 12))) := by rw [root_getElem?_eq 2324 (by unfold codeLen; omega)]; rfl
theorem dec_2325 : (image.code[2325]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x7)) := by rw [root_getElem?_eq 2325 (by unfold codeLen; omega)]; rfl
theorem dec_2326 : (image.code[2326]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (4 : BitVec 12))) := by rw [root_getElem?_eq 2326 (by unfold codeLen; omega)]; rfl
theorem dec_2327 : (image.code[2327]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 2327 (by unfold codeLen; omega)]; rfl
theorem dec_2328 : (image.code[2328]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 2328 (by unfold codeLen; omega)]; rfl
theorem dec_2329 : (image.code[2329]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 2329 (by unfold codeLen; omega)]; rfl
theorem dec_2330 : (image.code[2330]?).bind decodeInstruction = some (.base (.JAL .x1 (2088228 : BitVec 21))) := by rw [root_getElem?_eq 2330 (by unfold codeLen; omega)]; rfl
theorem dec_2331 : (image.code[2331]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2331 (by unfold codeLen; omega)]; rfl
theorem dec_2332 : (image.code[2332]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2332 (by unfold codeLen; omega)]; rfl
theorem dec_2333 : (image.code[2333]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2333 (by unfold codeLen; omega)]; rfl
theorem dec_2334 : (image.code[2334]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2334 (by unfold codeLen; omega)]; rfl
theorem dec_2335 : (image.code[2335]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2335 (by unfold codeLen; omega)]; rfl
theorem dec_2336 : (image.code[2336]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2336 (by unfold codeLen; omega)]; rfl
theorem dec_2337 : (image.code[2337]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2337 (by unfold codeLen; omega)]; rfl
theorem dec_2338 : (image.code[2338]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2338 (by unfold codeLen; omega)]; rfl
theorem dec_2339 : (image.code[2339]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2339 (by unfold codeLen; omega)]; rfl
theorem dec_2340 : (image.code[2340]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2340 (by unfold codeLen; omega)]; rfl
theorem dec_2341 : (image.code[2341]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2341 (by unfold codeLen; omega)]; rfl
theorem dec_2342 : (image.code[2342]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1 : BitVec 12))) := by rw [root_getElem?_eq 2342 (by unfold codeLen; omega)]; rfl
theorem dec_2343 : (image.code[2343]?).bind decodeInstruction = some (.base (.SD .x5 .x7 (40 : BitVec 12))) := by rw [root_getElem?_eq 2343 (by unfold codeLen; omega)]; rfl
theorem dec_2344 : (image.code[2344]?).bind decodeInstruction = some (.base (.JAL .x0 (2096804 : BitVec 21))) := by rw [root_getElem?_eq 2344 (by unfold codeLen; omega)]; rfl
theorem dec_2345 : (image.code[2345]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2345 (by unfold codeLen; omega)]; rfl
theorem dec_2346 : (image.code[2346]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2346 (by unfold codeLen; omega)]; rfl
theorem dec_2347 : (image.code[2347]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2347 (by unfold codeLen; omega)]; rfl
theorem dec_2348 : (image.code[2348]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2348 (by unfold codeLen; omega)]; rfl
theorem dec_2349 : (image.code[2349]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2349 (by unfold codeLen; omega)]; rfl
theorem dec_2350 : (image.code[2350]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2350 (by unfold codeLen; omega)]; rfl
theorem dec_2351 : (image.code[2351]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2351 (by unfold codeLen; omega)]; rfl
theorem dec_2352 : (image.code[2352]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2352 (by unfold codeLen; omega)]; rfl
theorem dec_2353 : (image.code[2353]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2353 (by unfold codeLen; omega)]; rfl
theorem dec_2354 : (image.code[2354]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2354 (by unfold codeLen; omega)]; rfl
theorem dec_2355 : (image.code[2355]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2355 (by unfold codeLen; omega)]; rfl
theorem dec_2356 : (image.code[2356]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2356 (by unfold codeLen; omega)]; rfl
theorem dec_2357 : (image.code[2357]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2357 (by unfold codeLen; omega)]; rfl
theorem dec_2358 : (image.code[2358]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2358 (by unfold codeLen; omega)]; rfl
theorem dec_2359 : (image.code[2359]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2359 (by unfold codeLen; omega)]; rfl
theorem dec_2360 : (image.code[2360]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2360 (by unfold codeLen; omega)]; rfl
theorem dec_2361 : (image.code[2361]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2361 (by unfold codeLen; omega)]; rfl
theorem dec_2362 : (image.code[2362]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2362 (by unfold codeLen; omega)]; rfl
theorem dec_2363 : (image.code[2363]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2363 (by unfold codeLen; omega)]; rfl
theorem dec_2364 : (image.code[2364]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2364 (by unfold codeLen; omega)]; rfl
theorem dec_2365 : (image.code[2365]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2365 (by unfold codeLen; omega)]; rfl
theorem dec_2366 : (image.code[2366]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2366 (by unfold codeLen; omega)]; rfl
theorem dec_2367 : (image.code[2367]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2367 (by unfold codeLen; omega)]; rfl
theorem dec_2368 : (image.code[2368]?).bind decodeInstruction = some (.base (.SD .x5 .x10 (24 : BitVec 12))) := by rw [root_getElem?_eq 2368 (by unfold codeLen; omega)]; rfl
theorem dec_2369 : (image.code[2369]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (96 : BitVec 12))) := by rw [root_getElem?_eq 2369 (by unfold codeLen; omega)]; rfl
theorem dec_2370 : (image.code[2370]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (72 : BitVec 12))) := by rw [root_getElem?_eq 2370 (by unfold codeLen; omega)]; rfl
theorem dec_2371 : (image.code[2371]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2371 (by unfold codeLen; omega)]; rfl
theorem dec_2372 : (image.code[2372]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2372 (by unfold codeLen; omega)]; rfl
theorem dec_2373 : (image.code[2373]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2373 (by unfold codeLen; omega)]; rfl
theorem dec_2374 : (image.code[2374]?).bind decodeInstruction = some (.base (.BGE .x28 .x11 (44 : BitVec 13))) := by rw [root_getElem?_eq 2374 (by unfold codeLen; omega)]; rfl
theorem dec_2375 : (image.code[2375]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2375 (by unfold codeLen; omega)]; rfl
theorem dec_2376 : (image.code[2376]?).bind decodeInstruction = some (.base (.SUB .x29 .x29 .x28)) := by rw [root_getElem?_eq 2376 (by unfold codeLen; omega)]; rfl
theorem dec_2377 : (image.code[2377]?).bind decodeInstruction = some (.base (.SLLI .x29 .x29 (3 : BitVec 6))) := by rw [root_getElem?_eq 2377 (by unfold codeLen; omega)]; rfl
theorem dec_2378 : (image.code[2378]?).bind decodeInstruction = some (.base (.ADD .x30 .x6 .x29)) := by rw [root_getElem?_eq 2378 (by unfold codeLen; omega)]; rfl
theorem dec_2379 : (image.code[2379]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 2379 (by unfold codeLen; omega)]; rfl
theorem dec_2380 : (image.code[2380]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 2380 (by unfold codeLen; omega)]; rfl
theorem dec_2381 : (image.code[2381]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 2381 (by unfold codeLen; omega)]; rfl
theorem dec_2382 : (image.code[2382]?).bind decodeInstruction = some (.base (.SD .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2382 (by unfold codeLen; omega)]; rfl
theorem dec_2383 : (image.code[2383]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 2383 (by unfold codeLen; omega)]; rfl
theorem dec_2384 : (image.code[2384]?).bind decodeInstruction = some (.base (.JAL .x0 (2097112 : BitVec 21))) := by rw [root_getElem?_eq 2384 (by unfold codeLen; omega)]; rfl
theorem dec_2385 : (image.code[2385]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2385 (by unfold codeLen; omega)]; rfl
theorem dec_2386 : (image.code[2386]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2386 (by unfold codeLen; omega)]; rfl
theorem dec_2387 : (image.code[2387]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2387 (by unfold codeLen; omega)]; rfl
theorem dec_2388 : (image.code[2388]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2388 (by unfold codeLen; omega)]; rfl
theorem dec_2389 : (image.code[2389]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2389 (by unfold codeLen; omega)]; rfl
theorem dec_2390 : (image.code[2390]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2390 (by unfold codeLen; omega)]; rfl
theorem dec_2391 : (image.code[2391]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2391 (by unfold codeLen; omega)]; rfl
theorem dec_2392 : (image.code[2392]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2392 (by unfold codeLen; omega)]; rfl
theorem dec_2393 : (image.code[2393]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2393 (by unfold codeLen; omega)]; rfl
theorem dec_2394 : (image.code[2394]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2394 (by unfold codeLen; omega)]; rfl
theorem dec_2395 : (image.code[2395]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2395 (by unfold codeLen; omega)]; rfl
theorem dec_2396 : (image.code[2396]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2396 (by unfold codeLen; omega)]; rfl
theorem dec_2397 : (image.code[2397]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2397 (by unfold codeLen; omega)]; rfl
theorem dec_2398 : (image.code[2398]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2398 (by unfold codeLen; omega)]; rfl
theorem dec_2399 : (image.code[2399]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2399 (by unfold codeLen; omega)]; rfl
theorem dec_2400 : (image.code[2400]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 2400 (by unfold codeLen; omega)]; rfl
theorem dec_2401 : (image.code[2401]?).bind decodeInstruction = some (.base (.BGE .x28 .x11 (60 : BitVec 13))) := by rw [root_getElem?_eq 2401 (by unfold codeLen; omega)]; rfl
theorem dec_2402 : (image.code[2402]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 2402 (by unfold codeLen; omega)]; rfl
theorem dec_2403 : (image.code[2403]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 2403 (by unfold codeLen; omega)]; rfl
theorem dec_2404 : (image.code[2404]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 2404 (by unfold codeLen; omega)]; rfl
theorem dec_2405 : (image.code[2405]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (36 : BitVec 13))) := by rw [root_getElem?_eq 2405 (by unfold codeLen; omega)]; rfl
theorem dec_2406 : (image.code[2406]?).bind decodeInstruction = some (.base (.ADDI .x16 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2406 (by unfold codeLen; omega)]; rfl
theorem dec_2407 : (image.code[2407]?).bind decodeInstruction = some (.base (.BGE .x16 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2407 (by unfold codeLen; omega)]; rfl
theorem dec_2408 : (image.code[2408]?).bind decodeInstruction = some (.base (.SUB .x16 .x0 .x16)) := by rw [root_getElem?_eq 2408 (by unfold codeLen; omega)]; rfl
theorem dec_2409 : (image.code[2409]?).bind decodeInstruction = some (.base (.BEQ .x13 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2409 (by unfold codeLen; omega)]; rfl
theorem dec_2410 : (image.code[2410]?).bind decodeInstruction = some (.base (.BGE .x16 .x15 (12 : BitVec 13))) := by rw [root_getElem?_eq 2410 (by unfold codeLen; omega)]; rfl
theorem dec_2411 : (image.code[2411]?).bind decodeInstruction = some (.base (.ADDI .x14 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 2411 (by unfold codeLen; omega)]; rfl
theorem dec_2412 : (image.code[2412]?).bind decodeInstruction = some (.base (.ADDI .x15 .x16 (0 : BitVec 12))) := by rw [root_getElem?_eq 2412 (by unfold codeLen; omega)]; rfl
theorem dec_2413 : (image.code[2413]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (1 : BitVec 12))) := by rw [root_getElem?_eq 2413 (by unfold codeLen; omega)]; rfl
theorem dec_2414 : (image.code[2414]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 2414 (by unfold codeLen; omega)]; rfl
theorem dec_2415 : (image.code[2415]?).bind decodeInstruction = some (.base (.JAL .x0 (2097096 : BitVec 21))) := by rw [root_getElem?_eq 2415 (by unfold codeLen; omega)]; rfl
theorem dec_2416 : (image.code[2416]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 2416 (by unfold codeLen; omega)]; rfl
theorem dec_2417 : (image.code[2417]?).bind decodeInstruction = some (.base (.BLT .x6 .x13 (32 : BitVec 13))) := by rw [root_getElem?_eq 2417 (by unfold codeLen; omega)]; rfl
theorem dec_2418 : (image.code[2418]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 2418 (by unfold codeLen; omega)]; rfl
theorem dec_2419 : (image.code[2419]?).bind decodeInstruction = some (.base (.BEQ .x14 .x6 (260 : BitVec 13))) := by rw [root_getElem?_eq 2419 (by unfold codeLen; omega)]; rfl
theorem dec_2420 : (image.code[2420]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2420 (by unfold codeLen; omega)]; rfl
theorem dec_2421 : (image.code[2421]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x14)) := by rw [root_getElem?_eq 2421 (by unfold codeLen; omega)]; rfl
theorem dec_2422 : (image.code[2422]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x6)) := by rw [root_getElem?_eq 2422 (by unfold codeLen; omega)]; rfl
theorem dec_2423 : (image.code[2423]?).bind decodeInstruction = some (.base (.JAL .x1 (2094748 : BitVec 21))) := by rw [root_getElem?_eq 2423 (by unfold codeLen; omega)]; rfl
theorem dec_2424 : (image.code[2424]?).bind decodeInstruction = some (.base (.JAL .x0 (240 : BitVec 21))) := by rw [root_getElem?_eq 2424 (by unfold codeLen; omega)]; rfl
theorem dec_2425 : (image.code[2425]?).bind decodeInstruction = some (.base (.SD .x5 .x14 (48 : BitVec 12))) := by rw [root_getElem?_eq 2425 (by unfold codeLen; omega)]; rfl
theorem dec_2426 : (image.code[2426]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 2426 (by unfold codeLen; omega)]; rfl
theorem dec_2427 : (image.code[2427]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2427 (by unfold codeLen; omega)]; rfl
theorem dec_2428 : (image.code[2428]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2428 (by unfold codeLen; omega)]; rfl
theorem dec_2429 : (image.code[2429]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2429 (by unfold codeLen; omega)]; rfl
theorem dec_2430 : (image.code[2430]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2430 (by unfold codeLen; omega)]; rfl
theorem dec_2431 : (image.code[2431]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2431 (by unfold codeLen; omega)]; rfl
theorem dec_2432 : (image.code[2432]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2432 (by unfold codeLen; omega)]; rfl
theorem dec_2433 : (image.code[2433]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2433 (by unfold codeLen; omega)]; rfl
theorem dec_2434 : (image.code[2434]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2434 (by unfold codeLen; omega)]; rfl
theorem dec_2435 : (image.code[2435]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2435 (by unfold codeLen; omega)]; rfl
theorem dec_2436 : (image.code[2436]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2436 (by unfold codeLen; omega)]; rfl
theorem dec_2437 : (image.code[2437]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2437 (by unfold codeLen; omega)]; rfl
theorem dec_2438 : (image.code[2438]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 2438 (by unfold codeLen; omega)]; rfl
theorem dec_2439 : (image.code[2439]?).bind decodeInstruction = some (.base (.BGE .x28 .x11 (7976 : BitVec 13))) := by rw [root_getElem?_eq 2439 (by unfold codeLen; omega)]; rfl
theorem dec_2440 : (image.code[2440]?).bind decodeInstruction = some (.base (.LD .x14 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 2440 (by unfold codeLen; omega)]; rfl
theorem dec_2441 : (image.code[2441]?).bind decodeInstruction = some (.base (.BEQ .x28 .x14 (116 : BitVec 13))) := by rw [root_getElem?_eq 2441 (by unfold codeLen; omega)]; rfl
theorem dec_2442 : (image.code[2442]?).bind decodeInstruction = some (.base (.LD .x7 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 2442 (by unfold codeLen; omega)]; rfl
theorem dec_2443 : (image.code[2443]?).bind decodeInstruction = some (.base (.SLLI .x29 .x28 (3 : BitVec 6))) := by rw [root_getElem?_eq 2443 (by unfold codeLen; omega)]; rfl
theorem dec_2444 : (image.code[2444]?).bind decodeInstruction = some (.base (.ADD .x30 .x7 .x29)) := by rw [root_getElem?_eq 2444 (by unfold codeLen; omega)]; rfl
theorem dec_2445 : (image.code[2445]?).bind decodeInstruction = some (.base (.LD .x31 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 2445 (by unfold codeLen; omega)]; rfl
theorem dec_2446 : (image.code[2446]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (96 : BitVec 13))) := by rw [root_getElem?_eq 2446 (by unfold codeLen; omega)]; rfl
theorem dec_2447 : (image.code[2447]?).bind decodeInstruction = some (.base (.SLLI .x29 .x14 (3 : BitVec 6))) := by rw [root_getElem?_eq 2447 (by unfold codeLen; omega)]; rfl
theorem dec_2448 : (image.code[2448]?).bind decodeInstruction = some (.base (.ADD .x15 .x7 .x29)) := by rw [root_getElem?_eq 2448 (by unfold codeLen; omega)]; rfl
theorem dec_2449 : (image.code[2449]?).bind decodeInstruction = some (.base (.LD .x29 .x15 (0 : BitVec 12))) := by rw [root_getElem?_eq 2449 (by unfold codeLen; omega)]; rfl
theorem dec_2450 : (image.code[2450]?).bind decodeInstruction = some (.base (.ADDI .x13 .x29 (0 : BitVec 12))) := by rw [root_getElem?_eq 2450 (by unfold codeLen; omega)]; rfl
theorem dec_2451 : (image.code[2451]?).bind decodeInstruction = some (.base (.BGE .x13 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2451 (by unfold codeLen; omega)]; rfl
theorem dec_2452 : (image.code[2452]?).bind decodeInstruction = some (.base (.SUB .x13 .x0 .x13)) := by rw [root_getElem?_eq 2452 (by unfold codeLen; omega)]; rfl
theorem dec_2453 : (image.code[2453]?).bind decodeInstruction = some (.base (.ADDI .x16 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2453 (by unfold codeLen; omega)]; rfl
theorem dec_2454 : (image.code[2454]?).bind decodeInstruction = some (.base (.BGE .x16 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2454 (by unfold codeLen; omega)]; rfl
theorem dec_2455 : (image.code[2455]?).bind decodeInstruction = some (.base (.SUB .x16 .x0 .x16)) := by rw [root_getElem?_eq 2455 (by unfold codeLen; omega)]; rfl
theorem dec_2456 : (image.code[2456]?).bind decodeInstruction = some (.base (.SRLI .x15 .x13 (1 : BitVec 6))) := by rw [root_getElem?_eq 2456 (by unfold codeLen; omega)]; rfl
theorem dec_2457 : (image.code[2457]?).bind decodeInstruction = some (.base (.ADD .x16 .x16 .x15)) := by rw [root_getElem?_eq 2457 (by unfold codeLen; omega)]; rfl
theorem dec_2458 : (image.code[2458]?).bind decodeInstruction = some (.base (.DIVU .x12 .x16 .x13)) := by rw [root_getElem?_eq 2458 (by unfold codeLen; omega)]; rfl
theorem dec_2459 : (image.code[2459]?).bind decodeInstruction = some (.base (.XOR .x15 .x31 .x29)) := by rw [root_getElem?_eq 2459 (by unfold codeLen; omega)]; rfl
theorem dec_2460 : (image.code[2460]?).bind decodeInstruction = some (.base (.BGE .x15 .x0 (8 : BitVec 13))) := by rw [root_getElem?_eq 2460 (by unfold codeLen; omega)]; rfl
theorem dec_2461 : (image.code[2461]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x12)) := by rw [root_getElem?_eq 2461 (by unfold codeLen; omega)]; rfl
theorem dec_2462 : (image.code[2462]?).bind decodeInstruction = some (.base (.MUL .x15 .x12 .x29)) := by rw [root_getElem?_eq 2462 (by unfold codeLen; omega)]; rfl
theorem dec_2463 : (image.code[2463]?).bind decodeInstruction = some (.base (.SUB .x31 .x31 .x15)) := by rw [root_getElem?_eq 2463 (by unfold codeLen; omega)]; rfl
theorem dec_2464 : (image.code[2464]?).bind decodeInstruction = some (.base (.SD .x30 .x31 (0 : BitVec 12))) := by rw [root_getElem?_eq 2464 (by unfold codeLen; omega)]; rfl
theorem dec_2465 : (image.code[2465]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x12)) := by rw [root_getElem?_eq 2465 (by unfold codeLen; omega)]; rfl
theorem dec_2466 : (image.code[2466]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 2466 (by unfold codeLen; omega)]; rfl
theorem dec_2467 : (image.code[2467]?).bind decodeInstruction = some (.base (.ADD .x10 .x6 .x28)) := by rw [root_getElem?_eq 2467 (by unfold codeLen; omega)]; rfl
theorem dec_2468 : (image.code[2468]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x14)) := by rw [root_getElem?_eq 2468 (by unfold codeLen; omega)]; rfl
theorem dec_2469 : (image.code[2469]?).bind decodeInstruction = some (.base (.JAL .x1 (2094620 : BitVec 21))) := by rw [root_getElem?_eq 2469 (by unfold codeLen; omega)]; rfl
theorem dec_2470 : (image.code[2470]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2470 (by unfold codeLen; omega)]; rfl
theorem dec_2471 : (image.code[2471]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2471 (by unfold codeLen; omega)]; rfl
theorem dec_2472 : (image.code[2472]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2472 (by unfold codeLen; omega)]; rfl
theorem dec_2473 : (image.code[2473]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2473 (by unfold codeLen; omega)]; rfl
theorem dec_2474 : (image.code[2474]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2474 (by unfold codeLen; omega)]; rfl
theorem dec_2475 : (image.code[2475]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2475 (by unfold codeLen; omega)]; rfl
theorem dec_2476 : (image.code[2476]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2476 (by unfold codeLen; omega)]; rfl
theorem dec_2477 : (image.code[2477]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2477 (by unfold codeLen; omega)]; rfl
theorem dec_2478 : (image.code[2478]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2478 (by unfold codeLen; omega)]; rfl
theorem dec_2479 : (image.code[2479]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2479 (by unfold codeLen; omega)]; rfl
theorem dec_2480 : (image.code[2480]?).bind decodeInstruction = some (.base (.LD .x28 .x5 (40 : BitVec 12))) := by rw [root_getElem?_eq 2480 (by unfold codeLen; omega)]; rfl
theorem dec_2481 : (image.code[2481]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (1 : BitVec 12))) := by rw [root_getElem?_eq 2481 (by unfold codeLen; omega)]; rfl
theorem dec_2482 : (image.code[2482]?).bind decodeInstruction = some (.base (.SD .x5 .x28 (40 : BitVec 12))) := by rw [root_getElem?_eq 2482 (by unfold codeLen; omega)]; rfl
theorem dec_2483 : (image.code[2483]?).bind decodeInstruction = some (.base (.JAL .x0 (2096928 : BitVec 21))) := by rw [root_getElem?_eq 2483 (by unfold codeLen; omega)]; rfl
theorem dec_2484 : (image.code[2484]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 2484 (by unfold codeLen; omega)]; rfl
theorem dec_2485 : (image.code[2485]?).bind decodeInstruction = some (.base (.MUL .x6 .x8 .x6)) := by rw [root_getElem?_eq 2485 (by unfold codeLen; omega)]; rfl
theorem dec_2486 : (image.code[2486]?).bind decodeInstruction = some (.base (.SRLI .x6 .x6 (1 : BitVec 6))) := by rw [root_getElem?_eq 2486 (by unfold codeLen; omega)]; rfl
theorem dec_2487 : (image.code[2487]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (504 : BitVec 12))) := by rw [root_getElem?_eq 2487 (by unfold codeLen; omega)]; rfl
theorem dec_2488 : (image.code[2488]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x5)) := by rw [root_getElem?_eq 2488 (by unfold codeLen; omega)]; rfl
theorem dec_2489 : (image.code[2489]?).bind decodeInstruction = some (.base (.ADD .x5 .x26 .x6)) := by rw [root_getElem?_eq 2489 (by unfold codeLen; omega)]; rfl
theorem dec_2490 : (image.code[2490]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (35 : BitVec 12))) := by rw [root_getElem?_eq 2490 (by unfold codeLen; omega)]; rfl
theorem dec_2491 : (image.code[2491]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x18)) := by rw [root_getElem?_eq 2491 (by unfold codeLen; omega)]; rfl
theorem dec_2492 : (image.code[2492]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := by rw [root_getElem?_eq 2492 (by unfold codeLen; omega)]; rfl
theorem dec_2493 : (image.code[2493]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (640 : BitVec 12))) := by rw [root_getElem?_eq 2493 (by unfold codeLen; omega)]; rfl
theorem dec_2494 : (image.code[2494]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (0 : BitVec 12))) := by rw [root_getElem?_eq 2494 (by unfold codeLen; omega)]; rfl
theorem dec_2495 : (image.code[2495]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 2495 (by unfold codeLen; omega)]; rfl
theorem dec_2496 : (image.code[2496]?).bind decodeInstruction = some (.base (.ADDI .x21 .x15 (0 : BitVec 12))) := by rw [root_getElem?_eq 2496 (by unfold codeLen; omega)]; rfl
theorem dec_2497 : (image.code[2497]?).bind decodeInstruction = some (.base (.SD .x21 .x10 (112 : BitVec 12))) := by rw [root_getElem?_eq 2497 (by unfold codeLen; omega)]; rfl
theorem dec_2498 : (image.code[2498]?).bind decodeInstruction = some (.base (.SD .x21 .x11 (120 : BitVec 12))) := by rw [root_getElem?_eq 2498 (by unfold codeLen; omega)]; rfl
theorem dec_2499 : (image.code[2499]?).bind decodeInstruction = some (.base (.SD .x21 .x13 (96 : BitVec 12))) := by rw [root_getElem?_eq 2499 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
end Submission_Fetch4
