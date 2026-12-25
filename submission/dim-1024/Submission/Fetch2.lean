import Submission.Code

/-! Decoded RV64IM instruction lemmas [1000..1499]. -/
namespace HermiteSVP.Gen
open Riscv RiscvZkvm.Rv64

theorem dec_1000 : (image.code[1000]?).bind decodeInstruction = some (.base (.ADD .x11 .x7 .x28)) := by rw [root_getElem?_eq 1000 (by unfold codeLen; omega)]; rfl
theorem dec_1001 : (image.code[1001]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1001 (by unfold codeLen; omega)]; rfl
theorem dec_1002 : (image.code[1002]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (34 : BitVec 12))) := by rw [root_getElem?_eq 1002 (by unfold codeLen; omega)]; rfl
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
theorem dec_1018 : (image.code[1018]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (536 : BitVec 12))) := by rw [root_getElem?_eq 1018 (by unfold codeLen; omega)]; rfl
theorem dec_1019 : (image.code[1019]?).bind decodeInstruction = some (.base (.ADD .x11 .x6 .x7)) := by rw [root_getElem?_eq 1019 (by unfold codeLen; omega)]; rfl
theorem dec_1020 : (image.code[1020]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (27 : BitVec 12))) := by rw [root_getElem?_eq 1020 (by unfold codeLen; omega)]; rfl
theorem dec_1021 : (image.code[1021]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1021 (by unfold codeLen; omega)]; rfl
theorem dec_1022 : (image.code[1022]?).bind decodeInstruction = some (.base (.JAL .x1 (2096156 : BitVec 21))) := by rw [root_getElem?_eq 1022 (by unfold codeLen; omega)]; rfl
theorem dec_1023 : (image.code[1023]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (72 : BitVec 12))) := by rw [root_getElem?_eq 1023 (by unfold codeLen; omega)]; rfl
theorem dec_1024 : (image.code[1024]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x18)) := by rw [root_getElem?_eq 1024 (by unfold codeLen; omega)]; rfl
theorem dec_1025 : (image.code[1025]?).bind decodeInstruction = some (.base (.ADD .x6 .x25 .x6)) := by rw [root_getElem?_eq 1025 (by unfold codeLen; omega)]; rfl
theorem dec_1026 : (image.code[1026]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (528 : BitVec 12))) := by rw [root_getElem?_eq 1026 (by unfold codeLen; omega)]; rfl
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
theorem dec_1051 : (image.code[1051]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (34 : BitVec 12))) := by rw [root_getElem?_eq 1051 (by unfold codeLen; omega)]; rfl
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
theorem dec_1067 : (image.code[1067]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (34 : BitVec 12))) := by rw [root_getElem?_eq 1067 (by unfold codeLen; omega)]; rfl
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
theorem dec_1078 : (image.code[1078]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (34 : BitVec 12))) := by rw [root_getElem?_eq 1078 (by unfold codeLen; omega)]; rfl
theorem dec_1079 : (image.code[1079]?).bind decodeInstruction = some (.base (.ADDI .x18 .x0 (272 : BitVec 12))) := by rw [root_getElem?_eq 1079 (by unfold codeLen; omega)]; rfl
theorem dec_1080 : (image.code[1080]?).bind decodeInstruction = some (.base (.JAL .x1 (2093908 : BitVec 21))) := by rw [root_getElem?_eq 1080 (by unfold codeLen; omega)]; rfl
theorem dec_1081 : (image.code[1081]?).bind decodeInstruction = some (.base (.SLLI .x18 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 1081 (by unfold codeLen; omega)]; rfl
theorem dec_1082 : (image.code[1082]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1082 (by unfold codeLen; omega)]; rfl
theorem dec_1083 : (image.code[1083]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (272 : BitVec 12))) := by rw [root_getElem?_eq 1083 (by unfold codeLen; omega)]; rfl
theorem dec_1084 : (image.code[1084]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 1084 (by unfold codeLen; omega)]; rfl
theorem dec_1085 : (image.code[1085]?).bind decodeInstruction = some (.base (.ADD .x10 .x20 .x6)) := by rw [root_getElem?_eq 1085 (by unfold codeLen; omega)]; rfl
theorem dec_1086 : (image.code[1086]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0 : BitVec 12))) := by rw [root_getElem?_eq 1086 (by unfold codeLen; omega)]; rfl
theorem dec_1087 : (image.code[1087]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1087 (by unfold codeLen; omega)]; rfl
theorem dec_1088 : (image.code[1088]?).bind decodeInstruction = some (.base (.MUL .x12 .x12 .x18)) := by rw [root_getElem?_eq 1088 (by unfold codeLen; omega)]; rfl
theorem dec_1089 : (image.code[1089]?).bind decodeInstruction = some (.base (.ADD .x12 .x22 .x12)) := by rw [root_getElem?_eq 1089 (by unfold codeLen; omega)]; rfl
theorem dec_1090 : (image.code[1090]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (34 : BitVec 12))) := by rw [root_getElem?_eq 1090 (by unfold codeLen; omega)]; rfl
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
theorem dec_1105 : (image.code[1105]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (544 : BitVec 12))) := by rw [root_getElem?_eq 1105 (by unfold codeLen; omega)]; rfl
theorem dec_1106 : (image.code[1106]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x11)) := by rw [root_getElem?_eq 1106 (by unfold codeLen; omega)]; rfl
theorem dec_1107 : (image.code[1107]?).bind decodeInstruction = some (.base (.ADD .x11 .x26 .x7)) := by rw [root_getElem?_eq 1107 (by unfold codeLen; omega)]; rfl
theorem dec_1108 : (image.code[1108]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1108 (by unfold codeLen; omega)]; rfl
theorem dec_1109 : (image.code[1109]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1109 (by unfold codeLen; omega)]; rfl
theorem dec_1110 : (image.code[1110]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1110 (by unfold codeLen; omega)]; rfl
theorem dec_1111 : (image.code[1111]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (68 : BitVec 12))) := by rw [root_getElem?_eq 1111 (by unfold codeLen; omega)]; rfl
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
theorem dec_1123 : (image.code[1123]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1123 (by unfold codeLen; omega)]; rfl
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
theorem dec_1152 : (image.code[1152]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (272 : BitVec 12))) := by rw [root_getElem?_eq 1152 (by unfold codeLen; omega)]; rfl
theorem dec_1153 : (image.code[1153]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 1153 (by unfold codeLen; omega)]; rfl
theorem dec_1154 : (image.code[1154]?).bind decodeInstruction = some (.base (.ADD .x11 .x20 .x6)) := by rw [root_getElem?_eq 1154 (by unfold codeLen; omega)]; rfl
theorem dec_1155 : (image.code[1155]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (34 : BitVec 12))) := by rw [root_getElem?_eq 1155 (by unfold codeLen; omega)]; rfl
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
theorem dec_1181 : (image.code[1181]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (536 : BitVec 12))) := by rw [root_getElem?_eq 1181 (by unfold codeLen; omega)]; rfl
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
theorem dec_1203 : (image.code[1203]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (536 : BitVec 12))) := by rw [root_getElem?_eq 1203 (by unfold codeLen; omega)]; rfl
theorem dec_1204 : (image.code[1204]?).bind decodeInstruction = some (.base (.ADD .x12 .x6 .x7)) := by rw [root_getElem?_eq 1204 (by unfold codeLen; omega)]; rfl
theorem dec_1205 : (image.code[1205]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1205 (by unfold codeLen; omega)]; rfl
theorem dec_1206 : (image.code[1206]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1206 (by unfold codeLen; omega)]; rfl
theorem dec_1207 : (image.code[1207]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1207 (by unfold codeLen; omega)]; rfl
theorem dec_1208 : (image.code[1208]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1208 (by unfold codeLen; omega)]; rfl
theorem dec_1209 : (image.code[1209]?).bind decodeInstruction = some (.base (.JAL .x1 (2092848 : BitVec 21))) := by rw [root_getElem?_eq 1209 (by unfold codeLen; omega)]; rfl
theorem dec_1210 : (image.code[1210]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (14 : BitVec 12))) := by rw [root_getElem?_eq 1210 (by unfold codeLen; omega)]; rfl
theorem dec_1211 : (image.code[1211]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1211 (by unfold codeLen; omega)]; rfl
theorem dec_1212 : (image.code[1212]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1212 (by unfold codeLen; omega)]; rfl
theorem dec_1213 : (image.code[1213]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1000 : BitVec 12))) := by rw [root_getElem?_eq 1213 (by unfold codeLen; omega)]; rfl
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
theorem dec_1230 : (image.code[1230]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (990 : BitVec 12))) := by rw [root_getElem?_eq 1230 (by unfold codeLen; omega)]; rfl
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
theorem dec_1278 : (image.code[1278]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (67 : BitVec 12))) := by rw [root_getElem?_eq 1278 (by unfold codeLen; omega)]; rfl
theorem dec_1279 : (image.code[1279]?).bind decodeInstruction = some (.base (.JAL .x1 (2092400 : BitVec 21))) := by rw [root_getElem?_eq 1279 (by unfold codeLen; omega)]; rfl
theorem dec_1280 : (image.code[1280]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (536 : BitVec 12))) := by rw [root_getElem?_eq 1280 (by unfold codeLen; omega)]; rfl
theorem dec_1281 : (image.code[1281]?).bind decodeInstruction = some (.base (.ADD .x10 .x23 .x5)) := by rw [root_getElem?_eq 1281 (by unfold codeLen; omega)]; rfl
theorem dec_1282 : (image.code[1282]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (15 : BitVec 12))) := by rw [root_getElem?_eq 1282 (by unfold codeLen; omega)]; rfl
theorem dec_1283 : (image.code[1283]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1283 (by unfold codeLen; omega)]; rfl
theorem dec_1284 : (image.code[1284]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1284 (by unfold codeLen; omega)]; rfl
theorem dec_1285 : (image.code[1285]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (27 : BitVec 12))) := by rw [root_getElem?_eq 1285 (by unfold codeLen; omega)]; rfl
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
theorem dec_1297 : (image.code[1297]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (544 : BitVec 12))) := by rw [root_getElem?_eq 1297 (by unfold codeLen; omega)]; rfl
theorem dec_1298 : (image.code[1298]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x10)) := by rw [root_getElem?_eq 1298 (by unfold codeLen; omega)]; rfl
theorem dec_1299 : (image.code[1299]?).bind decodeInstruction = some (.base (.ADD .x10 .x26 .x7)) := by rw [root_getElem?_eq 1299 (by unfold codeLen; omega)]; rfl
theorem dec_1300 : (image.code[1300]?).bind decodeInstruction = some (.base (.MUL .x28 .x5 .x18)) := by rw [root_getElem?_eq 1300 (by unfold codeLen; omega)]; rfl
theorem dec_1301 : (image.code[1301]?).bind decodeInstruction = some (.base (.ADD .x11 .x25 .x28)) := by rw [root_getElem?_eq 1301 (by unfold codeLen; omega)]; rfl
theorem dec_1302 : (image.code[1302]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (94 : BitVec 12))) := by rw [root_getElem?_eq 1302 (by unfold codeLen; omega)]; rfl
theorem dec_1303 : (image.code[1303]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (68 : BitVec 12))) := by rw [root_getElem?_eq 1303 (by unfold codeLen; omega)]; rfl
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
theorem dec_1321 : (image.code[1321]?).bind decodeInstruction = some (.base (.SD .x15 .x10 (112 : BitVec 12))) := by rw [root_getElem?_eq 1321 (by unfold codeLen; omega)]; rfl
theorem dec_1322 : (image.code[1322]?).bind decodeInstruction = some (.base (.SD .x15 .x11 (120 : BitVec 12))) := by rw [root_getElem?_eq 1322 (by unfold codeLen; omega)]; rfl
theorem dec_1323 : (image.code[1323]?).bind decodeInstruction = some (.base (.SD .x15 .x13 (96 : BitVec 12))) := by rw [root_getElem?_eq 1323 (by unfold codeLen; omega)]; rfl
theorem dec_1324 : (image.code[1324]?).bind decodeInstruction = some (.base (.SD .x15 .x14 (104 : BitVec 12))) := by rw [root_getElem?_eq 1324 (by unfold codeLen; omega)]; rfl
theorem dec_1325 : (image.code[1325]?).bind decodeInstruction = some (.base (.ADDI .x8 .x12 (0 : BitVec 12))) := by rw [root_getElem?_eq 1325 (by unfold codeLen; omega)]; rfl
theorem dec_1326 : (image.code[1326]?).bind decodeInstruction = some (.base (.ADDI .x9 .x0 (94 : BitVec 12))) := by rw [root_getElem?_eq 1326 (by unfold codeLen; omega)]; rfl
theorem dec_1327 : (image.code[1327]?).bind decodeInstruction = some (.base (.SLLI .x18 .x9 (3 : BitVec 6))) := by rw [root_getElem?_eq 1327 (by unfold codeLen; omega)]; rfl
theorem dec_1328 : (image.code[1328]?).bind decodeInstruction = some (.base (.ADDI .x21 .x15 (0 : BitVec 12))) := by rw [root_getElem?_eq 1328 (by unfold codeLen; omega)]; rfl
theorem dec_1329 : (image.code[1329]?).bind decodeInstruction = some (.base (.ADDI .x22 .x21 (256 : BitVec 12))) := by rw [root_getElem?_eq 1329 (by unfold codeLen; omega)]; rfl
theorem dec_1330 : (image.code[1330]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (21 : BitVec 12))) := by rw [root_getElem?_eq 1330 (by unfold codeLen; omega)]; rfl
theorem dec_1331 : (image.code[1331]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x18)) := by rw [root_getElem?_eq 1331 (by unfold codeLen; omega)]; rfl
theorem dec_1332 : (image.code[1332]?).bind decodeInstruction = some (.base (.ADD .x19 .x22 .x5)) := by rw [root_getElem?_eq 1332 (by unfold codeLen; omega)]; rfl
theorem dec_1333 : (image.code[1333]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 1333 (by unfold codeLen; omega)]; rfl
theorem dec_1334 : (image.code[1334]?).bind decodeInstruction = some (.base (.MUL .x27 .x8 .x5)) := by rw [root_getElem?_eq 1334 (by unfold codeLen; omega)]; rfl
theorem dec_1335 : (image.code[1335]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x27)) := by rw [root_getElem?_eq 1335 (by unfold codeLen; omega)]; rfl
theorem dec_1336 : (image.code[1336]?).bind decodeInstruction = some (.base (.ADD .x20 .x19 .x5)) := by rw [root_getElem?_eq 1336 (by unfold codeLen; omega)]; rfl
theorem dec_1337 : (image.code[1337]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (272 : BitVec 12))) := by rw [root_getElem?_eq 1337 (by unfold codeLen; omega)]; rfl
theorem dec_1338 : (image.code[1338]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x5)) := by rw [root_getElem?_eq 1338 (by unfold codeLen; omega)]; rfl
theorem dec_1339 : (image.code[1339]?).bind decodeInstruction = some (.base (.ADD .x23 .x20 .x5)) := by rw [root_getElem?_eq 1339 (by unfold codeLen; omega)]; rfl
theorem dec_1340 : (image.code[1340]?).bind decodeInstruction = some (.base (.MUL .x5 .x8 .x18)) := by rw [root_getElem?_eq 1340 (by unfold codeLen; omega)]; rfl
theorem dec_1341 : (image.code[1341]?).bind decodeInstruction = some (.base (.ADD .x24 .x23 .x5)) := by rw [root_getElem?_eq 1341 (by unfold codeLen; omega)]; rfl
theorem dec_1342 : (image.code[1342]?).bind decodeInstruction = some (.base (.ADD .x25 .x24 .x5)) := by rw [root_getElem?_eq 1342 (by unfold codeLen; omega)]; rfl
theorem dec_1343 : (image.code[1343]?).bind decodeInstruction = some (.base (.ADD .x26 .x25 .x5)) := by rw [root_getElem?_eq 1343 (by unfold codeLen; omega)]; rfl
theorem dec_1344 : (image.code[1344]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (20 : BitVec 12))) := by rw [root_getElem?_eq 1344 (by unfold codeLen; omega)]; rfl
theorem dec_1345 : (image.code[1345]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1345 (by unfold codeLen; omega)]; rfl
theorem dec_1346 : (image.code[1346]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1346 (by unfold codeLen; omega)]; rfl
theorem dec_1347 : (image.code[1347]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1347 (by unfold codeLen; omega)]; rfl
theorem dec_1348 : (image.code[1348]?).bind decodeInstruction = some (.base (.ADDI .x12 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1348 (by unfold codeLen; omega)]; rfl
theorem dec_1349 : (image.code[1349]?).bind decodeInstruction = some (.base (.JAL .x1 (2092192 : BitVec 21))) := by rw [root_getElem?_eq 1349 (by unfold codeLen; omega)]; rfl
theorem dec_1350 : (image.code[1350]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1350 (by unfold codeLen; omega)]; rfl
theorem dec_1351 : (image.code[1351]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1351 (by unfold codeLen; omega)]; rfl
theorem dec_1352 : (image.code[1352]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1352 (by unfold codeLen; omega)]; rfl
theorem dec_1353 : (image.code[1353]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (116 : BitVec 13))) := by rw [root_getElem?_eq 1353 (by unfold codeLen; omega)]; rfl
theorem dec_1354 : (image.code[1354]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1354 (by unfold codeLen; omega)]; rfl
theorem dec_1355 : (image.code[1355]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (232 : BitVec 12))) := by rw [root_getElem?_eq 1355 (by unfold codeLen; omega)]; rfl
theorem dec_1356 : (image.code[1356]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1356 (by unfold codeLen; omega)]; rfl
theorem dec_1357 : (image.code[1357]?).bind decodeInstruction = some (.base (.BGE .x6 .x8 (84 : BitVec 13))) := by rw [root_getElem?_eq 1357 (by unfold codeLen; omega)]; rfl
theorem dec_1358 : (image.code[1358]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1358 (by unfold codeLen; omega)]; rfl
theorem dec_1359 : (image.code[1359]?).bind decodeInstruction = some (.base (.MUL .x7 .x6 .x8)) := by rw [root_getElem?_eq 1359 (by unfold codeLen; omega)]; rfl
theorem dec_1360 : (image.code[1360]?).bind decodeInstruction = some (.base (.ADD .x7 .x7 .x5)) := by rw [root_getElem?_eq 1360 (by unfold codeLen; omega)]; rfl
theorem dec_1361 : (image.code[1361]?).bind decodeInstruction = some (.base (.LD .x12 .x21 (96 : BitVec 12))) := by rw [root_getElem?_eq 1361 (by unfold codeLen; omega)]; rfl
theorem dec_1362 : (image.code[1362]?).bind decodeInstruction = some (.base (.SLLI .x28 .x12 (3 : BitVec 6))) := by rw [root_getElem?_eq 1362 (by unfold codeLen; omega)]; rfl
theorem dec_1363 : (image.code[1363]?).bind decodeInstruction = some (.base (.MUL .x7 .x7 .x28)) := by rw [root_getElem?_eq 1363 (by unfold codeLen; omega)]; rfl
theorem dec_1364 : (image.code[1364]?).bind decodeInstruction = some (.base (.LD .x28 .x21 (112 : BitVec 12))) := by rw [root_getElem?_eq 1364 (by unfold codeLen; omega)]; rfl
theorem dec_1365 : (image.code[1365]?).bind decodeInstruction = some (.base (.ADDI .x28 .x28 (8 : BitVec 12))) := by rw [root_getElem?_eq 1365 (by unfold codeLen; omega)]; rfl
theorem dec_1366 : (image.code[1366]?).bind decodeInstruction = some (.base (.ADD .x11 .x28 .x7)) := by rw [root_getElem?_eq 1366 (by unfold codeLen; omega)]; rfl
theorem dec_1367 : (image.code[1367]?).bind decodeInstruction = some (.base (.MUL .x7 .x5 .x27)) := by rw [root_getElem?_eq 1367 (by unfold codeLen; omega)]; rfl
theorem dec_1368 : (image.code[1368]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x7)) := by rw [root_getElem?_eq 1368 (by unfold codeLen; omega)]; rfl
theorem dec_1369 : (image.code[1369]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 1369 (by unfold codeLen; omega)]; rfl
theorem dec_1370 : (image.code[1370]?).bind decodeInstruction = some (.base (.MUL .x28 .x6 .x28)) := by rw [root_getElem?_eq 1370 (by unfold codeLen; omega)]; rfl
theorem dec_1371 : (image.code[1371]?).bind decodeInstruction = some (.base (.ADD .x10 .x7 .x28)) := by rw [root_getElem?_eq 1371 (by unfold codeLen; omega)]; rfl
theorem dec_1372 : (image.code[1372]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1372 (by unfold codeLen; omega)]; rfl
theorem dec_1373 : (image.code[1373]?).bind decodeInstruction = some (.base (.JAL .x1 (2094752 : BitVec 21))) := by rw [root_getElem?_eq 1373 (by unfold codeLen; omega)]; rfl
theorem dec_1374 : (image.code[1374]?).bind decodeInstruction = some (.base (.LD .x6 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1374 (by unfold codeLen; omega)]; rfl
theorem dec_1375 : (image.code[1375]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (1 : BitVec 12))) := by rw [root_getElem?_eq 1375 (by unfold codeLen; omega)]; rfl
theorem dec_1376 : (image.code[1376]?).bind decodeInstruction = some (.base (.SD .x21 .x6 (232 : BitVec 12))) := by rw [root_getElem?_eq 1376 (by unfold codeLen; omega)]; rfl
theorem dec_1377 : (image.code[1377]?).bind decodeInstruction = some (.base (.JAL .x0 (2097068 : BitVec 21))) := by rw [root_getElem?_eq 1377 (by unfold codeLen; omega)]; rfl
theorem dec_1378 : (image.code[1378]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (64 : BitVec 12))) := by rw [root_getElem?_eq 1378 (by unfold codeLen; omega)]; rfl
theorem dec_1379 : (image.code[1379]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1379 (by unfold codeLen; omega)]; rfl
theorem dec_1380 : (image.code[1380]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (64 : BitVec 12))) := by rw [root_getElem?_eq 1380 (by unfold codeLen; omega)]; rfl
theorem dec_1381 : (image.code[1381]?).bind decodeInstruction = some (.base (.JAL .x0 (2097036 : BitVec 21))) := by rw [root_getElem?_eq 1381 (by unfold codeLen; omega)]; rfl
theorem dec_1382 : (image.code[1382]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1382 (by unfold codeLen; omega)]; rfl
theorem dec_1383 : (image.code[1383]?).bind decodeInstruction = some (.base (.BLT .x8 .x5 (8 : BitVec 13))) := by rw [root_getElem?_eq 1383 (by unfold codeLen; omega)]; rfl
theorem dec_1384 : (image.code[1384]?).bind decodeInstruction = some (.base (.JAL .x1 (88 : BitVec 21))) := by rw [root_getElem?_eq 1384 (by unfold codeLen; omega)]; rfl
theorem dec_1385 : (image.code[1385]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1385 (by unfold codeLen; omega)]; rfl
theorem dec_1386 : (image.code[1386]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1386 (by unfold codeLen; omega)]; rfl
theorem dec_1387 : (image.code[1387]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1387 (by unfold codeLen; omega)]; rfl
theorem dec_1388 : (image.code[1388]?).bind decodeInstruction = some (.base (.BGE .x5 .x8 (60 : BitVec 13))) := by rw [root_getElem?_eq 1388 (by unfold codeLen; omega)]; rfl
theorem dec_1389 : (image.code[1389]?).bind decodeInstruction = some (.base (.LD .x13 .x21 (104 : BitVec 12))) := by rw [root_getElem?_eq 1389 (by unfold codeLen; omega)]; rfl
theorem dec_1390 : (image.code[1390]?).bind decodeInstruction = some (.base (.SLLI .x6 .x13 (3 : BitVec 6))) := by rw [root_getElem?_eq 1390 (by unfold codeLen; omega)]; rfl
theorem dec_1391 : (image.code[1391]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 1391 (by unfold codeLen; omega)]; rfl
theorem dec_1392 : (image.code[1392]?).bind decodeInstruction = some (.base (.LD .x7 .x21 (120 : BitVec 12))) := by rw [root_getElem?_eq 1392 (by unfold codeLen; omega)]; rfl
theorem dec_1393 : (image.code[1393]?).bind decodeInstruction = some (.base (.ADD .x10 .x7 .x6)) := by rw [root_getElem?_eq 1393 (by unfold codeLen; omega)]; rfl
theorem dec_1394 : (image.code[1394]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (72 : BitVec 12))) := by rw [root_getElem?_eq 1394 (by unfold codeLen; omega)]; rfl
theorem dec_1395 : (image.code[1395]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x6)) := by rw [root_getElem?_eq 1395 (by unfold codeLen; omega)]; rfl
theorem dec_1396 : (image.code[1396]?).bind decodeInstruction = some (.base (.ADD .x11 .x19 .x6)) := by rw [root_getElem?_eq 1396 (by unfold codeLen; omega)]; rfl
theorem dec_1397 : (image.code[1397]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (9 : BitVec 12))) := by rw [root_getElem?_eq 1397 (by unfold codeLen; omega)]; rfl
theorem dec_1398 : (image.code[1398]?).bind decodeInstruction = some (.base (.JAL .x1 (2094652 : BitVec 21))) := by rw [root_getElem?_eq 1398 (by unfold codeLen; omega)]; rfl
theorem dec_1399 : (image.code[1399]?).bind decodeInstruction = some (.base (.LD .x5 .x21 (232 : BitVec 12))) := by rw [root_getElem?_eq 1399 (by unfold codeLen; omega)]; rfl
theorem dec_1400 : (image.code[1400]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1400 (by unfold codeLen; omega)]; rfl
theorem dec_1401 : (image.code[1401]?).bind decodeInstruction = some (.base (.SD .x21 .x5 (232 : BitVec 12))) := by rw [root_getElem?_eq 1401 (by unfold codeLen; omega)]; rfl
theorem dec_1402 : (image.code[1402]?).bind decodeInstruction = some (.base (.JAL .x0 (2097092 : BitVec 21))) := by rw [root_getElem?_eq 1402 (by unfold codeLen; omega)]; rfl
theorem dec_1403 : (image.code[1403]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1403 (by unfold codeLen; omega)]; rfl
theorem dec_1404 : (image.code[1404]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0 : BitVec 12))) := by rw [root_getElem?_eq 1404 (by unfold codeLen; omega)]; rfl
theorem dec_1405 : (image.code[1405]?).bind decodeInstruction = some (.base .ECALL) := by rw [root_getElem?_eq 1405 (by unfold codeLen; omega)]; rfl
theorem dec_1406 : (image.code[1406]?).bind decodeInstruction = some (.base (.JAL .x30 (156 : BitVec 21))) := by rw [root_getElem?_eq 1406 (by unfold codeLen; omega)]; rfl
theorem dec_1407 : (image.code[1407]?).bind decodeInstruction = some (.base (.SD .x28 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1407 (by unfold codeLen; omega)]; rfl
theorem dec_1408 : (image.code[1408]?).bind decodeInstruction = some (.base (.JAL .x1 (2095388 : BitVec 21))) := by rw [root_getElem?_eq 1408 (by unfold codeLen; omega)]; rfl
theorem dec_1409 : (image.code[1409]?).bind decodeInstruction = some (.base (.JAL .x30 (144 : BitVec 21))) := by rw [root_getElem?_eq 1409 (by unfold codeLen; omega)]; rfl
theorem dec_1410 : (image.code[1410]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (16 : BitVec 12))) := by rw [root_getElem?_eq 1410 (by unfold codeLen; omega)]; rfl
theorem dec_1411 : (image.code[1411]?).bind decodeInstruction = some (.base (.JAL .x30 (136 : BitVec 21))) := by rw [root_getElem?_eq 1411 (by unfold codeLen; omega)]; rfl
theorem dec_1412 : (image.code[1412]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (16 : BitVec 12))) := by rw [root_getElem?_eq 1412 (by unfold codeLen; omega)]; rfl
theorem dec_1413 : (image.code[1413]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (1450 : BitVec 12))) := by rw [root_getElem?_eq 1413 (by unfold codeLen; omega)]; rfl
theorem dec_1414 : (image.code[1414]?).bind decodeInstruction = some (.base (.BGE .x5 .x6 (112 : BitVec 13))) := by rw [root_getElem?_eq 1414 (by unfold codeLen; omega)]; rfl
theorem dec_1415 : (image.code[1415]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (24 : BitVec 12))) := by rw [root_getElem?_eq 1415 (by unfold codeLen; omega)]; rfl
theorem dec_1416 : (image.code[1416]?).bind decodeInstruction = some (.base (.JAL .x30 (116 : BitVec 21))) := by rw [root_getElem?_eq 1416 (by unfold codeLen; omega)]; rfl
theorem dec_1417 : (image.code[1417]?).bind decodeInstruction = some (.base (.LD .x10 .x28 (24 : BitVec 12))) := by rw [root_getElem?_eq 1417 (by unfold codeLen; omega)]; rfl
theorem dec_1418 : (image.code[1418]?).bind decodeInstruction = some (.base (.ADDI .x6 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1418 (by unfold codeLen; omega)]; rfl
theorem dec_1419 : (image.code[1419]?).bind decodeInstruction = some (.base (.BGE .x10 .x6 (72 : BitVec 13))) := by rw [root_getElem?_eq 1419 (by unfold codeLen; omega)]; rfl
theorem dec_1420 : (image.code[1420]?).bind decodeInstruction = some (.base (.SUB .x11 .x8 .x10)) := by rw [root_getElem?_eq 1420 (by unfold codeLen; omega)]; rfl
theorem dec_1421 : (image.code[1421]?).bind decodeInstruction = some (.base (.ADDI .x6 .x0 (36 : BitVec 12))) := by rw [root_getElem?_eq 1421 (by unfold codeLen; omega)]; rfl
theorem dec_1422 : (image.code[1422]?).bind decodeInstruction = some (.base (.BLT .x11 .x6 (8 : BitVec 13))) := by rw [root_getElem?_eq 1422 (by unfold codeLen; omega)]; rfl
theorem dec_1423 : (image.code[1423]?).bind decodeInstruction = some (.base (.ADDI .x11 .x6 (0 : BitVec 12))) := by rw [root_getElem?_eq 1423 (by unfold codeLen; omega)]; rfl
theorem dec_1424 : (image.code[1424]?).bind decodeInstruction = some (.base (.SD .x28 .x11 (32 : BitVec 12))) := by rw [root_getElem?_eq 1424 (by unfold codeLen; omega)]; rfl
theorem dec_1425 : (image.code[1425]?).bind decodeInstruction = some (.base (.JAL .x1 (108 : BitVec 21))) := by rw [root_getElem?_eq 1425 (by unfold codeLen; omega)]; rfl
theorem dec_1426 : (image.code[1426]?).bind decodeInstruction = some (.base (.BEQ .x10 .x0 (24 : BitVec 13))) := by rw [root_getElem?_eq 1426 (by unfold codeLen; omega)]; rfl
theorem dec_1427 : (image.code[1427]?).bind decodeInstruction = some (.base (.JAL .x30 (72 : BitVec 21))) := by rw [root_getElem?_eq 1427 (by unfold codeLen; omega)]; rfl
theorem dec_1428 : (image.code[1428]?).bind decodeInstruction = some (.base (.LD .x10 .x28 (24 : BitVec 12))) := by rw [root_getElem?_eq 1428 (by unfold codeLen; omega)]; rfl
theorem dec_1429 : (image.code[1429]?).bind decodeInstruction = some (.base (.LD .x11 .x28 (32 : BitVec 12))) := by rw [root_getElem?_eq 1429 (by unfold codeLen; omega)]; rfl
theorem dec_1430 : (image.code[1430]?).bind decodeInstruction = some (.base (.JAL .x1 (1348 : BitVec 21))) := by rw [root_getElem?_eq 1430 (by unfold codeLen; omega)]; rfl
theorem dec_1431 : (image.code[1431]?).bind decodeInstruction = some (.base (.JAL .x1 (2095296 : BitVec 21))) := by rw [root_getElem?_eq 1431 (by unfold codeLen; omega)]; rfl
theorem dec_1432 : (image.code[1432]?).bind decodeInstruction = some (.base (.JAL .x30 (52 : BitVec 21))) := by rw [root_getElem?_eq 1432 (by unfold codeLen; omega)]; rfl
theorem dec_1433 : (image.code[1433]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (24 : BitVec 12))) := by rw [root_getElem?_eq 1433 (by unfold codeLen; omega)]; rfl
theorem dec_1434 : (image.code[1434]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1434 (by unfold codeLen; omega)]; rfl
theorem dec_1435 : (image.code[1435]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (24 : BitVec 12))) := by rw [root_getElem?_eq 1435 (by unfold codeLen; omega)]; rfl
theorem dec_1436 : (image.code[1436]?).bind decodeInstruction = some (.base (.JAL .x0 (2097072 : BitVec 21))) := by rw [root_getElem?_eq 1436 (by unfold codeLen; omega)]; rfl
theorem dec_1437 : (image.code[1437]?).bind decodeInstruction = some (.base (.JAL .x30 (32 : BitVec 21))) := by rw [root_getElem?_eq 1437 (by unfold codeLen; omega)]; rfl
theorem dec_1438 : (image.code[1438]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (16 : BitVec 12))) := by rw [root_getElem?_eq 1438 (by unfold codeLen; omega)]; rfl
theorem dec_1439 : (image.code[1439]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1 : BitVec 12))) := by rw [root_getElem?_eq 1439 (by unfold codeLen; omega)]; rfl
theorem dec_1440 : (image.code[1440]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (16 : BitVec 12))) := by rw [root_getElem?_eq 1440 (by unfold codeLen; omega)]; rfl
theorem dec_1441 : (image.code[1441]?).bind decodeInstruction = some (.base (.JAL .x0 (2097032 : BitVec 21))) := by rw [root_getElem?_eq 1441 (by unfold codeLen; omega)]; rfl
theorem dec_1442 : (image.code[1442]?).bind decodeInstruction = some (.base (.JAL .x30 (12 : BitVec 21))) := by rw [root_getElem?_eq 1442 (by unfold codeLen; omega)]; rfl
theorem dec_1443 : (image.code[1443]?).bind decodeInstruction = some (.base (.LD .x1 .x28 (0 : BitVec 12))) := by rw [root_getElem?_eq 1443 (by unfold codeLen; omega)]; rfl
theorem dec_1444 : (image.code[1444]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0 : BitVec 12))) := by rw [root_getElem?_eq 1444 (by unfold codeLen; omega)]; rfl
theorem dec_1445 : (image.code[1445]?).bind decodeInstruction = some (.base (.ADDI .x31 .x8 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1445 (by unfold codeLen; omega)]; rfl
theorem dec_1446 : (image.code[1446]?).bind decodeInstruction = some (.base (.MUL .x28 .x8 .x31)) := by rw [root_getElem?_eq 1446 (by unfold codeLen; omega)]; rfl
theorem dec_1447 : (image.code[1447]?).bind decodeInstruction = some (.base (.SRLI .x28 .x28 (1 : BitVec 6))) := by rw [root_getElem?_eq 1447 (by unfold codeLen; omega)]; rfl
theorem dec_1448 : (image.code[1448]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 (544 : BitVec 12))) := by rw [root_getElem?_eq 1448 (by unfold codeLen; omega)]; rfl
theorem dec_1449 : (image.code[1449]?).bind decodeInstruction = some (.base (.MUL .x28 .x28 .x31)) := by rw [root_getElem?_eq 1449 (by unfold codeLen; omega)]; rfl
theorem dec_1450 : (image.code[1450]?).bind decodeInstruction = some (.base (.ADD .x28 .x26 .x28)) := by rw [root_getElem?_eq 1450 (by unfold codeLen; omega)]; rfl
theorem dec_1451 : (image.code[1451]?).bind decodeInstruction = some (.base (.JALR .x0 .x30 (0 : BitVec 12))) := by rw [root_getElem?_eq 1451 (by unfold codeLen; omega)]; rfl
theorem dec_1452 : (image.code[1452]?).bind decodeInstruction = some (.base (.JAL .x30 (2097124 : BitVec 21))) := by rw [root_getElem?_eq 1452 (by unfold codeLen; omega)]; rfl
theorem dec_1453 : (image.code[1453]?).bind decodeInstruction = some (.base (.SD .x28 .x1 (8 : BitVec 12))) := by rw [root_getElem?_eq 1453 (by unfold codeLen; omega)]; rfl
theorem dec_1454 : (image.code[1454]?).bind decodeInstruction = some (.base (.SD .x28 .x10 (24 : BitVec 12))) := by rw [root_getElem?_eq 1454 (by unfold codeLen; omega)]; rfl
theorem dec_1455 : (image.code[1455]?).bind decodeInstruction = some (.base (.SD .x28 .x11 (32 : BitVec 12))) := by rw [root_getElem?_eq 1455 (by unfold codeLen; omega)]; rfl
theorem dec_1456 : (image.code[1456]?).bind decodeInstruction = some (.base (.SD .x28 .x0 (40 : BitVec 12))) := by rw [root_getElem?_eq 1456 (by unfold codeLen; omega)]; rfl
theorem dec_1457 : (image.code[1457]?).bind decodeInstruction = some (.base (.MUL .x11 .x10 .x18)) := by rw [root_getElem?_eq 1457 (by unfold codeLen; omega)]; rfl
theorem dec_1458 : (image.code[1458]?).bind decodeInstruction = some (.base (.ADD .x11 .x23 .x11)) := by rw [root_getElem?_eq 1458 (by unfold codeLen; omega)]; rfl
theorem dec_1459 : (image.code[1459]?).bind decodeInstruction = some (.base (.ADDI .x10 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1459 (by unfold codeLen; omega)]; rfl
theorem dec_1460 : (image.code[1460]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (999 : BitVec 12))) := by rw [root_getElem?_eq 1460 (by unfold codeLen; omega)]; rfl
theorem dec_1461 : (image.code[1461]?).bind decodeInstruction = some (.base (.ADDI .x13 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1461 (by unfold codeLen; omega)]; rfl
theorem dec_1462 : (image.code[1462]?).bind decodeInstruction = some (.base (.JAL .x1 (2094332 : BitVec 21))) := by rw [root_getElem?_eq 1462 (by unfold codeLen; omega)]; rfl
theorem dec_1463 : (image.code[1463]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1463 (by unfold codeLen; omega)]; rfl
theorem dec_1464 : (image.code[1464]?).bind decodeInstruction = some (.base (.MUL .x10 .x10 .x18)) := by rw [root_getElem?_eq 1464 (by unfold codeLen; omega)]; rfl
theorem dec_1465 : (image.code[1465]?).bind decodeInstruction = some (.base (.ADD .x10 .x22 .x10)) := by rw [root_getElem?_eq 1465 (by unfold codeLen; omega)]; rfl
theorem dec_1466 : (image.code[1466]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1000 : BitVec 12))) := by rw [root_getElem?_eq 1466 (by unfold codeLen; omega)]; rfl
theorem dec_1467 : (image.code[1467]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1467 (by unfold codeLen; omega)]; rfl
theorem dec_1468 : (image.code[1468]?).bind decodeInstruction = some (.base (.JAL .x1 (2091716 : BitVec 21))) := by rw [root_getElem?_eq 1468 (by unfold codeLen; omega)]; rfl
theorem dec_1469 : (image.code[1469]?).bind decodeInstruction = some (.base (.JAL .x30 (2097056 : BitVec 21))) := by rw [root_getElem?_eq 1469 (by unfold codeLen; omega)]; rfl
theorem dec_1470 : (image.code[1470]?).bind decodeInstruction = some (.base (.ADDI .x10 .x28 (1280 : BitVec 12))) := by rw [root_getElem?_eq 1470 (by unfold codeLen; omega)]; rfl
theorem dec_1471 : (image.code[1471]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (2 : BitVec 12))) := by rw [root_getElem?_eq 1471 (by unfold codeLen; omega)]; rfl
theorem dec_1472 : (image.code[1472]?).bind decodeInstruction = some (.base (.MUL .x11 .x11 .x18)) := by rw [root_getElem?_eq 1472 (by unfold codeLen; omega)]; rfl
theorem dec_1473 : (image.code[1473]?).bind decodeInstruction = some (.base (.ADD .x11 .x22 .x11)) := by rw [root_getElem?_eq 1473 (by unfold codeLen; omega)]; rfl
theorem dec_1474 : (image.code[1474]?).bind decodeInstruction = some (.base (.ADDI .x12 .x22 (0 : BitVec 12))) := by rw [root_getElem?_eq 1474 (by unfold codeLen; omega)]; rfl
theorem dec_1475 : (image.code[1475]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1475 (by unfold codeLen; omega)]; rfl
theorem dec_1476 : (image.code[1476]?).bind decodeInstruction = some (.base (.MUL .x13 .x13 .x18)) := by rw [root_getElem?_eq 1476 (by unfold codeLen; omega)]; rfl
theorem dec_1477 : (image.code[1477]?).bind decodeInstruction = some (.base (.ADD .x13 .x22 .x13)) := by rw [root_getElem?_eq 1477 (by unfold codeLen; omega)]; rfl
theorem dec_1478 : (image.code[1478]?).bind decodeInstruction = some (.base (.ADDI .x14 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1478 (by unfold codeLen; omega)]; rfl
theorem dec_1479 : (image.code[1479]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (1 : BitVec 12))) := by rw [root_getElem?_eq 1479 (by unfold codeLen; omega)]; rfl
theorem dec_1480 : (image.code[1480]?).bind decodeInstruction = some (.base (.JAL .x1 (2092580 : BitVec 21))) := by rw [root_getElem?_eq 1480 (by unfold codeLen; omega)]; rfl
theorem dec_1481 : (image.code[1481]?).bind decodeInstruction = some (.base (.JAL .x30 (2097008 : BitVec 21))) := by rw [root_getElem?_eq 1481 (by unfold codeLen; omega)]; rfl
theorem dec_1482 : (image.code[1482]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (32 : BitVec 12))) := by rw [root_getElem?_eq 1482 (by unfold codeLen; omega)]; rfl
theorem dec_1483 : (image.code[1483]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x18)) := by rw [root_getElem?_eq 1483 (by unfold codeLen; omega)]; rfl
theorem dec_1484 : (image.code[1484]?).bind decodeInstruction = some (.base (.ADDI .x7 .x0 (2032 : BitVec 12))) := by rw [root_getElem?_eq 1484 (by unfold codeLen; omega)]; rfl
theorem dec_1485 : (image.code[1485]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x7)) := by rw [root_getElem?_eq 1485 (by unfold codeLen; omega)]; rfl
theorem dec_1486 : (image.code[1486]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by rw [root_getElem?_eq 1486 (by unfold codeLen; omega)]; rfl
theorem dec_1487 : (image.code[1487]?).bind decodeInstruction = some (.base (.ADDI .x11 .x9 (0 : BitVec 12))) := by rw [root_getElem?_eq 1487 (by unfold codeLen; omega)]; rfl
theorem dec_1488 : (image.code[1488]?).bind decodeInstruction = some (.base (.JAL .x1 (2091564 : BitVec 21))) := by rw [root_getElem?_eq 1488 (by unfold codeLen; omega)]; rfl
theorem dec_1489 : (image.code[1489]?).bind decodeInstruction = some (.base (.JAL .x30 (2096976 : BitVec 21))) := by rw [root_getElem?_eq 1489 (by unfold codeLen; omega)]; rfl
theorem dec_1490 : (image.code[1490]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (32 : BitVec 12))) := by rw [root_getElem?_eq 1490 (by unfold codeLen; omega)]; rfl
theorem dec_1491 : (image.code[1491]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (4095 : BitVec 12))) := by rw [root_getElem?_eq 1491 (by unfold codeLen; omega)]; rfl
theorem dec_1492 : (image.code[1492]?).bind decodeInstruction = some (.base (.SD .x28 .x5 (48 : BitVec 12))) := by rw [root_getElem?_eq 1492 (by unfold codeLen; omega)]; rfl
theorem dec_1493 : (image.code[1493]?).bind decodeInstruction = some (.base (.JAL .x30 (2096960 : BitVec 21))) := by rw [root_getElem?_eq 1493 (by unfold codeLen; omega)]; rfl
theorem dec_1494 : (image.code[1494]?).bind decodeInstruction = some (.base (.LD .x5 .x28 (48 : BitVec 12))) := by rw [root_getElem?_eq 1494 (by unfold codeLen; omega)]; rfl
theorem dec_1495 : (image.code[1495]?).bind decodeInstruction = some (.base (.MUL .x6 .x5 .x18)) := by rw [root_getElem?_eq 1495 (by unfold codeLen; omega)]; rfl
theorem dec_1496 : (image.code[1496]?).bind decodeInstruction = some (.base (.LUI .x7 (7 : BitVec 20))) := by rw [root_getElem?_eq 1496 (by unfold codeLen; omega)]; rfl
theorem dec_1497 : (image.code[1497]?).bind decodeInstruction = some (.base (.ADDI .x7 .x7 (1184 : BitVec 12))) := by rw [root_getElem?_eq 1497 (by unfold codeLen; omega)]; rfl
theorem dec_1498 : (image.code[1498]?).bind decodeInstruction = some (.base (.ADD .x10 .x28 .x7)) := by rw [root_getElem?_eq 1498 (by unfold codeLen; omega)]; rfl
theorem dec_1499 : (image.code[1499]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := by rw [root_getElem?_eq 1499 (by unfold codeLen; omega)]; rfl

end HermiteSVP.Gen
