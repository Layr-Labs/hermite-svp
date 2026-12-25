import Submission.DataTable

/-! Data word evaluation shard 1 (chunks 32..63). -/
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen
open Riscv

private theorem dataWord_1024 : image.dataWord 8192 = BitVec.ofNat 64 5270981395814683321 := by rw [dataWord_of_bytes 8192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1025 : image.dataWord 8200 = BitVec.ofNat 64 5125738092516624549 := by rw [dataWord_of_bytes 8200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1026 : image.dataWord 8208 = BitVec.ofNat 64 4980494788296984225 := by rw [dataWord_of_bytes 8208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1027 : image.dataWord 8216 = BitVec.ofNat 64 4835251484077343901 := by rw [dataWord_of_bytes 8216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1028 : image.dataWord 8224 = BitVec.ofNat 64 4690008179857703577 := by rw [dataWord_of_bytes 8224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1029 : image.dataWord 8232 = BitVec.ofNat 64 4617326131900858517 := by rw [dataWord_of_bytes 8232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1030 : image.dataWord 8240 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 8240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1031 : image.dataWord 8248 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 8248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1032 : image.dataWord 8256 = BitVec.ofNat 64 5960887091449825703 := by rw [dataWord_of_bytes 8256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1033 : image.dataWord 8264 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 8264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1034 : image.dataWord 8272 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 8272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1035 : image.dataWord 8280 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 8280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1036 : image.dataWord 8288 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 8288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1037 : image.dataWord 8296 = BitVec.ofNat 64 5307231826944150056 := by rw [dataWord_of_bytes 8296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1038 : image.dataWord 8304 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1039 : image.dataWord 8312 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1040 : image.dataWord 8320 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1041 : image.dataWord 8328 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1042 : image.dataWord 8336 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1043 : image.dataWord 8344 = BitVec.ofNat 64 1421751247508687270 := by rw [dataWord_of_bytes 8344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1044 : image.dataWord 8352 = BitVec.ofNat 64 1566994551728313404 := by rw [dataWord_of_bytes 8352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1045 : image.dataWord 8360 = BitVec.ofNat 64 1712237855947953728 := by rw [dataWord_of_bytes 8360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1046 : image.dataWord 8368 = BitVec.ofNat 64 1857481160167594052 := by rw [dataWord_of_bytes 8368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1047 : image.dataWord 8376 = BitVec.ofNat 64 2002724464387234376 := by rw [dataWord_of_bytes 8376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1048 : image.dataWord 8384 = BitVec.ofNat 64 2147967768606874700 := by rw [dataWord_of_bytes 8384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1049 : image.dataWord 8392 = BitVec.ofNat 64 6106130395077615184 := by rw [dataWord_of_bytes 8392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1050 : image.dataWord 8400 = BitVec.ofNat 64 2075406513265660988 := by rw [dataWord_of_bytes 8400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1051 : image.dataWord 8408 = BitVec.ofNat 64 2220589420716694862 := by rw [dataWord_of_bytes 8408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1052 : image.dataWord 8416 = BitVec.ofNat 64 7013901046255918930 := by rw [dataWord_of_bytes 8416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1053 : image.dataWord 8424 = BitVec.ofNat 64 6868657743152308437 := by rw [dataWord_of_bytes 8424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1054 : image.dataWord 8432 = BitVec.ofNat 64 6723414438932668113 := by rw [dataWord_of_bytes 8432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1055 : image.dataWord 8440 = BitVec.ofNat 64 6578171134713027789 := by rw [dataWord_of_bytes 8440 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_32 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1024 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1024 + r) 0) := by
  match r with
  | 0 => exact dataWord_1024
  | 1 => exact dataWord_1025
  | 2 => exact dataWord_1026
  | 3 => exact dataWord_1027
  | 4 => exact dataWord_1028
  | 5 => exact dataWord_1029
  | 6 => exact dataWord_1030
  | 7 => exact dataWord_1031
  | 8 => exact dataWord_1032
  | 9 => exact dataWord_1033
  | 10 => exact dataWord_1034
  | 11 => exact dataWord_1035
  | 12 => exact dataWord_1036
  | 13 => exact dataWord_1037
  | 14 => exact dataWord_1038
  | 15 => exact dataWord_1039
  | 16 => exact dataWord_1040
  | 17 => exact dataWord_1041
  | 18 => exact dataWord_1042
  | 19 => exact dataWord_1043
  | 20 => exact dataWord_1044
  | 21 => exact dataWord_1045
  | 22 => exact dataWord_1046
  | 23 => exact dataWord_1047
  | 24 => exact dataWord_1048
  | 25 => exact dataWord_1049
  | 26 => exact dataWord_1050
  | 27 => exact dataWord_1051
  | 28 => exact dataWord_1052
  | 29 => exact dataWord_1053
  | 30 => exact dataWord_1054
  | 31 => exact dataWord_1055
  | _ + 32 => omega

private theorem dataWord_1056 : image.dataWord 8448 = BitVec.ofNat 64 6432927830493387465 := by rw [dataWord_of_bytes 8448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1057 : image.dataWord 8456 = BitVec.ofNat 64 6287684526273747141 := by rw [dataWord_of_bytes 8456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1058 : image.dataWord 8464 = BitVec.ofNat 64 6142441222054106817 := by rw [dataWord_of_bytes 8464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1059 : image.dataWord 8472 = BitVec.ofNat 64 5997197917834466493 := by rw [dataWord_of_bytes 8472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1060 : image.dataWord 8480 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 8480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1061 : image.dataWord 8488 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 8488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1062 : image.dataWord 8496 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 8496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1063 : image.dataWord 8504 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 8504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1064 : image.dataWord 8512 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 8512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1065 : image.dataWord 8520 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 8520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1066 : image.dataWord 8528 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 8528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1067 : image.dataWord 8536 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 8536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1068 : image.dataWord 8544 = BitVec.ofNat 64 78250683477007564 := by rw [dataWord_of_bytes 8544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1069 : image.dataWord 8552 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 8552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1070 : image.dataWord 8560 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 8560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1071 : image.dataWord 8568 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 8568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1072 : image.dataWord 8576 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 8576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1073 : image.dataWord 8584 = BitVec.ofNat 64 804467204575201703 := by rw [dataWord_of_bytes 8584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1074 : image.dataWord 8592 = BitVec.ofNat 64 4617386527747883415 := by rw [dataWord_of_bytes 8592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1075 : image.dataWord 8600 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 8600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1076 : image.dataWord 8608 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 8608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1077 : image.dataWord 8616 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 8616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1078 : image.dataWord 8624 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 8624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1079 : image.dataWord 8632 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 8632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1080 : image.dataWord 8640 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1081 : image.dataWord 8648 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1082 : image.dataWord 8656 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1083 : image.dataWord 8664 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1084 : image.dataWord 8672 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 8672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1085 : image.dataWord 8680 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 8680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1086 : image.dataWord 8688 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 8688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1087 : image.dataWord 8696 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 8696 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_33 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1056 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1056 + r) 0) := by
  match r with
  | 0 => exact dataWord_1056
  | 1 => exact dataWord_1057
  | 2 => exact dataWord_1058
  | 3 => exact dataWord_1059
  | 4 => exact dataWord_1060
  | 5 => exact dataWord_1061
  | 6 => exact dataWord_1062
  | 7 => exact dataWord_1063
  | 8 => exact dataWord_1064
  | 9 => exact dataWord_1065
  | 10 => exact dataWord_1066
  | 11 => exact dataWord_1067
  | 12 => exact dataWord_1068
  | 13 => exact dataWord_1069
  | 14 => exact dataWord_1070
  | 15 => exact dataWord_1071
  | 16 => exact dataWord_1072
  | 17 => exact dataWord_1073
  | 18 => exact dataWord_1074
  | 19 => exact dataWord_1075
  | 20 => exact dataWord_1076
  | 21 => exact dataWord_1077
  | 22 => exact dataWord_1078
  | 23 => exact dataWord_1079
  | 24 => exact dataWord_1080
  | 25 => exact dataWord_1081
  | 26 => exact dataWord_1082
  | 27 => exact dataWord_1083
  | 28 => exact dataWord_1084
  | 29 => exact dataWord_1085
  | 30 => exact dataWord_1086
  | 31 => exact dataWord_1087
  | _ + 32 => omega

private theorem dataWord_1088 : image.dataWord 8704 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 8704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1089 : image.dataWord 8712 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1090 : image.dataWord 8720 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1091 : image.dataWord 8728 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1092 : image.dataWord 8736 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1093 : image.dataWord 8744 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1094 : image.dataWord 8752 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1095 : image.dataWord 8760 = BitVec.ofNat 64 768156378520305684 := by rw [dataWord_of_bytes 8760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1096 : image.dataWord 8768 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 8768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1097 : image.dataWord 8776 = BitVec.ofNat 64 1058642986959572270 := by rw [dataWord_of_bytes 8776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1098 : image.dataWord 8784 = BitVec.ofNat 64 1203886291179212594 := by rw [dataWord_of_bytes 8784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1099 : image.dataWord 8792 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 8792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1100 : image.dataWord 8800 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1101 : image.dataWord 8808 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1102 : image.dataWord 8816 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1103 : image.dataWord 8824 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1104 : image.dataWord 8832 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1105 : image.dataWord 8840 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1106 : image.dataWord 8848 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1107 : image.dataWord 8856 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1108 : image.dataWord 8864 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1109 : image.dataWord 8872 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 8872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1110 : image.dataWord 8880 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 8880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1111 : image.dataWord 8888 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 8888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1112 : image.dataWord 8896 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 8896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1113 : image.dataWord 8904 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 8904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1114 : image.dataWord 8912 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 8912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1115 : image.dataWord 8920 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1116 : image.dataWord 8928 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1117 : image.dataWord 8936 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1118 : image.dataWord 8944 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1119 : image.dataWord 8952 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8952 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_34 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1088 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1088 + r) 0) := by
  match r with
  | 0 => exact dataWord_1088
  | 1 => exact dataWord_1089
  | 2 => exact dataWord_1090
  | 3 => exact dataWord_1091
  | 4 => exact dataWord_1092
  | 5 => exact dataWord_1093
  | 6 => exact dataWord_1094
  | 7 => exact dataWord_1095
  | 8 => exact dataWord_1096
  | 9 => exact dataWord_1097
  | 10 => exact dataWord_1098
  | 11 => exact dataWord_1099
  | 12 => exact dataWord_1100
  | 13 => exact dataWord_1101
  | 14 => exact dataWord_1102
  | 15 => exact dataWord_1103
  | 16 => exact dataWord_1104
  | 17 => exact dataWord_1105
  | 18 => exact dataWord_1106
  | 19 => exact dataWord_1107
  | 20 => exact dataWord_1108
  | 21 => exact dataWord_1109
  | 22 => exact dataWord_1110
  | 23 => exact dataWord_1111
  | 24 => exact dataWord_1112
  | 25 => exact dataWord_1113
  | 26 => exact dataWord_1114
  | 27 => exact dataWord_1115
  | 28 => exact dataWord_1116
  | 29 => exact dataWord_1117
  | 30 => exact dataWord_1118
  | 31 => exact dataWord_1119
  | _ + 32 => omega

private theorem dataWord_1120 : image.dataWord 8960 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1121 : image.dataWord 8968 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1122 : image.dataWord 8976 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1123 : image.dataWord 8984 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1124 : image.dataWord 8992 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 8992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1125 : image.dataWord 9000 = BitVec.ofNat 64 86061301780 := by rw [dataWord_of_bytes 9000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1126 : image.dataWord 9008 = BitVec.ofNat 64 6977590221317038680 := by rw [dataWord_of_bytes 9008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1127 : image.dataWord 9016 = BitVec.ofNat 64 6832346917097398356 := by rw [dataWord_of_bytes 9016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1128 : image.dataWord 9024 = BitVec.ofNat 64 6687103612877758032 := by rw [dataWord_of_bytes 9024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1129 : image.dataWord 9032 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 9032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1130 : image.dataWord 9040 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 9040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1131 : image.dataWord 9048 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 9048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1132 : image.dataWord 9056 = BitVec.ofNat 64 2438454377046155348 := by rw [dataWord_of_bytes 9056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1133 : image.dataWord 9064 = BitVec.ofNat 64 78250683477008984 := by rw [dataWord_of_bytes 9064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1134 : image.dataWord 9072 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 9072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1135 : image.dataWord 9080 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 9080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1136 : image.dataWord 9088 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 9088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1137 : image.dataWord 9096 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 9096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1138 : image.dataWord 9104 = BitVec.ofNat 64 804467204575201703 := by rw [dataWord_of_bytes 9104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1139 : image.dataWord 9112 = BitVec.ofNat 64 4762629831045942187 := by rw [dataWord_of_bytes 9112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1140 : image.dataWord 9120 = BitVec.ofNat 64 6360306177977762199 := by rw [dataWord_of_bytes 9120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1141 : image.dataWord 9128 = BitVec.ofNat 64 6215062874163926979 := by rw [dataWord_of_bytes 9128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1142 : image.dataWord 9136 = BitVec.ofNat 64 6069819569944286655 := by rw [dataWord_of_bytes 9136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1143 : image.dataWord 9144 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 9144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1144 : image.dataWord 9152 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 9152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1145 : image.dataWord 9160 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 9160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1146 : image.dataWord 9168 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 9168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1147 : image.dataWord 9176 = BitVec.ofNat 64 1458122470332189611 := by rw [dataWord_of_bytes 9176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1148 : image.dataWord 9184 = BitVec.ofNat 64 1458122469410622121 := by rw [dataWord_of_bytes 9184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1149 : image.dataWord 9192 = BitVec.ofNat 64 1458122469410622121 := by rw [dataWord_of_bytes 9192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1150 : image.dataWord 9200 = BitVec.ofNat 64 1603305377783223485 := by rw [dataWord_of_bytes 9200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1151 : image.dataWord 9208 = BitVec.ofNat 64 1748548682002863809 := by rw [dataWord_of_bytes 9208 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_35 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1120 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1120 + r) 0) := by
  match r with
  | 0 => exact dataWord_1120
  | 1 => exact dataWord_1121
  | 2 => exact dataWord_1122
  | 3 => exact dataWord_1123
  | 4 => exact dataWord_1124
  | 5 => exact dataWord_1125
  | 6 => exact dataWord_1126
  | 7 => exact dataWord_1127
  | 8 => exact dataWord_1128
  | 9 => exact dataWord_1129
  | 10 => exact dataWord_1130
  | 11 => exact dataWord_1131
  | 12 => exact dataWord_1132
  | 13 => exact dataWord_1133
  | 14 => exact dataWord_1134
  | 15 => exact dataWord_1135
  | 16 => exact dataWord_1136
  | 17 => exact dataWord_1137
  | 18 => exact dataWord_1138
  | 19 => exact dataWord_1139
  | 20 => exact dataWord_1140
  | 21 => exact dataWord_1141
  | 22 => exact dataWord_1142
  | 23 => exact dataWord_1143
  | 24 => exact dataWord_1144
  | 25 => exact dataWord_1145
  | 26 => exact dataWord_1146
  | 27 => exact dataWord_1147
  | 28 => exact dataWord_1148
  | 29 => exact dataWord_1149
  | 30 => exact dataWord_1150
  | 31 => exact dataWord_1151
  | _ + 32 => omega

private theorem dataWord_1152 : image.dataWord 9216 = BitVec.ofNat 64 1893791986222504133 := by rw [dataWord_of_bytes 9216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1153 : image.dataWord 9224 = BitVec.ofNat 64 2039035290442144457 := by rw [dataWord_of_bytes 9224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1154 : image.dataWord 9232 = BitVec.ofNat 64 2184278594661784781 := by rw [dataWord_of_bytes 9232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1155 : image.dataWord 9240 = BitVec.ofNat 64 2329521898881425105 := by rw [dataWord_of_bytes 9240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1156 : image.dataWord 9248 = BitVec.ofNat 64 2474765203101065429 := by rw [dataWord_of_bytes 9248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1157 : image.dataWord 9256 = BitVec.ofNat 64 2474825598948104389 := by rw [dataWord_of_bytes 9256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1158 : image.dataWord 9264 = BitVec.ofNat 64 2474825598948104389 := by rw [dataWord_of_bytes 9264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1159 : image.dataWord 9272 = BitVec.ofNat 64 1494372899863681221 := by rw [dataWord_of_bytes 9272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1160 : image.dataWord 9280 = BitVec.ofNat 64 6396543310248219966 := by rw [dataWord_of_bytes 9280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1161 : image.dataWord 9288 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 9288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1162 : image.dataWord 9296 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 9296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1163 : image.dataWord 9304 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 9304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1164 : image.dataWord 9312 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 9312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1165 : image.dataWord 9320 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 9320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1166 : image.dataWord 9328 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 9328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1167 : image.dataWord 9336 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 9336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1168 : image.dataWord 9344 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 9344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1169 : image.dataWord 9352 = BitVec.ofNat 64 1203946687947819044 := by rw [dataWord_of_bytes 9352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1170 : image.dataWord 9360 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 9360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1171 : image.dataWord 9368 = BitVec.ofNat 64 5234670570681340730 := by rw [dataWord_of_bytes 9368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1172 : image.dataWord 9376 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 9376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1173 : image.dataWord 9384 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 9384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1174 : image.dataWord 9392 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 9392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1175 : image.dataWord 9400 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 9400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1176 : image.dataWord 9408 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 9408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1177 : image.dataWord 9416 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 9416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1178 : image.dataWord 9424 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 9424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1179 : image.dataWord 9432 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 9432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1180 : image.dataWord 9440 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 9440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1181 : image.dataWord 9448 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 9448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1182 : image.dataWord 9456 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 9456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1183 : image.dataWord 9464 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 9464 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_36 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1152 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1152 + r) 0) := by
  match r with
  | 0 => exact dataWord_1152
  | 1 => exact dataWord_1153
  | 2 => exact dataWord_1154
  | 3 => exact dataWord_1155
  | 4 => exact dataWord_1156
  | 5 => exact dataWord_1157
  | 6 => exact dataWord_1158
  | 7 => exact dataWord_1159
  | 8 => exact dataWord_1160
  | 9 => exact dataWord_1161
  | 10 => exact dataWord_1162
  | 11 => exact dataWord_1163
  | 12 => exact dataWord_1164
  | 13 => exact dataWord_1165
  | 14 => exact dataWord_1166
  | 15 => exact dataWord_1167
  | 16 => exact dataWord_1168
  | 17 => exact dataWord_1169
  | 18 => exact dataWord_1170
  | 19 => exact dataWord_1171
  | 20 => exact dataWord_1172
  | 21 => exact dataWord_1173
  | 22 => exact dataWord_1174
  | 23 => exact dataWord_1175
  | 24 => exact dataWord_1176
  | 25 => exact dataWord_1177
  | 26 => exact dataWord_1178
  | 27 => exact dataWord_1179
  | 28 => exact dataWord_1180
  | 29 => exact dataWord_1181
  | 30 => exact dataWord_1182
  | 31 => exact dataWord_1183
  | _ + 32 => omega

private theorem dataWord_1184 : image.dataWord 9472 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 9472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1185 : image.dataWord 9480 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1186 : image.dataWord 9488 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1187 : image.dataWord 9496 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1188 : image.dataWord 9504 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1189 : image.dataWord 9512 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1190 : image.dataWord 9520 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1191 : image.dataWord 9528 = BitVec.ofNat 64 7013901047371942439 := by rw [dataWord_of_bytes 9528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1192 : image.dataWord 9536 = BitVec.ofNat 64 6868657743152308437 := by rw [dataWord_of_bytes 9536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1193 : image.dataWord 9544 = BitVec.ofNat 64 6723414438932668113 := by rw [dataWord_of_bytes 9544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1194 : image.dataWord 9552 = BitVec.ofNat 64 1494372899618493242 := by rw [dataWord_of_bytes 9552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1195 : image.dataWord 9560 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 9560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1196 : image.dataWord 9568 = BitVec.ofNat 64 1784859508057773890 := by rw [dataWord_of_bytes 9568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1197 : image.dataWord 9576 = BitVec.ofNat 64 1930102812277414214 := by rw [dataWord_of_bytes 9576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1198 : image.dataWord 9584 = BitVec.ofNat 64 2075346116497054538 := by rw [dataWord_of_bytes 9584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1199 : image.dataWord 9592 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 9592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1200 : image.dataWord 9600 = BitVec.ofNat 64 2147967768606888762 := by rw [dataWord_of_bytes 9600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1201 : image.dataWord 9608 = BitVec.ofNat 64 2293211072826515024 := by rw [dataWord_of_bytes 9608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1202 : image.dataWord 9616 = BitVec.ofNat 64 7050211872319283284 := by rw [dataWord_of_bytes 9616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1203 : image.dataWord 9624 = BitVec.ofNat 64 6904968569207218518 := by rw [dataWord_of_bytes 9624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1204 : image.dataWord 9632 = BitVec.ofNat 64 6759725264987578194 := by rw [dataWord_of_bytes 9632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1205 : image.dataWord 9640 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 9640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1206 : image.dataWord 9648 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 9648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1207 : image.dataWord 9656 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 9656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1208 : image.dataWord 9664 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 9664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1209 : image.dataWord 9672 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 9672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1210 : image.dataWord 9680 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 9680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1211 : image.dataWord 9688 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 9688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1212 : image.dataWord 9696 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 9696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1213 : image.dataWord 9704 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 9704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1214 : image.dataWord 9712 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 9712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1215 : image.dataWord 9720 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 9720 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_37 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1184 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1184 + r) 0) := by
  match r with
  | 0 => exact dataWord_1184
  | 1 => exact dataWord_1185
  | 2 => exact dataWord_1186
  | 3 => exact dataWord_1187
  | 4 => exact dataWord_1188
  | 5 => exact dataWord_1189
  | 6 => exact dataWord_1190
  | 7 => exact dataWord_1191
  | 8 => exact dataWord_1192
  | 9 => exact dataWord_1193
  | 10 => exact dataWord_1194
  | 11 => exact dataWord_1195
  | 12 => exact dataWord_1196
  | 13 => exact dataWord_1197
  | 14 => exact dataWord_1198
  | 15 => exact dataWord_1199
  | 16 => exact dataWord_1200
  | 17 => exact dataWord_1201
  | 18 => exact dataWord_1202
  | 19 => exact dataWord_1203
  | 20 => exact dataWord_1204
  | 21 => exact dataWord_1205
  | 22 => exact dataWord_1206
  | 23 => exact dataWord_1207
  | 24 => exact dataWord_1208
  | 25 => exact dataWord_1209
  | 26 => exact dataWord_1210
  | 27 => exact dataWord_1211
  | 28 => exact dataWord_1212
  | 29 => exact dataWord_1213
  | 30 => exact dataWord_1214
  | 31 => exact dataWord_1215
  | _ + 32 => omega

private theorem dataWord_1216 : image.dataWord 9728 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 9728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1217 : image.dataWord 9736 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 9736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1218 : image.dataWord 9744 = BitVec.ofNat 64 6033448342825816890 := by rw [dataWord_of_bytes 9744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1219 : image.dataWord 9752 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 9752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1220 : image.dataWord 9760 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 9760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1221 : image.dataWord 9768 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 9768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1222 : image.dataWord 9776 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 9776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1223 : image.dataWord 9784 = BitVec.ofNat 64 5711036445969194 := by rw [dataWord_of_bytes 9784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1224 : image.dataWord 9792 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 9792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1225 : image.dataWord 9800 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 9800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1226 : image.dataWord 9808 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 9808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1227 : image.dataWord 9816 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 9816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1228 : image.dataWord 9824 = BitVec.ofNat 64 4617326130979276965 := by rw [dataWord_of_bytes 9824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1229 : image.dataWord 9832 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 9832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1230 : image.dataWord 9840 = BitVec.ofNat 64 804467204575201703 := by rw [dataWord_of_bytes 9840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1231 : image.dataWord 9848 = BitVec.ofNat 64 949710508794842027 := by rw [dataWord_of_bytes 9848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1232 : image.dataWord 9856 = BitVec.ofNat 64 1094953813014482351 := by rw [dataWord_of_bytes 9856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1233 : image.dataWord 9864 = BitVec.ofNat 64 1240197117234122675 := by rw [dataWord_of_bytes 9864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1234 : image.dataWord 9872 = BitVec.ofNat 64 1385440421453762999 := by rw [dataWord_of_bytes 9872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1235 : image.dataWord 9880 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1236 : image.dataWord 9888 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1237 : image.dataWord 9896 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1238 : image.dataWord 9904 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1239 : image.dataWord 9912 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 9912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1240 : image.dataWord 9920 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 9920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1241 : image.dataWord 9928 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 9928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1242 : image.dataWord 9936 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 9936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1243 : image.dataWord 9944 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 9944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1244 : image.dataWord 9952 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 9952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1245 : image.dataWord 9960 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 9960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1246 : image.dataWord 9968 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 9968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1247 : image.dataWord 9976 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 9976 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_38 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1216 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1216 + r) 0) := by
  match r with
  | 0 => exact dataWord_1216
  | 1 => exact dataWord_1217
  | 2 => exact dataWord_1218
  | 3 => exact dataWord_1219
  | 4 => exact dataWord_1220
  | 5 => exact dataWord_1221
  | 6 => exact dataWord_1222
  | 7 => exact dataWord_1223
  | 8 => exact dataWord_1224
  | 9 => exact dataWord_1225
  | 10 => exact dataWord_1226
  | 11 => exact dataWord_1227
  | 12 => exact dataWord_1228
  | 13 => exact dataWord_1229
  | 14 => exact dataWord_1230
  | 15 => exact dataWord_1231
  | 16 => exact dataWord_1232
  | 17 => exact dataWord_1233
  | 18 => exact dataWord_1234
  | 19 => exact dataWord_1235
  | 20 => exact dataWord_1236
  | 21 => exact dataWord_1237
  | 22 => exact dataWord_1238
  | 23 => exact dataWord_1239
  | 24 => exact dataWord_1240
  | 25 => exact dataWord_1241
  | 26 => exact dataWord_1242
  | 27 => exact dataWord_1243
  | 28 => exact dataWord_1244
  | 29 => exact dataWord_1245
  | 30 => exact dataWord_1246
  | 31 => exact dataWord_1247
  | _ + 32 => omega

private theorem dataWord_1248 : image.dataWord 9984 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 9984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1249 : image.dataWord 9992 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 9992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1250 : image.dataWord 10000 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1251 : image.dataWord 10008 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1252 : image.dataWord 10016 = BitVec.ofNat 64 768156378520305684 := by rw [dataWord_of_bytes 10016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1253 : image.dataWord 10024 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 10024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1254 : image.dataWord 10032 = BitVec.ofNat 64 1058642986959572270 := by rw [dataWord_of_bytes 10032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1255 : image.dataWord 10040 = BitVec.ofNat 64 1203886291179212594 := by rw [dataWord_of_bytes 10040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1256 : image.dataWord 10048 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 10048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1257 : image.dataWord 10056 = BitVec.ofNat 64 1421811643355697978 := by rw [dataWord_of_bytes 10056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1258 : image.dataWord 10064 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 10064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1259 : image.dataWord 10072 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 10072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1260 : image.dataWord 10080 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 10080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1261 : image.dataWord 10088 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 10088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1262 : image.dataWord 10096 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 10096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1263 : image.dataWord 10104 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 10104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1264 : image.dataWord 10112 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 10112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1265 : image.dataWord 10120 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 10120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1266 : image.dataWord 10128 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 10128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1267 : image.dataWord 10136 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 10136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1268 : image.dataWord 10144 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 10144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1269 : image.dataWord 10152 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 10152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1270 : image.dataWord 10160 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 10160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1271 : image.dataWord 10168 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 10168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1272 : image.dataWord 10176 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1273 : image.dataWord 10184 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1274 : image.dataWord 10192 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1275 : image.dataWord 10200 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1276 : image.dataWord 10208 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1277 : image.dataWord 10216 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1278 : image.dataWord 10224 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1279 : image.dataWord 10232 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10232 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_39 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1248 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1248 + r) 0) := by
  match r with
  | 0 => exact dataWord_1248
  | 1 => exact dataWord_1249
  | 2 => exact dataWord_1250
  | 3 => exact dataWord_1251
  | 4 => exact dataWord_1252
  | 5 => exact dataWord_1253
  | 6 => exact dataWord_1254
  | 7 => exact dataWord_1255
  | 8 => exact dataWord_1256
  | 9 => exact dataWord_1257
  | 10 => exact dataWord_1258
  | 11 => exact dataWord_1259
  | 12 => exact dataWord_1260
  | 13 => exact dataWord_1261
  | 14 => exact dataWord_1262
  | 15 => exact dataWord_1263
  | 16 => exact dataWord_1264
  | 17 => exact dataWord_1265
  | 18 => exact dataWord_1266
  | 19 => exact dataWord_1267
  | 20 => exact dataWord_1268
  | 21 => exact dataWord_1269
  | 22 => exact dataWord_1270
  | 23 => exact dataWord_1271
  | 24 => exact dataWord_1272
  | 25 => exact dataWord_1273
  | 26 => exact dataWord_1274
  | 27 => exact dataWord_1275
  | 28 => exact dataWord_1276
  | 29 => exact dataWord_1277
  | 30 => exact dataWord_1278
  | 31 => exact dataWord_1279
  | _ + 32 => omega

private theorem dataWord_1280 : image.dataWord 10240 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1281 : image.dataWord 10248 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1282 : image.dataWord 10256 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1283 : image.dataWord 10264 = BitVec.ofNat 64 86061301780 := by rw [dataWord_of_bytes 10264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1284 : image.dataWord 10272 = BitVec.ofNat 64 7013901047371948761 := by rw [dataWord_of_bytes 10272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1285 : image.dataWord 10280 = BitVec.ofNat 64 6868657743152308437 := by rw [dataWord_of_bytes 10280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1286 : image.dataWord 10288 = BitVec.ofNat 64 6723414438932668113 := by rw [dataWord_of_bytes 10288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1287 : image.dataWord 10296 = BitVec.ofNat 64 6578171134713027789 := by rw [dataWord_of_bytes 10296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1288 : image.dataWord 10304 = BitVec.ofNat 64 6432927830493387465 := by rw [dataWord_of_bytes 10304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1289 : image.dataWord 10312 = BitVec.ofNat 64 6287684526273747141 := by rw [dataWord_of_bytes 10312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1290 : image.dataWord 10320 = BitVec.ofNat 64 6142441222054106817 := by rw [dataWord_of_bytes 10320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1291 : image.dataWord 10328 = BitVec.ofNat 64 2111717339320571069 := by rw [dataWord_of_bytes 10328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1292 : image.dataWord 10336 = BitVec.ofNat 64 2256900246771604943 := by rw [dataWord_of_bytes 10336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1293 : image.dataWord 10344 = BitVec.ofNat 64 5665599276720083 := by rw [dataWord_of_bytes 10344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1294 : image.dataWord 10352 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 10352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1295 : image.dataWord 10360 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 10360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1296 : image.dataWord 10368 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 10368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1297 : image.dataWord 10376 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 10376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1298 : image.dataWord 10384 = BitVec.ofNat 64 731845552465381541 := by rw [dataWord_of_bytes 10384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1299 : image.dataWord 10392 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 10392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1300 : image.dataWord 10400 = BitVec.ofNat 64 4835251483155762349 := by rw [dataWord_of_bytes 10400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1301 : image.dataWord 10408 = BitVec.ofNat 64 4690008179857703577 := by rw [dataWord_of_bytes 10408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1302 : image.dataWord 10416 = BitVec.ofNat 64 6251373699821486229 := by rw [dataWord_of_bytes 10416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1303 : image.dataWord 10424 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 10424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1304 : image.dataWord 10432 = BitVec.ofNat 64 731845553716679740 := by rw [dataWord_of_bytes 10432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1305 : image.dataWord 10440 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 10440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1306 : image.dataWord 10448 = BitVec.ofNat 64 1022332160904662189 := by rw [dataWord_of_bytes 10448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1307 : image.dataWord 10456 = BitVec.ofNat 64 1167575465124302513 := by rw [dataWord_of_bytes 10456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1308 : image.dataWord 10464 = BitVec.ofNat 64 1312818769343942837 := by rw [dataWord_of_bytes 10464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1309 : image.dataWord 10472 = BitVec.ofNat 64 1385500817300787897 := by rw [dataWord_of_bytes 10472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1310 : image.dataWord 10480 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 10480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1311 : image.dataWord 10488 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 10488 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_40 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1280 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1280 + r) 0) := by
  match r with
  | 0 => exact dataWord_1280
  | 1 => exact dataWord_1281
  | 2 => exact dataWord_1282
  | 3 => exact dataWord_1283
  | 4 => exact dataWord_1284
  | 5 => exact dataWord_1285
  | 6 => exact dataWord_1286
  | 7 => exact dataWord_1287
  | 8 => exact dataWord_1288
  | 9 => exact dataWord_1289
  | 10 => exact dataWord_1290
  | 11 => exact dataWord_1291
  | 12 => exact dataWord_1292
  | 13 => exact dataWord_1293
  | 14 => exact dataWord_1294
  | 15 => exact dataWord_1295
  | 16 => exact dataWord_1296
  | 17 => exact dataWord_1297
  | 18 => exact dataWord_1298
  | 19 => exact dataWord_1299
  | 20 => exact dataWord_1300
  | 21 => exact dataWord_1301
  | 22 => exact dataWord_1302
  | 23 => exact dataWord_1303
  | 24 => exact dataWord_1304
  | 25 => exact dataWord_1305
  | 26 => exact dataWord_1306
  | 27 => exact dataWord_1307
  | 28 => exact dataWord_1308
  | 29 => exact dataWord_1309
  | 30 => exact dataWord_1310
  | 31 => exact dataWord_1311
  | _ + 32 => omega

private theorem dataWord_1312 : image.dataWord 10496 = BitVec.ofNat 64 1385440422383733159 := by rw [dataWord_of_bytes 10496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1313 : image.dataWord 10504 = BitVec.ofNat 64 1530683725673403323 := by rw [dataWord_of_bytes 10504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1314 : image.dataWord 10512 = BitVec.ofNat 64 1675927029893043647 := by rw [dataWord_of_bytes 10512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1315 : image.dataWord 10520 = BitVec.ofNat 64 1821170334112683971 := by rw [dataWord_of_bytes 10520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1316 : image.dataWord 10528 = BitVec.ofNat 64 1966413638332324295 := by rw [dataWord_of_bytes 10528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1317 : image.dataWord 10536 = BitVec.ofNat 64 2111656942551964619 := by rw [dataWord_of_bytes 10536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1318 : image.dataWord 10544 = BitVec.ofNat 64 7122758169168715215 := by rw [dataWord_of_bytes 10544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1319 : image.dataWord 10552 = BitVec.ofNat 64 6977590221317038680 := by rw [dataWord_of_bytes 10552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1320 : image.dataWord 10560 = BitVec.ofNat 64 6832346917097398356 := by rw [dataWord_of_bytes 10560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1321 : image.dataWord 10568 = BitVec.ofNat 64 6687103612877758032 := by rw [dataWord_of_bytes 10568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1322 : image.dataWord 10576 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 10576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1323 : image.dataWord 10584 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 10584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1324 : image.dataWord 10592 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 10592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1325 : image.dataWord 10600 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 10600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1326 : image.dataWord 10608 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 10608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1327 : image.dataWord 10616 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 10616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1328 : image.dataWord 10624 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 10624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1329 : image.dataWord 10632 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 10632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1330 : image.dataWord 10640 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 10640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1331 : image.dataWord 10648 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 10648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1332 : image.dataWord 10656 = BitVec.ofNat 64 5960887090857909324 := by rw [dataWord_of_bytes 10656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1333 : image.dataWord 10664 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 10664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1334 : image.dataWord 10672 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 10672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1335 : image.dataWord 10680 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 10680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1336 : image.dataWord 10688 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 10688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1337 : image.dataWord 10696 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 10696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1338 : image.dataWord 10704 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 10704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1339 : image.dataWord 10712 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 10712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1340 : image.dataWord 10720 = BitVec.ofNat 64 5307231826022568504 := by rw [dataWord_of_bytes 10720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1341 : image.dataWord 10728 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 10728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1342 : image.dataWord 10736 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 10736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1343 : image.dataWord 10744 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 10744 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_41 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1312 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1312 + r) 0) := by
  match r with
  | 0 => exact dataWord_1312
  | 1 => exact dataWord_1313
  | 2 => exact dataWord_1314
  | 3 => exact dataWord_1315
  | 4 => exact dataWord_1316
  | 5 => exact dataWord_1317
  | 6 => exact dataWord_1318
  | 7 => exact dataWord_1319
  | 8 => exact dataWord_1320
  | 9 => exact dataWord_1321
  | 10 => exact dataWord_1322
  | 11 => exact dataWord_1323
  | 12 => exact dataWord_1324
  | 13 => exact dataWord_1325
  | 14 => exact dataWord_1326
  | 15 => exact dataWord_1327
  | 16 => exact dataWord_1328
  | 17 => exact dataWord_1329
  | 18 => exact dataWord_1330
  | 19 => exact dataWord_1331
  | 20 => exact dataWord_1332
  | 21 => exact dataWord_1333
  | 22 => exact dataWord_1334
  | 23 => exact dataWord_1335
  | 24 => exact dataWord_1336
  | 25 => exact dataWord_1337
  | 26 => exact dataWord_1338
  | 27 => exact dataWord_1339
  | 28 => exact dataWord_1340
  | 29 => exact dataWord_1341
  | 30 => exact dataWord_1342
  | 31 => exact dataWord_1343
  | _ + 32 => omega

private theorem dataWord_1344 : image.dataWord 10752 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 10752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1345 : image.dataWord 10760 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 10760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1346 : image.dataWord 10768 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1347 : image.dataWord 10776 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1348 : image.dataWord 10784 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1349 : image.dataWord 10792 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 10792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1350 : image.dataWord 10800 = BitVec.ofNat 64 5924576265724641300 := by rw [dataWord_of_bytes 10800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1351 : image.dataWord 10808 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 10808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1352 : image.dataWord 10816 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 10816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1353 : image.dataWord 10824 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 10824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1354 : image.dataWord 10832 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 10832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1355 : image.dataWord 10840 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 10840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1356 : image.dataWord 10848 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 10848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1357 : image.dataWord 10856 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 10856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1358 : image.dataWord 10864 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 10864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1359 : image.dataWord 10872 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 10872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1360 : image.dataWord 10880 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 10880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1361 : image.dataWord 10888 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 10888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1362 : image.dataWord 10896 = BitVec.ofNat 64 7050211873426852263 := by rw [dataWord_of_bytes 10896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1363 : image.dataWord 10904 = BitVec.ofNat 64 6904968569207218518 := by rw [dataWord_of_bytes 10904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1364 : image.dataWord 10912 = BitVec.ofNat 64 6759725264987578194 := by rw [dataWord_of_bytes 10912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1365 : image.dataWord 10920 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 10920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1366 : image.dataWord 10928 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 10928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1367 : image.dataWord 10936 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 10936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1368 : image.dataWord 10944 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 10944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1369 : image.dataWord 10952 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 10952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1370 : image.dataWord 10960 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 10960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1371 : image.dataWord 10968 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 10968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1372 : image.dataWord 10976 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 10976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1373 : image.dataWord 10984 = BitVec.ofNat 64 2220589420716694862 := by rw [dataWord_of_bytes 10984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1374 : image.dataWord 10992 = BitVec.ofNat 64 2365832724936335186 := by rw [dataWord_of_bytes 10992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1375 : image.dataWord 11000 = BitVec.ofNat 64 7050211873426841942 := by rw [dataWord_of_bytes 11000 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_42 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1344 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1344 + r) 0) := by
  match r with
  | 0 => exact dataWord_1344
  | 1 => exact dataWord_1345
  | 2 => exact dataWord_1346
  | 3 => exact dataWord_1347
  | 4 => exact dataWord_1348
  | 5 => exact dataWord_1349
  | 6 => exact dataWord_1350
  | 7 => exact dataWord_1351
  | 8 => exact dataWord_1352
  | 9 => exact dataWord_1353
  | 10 => exact dataWord_1354
  | 11 => exact dataWord_1355
  | 12 => exact dataWord_1356
  | 13 => exact dataWord_1357
  | 14 => exact dataWord_1358
  | 15 => exact dataWord_1359
  | 16 => exact dataWord_1360
  | 17 => exact dataWord_1361
  | 18 => exact dataWord_1362
  | 19 => exact dataWord_1363
  | 20 => exact dataWord_1364
  | 21 => exact dataWord_1365
  | 22 => exact dataWord_1366
  | 23 => exact dataWord_1367
  | 24 => exact dataWord_1368
  | 25 => exact dataWord_1369
  | 26 => exact dataWord_1370
  | 27 => exact dataWord_1371
  | 28 => exact dataWord_1372
  | 29 => exact dataWord_1373
  | 30 => exact dataWord_1374
  | 31 => exact dataWord_1375
  | _ + 32 => omega

private theorem dataWord_1376 : image.dataWord 11008 = BitVec.ofNat 64 6904968569207218518 := by rw [dataWord_of_bytes 11008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1377 : image.dataWord 11016 = BitVec.ofNat 64 6759725264987578194 := by rw [dataWord_of_bytes 11016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1378 : image.dataWord 11024 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 11024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1379 : image.dataWord 11032 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 11032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1380 : image.dataWord 11040 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 11040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1381 : image.dataWord 11048 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 11048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1382 : image.dataWord 11056 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 11056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1383 : image.dataWord 11064 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 11064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1384 : image.dataWord 11072 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 11072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1385 : image.dataWord 11080 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 11080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1386 : image.dataWord 11088 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 11088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1387 : image.dataWord 11096 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 11096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1388 : image.dataWord 11104 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 11104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1389 : image.dataWord 11112 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 11112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1390 : image.dataWord 11120 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 11120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1391 : image.dataWord 11128 = BitVec.ofNat 64 2075406512344093498 := by rw [dataWord_of_bytes 11128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1392 : image.dataWord 11136 = BitVec.ofNat 64 6033448342825816890 := by rw [dataWord_of_bytes 11136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1393 : image.dataWord 11144 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 11144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1394 : image.dataWord 11152 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 11152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1395 : image.dataWord 11160 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 11160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1396 : image.dataWord 11168 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 11168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1397 : image.dataWord 11176 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 11176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1398 : image.dataWord 11184 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 11184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1399 : image.dataWord 11192 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 11192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1400 : image.dataWord 11200 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 11200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1401 : image.dataWord 11208 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 11208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1402 : image.dataWord 11216 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 11216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1403 : image.dataWord 11224 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 11224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1404 : image.dataWord 11232 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 11232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1405 : image.dataWord 11240 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 11240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1406 : image.dataWord 11248 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 11248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1407 : image.dataWord 11256 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 11256 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_43 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1376 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1376 + r) 0) := by
  match r with
  | 0 => exact dataWord_1376
  | 1 => exact dataWord_1377
  | 2 => exact dataWord_1378
  | 3 => exact dataWord_1379
  | 4 => exact dataWord_1380
  | 5 => exact dataWord_1381
  | 6 => exact dataWord_1382
  | 7 => exact dataWord_1383
  | 8 => exact dataWord_1384
  | 9 => exact dataWord_1385
  | 10 => exact dataWord_1386
  | 11 => exact dataWord_1387
  | 12 => exact dataWord_1388
  | 13 => exact dataWord_1389
  | 14 => exact dataWord_1390
  | 15 => exact dataWord_1391
  | 16 => exact dataWord_1392
  | 17 => exact dataWord_1393
  | 18 => exact dataWord_1394
  | 19 => exact dataWord_1395
  | 20 => exact dataWord_1396
  | 21 => exact dataWord_1397
  | 22 => exact dataWord_1398
  | 23 => exact dataWord_1399
  | 24 => exact dataWord_1400
  | 25 => exact dataWord_1401
  | 26 => exact dataWord_1402
  | 27 => exact dataWord_1403
  | 28 => exact dataWord_1404
  | 29 => exact dataWord_1405
  | 30 => exact dataWord_1406
  | 31 => exact dataWord_1407
  | _ + 32 => omega

private theorem dataWord_1408 : image.dataWord 11264 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 11264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1409 : image.dataWord 11272 = BitVec.ofNat 64 1421751247508673080 := by rw [dataWord_of_bytes 11272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1410 : image.dataWord 11280 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 11280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1411 : image.dataWord 11288 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 11288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1412 : image.dataWord 11296 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 11296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1413 : image.dataWord 11304 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 11304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1414 : image.dataWord 11312 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 11312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1415 : image.dataWord 11320 = BitVec.ofNat 64 78250683477019176 := by rw [dataWord_of_bytes 11320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1416 : image.dataWord 11328 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 11328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1417 : image.dataWord 11336 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 11336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1418 : image.dataWord 11344 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 11344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1419 : image.dataWord 11352 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 11352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1420 : image.dataWord 11360 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 11360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1421 : image.dataWord 11368 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 11368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1422 : image.dataWord 11376 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 11376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1423 : image.dataWord 11384 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 11384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1424 : image.dataWord 11392 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 11392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1425 : image.dataWord 11400 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 11400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1426 : image.dataWord 11408 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 11408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1427 : image.dataWord 11416 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 11416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1428 : image.dataWord 11424 = BitVec.ofNat 64 804467204575201703 := by rw [dataWord_of_bytes 11424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1429 : image.dataWord 11432 = BitVec.ofNat 64 949710508794842027 := by rw [dataWord_of_bytes 11432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1430 : image.dataWord 11440 = BitVec.ofNat 64 1094953813014482351 := by rw [dataWord_of_bytes 11440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1431 : image.dataWord 11448 = BitVec.ofNat 64 1240197117234122675 := by rw [dataWord_of_bytes 11448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1432 : image.dataWord 11456 = BitVec.ofNat 64 1385440421453762999 := by rw [dataWord_of_bytes 11456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1433 : image.dataWord 11464 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 11464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1434 : image.dataWord 11472 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 11472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1435 : image.dataWord 11480 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 11480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1436 : image.dataWord 11488 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 11488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1437 : image.dataWord 11496 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 11496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1438 : image.dataWord 11504 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 11504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1439 : image.dataWord 11512 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 11512 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_44 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1408 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1408 + r) 0) := by
  match r with
  | 0 => exact dataWord_1408
  | 1 => exact dataWord_1409
  | 2 => exact dataWord_1410
  | 3 => exact dataWord_1411
  | 4 => exact dataWord_1412
  | 5 => exact dataWord_1413
  | 6 => exact dataWord_1414
  | 7 => exact dataWord_1415
  | 8 => exact dataWord_1416
  | 9 => exact dataWord_1417
  | 10 => exact dataWord_1418
  | 11 => exact dataWord_1419
  | 12 => exact dataWord_1420
  | 13 => exact dataWord_1421
  | 14 => exact dataWord_1422
  | 15 => exact dataWord_1423
  | 16 => exact dataWord_1424
  | 17 => exact dataWord_1425
  | 18 => exact dataWord_1426
  | 19 => exact dataWord_1427
  | 20 => exact dataWord_1428
  | 21 => exact dataWord_1429
  | 22 => exact dataWord_1430
  | 23 => exact dataWord_1431
  | 24 => exact dataWord_1432
  | 25 => exact dataWord_1433
  | 26 => exact dataWord_1434
  | 27 => exact dataWord_1435
  | 28 => exact dataWord_1436
  | 29 => exact dataWord_1437
  | 30 => exact dataWord_1438
  | 31 => exact dataWord_1439
  | _ + 32 => omega

private theorem dataWord_1440 : image.dataWord 11520 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 11520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1441 : image.dataWord 11528 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 11528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1442 : image.dataWord 11536 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 11536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1443 : image.dataWord 11544 = BitVec.ofNat 64 5651194658165691 := by rw [dataWord_of_bytes 11544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1444 : image.dataWord 11552 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 11552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1445 : image.dataWord 11560 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 11560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1446 : image.dataWord 11568 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 11568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1447 : image.dataWord 11576 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 11576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1448 : image.dataWord 11584 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 11584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1449 : image.dataWord 11592 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 11592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1450 : image.dataWord 11600 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 11600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1451 : image.dataWord 11608 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 11608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1452 : image.dataWord 11616 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 11616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1453 : image.dataWord 11624 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 11624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1454 : image.dataWord 11632 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 11632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1455 : image.dataWord 11640 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 11640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1456 : image.dataWord 11648 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 11648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1457 : image.dataWord 11656 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 11656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1458 : image.dataWord 11664 = BitVec.ofNat 64 731905948143323688 := by rw [dataWord_of_bytes 11664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1459 : image.dataWord 11672 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 11672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1460 : image.dataWord 11680 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 11680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1461 : image.dataWord 11688 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 11688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1462 : image.dataWord 11696 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 11696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1463 : image.dataWord 11704 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 11704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1464 : image.dataWord 11712 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 11712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1465 : image.dataWord 11720 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 11720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1466 : image.dataWord 11728 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 11728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1467 : image.dataWord 11736 = BitVec.ofNat 64 20 := by rw [dataWord_of_bytes 11736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1468 : image.dataWord 11744 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 11744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1469 : image.dataWord 11752 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 11752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1470 : image.dataWord 11760 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 11760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1471 : image.dataWord 11768 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 11768 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_45 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1440 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1440 + r) 0) := by
  match r with
  | 0 => exact dataWord_1440
  | 1 => exact dataWord_1441
  | 2 => exact dataWord_1442
  | 3 => exact dataWord_1443
  | 4 => exact dataWord_1444
  | 5 => exact dataWord_1445
  | 6 => exact dataWord_1446
  | 7 => exact dataWord_1447
  | 8 => exact dataWord_1448
  | 9 => exact dataWord_1449
  | 10 => exact dataWord_1450
  | 11 => exact dataWord_1451
  | 12 => exact dataWord_1452
  | 13 => exact dataWord_1453
  | 14 => exact dataWord_1454
  | 15 => exact dataWord_1455
  | 16 => exact dataWord_1456
  | 17 => exact dataWord_1457
  | 18 => exact dataWord_1458
  | 19 => exact dataWord_1459
  | 20 => exact dataWord_1460
  | 21 => exact dataWord_1461
  | 22 => exact dataWord_1462
  | 23 => exact dataWord_1463
  | 24 => exact dataWord_1464
  | 25 => exact dataWord_1465
  | 26 => exact dataWord_1466
  | 27 => exact dataWord_1467
  | 28 => exact dataWord_1468
  | 29 => exact dataWord_1469
  | 30 => exact dataWord_1470
  | 31 => exact dataWord_1471
  | _ + 32 => omega

private theorem dataWord_1472 : image.dataWord 11776 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 11776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1473 : image.dataWord 11784 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 11784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1474 : image.dataWord 11792 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 11792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1475 : image.dataWord 11800 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 11800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1476 : image.dataWord 11808 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 11808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1477 : image.dataWord 11816 = BitVec.ofNat 64 1421751247508673080 := by rw [dataWord_of_bytes 11816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1478 : image.dataWord 11824 = BitVec.ofNat 64 5379913873979413564 := by rw [dataWord_of_bytes 11824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1479 : image.dataWord 11832 = BitVec.ofNat 64 7122833525097056808 := by rw [dataWord_of_bytes 11832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1480 : image.dataWord 11840 = BitVec.ofNat 64 6977590221317038680 := by rw [dataWord_of_bytes 11840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1481 : image.dataWord 11848 = BitVec.ofNat 64 6832346917097398356 := by rw [dataWord_of_bytes 11848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1482 : image.dataWord 11856 = BitVec.ofNat 64 1385522426532552272 := by rw [dataWord_of_bytes 11856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1483 : image.dataWord 11864 = BitVec.ofNat 64 1530683725673403323 := by rw [dataWord_of_bytes 11864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1484 : image.dataWord 11872 = BitVec.ofNat 64 1675927029893043647 := by rw [dataWord_of_bytes 11872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1485 : image.dataWord 11880 = BitVec.ofNat 64 1821170334112683971 := by rw [dataWord_of_bytes 11880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1486 : image.dataWord 11888 = BitVec.ofNat 64 1966413638332324295 := by rw [dataWord_of_bytes 11888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1487 : image.dataWord 11896 = BitVec.ofNat 64 5997137521065860043 := by rw [dataWord_of_bytes 11896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1488 : image.dataWord 11904 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 11904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1489 : image.dataWord 11912 = BitVec.ofNat 64 5661167724403917 := by rw [dataWord_of_bytes 11912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1490 : image.dataWord 11920 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 11920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1491 : image.dataWord 11928 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 11928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1492 : image.dataWord 11936 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 11936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1493 : image.dataWord 11944 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 11944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1494 : image.dataWord 11952 = BitVec.ofNat 64 731845552465381541 := by rw [dataWord_of_bytes 11952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1495 : image.dataWord 11960 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 11960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1496 : image.dataWord 11968 = BitVec.ofNat 64 4762629831967509677 := by rw [dataWord_of_bytes 11968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1497 : image.dataWord 11976 = BitVec.ofNat 64 4617386527747883415 := by rw [dataWord_of_bytes 11976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1498 : image.dataWord 11984 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 11984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1499 : image.dataWord 11992 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 11992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1500 : image.dataWord 12000 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 12000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1501 : image.dataWord 12008 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 12008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1502 : image.dataWord 12016 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 12016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1503 : image.dataWord 12024 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12024 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_46 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1472 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1472 + r) 0) := by
  match r with
  | 0 => exact dataWord_1472
  | 1 => exact dataWord_1473
  | 2 => exact dataWord_1474
  | 3 => exact dataWord_1475
  | 4 => exact dataWord_1476
  | 5 => exact dataWord_1477
  | 6 => exact dataWord_1478
  | 7 => exact dataWord_1479
  | 8 => exact dataWord_1480
  | 9 => exact dataWord_1481
  | 10 => exact dataWord_1482
  | 11 => exact dataWord_1483
  | 12 => exact dataWord_1484
  | 13 => exact dataWord_1485
  | 14 => exact dataWord_1486
  | 15 => exact dataWord_1487
  | 16 => exact dataWord_1488
  | 17 => exact dataWord_1489
  | 18 => exact dataWord_1490
  | 19 => exact dataWord_1491
  | 20 => exact dataWord_1492
  | 21 => exact dataWord_1493
  | 22 => exact dataWord_1494
  | 23 => exact dataWord_1495
  | 24 => exact dataWord_1496
  | 25 => exact dataWord_1497
  | 26 => exact dataWord_1498
  | 27 => exact dataWord_1499
  | 28 => exact dataWord_1500
  | 29 => exact dataWord_1501
  | 30 => exact dataWord_1502
  | 31 => exact dataWord_1503
  | _ + 32 => omega

private theorem dataWord_1504 : image.dataWord 12032 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1505 : image.dataWord 12040 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1506 : image.dataWord 12048 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1507 : image.dataWord 12056 = BitVec.ofNat 64 1494372899618493242 := by rw [dataWord_of_bytes 12056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1508 : image.dataWord 12064 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 12064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1509 : image.dataWord 12072 = BitVec.ofNat 64 1784859508057773890 := by rw [dataWord_of_bytes 12072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1510 : image.dataWord 12080 = BitVec.ofNat 64 1930102812277414214 := by rw [dataWord_of_bytes 12080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1511 : image.dataWord 12088 = BitVec.ofNat 64 2075346116497054538 := by rw [dataWord_of_bytes 12088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1512 : image.dataWord 12096 = BitVec.ofNat 64 2220589420716694862 := by rw [dataWord_of_bytes 12096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1513 : image.dataWord 12104 = BitVec.ofNat 64 7122833524395286354 := by rw [dataWord_of_bytes 12104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1514 : image.dataWord 12112 = BitVec.ofNat 64 6977590221317038680 := by rw [dataWord_of_bytes 12112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1515 : image.dataWord 12120 = BitVec.ofNat 64 6832346917097398356 := by rw [dataWord_of_bytes 12120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1516 : image.dataWord 12128 = BitVec.ofNat 64 1385522426532552272 := by rw [dataWord_of_bytes 12128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1517 : image.dataWord 12136 = BitVec.ofNat 64 1530683725673403323 := by rw [dataWord_of_bytes 12136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1518 : image.dataWord 12144 = BitVec.ofNat 64 1675927029893043647 := by rw [dataWord_of_bytes 12144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1519 : image.dataWord 12152 = BitVec.ofNat 64 1821170334112683971 := by rw [dataWord_of_bytes 12152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1520 : image.dataWord 12160 = BitVec.ofNat 64 1966413638332324295 := by rw [dataWord_of_bytes 12160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1521 : image.dataWord 12168 = BitVec.ofNat 64 5997137521065860043 := by rw [dataWord_of_bytes 12168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1522 : image.dataWord 12176 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 12176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1523 : image.dataWord 12184 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 12184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1524 : image.dataWord 12192 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 12192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1525 : image.dataWord 12200 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 12200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1526 : image.dataWord 12208 = BitVec.ofNat 64 5997137521987427533 := by rw [dataWord_of_bytes 12208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1527 : image.dataWord 12216 = BitVec.ofNat 64 5661167724403917 := by rw [dataWord_of_bytes 12216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1528 : image.dataWord 12224 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 12224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1529 : image.dataWord 12232 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 12232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1530 : image.dataWord 12240 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 12240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1531 : image.dataWord 12248 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 12248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1532 : image.dataWord 12256 = BitVec.ofNat 64 731845552465381541 := by rw [dataWord_of_bytes 12256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1533 : image.dataWord 12264 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 12264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1534 : image.dataWord 12272 = BitVec.ofNat 64 1022332160904662189 := by rw [dataWord_of_bytes 12272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1535 : image.dataWord 12280 = BitVec.ofNat 64 1167575465124302513 := by rw [dataWord_of_bytes 12280 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_47 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1504 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1504 + r) 0) := by
  match r with
  | 0 => exact dataWord_1504
  | 1 => exact dataWord_1505
  | 2 => exact dataWord_1506
  | 3 => exact dataWord_1507
  | 4 => exact dataWord_1508
  | 5 => exact dataWord_1509
  | 6 => exact dataWord_1510
  | 7 => exact dataWord_1511
  | 8 => exact dataWord_1512
  | 9 => exact dataWord_1513
  | 10 => exact dataWord_1514
  | 11 => exact dataWord_1515
  | 12 => exact dataWord_1516
  | 13 => exact dataWord_1517
  | 14 => exact dataWord_1518
  | 15 => exact dataWord_1519
  | 16 => exact dataWord_1520
  | 17 => exact dataWord_1521
  | 18 => exact dataWord_1522
  | 19 => exact dataWord_1523
  | 20 => exact dataWord_1524
  | 21 => exact dataWord_1525
  | 22 => exact dataWord_1526
  | 23 => exact dataWord_1527
  | 24 => exact dataWord_1528
  | 25 => exact dataWord_1529
  | 26 => exact dataWord_1530
  | 27 => exact dataWord_1531
  | 28 => exact dataWord_1532
  | 29 => exact dataWord_1533
  | 30 => exact dataWord_1534
  | 31 => exact dataWord_1535
  | _ + 32 => omega

private theorem dataWord_1536 : image.dataWord 12288 = BitVec.ofNat 64 1312818769343942837 := by rw [dataWord_of_bytes 12288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1537 : image.dataWord 12296 = BitVec.ofNat 64 1385500817300787897 := by rw [dataWord_of_bytes 12296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1538 : image.dataWord 12304 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 12304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1539 : image.dataWord 12312 = BitVec.ofNat 64 5270981395814697383 := by rw [dataWord_of_bytes 12312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1540 : image.dataWord 12320 = BitVec.ofNat 64 5125738092516624549 := by rw [dataWord_of_bytes 12320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1541 : image.dataWord 12328 = BitVec.ofNat 64 4980494788296984225 := by rw [dataWord_of_bytes 12328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1542 : image.dataWord 12336 = BitVec.ofNat 64 4835251484077343901 := by rw [dataWord_of_bytes 12336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1543 : image.dataWord 12344 = BitVec.ofNat 64 4690008179857703577 := by rw [dataWord_of_bytes 12344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1544 : image.dataWord 12352 = BitVec.ofNat 64 4617326131900858517 := by rw [dataWord_of_bytes 12352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1545 : image.dataWord 12360 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 12360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1546 : image.dataWord 12368 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 12368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1547 : image.dataWord 12376 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 12376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1548 : image.dataWord 12384 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 12384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1549 : image.dataWord 12392 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 12392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1550 : image.dataWord 12400 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 12400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1551 : image.dataWord 12408 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 12408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1552 : image.dataWord 12416 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 12416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1553 : image.dataWord 12424 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 12424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1554 : image.dataWord 12432 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 12432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1555 : image.dataWord 12440 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1556 : image.dataWord 12448 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1557 : image.dataWord 12456 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1558 : image.dataWord 12464 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1559 : image.dataWord 12472 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1560 : image.dataWord 12480 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1561 : image.dataWord 12488 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 12488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1562 : image.dataWord 12496 = BitVec.ofNat 64 7159115536207909690 := by rw [dataWord_of_bytes 12496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1563 : image.dataWord 12504 = BitVec.ofNat 64 7013901047371948761 := by rw [dataWord_of_bytes 12504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1564 : image.dataWord 12512 = BitVec.ofNat 64 6868657743152308437 := by rw [dataWord_of_bytes 12512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1565 : image.dataWord 12520 = BitVec.ofNat 64 6723414438932668113 := by rw [dataWord_of_bytes 12520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1566 : image.dataWord 12528 = BitVec.ofNat 64 6578171134713027789 := by rw [dataWord_of_bytes 12528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1567 : image.dataWord 12536 = BitVec.ofNat 64 6432927830493387465 := by rw [dataWord_of_bytes 12536 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_48 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1536 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1536 + r) 0) := by
  match r with
  | 0 => exact dataWord_1536
  | 1 => exact dataWord_1537
  | 2 => exact dataWord_1538
  | 3 => exact dataWord_1539
  | 4 => exact dataWord_1540
  | 5 => exact dataWord_1541
  | 6 => exact dataWord_1542
  | 7 => exact dataWord_1543
  | 8 => exact dataWord_1544
  | 9 => exact dataWord_1545
  | 10 => exact dataWord_1546
  | 11 => exact dataWord_1547
  | 12 => exact dataWord_1548
  | 13 => exact dataWord_1549
  | 14 => exact dataWord_1550
  | 15 => exact dataWord_1551
  | 16 => exact dataWord_1552
  | 17 => exact dataWord_1553
  | 18 => exact dataWord_1554
  | 19 => exact dataWord_1555
  | 20 => exact dataWord_1556
  | 21 => exact dataWord_1557
  | 22 => exact dataWord_1558
  | 23 => exact dataWord_1559
  | 24 => exact dataWord_1560
  | 25 => exact dataWord_1561
  | 26 => exact dataWord_1562
  | 27 => exact dataWord_1563
  | 28 => exact dataWord_1564
  | 29 => exact dataWord_1565
  | 30 => exact dataWord_1566
  | 31 => exact dataWord_1567
  | _ + 32 => omega

private theorem dataWord_1568 : image.dataWord 12544 = BitVec.ofNat 64 6360306178383553241 := by rw [dataWord_of_bytes 12544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1569 : image.dataWord 12552 = BitVec.ofNat 64 6215062874163926979 := by rw [dataWord_of_bytes 12552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1570 : image.dataWord 12560 = BitVec.ofNat 64 1458062073563583161 := by rw [dataWord_of_bytes 12560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1571 : image.dataWord 12568 = BitVec.ofNat 64 1603305377783223485 := by rw [dataWord_of_bytes 12568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1572 : image.dataWord 12576 = BitVec.ofNat 64 1748548682002863809 := by rw [dataWord_of_bytes 12576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1573 : image.dataWord 12584 = BitVec.ofNat 64 7122833524285380805 := by rw [dataWord_of_bytes 12584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1574 : image.dataWord 12592 = BitVec.ofNat 64 6977590221317038680 := by rw [dataWord_of_bytes 12592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1575 : image.dataWord 12600 = BitVec.ofNat 64 6832346917097398356 := by rw [dataWord_of_bytes 12600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1576 : image.dataWord 12608 = BitVec.ofNat 64 6687103612877758032 := by rw [dataWord_of_bytes 12608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1577 : image.dataWord 12616 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 12616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1578 : image.dataWord 12624 = BitVec.ofNat 64 6469178260701272648 := by rw [dataWord_of_bytes 12624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1579 : image.dataWord 12632 = BitVec.ofNat 64 6469178260701258586 := by rw [dataWord_of_bytes 12632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1580 : image.dataWord 12640 = BitVec.ofNat 64 6469178260701258586 := by rw [dataWord_of_bytes 12640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1581 : image.dataWord 12648 = BitVec.ofNat 64 6469178260701258586 := by rw [dataWord_of_bytes 12648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1582 : image.dataWord 12656 = BitVec.ofNat 64 6469178260701258586 := by rw [dataWord_of_bytes 12656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1583 : image.dataWord 12664 = BitVec.ofNat 64 6469178260701258586 := by rw [dataWord_of_bytes 12664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1584 : image.dataWord 12672 = BitVec.ofNat 64 2583416207210652506 := by rw [dataWord_of_bytes 12672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1585 : image.dataWord 12680 = BitVec.ofNat 64 2727533593421816922 := by rw [dataWord_of_bytes 12680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1586 : image.dataWord 12688 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 12688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1587 : image.dataWord 12696 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 12696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1588 : image.dataWord 12704 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 12704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1589 : image.dataWord 12712 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 12712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1590 : image.dataWord 12720 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 12720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1591 : image.dataWord 12728 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 12728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1592 : image.dataWord 12736 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 12736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1593 : image.dataWord 12744 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 12744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1594 : image.dataWord 12752 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 12752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1595 : image.dataWord 12760 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 12760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1596 : image.dataWord 12768 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 12768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1597 : image.dataWord 12776 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 12776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1598 : image.dataWord 12784 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 12784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1599 : image.dataWord 12792 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 12792 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_49 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1568 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1568 + r) 0) := by
  match r with
  | 0 => exact dataWord_1568
  | 1 => exact dataWord_1569
  | 2 => exact dataWord_1570
  | 3 => exact dataWord_1571
  | 4 => exact dataWord_1572
  | 5 => exact dataWord_1573
  | 6 => exact dataWord_1574
  | 7 => exact dataWord_1575
  | 8 => exact dataWord_1576
  | 9 => exact dataWord_1577
  | 10 => exact dataWord_1578
  | 11 => exact dataWord_1579
  | 12 => exact dataWord_1580
  | 13 => exact dataWord_1581
  | 14 => exact dataWord_1582
  | 15 => exact dataWord_1583
  | 16 => exact dataWord_1584
  | 17 => exact dataWord_1585
  | 18 => exact dataWord_1586
  | 19 => exact dataWord_1587
  | 20 => exact dataWord_1588
  | 21 => exact dataWord_1589
  | 22 => exact dataWord_1590
  | 23 => exact dataWord_1591
  | 24 => exact dataWord_1592
  | 25 => exact dataWord_1593
  | 26 => exact dataWord_1594
  | 27 => exact dataWord_1595
  | 28 => exact dataWord_1596
  | 29 => exact dataWord_1597
  | 30 => exact dataWord_1598
  | 31 => exact dataWord_1599
  | _ + 32 => omega

private theorem dataWord_1600 : image.dataWord 12800 = BitVec.ofNat 64 6033448338530769996 := by rw [dataWord_of_bytes 12800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1601 : image.dataWord 12808 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 12808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1602 : image.dataWord 12816 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 12816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1603 : image.dataWord 12824 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 12824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1604 : image.dataWord 12832 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 12832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1605 : image.dataWord 12840 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 12840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1606 : image.dataWord 12848 = BitVec.ofNat 64 5307231826022582566 := by rw [dataWord_of_bytes 12848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1607 : image.dataWord 12856 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 12856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1608 : image.dataWord 12864 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 12864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1609 : image.dataWord 12872 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 12872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1610 : image.dataWord 12880 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 12880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1611 : image.dataWord 12888 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 12888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1612 : image.dataWord 12896 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 12896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1613 : image.dataWord 12904 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 12904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1614 : image.dataWord 12912 = BitVec.ofNat 64 768156378520305684 := by rw [dataWord_of_bytes 12912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1615 : image.dataWord 12920 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 12920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1616 : image.dataWord 12928 = BitVec.ofNat 64 1058642986959572270 := by rw [dataWord_of_bytes 12928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1617 : image.dataWord 12936 = BitVec.ofNat 64 1203886291179212594 := by rw [dataWord_of_bytes 12936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1618 : image.dataWord 12944 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 12944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1619 : image.dataWord 12952 = BitVec.ofNat 64 1421811643355697978 := by rw [dataWord_of_bytes 12952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1620 : image.dataWord 12960 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 12960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1621 : image.dataWord 12968 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 12968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1622 : image.dataWord 12976 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 12976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1623 : image.dataWord 12984 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 12984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1624 : image.dataWord 12992 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 12992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1625 : image.dataWord 13000 = BitVec.ofNat 64 78250683477019176 := by rw [dataWord_of_bytes 13000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1626 : image.dataWord 13008 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 13008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1627 : image.dataWord 13016 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 13016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1628 : image.dataWord 13024 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 13024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1629 : image.dataWord 13032 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 13032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1630 : image.dataWord 13040 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 13040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1631 : image.dataWord 13048 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 13048 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_50 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1600 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1600 + r) 0) := by
  match r with
  | 0 => exact dataWord_1600
  | 1 => exact dataWord_1601
  | 2 => exact dataWord_1602
  | 3 => exact dataWord_1603
  | 4 => exact dataWord_1604
  | 5 => exact dataWord_1605
  | 6 => exact dataWord_1606
  | 7 => exact dataWord_1607
  | 8 => exact dataWord_1608
  | 9 => exact dataWord_1609
  | 10 => exact dataWord_1610
  | 11 => exact dataWord_1611
  | 12 => exact dataWord_1612
  | 13 => exact dataWord_1613
  | 14 => exact dataWord_1614
  | 15 => exact dataWord_1615
  | 16 => exact dataWord_1616
  | 17 => exact dataWord_1617
  | 18 => exact dataWord_1618
  | 19 => exact dataWord_1619
  | 20 => exact dataWord_1620
  | 21 => exact dataWord_1621
  | 22 => exact dataWord_1622
  | 23 => exact dataWord_1623
  | 24 => exact dataWord_1624
  | 25 => exact dataWord_1625
  | 26 => exact dataWord_1626
  | 27 => exact dataWord_1627
  | 28 => exact dataWord_1628
  | 29 => exact dataWord_1629
  | 30 => exact dataWord_1630
  | 31 => exact dataWord_1631
  | _ + 32 => omega

private theorem dataWord_1632 : image.dataWord 13056 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 13056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1633 : image.dataWord 13064 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 13064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1634 : image.dataWord 13072 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 13072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1635 : image.dataWord 13080 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 13080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1636 : image.dataWord 13088 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 13088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1637 : image.dataWord 13096 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 13096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1638 : image.dataWord 13104 = BitVec.ofNat 64 731845553386949031 := by rw [dataWord_of_bytes 13104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1639 : image.dataWord 13112 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 13112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1640 : image.dataWord 13120 = BitVec.ofNat 64 1022332160904662189 := by rw [dataWord_of_bytes 13120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1641 : image.dataWord 13128 = BitVec.ofNat 64 1167575465124302513 := by rw [dataWord_of_bytes 13128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1642 : image.dataWord 13136 = BitVec.ofNat 64 1312818769343942837 := by rw [dataWord_of_bytes 13136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1643 : image.dataWord 13144 = BitVec.ofNat 64 5343542652077478585 := by rw [dataWord_of_bytes 13144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1644 : image.dataWord 13152 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 13152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1645 : image.dataWord 13160 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 13160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1646 : image.dataWord 13168 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 13168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1647 : image.dataWord 13176 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 13176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1648 : image.dataWord 13184 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 13184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1649 : image.dataWord 13192 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 13192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1650 : image.dataWord 13200 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 13200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1651 : image.dataWord 13208 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 13208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1652 : image.dataWord 13216 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 13216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1653 : image.dataWord 13224 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 13224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1654 : image.dataWord 13232 = BitVec.ofNat 64 5651194658165691 := by rw [dataWord_of_bytes 13232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1655 : image.dataWord 13240 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 13240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1656 : image.dataWord 13248 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 13248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1657 : image.dataWord 13256 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 13256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1658 : image.dataWord 13264 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 13264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1659 : image.dataWord 13272 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 13272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1660 : image.dataWord 13280 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 13280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1661 : image.dataWord 13288 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 13288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1662 : image.dataWord 13296 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 13296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1663 : image.dataWord 13304 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 13304 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_51 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1632 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1632 + r) 0) := by
  match r with
  | 0 => exact dataWord_1632
  | 1 => exact dataWord_1633
  | 2 => exact dataWord_1634
  | 3 => exact dataWord_1635
  | 4 => exact dataWord_1636
  | 5 => exact dataWord_1637
  | 6 => exact dataWord_1638
  | 7 => exact dataWord_1639
  | 8 => exact dataWord_1640
  | 9 => exact dataWord_1641
  | 10 => exact dataWord_1642
  | 11 => exact dataWord_1643
  | 12 => exact dataWord_1644
  | 13 => exact dataWord_1645
  | 14 => exact dataWord_1646
  | 15 => exact dataWord_1647
  | 16 => exact dataWord_1648
  | 17 => exact dataWord_1649
  | 18 => exact dataWord_1650
  | 19 => exact dataWord_1651
  | 20 => exact dataWord_1652
  | 21 => exact dataWord_1653
  | 22 => exact dataWord_1654
  | 23 => exact dataWord_1655
  | 24 => exact dataWord_1656
  | 25 => exact dataWord_1657
  | 26 => exact dataWord_1658
  | 27 => exact dataWord_1659
  | 28 => exact dataWord_1660
  | 29 => exact dataWord_1661
  | 30 => exact dataWord_1662
  | 31 => exact dataWord_1663
  | _ + 32 => omega

private theorem dataWord_1664 : image.dataWord 13312 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 13312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1665 : image.dataWord 13320 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 13320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1666 : image.dataWord 13328 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 13328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1667 : image.dataWord 13336 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 13336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1668 : image.dataWord 13344 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 13344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1669 : image.dataWord 13352 = BitVec.ofNat 64 731905948143323688 := by rw [dataWord_of_bytes 13352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1670 : image.dataWord 13360 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 13360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1671 : image.dataWord 13368 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 13368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1672 : image.dataWord 13376 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 13376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1673 : image.dataWord 13384 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 13384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1674 : image.dataWord 13392 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 13392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1675 : image.dataWord 13400 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 13400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1676 : image.dataWord 13408 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 13408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1677 : image.dataWord 13416 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 13416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1678 : image.dataWord 13424 = BitVec.ofNat 64 20 := by rw [dataWord_of_bytes 13424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1679 : image.dataWord 13432 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 13432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1680 : image.dataWord 13440 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 13440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1681 : image.dataWord 13448 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 13448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1682 : image.dataWord 13456 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 13456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1683 : image.dataWord 13464 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 13464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1684 : image.dataWord 13472 = BitVec.ofNat 64 4726258609144007208 := by rw [dataWord_of_bytes 13472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1685 : image.dataWord 13480 = BitVec.ofNat 64 768156379441873174 := by rw [dataWord_of_bytes 13480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1686 : image.dataWord 13488 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 13488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1687 : image.dataWord 13496 = BitVec.ofNat 64 1058642986959572270 := by rw [dataWord_of_bytes 13496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1688 : image.dataWord 13504 = BitVec.ofNat 64 1203886291179212594 := by rw [dataWord_of_bytes 13504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1689 : image.dataWord 13512 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 13512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1690 : image.dataWord 13520 = BitVec.ofNat 64 1494372899618493242 := by rw [dataWord_of_bytes 13520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1691 : image.dataWord 13528 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 13528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1692 : image.dataWord 13536 = BitVec.ofNat 64 5525157179120621378 := by rw [dataWord_of_bytes 13536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1693 : image.dataWord 13544 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 13544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1694 : image.dataWord 13552 = BitVec.ofNat 64 7122833525536672296 := by rw [dataWord_of_bytes 13552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1695 : image.dataWord 13560 = BitVec.ofNat 64 6977590221317038680 := by rw [dataWord_of_bytes 13560 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_52 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1664 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1664 + r) 0) := by
  match r with
  | 0 => exact dataWord_1664
  | 1 => exact dataWord_1665
  | 2 => exact dataWord_1666
  | 3 => exact dataWord_1667
  | 4 => exact dataWord_1668
  | 5 => exact dataWord_1669
  | 6 => exact dataWord_1670
  | 7 => exact dataWord_1671
  | 8 => exact dataWord_1672
  | 9 => exact dataWord_1673
  | 10 => exact dataWord_1674
  | 11 => exact dataWord_1675
  | 12 => exact dataWord_1676
  | 13 => exact dataWord_1677
  | 14 => exact dataWord_1678
  | 15 => exact dataWord_1679
  | 16 => exact dataWord_1680
  | 17 => exact dataWord_1681
  | 18 => exact dataWord_1682
  | 19 => exact dataWord_1683
  | 20 => exact dataWord_1684
  | 21 => exact dataWord_1685
  | 22 => exact dataWord_1686
  | 23 => exact dataWord_1687
  | 24 => exact dataWord_1688
  | 25 => exact dataWord_1689
  | 26 => exact dataWord_1690
  | 27 => exact dataWord_1691
  | 28 => exact dataWord_1692
  | 29 => exact dataWord_1693
  | 30 => exact dataWord_1694
  | 31 => exact dataWord_1695
  | _ + 32 => omega

private theorem dataWord_1696 : image.dataWord 13568 = BitVec.ofNat 64 6832346917097398356 := by rw [dataWord_of_bytes 13568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1697 : image.dataWord 13576 = BitVec.ofNat 64 1458062074814881360 := by rw [dataWord_of_bytes 13576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1698 : image.dataWord 13584 = BitVec.ofNat 64 1603305377783223485 := by rw [dataWord_of_bytes 13584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1699 : image.dataWord 13592 = BitVec.ofNat 64 1748548682002863809 := by rw [dataWord_of_bytes 13592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1700 : image.dataWord 13600 = BitVec.ofNat 64 1893791986222504133 := by rw [dataWord_of_bytes 13600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1701 : image.dataWord 13608 = BitVec.ofNat 64 2039035290442144457 := by rw [dataWord_of_bytes 13608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1702 : image.dataWord 13616 = BitVec.ofNat 64 2111717338398989517 := by rw [dataWord_of_bytes 13616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1703 : image.dataWord 13624 = BitVec.ofNat 64 2111717338399003579 := by rw [dataWord_of_bytes 13624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1704 : image.dataWord 13632 = BitVec.ofNat 64 2111717338399003579 := by rw [dataWord_of_bytes 13632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1705 : image.dataWord 13640 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 13640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1706 : image.dataWord 13648 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 13648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1707 : image.dataWord 13656 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 13656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1708 : image.dataWord 13664 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 13664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1709 : image.dataWord 13672 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 13672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1710 : image.dataWord 13680 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 13680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1711 : image.dataWord 13688 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 13688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1712 : image.dataWord 13696 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 13696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1713 : image.dataWord 13704 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 13704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1714 : image.dataWord 13712 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 13712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1715 : image.dataWord 13720 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 13720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1716 : image.dataWord 13728 = BitVec.ofNat 64 5997176308602716180 := by rw [dataWord_of_bytes 13728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1717 : image.dataWord 13736 = BitVec.ofNat 64 5851954613614826169 := by rw [dataWord_of_bytes 13736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1718 : image.dataWord 13744 = BitVec.ofNat 64 5706711309395185845 := by rw [dataWord_of_bytes 13744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1719 : image.dataWord 13752 = BitVec.ofNat 64 5561468005175545521 := by rw [dataWord_of_bytes 13752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1720 : image.dataWord 13760 = BitVec.ofNat 64 5416224700955905197 := by rw [dataWord_of_bytes 13760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1721 : image.dataWord 13768 = BitVec.ofNat 64 1385500818222369449 := by rw [dataWord_of_bytes 13768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1722 : image.dataWord 13776 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 13776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1723 : image.dataWord 13784 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 13784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1724 : image.dataWord 13792 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 13792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1725 : image.dataWord 13800 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 13800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1726 : image.dataWord 13808 = BitVec.ofNat 64 1385440422383733159 := by rw [dataWord_of_bytes 13808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1727 : image.dataWord 13816 = BitVec.ofNat 64 1530683725673403323 := by rw [dataWord_of_bytes 13816 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_53 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1696 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1696 + r) 0) := by
  match r with
  | 0 => exact dataWord_1696
  | 1 => exact dataWord_1697
  | 2 => exact dataWord_1698
  | 3 => exact dataWord_1699
  | 4 => exact dataWord_1700
  | 5 => exact dataWord_1701
  | 6 => exact dataWord_1702
  | 7 => exact dataWord_1703
  | 8 => exact dataWord_1704
  | 9 => exact dataWord_1705
  | 10 => exact dataWord_1706
  | 11 => exact dataWord_1707
  | 12 => exact dataWord_1708
  | 13 => exact dataWord_1709
  | 14 => exact dataWord_1710
  | 15 => exact dataWord_1711
  | 16 => exact dataWord_1712
  | 17 => exact dataWord_1713
  | 18 => exact dataWord_1714
  | 19 => exact dataWord_1715
  | 20 => exact dataWord_1716
  | 21 => exact dataWord_1717
  | 22 => exact dataWord_1718
  | 23 => exact dataWord_1719
  | 24 => exact dataWord_1720
  | 25 => exact dataWord_1721
  | 26 => exact dataWord_1722
  | 27 => exact dataWord_1723
  | 28 => exact dataWord_1724
  | 29 => exact dataWord_1725
  | 30 => exact dataWord_1726
  | 31 => exact dataWord_1727
  | _ + 32 => omega

private theorem dataWord_1728 : image.dataWord 13824 = BitVec.ofNat 64 1675927029893043647 := by rw [dataWord_of_bytes 13824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1729 : image.dataWord 13832 = BitVec.ofNat 64 1821170334112683971 := by rw [dataWord_of_bytes 13832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1730 : image.dataWord 13840 = BitVec.ofNat 64 1966413638332324295 := by rw [dataWord_of_bytes 13840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1731 : image.dataWord 13848 = BitVec.ofNat 64 2111656942551964619 := by rw [dataWord_of_bytes 13848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1732 : image.dataWord 13856 = BitVec.ofNat 64 5997197917834452431 := by rw [dataWord_of_bytes 13856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1733 : image.dataWord 13864 = BitVec.ofNat 64 2184278594661784781 := by rw [dataWord_of_bytes 13864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1734 : image.dataWord 13872 = BitVec.ofNat 64 2329521898881425105 := by rw [dataWord_of_bytes 13872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1735 : image.dataWord 13880 = BitVec.ofNat 64 7086522699481768923 := by rw [dataWord_of_bytes 13880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1736 : image.dataWord 13888 = BitVec.ofNat 64 6941279395262128599 := by rw [dataWord_of_bytes 13888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1737 : image.dataWord 13896 = BitVec.ofNat 64 6796036091042488275 := by rw [dataWord_of_bytes 13896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1738 : image.dataWord 13904 = BitVec.ofNat 64 1349211600477642191 := by rw [dataWord_of_bytes 13904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1739 : image.dataWord 13912 = BitVec.ofNat 64 1494372899618493242 := by rw [dataWord_of_bytes 13912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1740 : image.dataWord 13920 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 13920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1741 : image.dataWord 13928 = BitVec.ofNat 64 1784859508057773890 := by rw [dataWord_of_bytes 13928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1742 : image.dataWord 13936 = BitVec.ofNat 64 1930102812277414214 := by rw [dataWord_of_bytes 13936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1743 : image.dataWord 13944 = BitVec.ofNat 64 5960826695010949962 := by rw [dataWord_of_bytes 13944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1744 : image.dataWord 13952 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 13952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1745 : image.dataWord 13960 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 13960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1746 : image.dataWord 13968 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 13968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1747 : image.dataWord 13976 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 13976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1748 : image.dataWord 13984 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 13984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1749 : image.dataWord 13992 = BitVec.ofNat 64 5960826695932517452 := by rw [dataWord_of_bytes 13992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1750 : image.dataWord 14000 = BitVec.ofNat 64 78250683477007436 := by rw [dataWord_of_bytes 14000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1751 : image.dataWord 14008 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 14008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1752 : image.dataWord 14016 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 14016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1753 : image.dataWord 14024 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 14024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1754 : image.dataWord 14032 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 14032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1755 : image.dataWord 14040 = BitVec.ofNat 64 5960866033225173415 := by rw [dataWord_of_bytes 14040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1756 : image.dataWord 14048 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 14048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1757 : image.dataWord 14056 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 14056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1758 : image.dataWord 14064 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 14064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1759 : image.dataWord 14072 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 14072 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_54 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1728 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1728 + r) 0) := by
  match r with
  | 0 => exact dataWord_1728
  | 1 => exact dataWord_1729
  | 2 => exact dataWord_1730
  | 3 => exact dataWord_1731
  | 4 => exact dataWord_1732
  | 5 => exact dataWord_1733
  | 6 => exact dataWord_1734
  | 7 => exact dataWord_1735
  | 8 => exact dataWord_1736
  | 9 => exact dataWord_1737
  | 10 => exact dataWord_1738
  | 11 => exact dataWord_1739
  | 12 => exact dataWord_1740
  | 13 => exact dataWord_1741
  | 14 => exact dataWord_1742
  | 15 => exact dataWord_1743
  | 16 => exact dataWord_1744
  | 17 => exact dataWord_1745
  | 18 => exact dataWord_1746
  | 19 => exact dataWord_1747
  | 20 => exact dataWord_1748
  | 21 => exact dataWord_1749
  | 22 => exact dataWord_1750
  | 23 => exact dataWord_1751
  | 24 => exact dataWord_1752
  | 25 => exact dataWord_1753
  | 26 => exact dataWord_1754
  | 27 => exact dataWord_1755
  | 28 => exact dataWord_1756
  | 29 => exact dataWord_1757
  | 30 => exact dataWord_1758
  | 31 => exact dataWord_1759
  | _ + 32 => omega

private theorem dataWord_1760 : image.dataWord 14080 = BitVec.ofNat 64 1349189992167459368 := by rw [dataWord_of_bytes 14080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1761 : image.dataWord 14088 = BitVec.ofNat 64 1349189991245891878 := by rw [dataWord_of_bytes 14088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1762 : image.dataWord 14096 = BitVec.ofNat 64 1349189991245891878 := by rw [dataWord_of_bytes 14096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1763 : image.dataWord 14104 = BitVec.ofNat 64 5650635382409510 := by rw [dataWord_of_bytes 14104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1764 : image.dataWord 14112 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 14112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1765 : image.dataWord 14120 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 14120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1766 : image.dataWord 14128 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 14128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1767 : image.dataWord 14136 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 14136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1768 : image.dataWord 14144 = BitVec.ofNat 64 4617326130979276965 := by rw [dataWord_of_bytes 14144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1769 : image.dataWord 14152 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1770 : image.dataWord 14160 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1771 : image.dataWord 14168 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1772 : image.dataWord 14176 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1773 : image.dataWord 14184 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1774 : image.dataWord 14192 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1775 : image.dataWord 14200 = BitVec.ofNat 64 731845552465395731 := by rw [dataWord_of_bytes 14200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1776 : image.dataWord 14208 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 14208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1777 : image.dataWord 14216 = BitVec.ofNat 64 1022332160904662189 := by rw [dataWord_of_bytes 14216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1778 : image.dataWord 14224 = BitVec.ofNat 64 1167575465124302513 := by rw [dataWord_of_bytes 14224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1779 : image.dataWord 14232 = BitVec.ofNat 64 1312818769343942837 := by rw [dataWord_of_bytes 14232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1780 : image.dataWord 14240 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 14240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1781 : image.dataWord 14248 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 14248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1782 : image.dataWord 14256 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 14256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1783 : image.dataWord 14264 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 14264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1784 : image.dataWord 14272 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 14272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1785 : image.dataWord 14280 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 14280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1786 : image.dataWord 14288 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 14288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1787 : image.dataWord 14296 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 14296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1788 : image.dataWord 14304 = BitVec.ofNat 64 5270417888420172473 := by rw [dataWord_of_bytes 14304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1789 : image.dataWord 14312 = BitVec.ofNat 64 1385440421453762999 := by rw [dataWord_of_bytes 14312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1790 : image.dataWord 14320 = BitVec.ofNat 64 1530683725673403323 := by rw [dataWord_of_bytes 14320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1791 : image.dataWord 14328 = BitVec.ofNat 64 1675927029893043647 := by rw [dataWord_of_bytes 14328 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_55 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1760 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1760 + r) 0) := by
  match r with
  | 0 => exact dataWord_1760
  | 1 => exact dataWord_1761
  | 2 => exact dataWord_1762
  | 3 => exact dataWord_1763
  | 4 => exact dataWord_1764
  | 5 => exact dataWord_1765
  | 6 => exact dataWord_1766
  | 7 => exact dataWord_1767
  | 8 => exact dataWord_1768
  | 9 => exact dataWord_1769
  | 10 => exact dataWord_1770
  | 11 => exact dataWord_1771
  | 12 => exact dataWord_1772
  | 13 => exact dataWord_1773
  | 14 => exact dataWord_1774
  | 15 => exact dataWord_1775
  | 16 => exact dataWord_1776
  | 17 => exact dataWord_1777
  | 18 => exact dataWord_1778
  | 19 => exact dataWord_1779
  | 20 => exact dataWord_1780
  | 21 => exact dataWord_1781
  | 22 => exact dataWord_1782
  | 23 => exact dataWord_1783
  | 24 => exact dataWord_1784
  | 25 => exact dataWord_1785
  | 26 => exact dataWord_1786
  | 27 => exact dataWord_1787
  | 28 => exact dataWord_1788
  | 29 => exact dataWord_1789
  | 30 => exact dataWord_1790
  | 31 => exact dataWord_1791
  | _ + 32 => omega

private theorem dataWord_1792 : image.dataWord 14336 = BitVec.ofNat 64 1821170334112683971 := by rw [dataWord_of_bytes 14336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1793 : image.dataWord 14344 = BitVec.ofNat 64 1966413638332324295 := by rw [dataWord_of_bytes 14344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1794 : image.dataWord 14352 = BitVec.ofNat 64 2111656942551964619 := by rw [dataWord_of_bytes 14352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1795 : image.dataWord 14360 = BitVec.ofNat 64 7086522699481768923 := by rw [dataWord_of_bytes 14360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1796 : image.dataWord 14368 = BitVec.ofNat 64 6941279395262128599 := by rw [dataWord_of_bytes 14368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1797 : image.dataWord 14376 = BitVec.ofNat 64 6796036091042488275 := by rw [dataWord_of_bytes 14376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1798 : image.dataWord 14384 = BitVec.ofNat 64 6650792786822847951 := by rw [dataWord_of_bytes 14384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1799 : image.dataWord 14392 = BitVec.ofNat 64 6505549482603207627 := by rw [dataWord_of_bytes 14392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1800 : image.dataWord 14400 = BitVec.ofNat 64 6360306178383567303 := by rw [dataWord_of_bytes 14400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1801 : image.dataWord 14408 = BitVec.ofNat 64 6215062874163926979 := by rw [dataWord_of_bytes 14408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1802 : image.dataWord 14416 = BitVec.ofNat 64 6069819569944286655 := by rw [dataWord_of_bytes 14416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1803 : image.dataWord 14424 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 14424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1804 : image.dataWord 14432 = BitVec.ofNat 64 1966474034179363255 := by rw [dataWord_of_bytes 14432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1805 : image.dataWord 14440 = BitVec.ofNat 64 1966474034179363255 := by rw [dataWord_of_bytes 14440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1806 : image.dataWord 14448 = BitVec.ofNat 64 1966474034179363255 := by rw [dataWord_of_bytes 14448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1807 : image.dataWord 14456 = BitVec.ofNat 64 1966474034179363255 := by rw [dataWord_of_bytes 14456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1808 : image.dataWord 14464 = BitVec.ofNat 64 1966474034179363255 := by rw [dataWord_of_bytes 14464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1809 : image.dataWord 14472 = BitVec.ofNat 64 7195434668856332727 := by rw [dataWord_of_bytes 14472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1810 : image.dataWord 14480 = BitVec.ofNat 64 7050211873426858842 := by rw [dataWord_of_bytes 14480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1811 : image.dataWord 14488 = BitVec.ofNat 64 6904968569207218518 := by rw [dataWord_of_bytes 14488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1812 : image.dataWord 14496 = BitVec.ofNat 64 6759725264987578194 := by rw [dataWord_of_bytes 14496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1813 : image.dataWord 14504 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 14504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1814 : image.dataWord 14512 = BitVec.ofNat 64 2583758078034402122 := by rw [dataWord_of_bytes 14512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1815 : image.dataWord 14520 = BitVec.ofNat 64 2583758077112834632 := by rw [dataWord_of_bytes 14520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1816 : image.dataWord 14528 = BitVec.ofNat 64 2583758077112834632 := by rw [dataWord_of_bytes 14528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1817 : image.dataWord 14536 = BitVec.ofNat 64 2583758077112834632 := by rw [dataWord_of_bytes 14536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1818 : image.dataWord 14544 = BitVec.ofNat 64 2583758077112834632 := by rw [dataWord_of_bytes 14544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1819 : image.dataWord 14552 = BitVec.ofNat 64 2583758077112834632 := by rw [dataWord_of_bytes 14552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1820 : image.dataWord 14560 = BitVec.ofNat 64 2583758077112834632 := by rw [dataWord_of_bytes 14560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1821 : image.dataWord 14568 = BitVec.ofNat 64 2583758077112834632 := by rw [dataWord_of_bytes 14568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1822 : image.dataWord 14576 = BitVec.ofNat 64 2583758077112834632 := by rw [dataWord_of_bytes 14576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1823 : image.dataWord 14584 = BitVec.ofNat 64 6541860307736405083 := by rw [dataWord_of_bytes 14584 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_56 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1792 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1792 + r) 0) := by
  match r with
  | 0 => exact dataWord_1792
  | 1 => exact dataWord_1793
  | 2 => exact dataWord_1794
  | 3 => exact dataWord_1795
  | 4 => exact dataWord_1796
  | 5 => exact dataWord_1797
  | 6 => exact dataWord_1798
  | 7 => exact dataWord_1799
  | 8 => exact dataWord_1800
  | 9 => exact dataWord_1801
  | 10 => exact dataWord_1802
  | 11 => exact dataWord_1803
  | 12 => exact dataWord_1804
  | 13 => exact dataWord_1805
  | 14 => exact dataWord_1806
  | 15 => exact dataWord_1807
  | 16 => exact dataWord_1808
  | 17 => exact dataWord_1809
  | 18 => exact dataWord_1810
  | 19 => exact dataWord_1811
  | 20 => exact dataWord_1812
  | 21 => exact dataWord_1813
  | 22 => exact dataWord_1814
  | 23 => exact dataWord_1815
  | 24 => exact dataWord_1816
  | 25 => exact dataWord_1817
  | 26 => exact dataWord_1818
  | 27 => exact dataWord_1819
  | 28 => exact dataWord_1820
  | 29 => exact dataWord_1821
  | 30 => exact dataWord_1822
  | 31 => exact dataWord_1823
  | _ + 32 => omega

private theorem dataWord_1824 : image.dataWord 14592 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 14592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1825 : image.dataWord 14600 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 14600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1826 : image.dataWord 14608 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 14608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1827 : image.dataWord 14616 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 14616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1828 : image.dataWord 14624 = BitVec.ofNat 64 5888205043822711352 := by rw [dataWord_of_bytes 14624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1829 : image.dataWord 14632 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 14632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1830 : image.dataWord 14640 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 14640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1831 : image.dataWord 14648 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 14648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1832 : image.dataWord 14656 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 14656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1833 : image.dataWord 14664 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 14664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1834 : image.dataWord 14672 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 14672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1835 : image.dataWord 14680 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 14680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1836 : image.dataWord 14688 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 14688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1837 : image.dataWord 14696 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 14696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1838 : image.dataWord 14704 = BitVec.ofNat 64 2074501682976922442 := by rw [dataWord_of_bytes 14704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1839 : image.dataWord 14712 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 14712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1840 : image.dataWord 14720 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 14720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1841 : image.dataWord 14728 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 14728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1842 : image.dataWord 14736 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 14736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1843 : image.dataWord 14744 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 14744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1844 : image.dataWord 14752 = BitVec.ofNat 64 1276568340057639206 := by rw [dataWord_of_bytes 14752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1845 : image.dataWord 14760 = BitVec.ofNat 64 5650639677362744 := by rw [dataWord_of_bytes 14760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1846 : image.dataWord 14768 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 14768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1847 : image.dataWord 14776 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 14776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1848 : image.dataWord 14784 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 14784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1849 : image.dataWord 14792 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 14792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1850 : image.dataWord 14800 = BitVec.ofNat 64 4617326130979276965 := by rw [dataWord_of_bytes 14800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1851 : image.dataWord 14808 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1852 : image.dataWord 14816 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1853 : image.dataWord 14824 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1854 : image.dataWord 14832 = BitVec.ofNat 64 731845553386949031 := by rw [dataWord_of_bytes 14832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1855 : image.dataWord 14840 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 14840 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_57 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1824 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1824 + r) 0) := by
  match r with
  | 0 => exact dataWord_1824
  | 1 => exact dataWord_1825
  | 2 => exact dataWord_1826
  | 3 => exact dataWord_1827
  | 4 => exact dataWord_1828
  | 5 => exact dataWord_1829
  | 6 => exact dataWord_1830
  | 7 => exact dataWord_1831
  | 8 => exact dataWord_1832
  | 9 => exact dataWord_1833
  | 10 => exact dataWord_1834
  | 11 => exact dataWord_1835
  | 12 => exact dataWord_1836
  | 13 => exact dataWord_1837
  | 14 => exact dataWord_1838
  | 15 => exact dataWord_1839
  | 16 => exact dataWord_1840
  | 17 => exact dataWord_1841
  | 18 => exact dataWord_1842
  | 19 => exact dataWord_1843
  | 20 => exact dataWord_1844
  | 21 => exact dataWord_1845
  | 22 => exact dataWord_1846
  | 23 => exact dataWord_1847
  | 24 => exact dataWord_1848
  | 25 => exact dataWord_1849
  | 26 => exact dataWord_1850
  | 27 => exact dataWord_1851
  | 28 => exact dataWord_1852
  | 29 => exact dataWord_1853
  | 30 => exact dataWord_1854
  | 31 => exact dataWord_1855
  | _ + 32 => omega

private theorem dataWord_1856 : image.dataWord 14848 = BitVec.ofNat 64 1022332160904662189 := by rw [dataWord_of_bytes 14848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1857 : image.dataWord 14856 = BitVec.ofNat 64 1167575465124302513 := by rw [dataWord_of_bytes 14856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1858 : image.dataWord 14864 = BitVec.ofNat 64 1312818769343942837 := by rw [dataWord_of_bytes 14864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1859 : image.dataWord 14872 = BitVec.ofNat 64 1385500817300787897 := by rw [dataWord_of_bytes 14872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1860 : image.dataWord 14880 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 14880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1861 : image.dataWord 14888 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 14888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1862 : image.dataWord 14896 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 14896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1863 : image.dataWord 14904 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 14904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1864 : image.dataWord 14912 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 14912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1865 : image.dataWord 14920 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 14920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1866 : image.dataWord 14928 = BitVec.ofNat 64 5198359744626444711 := by rw [dataWord_of_bytes 14928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1867 : image.dataWord 14936 = BitVec.ofNat 64 5053116440406804387 := by rw [dataWord_of_bytes 14936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1868 : image.dataWord 14944 = BitVec.ofNat 64 4907873136187164063 := by rw [dataWord_of_bytes 14944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1869 : image.dataWord 14952 = BitVec.ofNat 64 4762629831967523739 := by rw [dataWord_of_bytes 14952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1870 : image.dataWord 14960 = BitVec.ofNat 64 4617386527747883415 := by rw [dataWord_of_bytes 14960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1871 : image.dataWord 14968 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1872 : image.dataWord 14976 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1873 : image.dataWord 14984 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1874 : image.dataWord 14992 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 14992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1875 : image.dataWord 15000 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 15000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1876 : image.dataWord 15008 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 15008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1877 : image.dataWord 15016 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 15016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1878 : image.dataWord 15024 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 15024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1879 : image.dataWord 15032 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 15032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1880 : image.dataWord 15040 = BitVec.ofNat 64 731845553386949031 := by rw [dataWord_of_bytes 15040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1881 : image.dataWord 15048 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 15048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1882 : image.dataWord 15056 = BitVec.ofNat 64 1022332160904662189 := by rw [dataWord_of_bytes 15056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1883 : image.dataWord 15064 = BitVec.ofNat 64 1167575465124302513 := by rw [dataWord_of_bytes 15064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1884 : image.dataWord 15072 = BitVec.ofNat 64 1312818769343942837 := by rw [dataWord_of_bytes 15072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1885 : image.dataWord 15080 = BitVec.ofNat 64 1385500817300787897 := by rw [dataWord_of_bytes 15080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1886 : image.dataWord 15088 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 15088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1887 : image.dataWord 15096 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 15096 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_58 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1856 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1856 + r) 0) := by
  match r with
  | 0 => exact dataWord_1856
  | 1 => exact dataWord_1857
  | 2 => exact dataWord_1858
  | 3 => exact dataWord_1859
  | 4 => exact dataWord_1860
  | 5 => exact dataWord_1861
  | 6 => exact dataWord_1862
  | 7 => exact dataWord_1863
  | 8 => exact dataWord_1864
  | 9 => exact dataWord_1865
  | 10 => exact dataWord_1866
  | 11 => exact dataWord_1867
  | 12 => exact dataWord_1868
  | 13 => exact dataWord_1869
  | 14 => exact dataWord_1870
  | 15 => exact dataWord_1871
  | 16 => exact dataWord_1872
  | 17 => exact dataWord_1873
  | 18 => exact dataWord_1874
  | 19 => exact dataWord_1875
  | 20 => exact dataWord_1876
  | 21 => exact dataWord_1877
  | 22 => exact dataWord_1878
  | 23 => exact dataWord_1879
  | 24 => exact dataWord_1880
  | 25 => exact dataWord_1881
  | 26 => exact dataWord_1882
  | 27 => exact dataWord_1883
  | 28 => exact dataWord_1884
  | 29 => exact dataWord_1885
  | 30 => exact dataWord_1886
  | 31 => exact dataWord_1887
  | _ + 32 => omega

private theorem dataWord_1888 : image.dataWord 15104 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 15104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1889 : image.dataWord 15112 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 15112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1890 : image.dataWord 15120 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 15120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1891 : image.dataWord 15128 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 15128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1892 : image.dataWord 15136 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 15136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1893 : image.dataWord 15144 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 15144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1894 : image.dataWord 15152 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 15152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1895 : image.dataWord 15160 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 15160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1896 : image.dataWord 15168 = BitVec.ofNat 64 5651189441644967 := by rw [dataWord_of_bytes 15168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1897 : image.dataWord 15176 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 15176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1898 : image.dataWord 15184 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 15184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1899 : image.dataWord 15192 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 15192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1900 : image.dataWord 15200 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 15200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1901 : image.dataWord 15208 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 15208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1902 : image.dataWord 15216 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 15216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1903 : image.dataWord 15224 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 15224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1904 : image.dataWord 15232 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 15232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1905 : image.dataWord 15240 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 15240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1906 : image.dataWord 15248 = BitVec.ofNat 64 4653636957955754536 := by rw [dataWord_of_bytes 15248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1907 : image.dataWord 15256 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 15256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1908 : image.dataWord 15264 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 15264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1909 : image.dataWord 15272 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 15272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1910 : image.dataWord 15280 = BitVec.ofNat 64 695595123179063848 := by rw [dataWord_of_bytes 15280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1911 : image.dataWord 15288 = BitVec.ofNat 64 731905948143323688 := by rw [dataWord_of_bytes 15288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1912 : image.dataWord 15296 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 15296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1913 : image.dataWord 15304 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 15304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1914 : image.dataWord 15312 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 15312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1915 : image.dataWord 15320 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 15320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1916 : image.dataWord 15328 = BitVec.ofNat 64 4653625876027017639 := by rw [dataWord_of_bytes 15328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1917 : image.dataWord 15336 = BitVec.ofNat 64 731845553556045844 := by rw [dataWord_of_bytes 15336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1918 : image.dataWord 15344 = BitVec.ofNat 64 5343591413602123796 := by rw [dataWord_of_bytes 15344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1919 : image.dataWord 15352 = BitVec.ofNat 64 695606204186233255 := by rw [dataWord_of_bytes 15352 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_59 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1888 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1888 + r) 0) := by
  match r with
  | 0 => exact dataWord_1888
  | 1 => exact dataWord_1889
  | 2 => exact dataWord_1890
  | 3 => exact dataWord_1891
  | 4 => exact dataWord_1892
  | 5 => exact dataWord_1893
  | 6 => exact dataWord_1894
  | 7 => exact dataWord_1895
  | 8 => exact dataWord_1896
  | 9 => exact dataWord_1897
  | 10 => exact dataWord_1898
  | 11 => exact dataWord_1899
  | 12 => exact dataWord_1900
  | 13 => exact dataWord_1901
  | 14 => exact dataWord_1902
  | 15 => exact dataWord_1903
  | 16 => exact dataWord_1904
  | 17 => exact dataWord_1905
  | 18 => exact dataWord_1906
  | 19 => exact dataWord_1907
  | 20 => exact dataWord_1908
  | 21 => exact dataWord_1909
  | 22 => exact dataWord_1910
  | 23 => exact dataWord_1911
  | 24 => exact dataWord_1912
  | 25 => exact dataWord_1913
  | 26 => exact dataWord_1914
  | 27 => exact dataWord_1915
  | 28 => exact dataWord_1916
  | 29 => exact dataWord_1917
  | 30 => exact dataWord_1918
  | 31 => exact dataWord_1919
  | _ + 32 => omega

private theorem dataWord_1920 : image.dataWord 15360 = BitVec.ofNat 64 5700508229831208 := by rw [dataWord_of_bytes 15360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1921 : image.dataWord 15368 = BitVec.ofNat 64 7122833525536679004 := by rw [dataWord_of_bytes 15368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1922 : image.dataWord 15376 = BitVec.ofNat 64 6977590221317038680 := by rw [dataWord_of_bytes 15376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1923 : image.dataWord 15384 = BitVec.ofNat 64 6832346917097398356 := by rw [dataWord_of_bytes 15384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1924 : image.dataWord 15392 = BitVec.ofNat 64 6687103612877758032 := by rw [dataWord_of_bytes 15392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1925 : image.dataWord 15400 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 15400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1926 : image.dataWord 15408 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 15408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1927 : image.dataWord 15416 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 15416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1928 : image.dataWord 15424 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 15424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1929 : image.dataWord 15432 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 15432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1930 : image.dataWord 15440 = BitVec.ofNat 64 5661720862071884 := by rw [dataWord_of_bytes 15440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1931 : image.dataWord 15448 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 15448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1932 : image.dataWord 15456 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 15456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1933 : image.dataWord 15464 = BitVec.ofNat 64 6033422306336703645 := by rw [dataWord_of_bytes 15464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1934 : image.dataWord 15472 = BitVec.ofNat 64 5960802870463845178 := by rw [dataWord_of_bytes 15472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1935 : image.dataWord 15480 = BitVec.ofNat 64 586602248245760568 := by rw [dataWord_of_bytes 15480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1936 : image.dataWord 15488 = BitVec.ofNat 64 731845552465381541 := by rw [dataWord_of_bytes 15488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1937 : image.dataWord 15496 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 15496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1938 : image.dataWord 15504 = BitVec.ofNat 64 1022332160904662189 := by rw [dataWord_of_bytes 15504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1939 : image.dataWord 15512 = BitVec.ofNat 64 1167575465124302513 := by rw [dataWord_of_bytes 15512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1940 : image.dataWord 15520 = BitVec.ofNat 64 5198299347857838261 := by rw [dataWord_of_bytes 15520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1941 : image.dataWord 15528 = BitVec.ofNat 64 5198299348779405751 := by rw [dataWord_of_bytes 15528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1942 : image.dataWord 15536 = BitVec.ofNat 64 7195455177164591543 := by rw [dataWord_of_bytes 15536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1943 : image.dataWord 15544 = BitVec.ofNat 64 7050211873426858842 := by rw [dataWord_of_bytes 15544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1944 : image.dataWord 15552 = BitVec.ofNat 64 6904968569207218518 := by rw [dataWord_of_bytes 15552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1945 : image.dataWord 15560 = BitVec.ofNat 64 6759725264987578194 := by rw [dataWord_of_bytes 15560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1946 : image.dataWord 15568 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 15568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1947 : image.dataWord 15576 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 15576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1948 : image.dataWord 15584 = BitVec.ofNat 64 2511076030077557062 := by rw [dataWord_of_bytes 15584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1949 : image.dataWord 15592 = BitVec.ofNat 64 2656037858398905178 := by rw [dataWord_of_bytes 15592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1950 : image.dataWord 15600 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 15600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1951 : image.dataWord 15608 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 15608 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_60 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1920 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1920 + r) 0) := by
  match r with
  | 0 => exact dataWord_1920
  | 1 => exact dataWord_1921
  | 2 => exact dataWord_1922
  | 3 => exact dataWord_1923
  | 4 => exact dataWord_1924
  | 5 => exact dataWord_1925
  | 6 => exact dataWord_1926
  | 7 => exact dataWord_1927
  | 8 => exact dataWord_1928
  | 9 => exact dataWord_1929
  | 10 => exact dataWord_1930
  | 11 => exact dataWord_1931
  | 12 => exact dataWord_1932
  | 13 => exact dataWord_1933
  | 14 => exact dataWord_1934
  | 15 => exact dataWord_1935
  | 16 => exact dataWord_1936
  | 17 => exact dataWord_1937
  | 18 => exact dataWord_1938
  | 19 => exact dataWord_1939
  | 20 => exact dataWord_1940
  | 21 => exact dataWord_1941
  | 22 => exact dataWord_1942
  | 23 => exact dataWord_1943
  | 24 => exact dataWord_1944
  | 25 => exact dataWord_1945
  | 26 => exact dataWord_1946
  | 27 => exact dataWord_1947
  | 28 => exact dataWord_1948
  | 29 => exact dataWord_1949
  | 30 => exact dataWord_1950
  | 31 => exact dataWord_1951
  | _ + 32 => omega

private theorem dataWord_1952 : image.dataWord 15616 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 15616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1953 : image.dataWord 15624 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 15624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1954 : image.dataWord 15632 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 15632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1955 : image.dataWord 15640 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 15640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1956 : image.dataWord 15648 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 15648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1957 : image.dataWord 15656 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 15656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1958 : image.dataWord 15664 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 15664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1959 : image.dataWord 15672 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 15672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1960 : image.dataWord 15680 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 15680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1961 : image.dataWord 15688 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 15688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1962 : image.dataWord 15696 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 15696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1963 : image.dataWord 15704 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 15704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1964 : image.dataWord 15712 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 15712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1965 : image.dataWord 15720 = BitVec.ofNat 64 41939858580391198 := by rw [dataWord_of_bytes 15720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1966 : image.dataWord 15728 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 15728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1967 : image.dataWord 15736 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 15736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1968 : image.dataWord 15744 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 15744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1969 : image.dataWord 15752 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 15752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1970 : image.dataWord 15760 = BitVec.ofNat 64 768156378520291622 := by rw [dataWord_of_bytes 15760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1971 : image.dataWord 15768 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 15768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1972 : image.dataWord 15776 = BitVec.ofNat 64 1058642986959572270 := by rw [dataWord_of_bytes 15776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1973 : image.dataWord 15784 = BitVec.ofNat 64 1203886291179212594 := by rw [dataWord_of_bytes 15784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1974 : image.dataWord 15792 = BitVec.ofNat 64 1276568339136057654 := by rw [dataWord_of_bytes 15792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1975 : image.dataWord 15800 = BitVec.ofNat 64 1276568339136071716 := by rw [dataWord_of_bytes 15800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1976 : image.dataWord 15808 = BitVec.ofNat 64 1276568339136071716 := by rw [dataWord_of_bytes 15808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1977 : image.dataWord 15816 = BitVec.ofNat 64 1276568339136071716 := by rw [dataWord_of_bytes 15816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1978 : image.dataWord 15824 = BitVec.ofNat 64 1276568339136071716 := by rw [dataWord_of_bytes 15824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1979 : image.dataWord 15832 = BitVec.ofNat 64 1276568339136071716 := by rw [dataWord_of_bytes 15832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1980 : image.dataWord 15840 = BitVec.ofNat 64 7159144351591581732 := by rw [dataWord_of_bytes 15840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1981 : image.dataWord 15848 = BitVec.ofNat 64 7013901047371948761 := by rw [dataWord_of_bytes 15848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1982 : image.dataWord 15856 = BitVec.ofNat 64 6868657743152308437 := by rw [dataWord_of_bytes 15856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1983 : image.dataWord 15864 = BitVec.ofNat 64 6723414438932668113 := by rw [dataWord_of_bytes 15864 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_61 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1952 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1952 + r) 0) := by
  match r with
  | 0 => exact dataWord_1952
  | 1 => exact dataWord_1953
  | 2 => exact dataWord_1954
  | 3 => exact dataWord_1955
  | 4 => exact dataWord_1956
  | 5 => exact dataWord_1957
  | 6 => exact dataWord_1958
  | 7 => exact dataWord_1959
  | 8 => exact dataWord_1960
  | 9 => exact dataWord_1961
  | 10 => exact dataWord_1962
  | 11 => exact dataWord_1963
  | 12 => exact dataWord_1964
  | 13 => exact dataWord_1965
  | 14 => exact dataWord_1966
  | 15 => exact dataWord_1967
  | 16 => exact dataWord_1968
  | 17 => exact dataWord_1969
  | 18 => exact dataWord_1970
  | 19 => exact dataWord_1971
  | 20 => exact dataWord_1972
  | 21 => exact dataWord_1973
  | 22 => exact dataWord_1974
  | 23 => exact dataWord_1975
  | 24 => exact dataWord_1976
  | 25 => exact dataWord_1977
  | 26 => exact dataWord_1978
  | 27 => exact dataWord_1979
  | 28 => exact dataWord_1980
  | 29 => exact dataWord_1981
  | 30 => exact dataWord_1982
  | 31 => exact dataWord_1983
  | _ + 32 => omega

private theorem dataWord_1984 : image.dataWord 15872 = BitVec.ofNat 64 6578171134713027789 := by rw [dataWord_of_bytes 15872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1985 : image.dataWord 15880 = BitVec.ofNat 64 6432927830493387465 := by rw [dataWord_of_bytes 15880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1986 : image.dataWord 15888 = BitVec.ofNat 64 6287684526273747141 := by rw [dataWord_of_bytes 15888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1987 : image.dataWord 15896 = BitVec.ofNat 64 6142441222054106817 := by rw [dataWord_of_bytes 15896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1988 : image.dataWord 15904 = BitVec.ofNat 64 5997197917834466493 := by rw [dataWord_of_bytes 15904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1989 : image.dataWord 15912 = BitVec.ofNat 64 1966474035100930745 := by rw [dataWord_of_bytes 15912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1990 : image.dataWord 15920 = BitVec.ofNat 64 1966474034179363255 := by rw [dataWord_of_bytes 15920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1991 : image.dataWord 15928 = BitVec.ofNat 64 7195455177325171127 := by rw [dataWord_of_bytes 15928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1992 : image.dataWord 15936 = BitVec.ofNat 64 7050211873426858842 := by rw [dataWord_of_bytes 15936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1993 : image.dataWord 15944 = BitVec.ofNat 64 6904968569207218518 := by rw [dataWord_of_bytes 15944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1994 : image.dataWord 15952 = BitVec.ofNat 64 6759725264987578194 := by rw [dataWord_of_bytes 15952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1995 : image.dataWord 15960 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 15960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1996 : image.dataWord 15968 = BitVec.ofNat 64 6541799912811092810 := by rw [dataWord_of_bytes 15968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1997 : image.dataWord 15976 = BitVec.ofNat 64 6541799912811078748 := by rw [dataWord_of_bytes 15976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1998 : image.dataWord 15984 = BitVec.ofNat 64 6541799912811078748 := by rw [dataWord_of_bytes 15984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1999 : image.dataWord 15992 = BitVec.ofNat 64 6541799912811078748 := by rw [dataWord_of_bytes 15992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2000 : image.dataWord 16000 = BitVec.ofNat 64 6541799912811078748 := by rw [dataWord_of_bytes 16000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2001 : image.dataWord 16008 = BitVec.ofNat 64 2656037859320472668 := by rw [dataWord_of_bytes 16008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2002 : image.dataWord 16016 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 16016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2003 : image.dataWord 16024 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 16024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2004 : image.dataWord 16032 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 16032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2005 : image.dataWord 16040 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 16040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2006 : image.dataWord 16048 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 16048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2007 : image.dataWord 16056 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 16056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2008 : image.dataWord 16064 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 16064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2009 : image.dataWord 16072 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 16072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2010 : image.dataWord 16080 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 16080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2011 : image.dataWord 16088 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 16088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2012 : image.dataWord 16096 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 16096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2013 : image.dataWord 16104 = BitVec.ofNat 64 5888205043822697290 := by rw [dataWord_of_bytes 16104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2014 : image.dataWord 16112 = BitVec.ofNat 64 5660604153600842 := by rw [dataWord_of_bytes 16112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2015 : image.dataWord 16120 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 16120 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_62 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (1984 + r)) = BitVec.ofNat 64 (dataTableWords.getD (1984 + r) 0) := by
  match r with
  | 0 => exact dataWord_1984
  | 1 => exact dataWord_1985
  | 2 => exact dataWord_1986
  | 3 => exact dataWord_1987
  | 4 => exact dataWord_1988
  | 5 => exact dataWord_1989
  | 6 => exact dataWord_1990
  | 7 => exact dataWord_1991
  | 8 => exact dataWord_1992
  | 9 => exact dataWord_1993
  | 10 => exact dataWord_1994
  | 11 => exact dataWord_1995
  | 12 => exact dataWord_1996
  | 13 => exact dataWord_1997
  | 14 => exact dataWord_1998
  | 15 => exact dataWord_1999
  | 16 => exact dataWord_2000
  | 17 => exact dataWord_2001
  | 18 => exact dataWord_2002
  | 19 => exact dataWord_2003
  | 20 => exact dataWord_2004
  | 21 => exact dataWord_2005
  | 22 => exact dataWord_2006
  | 23 => exact dataWord_2007
  | 24 => exact dataWord_2008
  | 25 => exact dataWord_2009
  | 26 => exact dataWord_2010
  | 27 => exact dataWord_2011
  | 28 => exact dataWord_2012
  | 29 => exact dataWord_2013
  | 30 => exact dataWord_2014
  | 31 => exact dataWord_2015
  | _ + 32 => omega

private theorem dataWord_2016 : image.dataWord 16128 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 16128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2017 : image.dataWord 16136 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 16136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2018 : image.dataWord 16144 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 16144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2019 : image.dataWord 16152 = BitVec.ofNat 64 731845552465381541 := by rw [dataWord_of_bytes 16152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2020 : image.dataWord 16160 = BitVec.ofNat 64 4762569435198917289 := by rw [dataWord_of_bytes 16160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2021 : image.dataWord 16168 = BitVec.ofNat 64 4617386527747883415 := by rw [dataWord_of_bytes 16168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2022 : image.dataWord 16176 = BitVec.ofNat 64 731845552465395731 := by rw [dataWord_of_bytes 16176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2023 : image.dataWord 16184 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 16184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2024 : image.dataWord 16192 = BitVec.ofNat 64 1022332160904662189 := by rw [dataWord_of_bytes 16192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2025 : image.dataWord 16200 = BitVec.ofNat 64 1167575465124302513 := by rw [dataWord_of_bytes 16200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2026 : image.dataWord 16208 = BitVec.ofNat 64 1312818769343942837 := by rw [dataWord_of_bytes 16208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2027 : image.dataWord 16216 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 16216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2028 : image.dataWord 16224 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 16224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2029 : image.dataWord 16232 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 16232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2030 : image.dataWord 16240 = BitVec.ofNat 64 5270921000889225913 := by rw [dataWord_of_bytes 16240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2031 : image.dataWord 16248 = BitVec.ofNat 64 5270981395814617785 := by rw [dataWord_of_bytes 16248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2032 : image.dataWord 16256 = BitVec.ofNat 64 5125738092516624549 := by rw [dataWord_of_bytes 16256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2033 : image.dataWord 16264 = BitVec.ofNat 64 4980494788296984225 := by rw [dataWord_of_bytes 16264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2034 : image.dataWord 16272 = BitVec.ofNat 64 4835251484077343901 := by rw [dataWord_of_bytes 16272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2035 : image.dataWord 16280 = BitVec.ofNat 64 4690008179857703577 := by rw [dataWord_of_bytes 16280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2036 : image.dataWord 16288 = BitVec.ofNat 64 4617326131900858517 := by rw [dataWord_of_bytes 16288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2037 : image.dataWord 16296 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 16296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2038 : image.dataWord 16304 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 16304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2039 : image.dataWord 16312 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 16312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2040 : image.dataWord 16320 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 16320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2041 : image.dataWord 16328 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 16328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2042 : image.dataWord 16336 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 16336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2043 : image.dataWord 16344 = BitVec.ofNat 64 659284846879967655 := by rw [dataWord_of_bytes 16344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2044 : image.dataWord 16352 = BitVec.ofNat 64 804467204575201703 := by rw [dataWord_of_bytes 16352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2045 : image.dataWord 16360 = BitVec.ofNat 64 949710508794842027 := by rw [dataWord_of_bytes 16360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2046 : image.dataWord 16368 = BitVec.ofNat 64 1094953813014482351 := by rw [dataWord_of_bytes 16368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2047 : image.dataWord 16376 = BitVec.ofNat 64 1240197117234122675 := by rw [dataWord_of_bytes 16376 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_63 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (2016 + r)) = BitVec.ofNat 64 (dataTableWords.getD (2016 + r) 0) := by
  match r with
  | 0 => exact dataWord_2016
  | 1 => exact dataWord_2017
  | 2 => exact dataWord_2018
  | 3 => exact dataWord_2019
  | 4 => exact dataWord_2020
  | 5 => exact dataWord_2021
  | 6 => exact dataWord_2022
  | 7 => exact dataWord_2023
  | 8 => exact dataWord_2024
  | 9 => exact dataWord_2025
  | 10 => exact dataWord_2026
  | 11 => exact dataWord_2027
  | 12 => exact dataWord_2028
  | 13 => exact dataWord_2029
  | 14 => exact dataWord_2030
  | 15 => exact dataWord_2031
  | 16 => exact dataWord_2032
  | 17 => exact dataWord_2033
  | 18 => exact dataWord_2034
  | 19 => exact dataWord_2035
  | 20 => exact dataWord_2036
  | 21 => exact dataWord_2037
  | 22 => exact dataWord_2038
  | 23 => exact dataWord_2039
  | 24 => exact dataWord_2040
  | 25 => exact dataWord_2041
  | 26 => exact dataWord_2042
  | 27 => exact dataWord_2043
  | 28 => exact dataWord_2044
  | 29 => exact dataWord_2045
  | 30 => exact dataWord_2046
  | 31 => exact dataWord_2047
  | _ + 32 => omega

end HermiteSVP.Gen
