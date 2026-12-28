import RiscvMachine
import RiscvArtifact

/-! Exact RV64IM image (3828 instrs) and balanced 32-word fetch tree for `dim-1024`. -/
namespace HermiteSVP.Gen

open Riscv RiscvZkvm.Rv64

def image : Riscv.Image := RiscvArtifact.image
def codeLen : Nat := 3828
def defaultLd : Nat := 94

theorem image_data_empty : image.data = [] := rfl

private abbrev c_0 : List Nat := RiscvArtifact.code_0
private theorem c_0_len : c_0.length = 32 := rfl
private abbrev c_1 : List Nat := RiscvArtifact.code_1
private theorem c_1_len : c_1.length = 32 := rfl
private abbrev c_2 : List Nat := RiscvArtifact.code_2
private theorem c_2_len : c_2.length = 32 := rfl
private abbrev c_3 : List Nat := RiscvArtifact.code_3
private theorem c_3_len : c_3.length = 32 := rfl
private abbrev c_4 : List Nat := RiscvArtifact.code_4
private theorem c_4_len : c_4.length = 32 := rfl
private abbrev c_5 : List Nat := RiscvArtifact.code_5
private theorem c_5_len : c_5.length = 32 := rfl
private abbrev c_6 : List Nat := RiscvArtifact.code_6
private theorem c_6_len : c_6.length = 32 := rfl
private abbrev c_7 : List Nat := RiscvArtifact.code_7
private theorem c_7_len : c_7.length = 32 := rfl
private abbrev c_8 : List Nat := RiscvArtifact.code_8
private theorem c_8_len : c_8.length = 32 := rfl
private abbrev c_9 : List Nat := RiscvArtifact.code_9
private theorem c_9_len : c_9.length = 32 := rfl
private abbrev c_10 : List Nat := RiscvArtifact.code_10
private theorem c_10_len : c_10.length = 32 := rfl
private abbrev c_11 : List Nat := RiscvArtifact.code_11
private theorem c_11_len : c_11.length = 32 := rfl
private abbrev c_12 : List Nat := RiscvArtifact.code_12
private theorem c_12_len : c_12.length = 32 := rfl
private abbrev c_13 : List Nat := RiscvArtifact.code_13
private theorem c_13_len : c_13.length = 32 := rfl
private abbrev c_14 : List Nat := RiscvArtifact.code_14
private theorem c_14_len : c_14.length = 32 := rfl
private abbrev c_15 : List Nat := RiscvArtifact.code_15
private theorem c_15_len : c_15.length = 32 := rfl
private abbrev c_16 : List Nat := RiscvArtifact.code_16
private theorem c_16_len : c_16.length = 32 := rfl
private abbrev c_17 : List Nat := RiscvArtifact.code_17
private theorem c_17_len : c_17.length = 32 := rfl
private abbrev c_18 : List Nat := RiscvArtifact.code_18
private theorem c_18_len : c_18.length = 32 := rfl
private abbrev c_19 : List Nat := RiscvArtifact.code_19
private theorem c_19_len : c_19.length = 32 := rfl
private abbrev c_20 : List Nat := RiscvArtifact.code_20
private theorem c_20_len : c_20.length = 32 := rfl
private abbrev c_21 : List Nat := RiscvArtifact.code_21
private theorem c_21_len : c_21.length = 32 := rfl
private abbrev c_22 : List Nat := RiscvArtifact.code_22
private theorem c_22_len : c_22.length = 32 := rfl
private abbrev c_23 : List Nat := RiscvArtifact.code_23
private theorem c_23_len : c_23.length = 32 := rfl
private abbrev c_24 : List Nat := RiscvArtifact.code_24
private theorem c_24_len : c_24.length = 32 := rfl
private abbrev c_25 : List Nat := RiscvArtifact.code_25
private theorem c_25_len : c_25.length = 32 := rfl
private abbrev c_26 : List Nat := RiscvArtifact.code_26
private theorem c_26_len : c_26.length = 32 := rfl
private abbrev c_27 : List Nat := RiscvArtifact.code_27
private theorem c_27_len : c_27.length = 32 := rfl
private abbrev c_28 : List Nat := RiscvArtifact.code_28
private theorem c_28_len : c_28.length = 32 := rfl
private abbrev c_29 : List Nat := RiscvArtifact.code_29
private theorem c_29_len : c_29.length = 32 := rfl
private abbrev c_30 : List Nat := RiscvArtifact.code_30
private theorem c_30_len : c_30.length = 32 := rfl
private abbrev c_31 : List Nat := RiscvArtifact.code_31
private theorem c_31_len : c_31.length = 32 := rfl
private abbrev c_32 : List Nat := RiscvArtifact.code_32
private theorem c_32_len : c_32.length = 32 := rfl
private abbrev c_33 : List Nat := RiscvArtifact.code_33
private theorem c_33_len : c_33.length = 32 := rfl
private abbrev c_34 : List Nat := RiscvArtifact.code_34
private theorem c_34_len : c_34.length = 32 := rfl
private abbrev c_35 : List Nat := RiscvArtifact.code_35
private theorem c_35_len : c_35.length = 32 := rfl
private abbrev c_36 : List Nat := RiscvArtifact.code_36
private theorem c_36_len : c_36.length = 32 := rfl
private abbrev c_37 : List Nat := RiscvArtifact.code_37
private theorem c_37_len : c_37.length = 32 := rfl
private abbrev c_38 : List Nat := RiscvArtifact.code_38
private theorem c_38_len : c_38.length = 32 := rfl
private abbrev c_39 : List Nat := RiscvArtifact.code_39
private theorem c_39_len : c_39.length = 32 := rfl
private abbrev c_40 : List Nat := RiscvArtifact.code_40
private theorem c_40_len : c_40.length = 32 := rfl
private abbrev c_41 : List Nat := RiscvArtifact.code_41
private theorem c_41_len : c_41.length = 32 := rfl
private abbrev c_42 : List Nat := RiscvArtifact.code_42
private theorem c_42_len : c_42.length = 32 := rfl
private abbrev c_43 : List Nat := RiscvArtifact.code_43
private theorem c_43_len : c_43.length = 32 := rfl
private abbrev c_44 : List Nat := RiscvArtifact.code_44
private theorem c_44_len : c_44.length = 32 := rfl
private abbrev c_45 : List Nat := RiscvArtifact.code_45
private theorem c_45_len : c_45.length = 32 := rfl
private abbrev c_46 : List Nat := RiscvArtifact.code_46
private theorem c_46_len : c_46.length = 32 := rfl
private abbrev c_47 : List Nat := RiscvArtifact.code_47
private theorem c_47_len : c_47.length = 32 := rfl
private abbrev c_48 : List Nat := RiscvArtifact.code_48
private theorem c_48_len : c_48.length = 32 := rfl
private abbrev c_49 : List Nat := RiscvArtifact.code_49
private theorem c_49_len : c_49.length = 32 := rfl
private abbrev c_50 : List Nat := RiscvArtifact.code_50
private theorem c_50_len : c_50.length = 32 := rfl
private abbrev c_51 : List Nat := RiscvArtifact.code_51
private theorem c_51_len : c_51.length = 32 := rfl
private abbrev c_52 : List Nat := RiscvArtifact.code_52
private theorem c_52_len : c_52.length = 32 := rfl
private abbrev c_53 : List Nat := RiscvArtifact.code_53
private theorem c_53_len : c_53.length = 32 := rfl
private abbrev c_54 : List Nat := RiscvArtifact.code_54
private theorem c_54_len : c_54.length = 32 := rfl
private abbrev c_55 : List Nat := RiscvArtifact.code_55
private theorem c_55_len : c_55.length = 32 := rfl
private abbrev c_56 : List Nat := RiscvArtifact.code_56
private theorem c_56_len : c_56.length = 32 := rfl
private abbrev c_57 : List Nat := RiscvArtifact.code_57
private theorem c_57_len : c_57.length = 32 := rfl
private abbrev c_58 : List Nat := RiscvArtifact.code_58
private theorem c_58_len : c_58.length = 32 := rfl
private abbrev c_59 : List Nat := RiscvArtifact.code_59
private theorem c_59_len : c_59.length = 32 := rfl
private abbrev c_60 : List Nat := RiscvArtifact.code_60
private theorem c_60_len : c_60.length = 32 := rfl
private abbrev c_61 : List Nat := RiscvArtifact.code_61
private theorem c_61_len : c_61.length = 32 := rfl
private abbrev c_62 : List Nat := RiscvArtifact.code_62
private theorem c_62_len : c_62.length = 32 := rfl
private abbrev c_63 : List Nat := RiscvArtifact.code_63
private theorem c_63_len : c_63.length = 32 := rfl
private abbrev c_64 : List Nat := RiscvArtifact.code_64
private theorem c_64_len : c_64.length = 32 := rfl
private abbrev c_65 : List Nat := RiscvArtifact.code_65
private theorem c_65_len : c_65.length = 32 := rfl
private abbrev c_66 : List Nat := RiscvArtifact.code_66
private theorem c_66_len : c_66.length = 32 := rfl
private abbrev c_67 : List Nat := RiscvArtifact.code_67
private theorem c_67_len : c_67.length = 32 := rfl
private abbrev c_68 : List Nat := RiscvArtifact.code_68
private theorem c_68_len : c_68.length = 32 := rfl
private abbrev c_69 : List Nat := RiscvArtifact.code_69
private theorem c_69_len : c_69.length = 32 := rfl
private abbrev c_70 : List Nat := RiscvArtifact.code_70
private theorem c_70_len : c_70.length = 32 := rfl
private abbrev c_71 : List Nat := RiscvArtifact.code_71
private theorem c_71_len : c_71.length = 32 := rfl
private abbrev c_72 : List Nat := RiscvArtifact.code_72
private theorem c_72_len : c_72.length = 32 := rfl
private abbrev c_73 : List Nat := RiscvArtifact.code_73
private theorem c_73_len : c_73.length = 32 := rfl
private abbrev c_74 : List Nat := RiscvArtifact.code_74
private theorem c_74_len : c_74.length = 32 := rfl
private abbrev c_75 : List Nat := RiscvArtifact.code_75
private theorem c_75_len : c_75.length = 32 := rfl
private abbrev c_76 : List Nat := RiscvArtifact.code_76
private theorem c_76_len : c_76.length = 32 := rfl
private abbrev c_77 : List Nat := RiscvArtifact.code_77
private theorem c_77_len : c_77.length = 32 := rfl
private abbrev c_78 : List Nat := RiscvArtifact.code_78
private theorem c_78_len : c_78.length = 32 := rfl
private abbrev c_79 : List Nat := RiscvArtifact.code_79
private theorem c_79_len : c_79.length = 32 := rfl
private abbrev c_80 : List Nat := RiscvArtifact.code_80
private theorem c_80_len : c_80.length = 32 := rfl
private abbrev c_81 : List Nat := RiscvArtifact.code_81
private theorem c_81_len : c_81.length = 32 := rfl
private abbrev c_82 : List Nat := RiscvArtifact.code_82
private theorem c_82_len : c_82.length = 32 := rfl
private abbrev c_83 : List Nat := RiscvArtifact.code_83
private theorem c_83_len : c_83.length = 32 := rfl
private abbrev c_84 : List Nat := RiscvArtifact.code_84
private theorem c_84_len : c_84.length = 32 := rfl
private abbrev c_85 : List Nat := RiscvArtifact.code_85
private theorem c_85_len : c_85.length = 32 := rfl
private abbrev c_86 : List Nat := RiscvArtifact.code_86
private theorem c_86_len : c_86.length = 32 := rfl
private abbrev c_87 : List Nat := RiscvArtifact.code_87
private theorem c_87_len : c_87.length = 32 := rfl
private abbrev c_88 : List Nat := RiscvArtifact.code_88
private theorem c_88_len : c_88.length = 32 := rfl
private abbrev c_89 : List Nat := RiscvArtifact.code_89
private theorem c_89_len : c_89.length = 32 := rfl
private abbrev c_90 : List Nat := RiscvArtifact.code_90
private theorem c_90_len : c_90.length = 32 := rfl
private abbrev c_91 : List Nat := RiscvArtifact.code_91
private theorem c_91_len : c_91.length = 32 := rfl
private abbrev c_92 : List Nat := RiscvArtifact.code_92
private theorem c_92_len : c_92.length = 32 := rfl
private abbrev c_93 : List Nat := RiscvArtifact.code_93
private theorem c_93_len : c_93.length = 32 := rfl
private abbrev c_94 : List Nat := RiscvArtifact.code_94
private theorem c_94_len : c_94.length = 32 := rfl
private abbrev c_95 : List Nat := RiscvArtifact.code_95
private theorem c_95_len : c_95.length = 32 := rfl
private abbrev c_96 : List Nat := RiscvArtifact.code_96
private theorem c_96_len : c_96.length = 32 := rfl
private abbrev c_97 : List Nat := RiscvArtifact.code_97
private theorem c_97_len : c_97.length = 32 := rfl
private abbrev c_98 : List Nat := RiscvArtifact.code_98
private theorem c_98_len : c_98.length = 32 := rfl
private abbrev c_99 : List Nat := RiscvArtifact.code_99
private theorem c_99_len : c_99.length = 32 := rfl
private abbrev c_100 : List Nat := RiscvArtifact.code_100
private theorem c_100_len : c_100.length = 32 := rfl
private abbrev c_101 : List Nat := RiscvArtifact.code_101
private theorem c_101_len : c_101.length = 32 := rfl
private abbrev c_102 : List Nat := RiscvArtifact.code_102
private theorem c_102_len : c_102.length = 32 := rfl
private abbrev c_103 : List Nat := RiscvArtifact.code_103
private theorem c_103_len : c_103.length = 32 := rfl
private abbrev c_104 : List Nat := RiscvArtifact.code_104
private theorem c_104_len : c_104.length = 32 := rfl
private abbrev c_105 : List Nat := RiscvArtifact.code_105
private theorem c_105_len : c_105.length = 32 := rfl
private abbrev c_106 : List Nat := RiscvArtifact.code_106
private theorem c_106_len : c_106.length = 32 := rfl
private abbrev c_107 : List Nat := RiscvArtifact.code_107
private theorem c_107_len : c_107.length = 32 := rfl
private abbrev c_108 : List Nat := RiscvArtifact.code_108
private theorem c_108_len : c_108.length = 32 := rfl
private abbrev c_109 : List Nat := RiscvArtifact.code_109
private theorem c_109_len : c_109.length = 32 := rfl
private abbrev c_110 : List Nat := RiscvArtifact.code_110
private theorem c_110_len : c_110.length = 32 := rfl
private abbrev c_111 : List Nat := RiscvArtifact.code_111
private theorem c_111_len : c_111.length = 32 := rfl
private abbrev c_112 : List Nat := RiscvArtifact.code_112
private theorem c_112_len : c_112.length = 32 := rfl
private abbrev c_113 : List Nat := RiscvArtifact.code_113
private theorem c_113_len : c_113.length = 32 := rfl
private abbrev c_114 : List Nat := RiscvArtifact.code_114
private theorem c_114_len : c_114.length = 32 := rfl
private abbrev c_115 : List Nat := RiscvArtifact.code_115
private theorem c_115_len : c_115.length = 32 := rfl
private abbrev c_116 : List Nat := RiscvArtifact.code_116
private theorem c_116_len : c_116.length = 32 := rfl
private abbrev c_117 : List Nat := RiscvArtifact.code_117
private theorem c_117_len : c_117.length = 32 := rfl
private abbrev c_118 : List Nat := RiscvArtifact.code_118
private theorem c_118_len : c_118.length = 32 := rfl
private abbrev c_119 : List Nat := RiscvArtifact.code_119
private theorem c_119_len : c_119.length = 20 := rfl

private def getChunk : Nat → List Nat
  | 0 => c_0
  | 1 => c_1
  | 2 => c_2
  | 3 => c_3
  | 4 => c_4
  | 5 => c_5
  | 6 => c_6
  | 7 => c_7
  | 8 => c_8
  | 9 => c_9
  | 10 => c_10
  | 11 => c_11
  | 12 => c_12
  | 13 => c_13
  | 14 => c_14
  | 15 => c_15
  | 16 => c_16
  | 17 => c_17
  | 18 => c_18
  | 19 => c_19
  | 20 => c_20
  | 21 => c_21
  | 22 => c_22
  | 23 => c_23
  | 24 => c_24
  | 25 => c_25
  | 26 => c_26
  | 27 => c_27
  | 28 => c_28
  | 29 => c_29
  | 30 => c_30
  | 31 => c_31
  | 32 => c_32
  | 33 => c_33
  | 34 => c_34
  | 35 => c_35
  | 36 => c_36
  | 37 => c_37
  | 38 => c_38
  | 39 => c_39
  | 40 => c_40
  | 41 => c_41
  | 42 => c_42
  | 43 => c_43
  | 44 => c_44
  | 45 => c_45
  | 46 => c_46
  | 47 => c_47
  | 48 => c_48
  | 49 => c_49
  | 50 => c_50
  | 51 => c_51
  | 52 => c_52
  | 53 => c_53
  | 54 => c_54
  | 55 => c_55
  | 56 => c_56
  | 57 => c_57
  | 58 => c_58
  | 59 => c_59
  | 60 => c_60
  | 61 => c_61
  | 62 => c_62
  | 63 => c_63
  | 64 => c_64
  | 65 => c_65
  | 66 => c_66
  | 67 => c_67
  | 68 => c_68
  | 69 => c_69
  | 70 => c_70
  | 71 => c_71
  | 72 => c_72
  | 73 => c_73
  | 74 => c_74
  | 75 => c_75
  | 76 => c_76
  | 77 => c_77
  | 78 => c_78
  | 79 => c_79
  | 80 => c_80
  | 81 => c_81
  | 82 => c_82
  | 83 => c_83
  | 84 => c_84
  | 85 => c_85
  | 86 => c_86
  | 87 => c_87
  | 88 => c_88
  | 89 => c_89
  | 90 => c_90
  | 91 => c_91
  | 92 => c_92
  | 93 => c_93
  | 94 => c_94
  | 95 => c_95
  | 96 => c_96
  | 97 => c_97
  | 98 => c_98
  | 99 => c_99
  | 100 => c_100
  | 101 => c_101
  | 102 => c_102
  | 103 => c_103
  | 104 => c_104
  | 105 => c_105
  | 106 => c_106
  | 107 => c_107
  | 108 => c_108
  | 109 => c_109
  | 110 => c_110
  | 111 => c_111
  | 112 => c_112
  | 113 => c_113
  | 114 => c_114
  | 115 => c_115
  | 116 => c_116
  | 117 => c_117
  | 118 => c_118
  | 119 => c_119
  | _ => []

private theorem list_getElem?_append_left {α : Type} (xs ys : List α) (i : Nat) (h : i < xs.length) :
    (xs ++ ys)[i]? = xs[i]? := by
  rw [List.getElem?_append_left h]

private theorem list_getElem?_append_right {α : Type} (xs ys : List α) (i : Nat) (h : xs.length ≤ i) :
    (xs ++ ys)[i]? = ys[i - xs.length]? := by
  rw [List.getElem?_append_right h]

private theorem get_c_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 32) :
    c_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 0 := by omega
  have hm : i % 32 = i - 0 := by omega
  rw [hd, hm]; rfl
private theorem get_c_1 (i : Nat) (h1 : 32 ≤ i) (h2 : i < 64) :
    c_1[i - 32]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 1 := by omega
  have hm : i % 32 = i - 32 := by omega
  rw [hd, hm]; rfl
private theorem get_c_2 (i : Nat) (h1 : 64 ≤ i) (h2 : i < 96) :
    c_2[i - 64]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 2 := by omega
  have hm : i % 32 = i - 64 := by omega
  rw [hd, hm]; rfl
private theorem get_c_3 (i : Nat) (h1 : 96 ≤ i) (h2 : i < 128) :
    c_3[i - 96]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 3 := by omega
  have hm : i % 32 = i - 96 := by omega
  rw [hd, hm]; rfl
private theorem get_c_4 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 160) :
    c_4[i - 128]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 4 := by omega
  have hm : i % 32 = i - 128 := by omega
  rw [hd, hm]; rfl
private theorem get_c_5 (i : Nat) (h1 : 160 ≤ i) (h2 : i < 192) :
    c_5[i - 160]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 5 := by omega
  have hm : i % 32 = i - 160 := by omega
  rw [hd, hm]; rfl
private theorem get_c_6 (i : Nat) (h1 : 192 ≤ i) (h2 : i < 224) :
    c_6[i - 192]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 6 := by omega
  have hm : i % 32 = i - 192 := by omega
  rw [hd, hm]; rfl
private theorem get_c_7 (i : Nat) (h1 : 224 ≤ i) (h2 : i < 256) :
    c_7[i - 224]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 7 := by omega
  have hm : i % 32 = i - 224 := by omega
  rw [hd, hm]; rfl
private theorem get_c_8 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 288) :
    c_8[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 8 := by omega
  have hm : i % 32 = i - 256 := by omega
  rw [hd, hm]; rfl
private theorem get_c_9 (i : Nat) (h1 : 288 ≤ i) (h2 : i < 320) :
    c_9[i - 288]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 9 := by omega
  have hm : i % 32 = i - 288 := by omega
  rw [hd, hm]; rfl
private theorem get_c_10 (i : Nat) (h1 : 320 ≤ i) (h2 : i < 352) :
    c_10[i - 320]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 10 := by omega
  have hm : i % 32 = i - 320 := by omega
  rw [hd, hm]; rfl
private theorem get_c_11 (i : Nat) (h1 : 352 ≤ i) (h2 : i < 384) :
    c_11[i - 352]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 11 := by omega
  have hm : i % 32 = i - 352 := by omega
  rw [hd, hm]; rfl
private theorem get_c_12 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 416) :
    c_12[i - 384]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 12 := by omega
  have hm : i % 32 = i - 384 := by omega
  rw [hd, hm]; rfl
private theorem get_c_13 (i : Nat) (h1 : 416 ≤ i) (h2 : i < 448) :
    c_13[i - 416]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 13 := by omega
  have hm : i % 32 = i - 416 := by omega
  rw [hd, hm]; rfl
private theorem get_c_14 (i : Nat) (h1 : 448 ≤ i) (h2 : i < 480) :
    c_14[i - 448]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 14 := by omega
  have hm : i % 32 = i - 448 := by omega
  rw [hd, hm]; rfl
private theorem get_c_15 (i : Nat) (h1 : 480 ≤ i) (h2 : i < 512) :
    c_15[i - 480]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 15 := by omega
  have hm : i % 32 = i - 480 := by omega
  rw [hd, hm]; rfl
private theorem get_c_16 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 544) :
    c_16[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 16 := by omega
  have hm : i % 32 = i - 512 := by omega
  rw [hd, hm]; rfl
private theorem get_c_17 (i : Nat) (h1 : 544 ≤ i) (h2 : i < 576) :
    c_17[i - 544]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 17 := by omega
  have hm : i % 32 = i - 544 := by omega
  rw [hd, hm]; rfl
private theorem get_c_18 (i : Nat) (h1 : 576 ≤ i) (h2 : i < 608) :
    c_18[i - 576]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 18 := by omega
  have hm : i % 32 = i - 576 := by omega
  rw [hd, hm]; rfl
private theorem get_c_19 (i : Nat) (h1 : 608 ≤ i) (h2 : i < 640) :
    c_19[i - 608]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 19 := by omega
  have hm : i % 32 = i - 608 := by omega
  rw [hd, hm]; rfl
private theorem get_c_20 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 672) :
    c_20[i - 640]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 20 := by omega
  have hm : i % 32 = i - 640 := by omega
  rw [hd, hm]; rfl
private theorem get_c_21 (i : Nat) (h1 : 672 ≤ i) (h2 : i < 704) :
    c_21[i - 672]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 21 := by omega
  have hm : i % 32 = i - 672 := by omega
  rw [hd, hm]; rfl
private theorem get_c_22 (i : Nat) (h1 : 704 ≤ i) (h2 : i < 736) :
    c_22[i - 704]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 22 := by omega
  have hm : i % 32 = i - 704 := by omega
  rw [hd, hm]; rfl
private theorem get_c_23 (i : Nat) (h1 : 736 ≤ i) (h2 : i < 768) :
    c_23[i - 736]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 23 := by omega
  have hm : i % 32 = i - 736 := by omega
  rw [hd, hm]; rfl
private theorem get_c_24 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 800) :
    c_24[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 24 := by omega
  have hm : i % 32 = i - 768 := by omega
  rw [hd, hm]; rfl
private theorem get_c_25 (i : Nat) (h1 : 800 ≤ i) (h2 : i < 832) :
    c_25[i - 800]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 25 := by omega
  have hm : i % 32 = i - 800 := by omega
  rw [hd, hm]; rfl
private theorem get_c_26 (i : Nat) (h1 : 832 ≤ i) (h2 : i < 864) :
    c_26[i - 832]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 26 := by omega
  have hm : i % 32 = i - 832 := by omega
  rw [hd, hm]; rfl
private theorem get_c_27 (i : Nat) (h1 : 864 ≤ i) (h2 : i < 896) :
    c_27[i - 864]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 27 := by omega
  have hm : i % 32 = i - 864 := by omega
  rw [hd, hm]; rfl
private theorem get_c_28 (i : Nat) (h1 : 896 ≤ i) (h2 : i < 928) :
    c_28[i - 896]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 28 := by omega
  have hm : i % 32 = i - 896 := by omega
  rw [hd, hm]; rfl
private theorem get_c_29 (i : Nat) (h1 : 928 ≤ i) (h2 : i < 960) :
    c_29[i - 928]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 29 := by omega
  have hm : i % 32 = i - 928 := by omega
  rw [hd, hm]; rfl
private theorem get_c_30 (i : Nat) (h1 : 960 ≤ i) (h2 : i < 992) :
    c_30[i - 960]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 30 := by omega
  have hm : i % 32 = i - 960 := by omega
  rw [hd, hm]; rfl
private theorem get_c_31 (i : Nat) (h1 : 992 ≤ i) (h2 : i < 1024) :
    c_31[i - 992]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 31 := by omega
  have hm : i % 32 = i - 992 := by omega
  rw [hd, hm]; rfl
private theorem get_c_32 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1056) :
    c_32[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 32 := by omega
  have hm : i % 32 = i - 1024 := by omega
  rw [hd, hm]; rfl
private theorem get_c_33 (i : Nat) (h1 : 1056 ≤ i) (h2 : i < 1088) :
    c_33[i - 1056]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 33 := by omega
  have hm : i % 32 = i - 1056 := by omega
  rw [hd, hm]; rfl
private theorem get_c_34 (i : Nat) (h1 : 1088 ≤ i) (h2 : i < 1120) :
    c_34[i - 1088]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 34 := by omega
  have hm : i % 32 = i - 1088 := by omega
  rw [hd, hm]; rfl
private theorem get_c_35 (i : Nat) (h1 : 1120 ≤ i) (h2 : i < 1152) :
    c_35[i - 1120]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 35 := by omega
  have hm : i % 32 = i - 1120 := by omega
  rw [hd, hm]; rfl
private theorem get_c_36 (i : Nat) (h1 : 1152 ≤ i) (h2 : i < 1184) :
    c_36[i - 1152]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 36 := by omega
  have hm : i % 32 = i - 1152 := by omega
  rw [hd, hm]; rfl
private theorem get_c_37 (i : Nat) (h1 : 1184 ≤ i) (h2 : i < 1216) :
    c_37[i - 1184]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 37 := by omega
  have hm : i % 32 = i - 1184 := by omega
  rw [hd, hm]; rfl
private theorem get_c_38 (i : Nat) (h1 : 1216 ≤ i) (h2 : i < 1248) :
    c_38[i - 1216]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 38 := by omega
  have hm : i % 32 = i - 1216 := by omega
  rw [hd, hm]; rfl
private theorem get_c_39 (i : Nat) (h1 : 1248 ≤ i) (h2 : i < 1280) :
    c_39[i - 1248]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 39 := by omega
  have hm : i % 32 = i - 1248 := by omega
  rw [hd, hm]; rfl
private theorem get_c_40 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1312) :
    c_40[i - 1280]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 40 := by omega
  have hm : i % 32 = i - 1280 := by omega
  rw [hd, hm]; rfl
private theorem get_c_41 (i : Nat) (h1 : 1312 ≤ i) (h2 : i < 1344) :
    c_41[i - 1312]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 41 := by omega
  have hm : i % 32 = i - 1312 := by omega
  rw [hd, hm]; rfl
private theorem get_c_42 (i : Nat) (h1 : 1344 ≤ i) (h2 : i < 1376) :
    c_42[i - 1344]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 42 := by omega
  have hm : i % 32 = i - 1344 := by omega
  rw [hd, hm]; rfl
private theorem get_c_43 (i : Nat) (h1 : 1376 ≤ i) (h2 : i < 1408) :
    c_43[i - 1376]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 43 := by omega
  have hm : i % 32 = i - 1376 := by omega
  rw [hd, hm]; rfl
private theorem get_c_44 (i : Nat) (h1 : 1408 ≤ i) (h2 : i < 1440) :
    c_44[i - 1408]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 44 := by omega
  have hm : i % 32 = i - 1408 := by omega
  rw [hd, hm]; rfl
private theorem get_c_45 (i : Nat) (h1 : 1440 ≤ i) (h2 : i < 1472) :
    c_45[i - 1440]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 45 := by omega
  have hm : i % 32 = i - 1440 := by omega
  rw [hd, hm]; rfl
private theorem get_c_46 (i : Nat) (h1 : 1472 ≤ i) (h2 : i < 1504) :
    c_46[i - 1472]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 46 := by omega
  have hm : i % 32 = i - 1472 := by omega
  rw [hd, hm]; rfl
private theorem get_c_47 (i : Nat) (h1 : 1504 ≤ i) (h2 : i < 1536) :
    c_47[i - 1504]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 47 := by omega
  have hm : i % 32 = i - 1504 := by omega
  rw [hd, hm]; rfl
private theorem get_c_48 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1568) :
    c_48[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 48 := by omega
  have hm : i % 32 = i - 1536 := by omega
  rw [hd, hm]; rfl
private theorem get_c_49 (i : Nat) (h1 : 1568 ≤ i) (h2 : i < 1600) :
    c_49[i - 1568]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 49 := by omega
  have hm : i % 32 = i - 1568 := by omega
  rw [hd, hm]; rfl
private theorem get_c_50 (i : Nat) (h1 : 1600 ≤ i) (h2 : i < 1632) :
    c_50[i - 1600]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 50 := by omega
  have hm : i % 32 = i - 1600 := by omega
  rw [hd, hm]; rfl
private theorem get_c_51 (i : Nat) (h1 : 1632 ≤ i) (h2 : i < 1664) :
    c_51[i - 1632]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 51 := by omega
  have hm : i % 32 = i - 1632 := by omega
  rw [hd, hm]; rfl
private theorem get_c_52 (i : Nat) (h1 : 1664 ≤ i) (h2 : i < 1696) :
    c_52[i - 1664]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 52 := by omega
  have hm : i % 32 = i - 1664 := by omega
  rw [hd, hm]; rfl
private theorem get_c_53 (i : Nat) (h1 : 1696 ≤ i) (h2 : i < 1728) :
    c_53[i - 1696]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 53 := by omega
  have hm : i % 32 = i - 1696 := by omega
  rw [hd, hm]; rfl
private theorem get_c_54 (i : Nat) (h1 : 1728 ≤ i) (h2 : i < 1760) :
    c_54[i - 1728]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 54 := by omega
  have hm : i % 32 = i - 1728 := by omega
  rw [hd, hm]; rfl
private theorem get_c_55 (i : Nat) (h1 : 1760 ≤ i) (h2 : i < 1792) :
    c_55[i - 1760]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 55 := by omega
  have hm : i % 32 = i - 1760 := by omega
  rw [hd, hm]; rfl
private theorem get_c_56 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 1824) :
    c_56[i - 1792]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 56 := by omega
  have hm : i % 32 = i - 1792 := by omega
  rw [hd, hm]; rfl
private theorem get_c_57 (i : Nat) (h1 : 1824 ≤ i) (h2 : i < 1856) :
    c_57[i - 1824]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 57 := by omega
  have hm : i % 32 = i - 1824 := by omega
  rw [hd, hm]; rfl
private theorem get_c_58 (i : Nat) (h1 : 1856 ≤ i) (h2 : i < 1888) :
    c_58[i - 1856]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 58 := by omega
  have hm : i % 32 = i - 1856 := by omega
  rw [hd, hm]; rfl
private theorem get_c_59 (i : Nat) (h1 : 1888 ≤ i) (h2 : i < 1920) :
    c_59[i - 1888]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 59 := by omega
  have hm : i % 32 = i - 1888 := by omega
  rw [hd, hm]; rfl
private theorem get_c_60 (i : Nat) (h1 : 1920 ≤ i) (h2 : i < 1952) :
    c_60[i - 1920]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 60 := by omega
  have hm : i % 32 = i - 1920 := by omega
  rw [hd, hm]; rfl
private theorem get_c_61 (i : Nat) (h1 : 1952 ≤ i) (h2 : i < 1984) :
    c_61[i - 1952]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 61 := by omega
  have hm : i % 32 = i - 1952 := by omega
  rw [hd, hm]; rfl
private theorem get_c_62 (i : Nat) (h1 : 1984 ≤ i) (h2 : i < 2016) :
    c_62[i - 1984]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 62 := by omega
  have hm : i % 32 = i - 1984 := by omega
  rw [hd, hm]; rfl
private theorem get_c_63 (i : Nat) (h1 : 2016 ≤ i) (h2 : i < 2048) :
    c_63[i - 2016]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 63 := by omega
  have hm : i % 32 = i - 2016 := by omega
  rw [hd, hm]; rfl
private theorem get_c_64 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2080) :
    c_64[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 64 := by omega
  have hm : i % 32 = i - 2048 := by omega
  rw [hd, hm]; rfl
private theorem get_c_65 (i : Nat) (h1 : 2080 ≤ i) (h2 : i < 2112) :
    c_65[i - 2080]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 65 := by omega
  have hm : i % 32 = i - 2080 := by omega
  rw [hd, hm]; rfl
private theorem get_c_66 (i : Nat) (h1 : 2112 ≤ i) (h2 : i < 2144) :
    c_66[i - 2112]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 66 := by omega
  have hm : i % 32 = i - 2112 := by omega
  rw [hd, hm]; rfl
private theorem get_c_67 (i : Nat) (h1 : 2144 ≤ i) (h2 : i < 2176) :
    c_67[i - 2144]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 67 := by omega
  have hm : i % 32 = i - 2144 := by omega
  rw [hd, hm]; rfl
private theorem get_c_68 (i : Nat) (h1 : 2176 ≤ i) (h2 : i < 2208) :
    c_68[i - 2176]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 68 := by omega
  have hm : i % 32 = i - 2176 := by omega
  rw [hd, hm]; rfl
private theorem get_c_69 (i : Nat) (h1 : 2208 ≤ i) (h2 : i < 2240) :
    c_69[i - 2208]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 69 := by omega
  have hm : i % 32 = i - 2208 := by omega
  rw [hd, hm]; rfl
private theorem get_c_70 (i : Nat) (h1 : 2240 ≤ i) (h2 : i < 2272) :
    c_70[i - 2240]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 70 := by omega
  have hm : i % 32 = i - 2240 := by omega
  rw [hd, hm]; rfl
private theorem get_c_71 (i : Nat) (h1 : 2272 ≤ i) (h2 : i < 2304) :
    c_71[i - 2272]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 71 := by omega
  have hm : i % 32 = i - 2272 := by omega
  rw [hd, hm]; rfl
private theorem get_c_72 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2336) :
    c_72[i - 2304]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 72 := by omega
  have hm : i % 32 = i - 2304 := by omega
  rw [hd, hm]; rfl
private theorem get_c_73 (i : Nat) (h1 : 2336 ≤ i) (h2 : i < 2368) :
    c_73[i - 2336]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 73 := by omega
  have hm : i % 32 = i - 2336 := by omega
  rw [hd, hm]; rfl
private theorem get_c_74 (i : Nat) (h1 : 2368 ≤ i) (h2 : i < 2400) :
    c_74[i - 2368]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 74 := by omega
  have hm : i % 32 = i - 2368 := by omega
  rw [hd, hm]; rfl
private theorem get_c_75 (i : Nat) (h1 : 2400 ≤ i) (h2 : i < 2432) :
    c_75[i - 2400]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 75 := by omega
  have hm : i % 32 = i - 2400 := by omega
  rw [hd, hm]; rfl
private theorem get_c_76 (i : Nat) (h1 : 2432 ≤ i) (h2 : i < 2464) :
    c_76[i - 2432]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 76 := by omega
  have hm : i % 32 = i - 2432 := by omega
  rw [hd, hm]; rfl
private theorem get_c_77 (i : Nat) (h1 : 2464 ≤ i) (h2 : i < 2496) :
    c_77[i - 2464]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 77 := by omega
  have hm : i % 32 = i - 2464 := by omega
  rw [hd, hm]; rfl
private theorem get_c_78 (i : Nat) (h1 : 2496 ≤ i) (h2 : i < 2528) :
    c_78[i - 2496]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 78 := by omega
  have hm : i % 32 = i - 2496 := by omega
  rw [hd, hm]; rfl
private theorem get_c_79 (i : Nat) (h1 : 2528 ≤ i) (h2 : i < 2560) :
    c_79[i - 2528]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 79 := by omega
  have hm : i % 32 = i - 2528 := by omega
  rw [hd, hm]; rfl
private theorem get_c_80 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2592) :
    c_80[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 80 := by omega
  have hm : i % 32 = i - 2560 := by omega
  rw [hd, hm]; rfl
private theorem get_c_81 (i : Nat) (h1 : 2592 ≤ i) (h2 : i < 2624) :
    c_81[i - 2592]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 81 := by omega
  have hm : i % 32 = i - 2592 := by omega
  rw [hd, hm]; rfl
private theorem get_c_82 (i : Nat) (h1 : 2624 ≤ i) (h2 : i < 2656) :
    c_82[i - 2624]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 82 := by omega
  have hm : i % 32 = i - 2624 := by omega
  rw [hd, hm]; rfl
private theorem get_c_83 (i : Nat) (h1 : 2656 ≤ i) (h2 : i < 2688) :
    c_83[i - 2656]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 83 := by omega
  have hm : i % 32 = i - 2656 := by omega
  rw [hd, hm]; rfl
private theorem get_c_84 (i : Nat) (h1 : 2688 ≤ i) (h2 : i < 2720) :
    c_84[i - 2688]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 84 := by omega
  have hm : i % 32 = i - 2688 := by omega
  rw [hd, hm]; rfl
private theorem get_c_85 (i : Nat) (h1 : 2720 ≤ i) (h2 : i < 2752) :
    c_85[i - 2720]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 85 := by omega
  have hm : i % 32 = i - 2720 := by omega
  rw [hd, hm]; rfl
private theorem get_c_86 (i : Nat) (h1 : 2752 ≤ i) (h2 : i < 2784) :
    c_86[i - 2752]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 86 := by omega
  have hm : i % 32 = i - 2752 := by omega
  rw [hd, hm]; rfl
private theorem get_c_87 (i : Nat) (h1 : 2784 ≤ i) (h2 : i < 2816) :
    c_87[i - 2784]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 87 := by omega
  have hm : i % 32 = i - 2784 := by omega
  rw [hd, hm]; rfl
private theorem get_c_88 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 2848) :
    c_88[i - 2816]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 88 := by omega
  have hm : i % 32 = i - 2816 := by omega
  rw [hd, hm]; rfl
private theorem get_c_89 (i : Nat) (h1 : 2848 ≤ i) (h2 : i < 2880) :
    c_89[i - 2848]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 89 := by omega
  have hm : i % 32 = i - 2848 := by omega
  rw [hd, hm]; rfl
private theorem get_c_90 (i : Nat) (h1 : 2880 ≤ i) (h2 : i < 2912) :
    c_90[i - 2880]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 90 := by omega
  have hm : i % 32 = i - 2880 := by omega
  rw [hd, hm]; rfl
private theorem get_c_91 (i : Nat) (h1 : 2912 ≤ i) (h2 : i < 2944) :
    c_91[i - 2912]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 91 := by omega
  have hm : i % 32 = i - 2912 := by omega
  rw [hd, hm]; rfl
private theorem get_c_92 (i : Nat) (h1 : 2944 ≤ i) (h2 : i < 2976) :
    c_92[i - 2944]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 92 := by omega
  have hm : i % 32 = i - 2944 := by omega
  rw [hd, hm]; rfl
private theorem get_c_93 (i : Nat) (h1 : 2976 ≤ i) (h2 : i < 3008) :
    c_93[i - 2976]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 93 := by omega
  have hm : i % 32 = i - 2976 := by omega
  rw [hd, hm]; rfl
private theorem get_c_94 (i : Nat) (h1 : 3008 ≤ i) (h2 : i < 3040) :
    c_94[i - 3008]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 94 := by omega
  have hm : i % 32 = i - 3008 := by omega
  rw [hd, hm]; rfl
private theorem get_c_95 (i : Nat) (h1 : 3040 ≤ i) (h2 : i < 3072) :
    c_95[i - 3040]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 95 := by omega
  have hm : i % 32 = i - 3040 := by omega
  rw [hd, hm]; rfl
private theorem get_c_96 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3104) :
    c_96[i - 3072]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 96 := by omega
  have hm : i % 32 = i - 3072 := by omega
  rw [hd, hm]; rfl
private theorem get_c_97 (i : Nat) (h1 : 3104 ≤ i) (h2 : i < 3136) :
    c_97[i - 3104]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 97 := by omega
  have hm : i % 32 = i - 3104 := by omega
  rw [hd, hm]; rfl
private theorem get_c_98 (i : Nat) (h1 : 3136 ≤ i) (h2 : i < 3168) :
    c_98[i - 3136]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 98 := by omega
  have hm : i % 32 = i - 3136 := by omega
  rw [hd, hm]; rfl
private theorem get_c_99 (i : Nat) (h1 : 3168 ≤ i) (h2 : i < 3200) :
    c_99[i - 3168]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 99 := by omega
  have hm : i % 32 = i - 3168 := by omega
  rw [hd, hm]; rfl
private theorem get_c_100 (i : Nat) (h1 : 3200 ≤ i) (h2 : i < 3232) :
    c_100[i - 3200]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 100 := by omega
  have hm : i % 32 = i - 3200 := by omega
  rw [hd, hm]; rfl
private theorem get_c_101 (i : Nat) (h1 : 3232 ≤ i) (h2 : i < 3264) :
    c_101[i - 3232]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 101 := by omega
  have hm : i % 32 = i - 3232 := by omega
  rw [hd, hm]; rfl
private theorem get_c_102 (i : Nat) (h1 : 3264 ≤ i) (h2 : i < 3296) :
    c_102[i - 3264]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 102 := by omega
  have hm : i % 32 = i - 3264 := by omega
  rw [hd, hm]; rfl
private theorem get_c_103 (i : Nat) (h1 : 3296 ≤ i) (h2 : i < 3328) :
    c_103[i - 3296]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 103 := by omega
  have hm : i % 32 = i - 3296 := by omega
  rw [hd, hm]; rfl
private theorem get_c_104 (i : Nat) (h1 : 3328 ≤ i) (h2 : i < 3360) :
    c_104[i - 3328]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 104 := by omega
  have hm : i % 32 = i - 3328 := by omega
  rw [hd, hm]; rfl
private theorem get_c_105 (i : Nat) (h1 : 3360 ≤ i) (h2 : i < 3392) :
    c_105[i - 3360]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 105 := by omega
  have hm : i % 32 = i - 3360 := by omega
  rw [hd, hm]; rfl
private theorem get_c_106 (i : Nat) (h1 : 3392 ≤ i) (h2 : i < 3424) :
    c_106[i - 3392]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 106 := by omega
  have hm : i % 32 = i - 3392 := by omega
  rw [hd, hm]; rfl
private theorem get_c_107 (i : Nat) (h1 : 3424 ≤ i) (h2 : i < 3456) :
    c_107[i - 3424]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 107 := by omega
  have hm : i % 32 = i - 3424 := by omega
  rw [hd, hm]; rfl
private theorem get_c_108 (i : Nat) (h1 : 3456 ≤ i) (h2 : i < 3488) :
    c_108[i - 3456]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 108 := by omega
  have hm : i % 32 = i - 3456 := by omega
  rw [hd, hm]; rfl
private theorem get_c_109 (i : Nat) (h1 : 3488 ≤ i) (h2 : i < 3520) :
    c_109[i - 3488]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 109 := by omega
  have hm : i % 32 = i - 3488 := by omega
  rw [hd, hm]; rfl
private theorem get_c_110 (i : Nat) (h1 : 3520 ≤ i) (h2 : i < 3552) :
    c_110[i - 3520]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 110 := by omega
  have hm : i % 32 = i - 3520 := by omega
  rw [hd, hm]; rfl
private theorem get_c_111 (i : Nat) (h1 : 3552 ≤ i) (h2 : i < 3584) :
    c_111[i - 3552]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 111 := by omega
  have hm : i % 32 = i - 3552 := by omega
  rw [hd, hm]; rfl
private theorem get_c_112 (i : Nat) (h1 : 3584 ≤ i) (h2 : i < 3616) :
    c_112[i - 3584]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 112 := by omega
  have hm : i % 32 = i - 3584 := by omega
  rw [hd, hm]; rfl
private theorem get_c_113 (i : Nat) (h1 : 3616 ≤ i) (h2 : i < 3648) :
    c_113[i - 3616]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 113 := by omega
  have hm : i % 32 = i - 3616 := by omega
  rw [hd, hm]; rfl
private theorem get_c_114 (i : Nat) (h1 : 3648 ≤ i) (h2 : i < 3680) :
    c_114[i - 3648]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 114 := by omega
  have hm : i % 32 = i - 3648 := by omega
  rw [hd, hm]; rfl
private theorem get_c_115 (i : Nat) (h1 : 3680 ≤ i) (h2 : i < 3712) :
    c_115[i - 3680]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 115 := by omega
  have hm : i % 32 = i - 3680 := by omega
  rw [hd, hm]; rfl
private theorem get_c_116 (i : Nat) (h1 : 3712 ≤ i) (h2 : i < 3744) :
    c_116[i - 3712]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 116 := by omega
  have hm : i % 32 = i - 3712 := by omega
  rw [hd, hm]; rfl
private theorem get_c_117 (i : Nat) (h1 : 3744 ≤ i) (h2 : i < 3776) :
    c_117[i - 3744]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 117 := by omega
  have hm : i % 32 = i - 3744 := by omega
  rw [hd, hm]; rfl
private theorem get_c_118 (i : Nat) (h1 : 3776 ≤ i) (h2 : i < 3808) :
    c_118[i - 3776]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 118 := by omega
  have hm : i % 32 = i - 3776 := by omega
  rw [hd, hm]; rfl
private theorem get_c_119 (i : Nat) (h1 : 3808 ≤ i) (h2 : i < 3828) :
    c_119[i - 3808]? = (getChunk (i / 32))[i % 32]? := by
  have hd : i / 32 = 119 := by omega
  have hm : i % 32 = i - 3808 := by omega
  rw [hd, hm]; rfl
private abbrev cj_0_0 : List Nat := RiscvArtifact.code_join_0_0
private theorem cj_0_0_len : cj_0_0.length = 64 := by
  show (c_0 ++ c_1).length = 64; rw [List.length_append, c_0_len, c_1_len]
private theorem get_cj_0_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 64) :
    cj_0_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 32
  · rw [show cj_0_0 = c_0 ++ c_1 from rfl, list_getElem?_append_left _ _ _ (by rw [c_0_len]; omega)]
    exact get_c_0 i h1 hlt
  · rw [show cj_0_0 = c_0 ++ c_1 from rfl, list_getElem?_append_right _ _ _ (by rw [c_0_len]; omega),
        show i - 0 - c_0.length = i - 32 by rw [c_0_len]; omega]
    exact get_c_1 i (by omega) h2
private abbrev cj_0_1 : List Nat := RiscvArtifact.code_join_0_1
private theorem cj_0_1_len : cj_0_1.length = 64 := by
  show (c_2 ++ c_3).length = 64; rw [List.length_append, c_2_len, c_3_len]
private theorem get_cj_0_1 (i : Nat) (h1 : 64 ≤ i) (h2 : i < 128) :
    cj_0_1[i - 64]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 96
  · rw [show cj_0_1 = c_2 ++ c_3 from rfl, list_getElem?_append_left _ _ _ (by rw [c_2_len]; omega)]
    exact get_c_2 i h1 hlt
  · rw [show cj_0_1 = c_2 ++ c_3 from rfl, list_getElem?_append_right _ _ _ (by rw [c_2_len]; omega),
        show i - 64 - c_2.length = i - 96 by rw [c_2_len]; omega]
    exact get_c_3 i (by omega) h2
private abbrev cj_0_2 : List Nat := RiscvArtifact.code_join_0_2
private theorem cj_0_2_len : cj_0_2.length = 64 := by
  show (c_4 ++ c_5).length = 64; rw [List.length_append, c_4_len, c_5_len]
private theorem get_cj_0_2 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 192) :
    cj_0_2[i - 128]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 160
  · rw [show cj_0_2 = c_4 ++ c_5 from rfl, list_getElem?_append_left _ _ _ (by rw [c_4_len]; omega)]
    exact get_c_4 i h1 hlt
  · rw [show cj_0_2 = c_4 ++ c_5 from rfl, list_getElem?_append_right _ _ _ (by rw [c_4_len]; omega),
        show i - 128 - c_4.length = i - 160 by rw [c_4_len]; omega]
    exact get_c_5 i (by omega) h2
private abbrev cj_0_3 : List Nat := RiscvArtifact.code_join_0_3
private theorem cj_0_3_len : cj_0_3.length = 64 := by
  show (c_6 ++ c_7).length = 64; rw [List.length_append, c_6_len, c_7_len]
private theorem get_cj_0_3 (i : Nat) (h1 : 192 ≤ i) (h2 : i < 256) :
    cj_0_3[i - 192]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 224
  · rw [show cj_0_3 = c_6 ++ c_7 from rfl, list_getElem?_append_left _ _ _ (by rw [c_6_len]; omega)]
    exact get_c_6 i h1 hlt
  · rw [show cj_0_3 = c_6 ++ c_7 from rfl, list_getElem?_append_right _ _ _ (by rw [c_6_len]; omega),
        show i - 192 - c_6.length = i - 224 by rw [c_6_len]; omega]
    exact get_c_7 i (by omega) h2
private abbrev cj_0_4 : List Nat := RiscvArtifact.code_join_0_4
private theorem cj_0_4_len : cj_0_4.length = 64 := by
  show (c_8 ++ c_9).length = 64; rw [List.length_append, c_8_len, c_9_len]
private theorem get_cj_0_4 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 320) :
    cj_0_4[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 288
  · rw [show cj_0_4 = c_8 ++ c_9 from rfl, list_getElem?_append_left _ _ _ (by rw [c_8_len]; omega)]
    exact get_c_8 i h1 hlt
  · rw [show cj_0_4 = c_8 ++ c_9 from rfl, list_getElem?_append_right _ _ _ (by rw [c_8_len]; omega),
        show i - 256 - c_8.length = i - 288 by rw [c_8_len]; omega]
    exact get_c_9 i (by omega) h2
private abbrev cj_0_5 : List Nat := RiscvArtifact.code_join_0_5
private theorem cj_0_5_len : cj_0_5.length = 64 := by
  show (c_10 ++ c_11).length = 64; rw [List.length_append, c_10_len, c_11_len]
private theorem get_cj_0_5 (i : Nat) (h1 : 320 ≤ i) (h2 : i < 384) :
    cj_0_5[i - 320]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 352
  · rw [show cj_0_5 = c_10 ++ c_11 from rfl, list_getElem?_append_left _ _ _ (by rw [c_10_len]; omega)]
    exact get_c_10 i h1 hlt
  · rw [show cj_0_5 = c_10 ++ c_11 from rfl, list_getElem?_append_right _ _ _ (by rw [c_10_len]; omega),
        show i - 320 - c_10.length = i - 352 by rw [c_10_len]; omega]
    exact get_c_11 i (by omega) h2
private abbrev cj_0_6 : List Nat := RiscvArtifact.code_join_0_6
private theorem cj_0_6_len : cj_0_6.length = 64 := by
  show (c_12 ++ c_13).length = 64; rw [List.length_append, c_12_len, c_13_len]
private theorem get_cj_0_6 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 448) :
    cj_0_6[i - 384]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 416
  · rw [show cj_0_6 = c_12 ++ c_13 from rfl, list_getElem?_append_left _ _ _ (by rw [c_12_len]; omega)]
    exact get_c_12 i h1 hlt
  · rw [show cj_0_6 = c_12 ++ c_13 from rfl, list_getElem?_append_right _ _ _ (by rw [c_12_len]; omega),
        show i - 384 - c_12.length = i - 416 by rw [c_12_len]; omega]
    exact get_c_13 i (by omega) h2
private abbrev cj_0_7 : List Nat := RiscvArtifact.code_join_0_7
private theorem cj_0_7_len : cj_0_7.length = 64 := by
  show (c_14 ++ c_15).length = 64; rw [List.length_append, c_14_len, c_15_len]
private theorem get_cj_0_7 (i : Nat) (h1 : 448 ≤ i) (h2 : i < 512) :
    cj_0_7[i - 448]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 480
  · rw [show cj_0_7 = c_14 ++ c_15 from rfl, list_getElem?_append_left _ _ _ (by rw [c_14_len]; omega)]
    exact get_c_14 i h1 hlt
  · rw [show cj_0_7 = c_14 ++ c_15 from rfl, list_getElem?_append_right _ _ _ (by rw [c_14_len]; omega),
        show i - 448 - c_14.length = i - 480 by rw [c_14_len]; omega]
    exact get_c_15 i (by omega) h2
private abbrev cj_0_8 : List Nat := RiscvArtifact.code_join_0_8
private theorem cj_0_8_len : cj_0_8.length = 64 := by
  show (c_16 ++ c_17).length = 64; rw [List.length_append, c_16_len, c_17_len]
private theorem get_cj_0_8 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 576) :
    cj_0_8[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 544
  · rw [show cj_0_8 = c_16 ++ c_17 from rfl, list_getElem?_append_left _ _ _ (by rw [c_16_len]; omega)]
    exact get_c_16 i h1 hlt
  · rw [show cj_0_8 = c_16 ++ c_17 from rfl, list_getElem?_append_right _ _ _ (by rw [c_16_len]; omega),
        show i - 512 - c_16.length = i - 544 by rw [c_16_len]; omega]
    exact get_c_17 i (by omega) h2
private abbrev cj_0_9 : List Nat := RiscvArtifact.code_join_0_9
private theorem cj_0_9_len : cj_0_9.length = 64 := by
  show (c_18 ++ c_19).length = 64; rw [List.length_append, c_18_len, c_19_len]
private theorem get_cj_0_9 (i : Nat) (h1 : 576 ≤ i) (h2 : i < 640) :
    cj_0_9[i - 576]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 608
  · rw [show cj_0_9 = c_18 ++ c_19 from rfl, list_getElem?_append_left _ _ _ (by rw [c_18_len]; omega)]
    exact get_c_18 i h1 hlt
  · rw [show cj_0_9 = c_18 ++ c_19 from rfl, list_getElem?_append_right _ _ _ (by rw [c_18_len]; omega),
        show i - 576 - c_18.length = i - 608 by rw [c_18_len]; omega]
    exact get_c_19 i (by omega) h2
private abbrev cj_0_10 : List Nat := RiscvArtifact.code_join_0_10
private theorem cj_0_10_len : cj_0_10.length = 64 := by
  show (c_20 ++ c_21).length = 64; rw [List.length_append, c_20_len, c_21_len]
private theorem get_cj_0_10 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 704) :
    cj_0_10[i - 640]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 672
  · rw [show cj_0_10 = c_20 ++ c_21 from rfl, list_getElem?_append_left _ _ _ (by rw [c_20_len]; omega)]
    exact get_c_20 i h1 hlt
  · rw [show cj_0_10 = c_20 ++ c_21 from rfl, list_getElem?_append_right _ _ _ (by rw [c_20_len]; omega),
        show i - 640 - c_20.length = i - 672 by rw [c_20_len]; omega]
    exact get_c_21 i (by omega) h2
private abbrev cj_0_11 : List Nat := RiscvArtifact.code_join_0_11
private theorem cj_0_11_len : cj_0_11.length = 64 := by
  show (c_22 ++ c_23).length = 64; rw [List.length_append, c_22_len, c_23_len]
private theorem get_cj_0_11 (i : Nat) (h1 : 704 ≤ i) (h2 : i < 768) :
    cj_0_11[i - 704]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 736
  · rw [show cj_0_11 = c_22 ++ c_23 from rfl, list_getElem?_append_left _ _ _ (by rw [c_22_len]; omega)]
    exact get_c_22 i h1 hlt
  · rw [show cj_0_11 = c_22 ++ c_23 from rfl, list_getElem?_append_right _ _ _ (by rw [c_22_len]; omega),
        show i - 704 - c_22.length = i - 736 by rw [c_22_len]; omega]
    exact get_c_23 i (by omega) h2
private abbrev cj_0_12 : List Nat := RiscvArtifact.code_join_0_12
private theorem cj_0_12_len : cj_0_12.length = 64 := by
  show (c_24 ++ c_25).length = 64; rw [List.length_append, c_24_len, c_25_len]
private theorem get_cj_0_12 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 832) :
    cj_0_12[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 800
  · rw [show cj_0_12 = c_24 ++ c_25 from rfl, list_getElem?_append_left _ _ _ (by rw [c_24_len]; omega)]
    exact get_c_24 i h1 hlt
  · rw [show cj_0_12 = c_24 ++ c_25 from rfl, list_getElem?_append_right _ _ _ (by rw [c_24_len]; omega),
        show i - 768 - c_24.length = i - 800 by rw [c_24_len]; omega]
    exact get_c_25 i (by omega) h2
private abbrev cj_0_13 : List Nat := RiscvArtifact.code_join_0_13
private theorem cj_0_13_len : cj_0_13.length = 64 := by
  show (c_26 ++ c_27).length = 64; rw [List.length_append, c_26_len, c_27_len]
private theorem get_cj_0_13 (i : Nat) (h1 : 832 ≤ i) (h2 : i < 896) :
    cj_0_13[i - 832]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 864
  · rw [show cj_0_13 = c_26 ++ c_27 from rfl, list_getElem?_append_left _ _ _ (by rw [c_26_len]; omega)]
    exact get_c_26 i h1 hlt
  · rw [show cj_0_13 = c_26 ++ c_27 from rfl, list_getElem?_append_right _ _ _ (by rw [c_26_len]; omega),
        show i - 832 - c_26.length = i - 864 by rw [c_26_len]; omega]
    exact get_c_27 i (by omega) h2
private abbrev cj_0_14 : List Nat := RiscvArtifact.code_join_0_14
private theorem cj_0_14_len : cj_0_14.length = 64 := by
  show (c_28 ++ c_29).length = 64; rw [List.length_append, c_28_len, c_29_len]
private theorem get_cj_0_14 (i : Nat) (h1 : 896 ≤ i) (h2 : i < 960) :
    cj_0_14[i - 896]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 928
  · rw [show cj_0_14 = c_28 ++ c_29 from rfl, list_getElem?_append_left _ _ _ (by rw [c_28_len]; omega)]
    exact get_c_28 i h1 hlt
  · rw [show cj_0_14 = c_28 ++ c_29 from rfl, list_getElem?_append_right _ _ _ (by rw [c_28_len]; omega),
        show i - 896 - c_28.length = i - 928 by rw [c_28_len]; omega]
    exact get_c_29 i (by omega) h2
private abbrev cj_0_15 : List Nat := RiscvArtifact.code_join_0_15
private theorem cj_0_15_len : cj_0_15.length = 64 := by
  show (c_30 ++ c_31).length = 64; rw [List.length_append, c_30_len, c_31_len]
private theorem get_cj_0_15 (i : Nat) (h1 : 960 ≤ i) (h2 : i < 1024) :
    cj_0_15[i - 960]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 992
  · rw [show cj_0_15 = c_30 ++ c_31 from rfl, list_getElem?_append_left _ _ _ (by rw [c_30_len]; omega)]
    exact get_c_30 i h1 hlt
  · rw [show cj_0_15 = c_30 ++ c_31 from rfl, list_getElem?_append_right _ _ _ (by rw [c_30_len]; omega),
        show i - 960 - c_30.length = i - 992 by rw [c_30_len]; omega]
    exact get_c_31 i (by omega) h2
private abbrev cj_0_16 : List Nat := RiscvArtifact.code_join_0_16
private theorem cj_0_16_len : cj_0_16.length = 64 := by
  show (c_32 ++ c_33).length = 64; rw [List.length_append, c_32_len, c_33_len]
private theorem get_cj_0_16 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1088) :
    cj_0_16[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1056
  · rw [show cj_0_16 = c_32 ++ c_33 from rfl, list_getElem?_append_left _ _ _ (by rw [c_32_len]; omega)]
    exact get_c_32 i h1 hlt
  · rw [show cj_0_16 = c_32 ++ c_33 from rfl, list_getElem?_append_right _ _ _ (by rw [c_32_len]; omega),
        show i - 1024 - c_32.length = i - 1056 by rw [c_32_len]; omega]
    exact get_c_33 i (by omega) h2
private abbrev cj_0_17 : List Nat := RiscvArtifact.code_join_0_17
private theorem cj_0_17_len : cj_0_17.length = 64 := by
  show (c_34 ++ c_35).length = 64; rw [List.length_append, c_34_len, c_35_len]
private theorem get_cj_0_17 (i : Nat) (h1 : 1088 ≤ i) (h2 : i < 1152) :
    cj_0_17[i - 1088]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1120
  · rw [show cj_0_17 = c_34 ++ c_35 from rfl, list_getElem?_append_left _ _ _ (by rw [c_34_len]; omega)]
    exact get_c_34 i h1 hlt
  · rw [show cj_0_17 = c_34 ++ c_35 from rfl, list_getElem?_append_right _ _ _ (by rw [c_34_len]; omega),
        show i - 1088 - c_34.length = i - 1120 by rw [c_34_len]; omega]
    exact get_c_35 i (by omega) h2
private abbrev cj_0_18 : List Nat := RiscvArtifact.code_join_0_18
private theorem cj_0_18_len : cj_0_18.length = 64 := by
  show (c_36 ++ c_37).length = 64; rw [List.length_append, c_36_len, c_37_len]
private theorem get_cj_0_18 (i : Nat) (h1 : 1152 ≤ i) (h2 : i < 1216) :
    cj_0_18[i - 1152]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1184
  · rw [show cj_0_18 = c_36 ++ c_37 from rfl, list_getElem?_append_left _ _ _ (by rw [c_36_len]; omega)]
    exact get_c_36 i h1 hlt
  · rw [show cj_0_18 = c_36 ++ c_37 from rfl, list_getElem?_append_right _ _ _ (by rw [c_36_len]; omega),
        show i - 1152 - c_36.length = i - 1184 by rw [c_36_len]; omega]
    exact get_c_37 i (by omega) h2
private abbrev cj_0_19 : List Nat := RiscvArtifact.code_join_0_19
private theorem cj_0_19_len : cj_0_19.length = 64 := by
  show (c_38 ++ c_39).length = 64; rw [List.length_append, c_38_len, c_39_len]
private theorem get_cj_0_19 (i : Nat) (h1 : 1216 ≤ i) (h2 : i < 1280) :
    cj_0_19[i - 1216]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1248
  · rw [show cj_0_19 = c_38 ++ c_39 from rfl, list_getElem?_append_left _ _ _ (by rw [c_38_len]; omega)]
    exact get_c_38 i h1 hlt
  · rw [show cj_0_19 = c_38 ++ c_39 from rfl, list_getElem?_append_right _ _ _ (by rw [c_38_len]; omega),
        show i - 1216 - c_38.length = i - 1248 by rw [c_38_len]; omega]
    exact get_c_39 i (by omega) h2
private abbrev cj_0_20 : List Nat := RiscvArtifact.code_join_0_20
private theorem cj_0_20_len : cj_0_20.length = 64 := by
  show (c_40 ++ c_41).length = 64; rw [List.length_append, c_40_len, c_41_len]
private theorem get_cj_0_20 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1344) :
    cj_0_20[i - 1280]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1312
  · rw [show cj_0_20 = c_40 ++ c_41 from rfl, list_getElem?_append_left _ _ _ (by rw [c_40_len]; omega)]
    exact get_c_40 i h1 hlt
  · rw [show cj_0_20 = c_40 ++ c_41 from rfl, list_getElem?_append_right _ _ _ (by rw [c_40_len]; omega),
        show i - 1280 - c_40.length = i - 1312 by rw [c_40_len]; omega]
    exact get_c_41 i (by omega) h2
private abbrev cj_0_21 : List Nat := RiscvArtifact.code_join_0_21
private theorem cj_0_21_len : cj_0_21.length = 64 := by
  show (c_42 ++ c_43).length = 64; rw [List.length_append, c_42_len, c_43_len]
private theorem get_cj_0_21 (i : Nat) (h1 : 1344 ≤ i) (h2 : i < 1408) :
    cj_0_21[i - 1344]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1376
  · rw [show cj_0_21 = c_42 ++ c_43 from rfl, list_getElem?_append_left _ _ _ (by rw [c_42_len]; omega)]
    exact get_c_42 i h1 hlt
  · rw [show cj_0_21 = c_42 ++ c_43 from rfl, list_getElem?_append_right _ _ _ (by rw [c_42_len]; omega),
        show i - 1344 - c_42.length = i - 1376 by rw [c_42_len]; omega]
    exact get_c_43 i (by omega) h2
private abbrev cj_0_22 : List Nat := RiscvArtifact.code_join_0_22
private theorem cj_0_22_len : cj_0_22.length = 64 := by
  show (c_44 ++ c_45).length = 64; rw [List.length_append, c_44_len, c_45_len]
private theorem get_cj_0_22 (i : Nat) (h1 : 1408 ≤ i) (h2 : i < 1472) :
    cj_0_22[i - 1408]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1440
  · rw [show cj_0_22 = c_44 ++ c_45 from rfl, list_getElem?_append_left _ _ _ (by rw [c_44_len]; omega)]
    exact get_c_44 i h1 hlt
  · rw [show cj_0_22 = c_44 ++ c_45 from rfl, list_getElem?_append_right _ _ _ (by rw [c_44_len]; omega),
        show i - 1408 - c_44.length = i - 1440 by rw [c_44_len]; omega]
    exact get_c_45 i (by omega) h2
private abbrev cj_0_23 : List Nat := RiscvArtifact.code_join_0_23
private theorem cj_0_23_len : cj_0_23.length = 64 := by
  show (c_46 ++ c_47).length = 64; rw [List.length_append, c_46_len, c_47_len]
private theorem get_cj_0_23 (i : Nat) (h1 : 1472 ≤ i) (h2 : i < 1536) :
    cj_0_23[i - 1472]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1504
  · rw [show cj_0_23 = c_46 ++ c_47 from rfl, list_getElem?_append_left _ _ _ (by rw [c_46_len]; omega)]
    exact get_c_46 i h1 hlt
  · rw [show cj_0_23 = c_46 ++ c_47 from rfl, list_getElem?_append_right _ _ _ (by rw [c_46_len]; omega),
        show i - 1472 - c_46.length = i - 1504 by rw [c_46_len]; omega]
    exact get_c_47 i (by omega) h2
private abbrev cj_0_24 : List Nat := RiscvArtifact.code_join_0_24
private theorem cj_0_24_len : cj_0_24.length = 64 := by
  show (c_48 ++ c_49).length = 64; rw [List.length_append, c_48_len, c_49_len]
private theorem get_cj_0_24 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1600) :
    cj_0_24[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1568
  · rw [show cj_0_24 = c_48 ++ c_49 from rfl, list_getElem?_append_left _ _ _ (by rw [c_48_len]; omega)]
    exact get_c_48 i h1 hlt
  · rw [show cj_0_24 = c_48 ++ c_49 from rfl, list_getElem?_append_right _ _ _ (by rw [c_48_len]; omega),
        show i - 1536 - c_48.length = i - 1568 by rw [c_48_len]; omega]
    exact get_c_49 i (by omega) h2
private abbrev cj_0_25 : List Nat := RiscvArtifact.code_join_0_25
private theorem cj_0_25_len : cj_0_25.length = 64 := by
  show (c_50 ++ c_51).length = 64; rw [List.length_append, c_50_len, c_51_len]
private theorem get_cj_0_25 (i : Nat) (h1 : 1600 ≤ i) (h2 : i < 1664) :
    cj_0_25[i - 1600]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1632
  · rw [show cj_0_25 = c_50 ++ c_51 from rfl, list_getElem?_append_left _ _ _ (by rw [c_50_len]; omega)]
    exact get_c_50 i h1 hlt
  · rw [show cj_0_25 = c_50 ++ c_51 from rfl, list_getElem?_append_right _ _ _ (by rw [c_50_len]; omega),
        show i - 1600 - c_50.length = i - 1632 by rw [c_50_len]; omega]
    exact get_c_51 i (by omega) h2
private abbrev cj_0_26 : List Nat := RiscvArtifact.code_join_0_26
private theorem cj_0_26_len : cj_0_26.length = 64 := by
  show (c_52 ++ c_53).length = 64; rw [List.length_append, c_52_len, c_53_len]
private theorem get_cj_0_26 (i : Nat) (h1 : 1664 ≤ i) (h2 : i < 1728) :
    cj_0_26[i - 1664]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1696
  · rw [show cj_0_26 = c_52 ++ c_53 from rfl, list_getElem?_append_left _ _ _ (by rw [c_52_len]; omega)]
    exact get_c_52 i h1 hlt
  · rw [show cj_0_26 = c_52 ++ c_53 from rfl, list_getElem?_append_right _ _ _ (by rw [c_52_len]; omega),
        show i - 1664 - c_52.length = i - 1696 by rw [c_52_len]; omega]
    exact get_c_53 i (by omega) h2
private abbrev cj_0_27 : List Nat := RiscvArtifact.code_join_0_27
private theorem cj_0_27_len : cj_0_27.length = 64 := by
  show (c_54 ++ c_55).length = 64; rw [List.length_append, c_54_len, c_55_len]
private theorem get_cj_0_27 (i : Nat) (h1 : 1728 ≤ i) (h2 : i < 1792) :
    cj_0_27[i - 1728]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1760
  · rw [show cj_0_27 = c_54 ++ c_55 from rfl, list_getElem?_append_left _ _ _ (by rw [c_54_len]; omega)]
    exact get_c_54 i h1 hlt
  · rw [show cj_0_27 = c_54 ++ c_55 from rfl, list_getElem?_append_right _ _ _ (by rw [c_54_len]; omega),
        show i - 1728 - c_54.length = i - 1760 by rw [c_54_len]; omega]
    exact get_c_55 i (by omega) h2
private abbrev cj_0_28 : List Nat := RiscvArtifact.code_join_0_28
private theorem cj_0_28_len : cj_0_28.length = 64 := by
  show (c_56 ++ c_57).length = 64; rw [List.length_append, c_56_len, c_57_len]
private theorem get_cj_0_28 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 1856) :
    cj_0_28[i - 1792]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1824
  · rw [show cj_0_28 = c_56 ++ c_57 from rfl, list_getElem?_append_left _ _ _ (by rw [c_56_len]; omega)]
    exact get_c_56 i h1 hlt
  · rw [show cj_0_28 = c_56 ++ c_57 from rfl, list_getElem?_append_right _ _ _ (by rw [c_56_len]; omega),
        show i - 1792 - c_56.length = i - 1824 by rw [c_56_len]; omega]
    exact get_c_57 i (by omega) h2
private abbrev cj_0_29 : List Nat := RiscvArtifact.code_join_0_29
private theorem cj_0_29_len : cj_0_29.length = 64 := by
  show (c_58 ++ c_59).length = 64; rw [List.length_append, c_58_len, c_59_len]
private theorem get_cj_0_29 (i : Nat) (h1 : 1856 ≤ i) (h2 : i < 1920) :
    cj_0_29[i - 1856]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1888
  · rw [show cj_0_29 = c_58 ++ c_59 from rfl, list_getElem?_append_left _ _ _ (by rw [c_58_len]; omega)]
    exact get_c_58 i h1 hlt
  · rw [show cj_0_29 = c_58 ++ c_59 from rfl, list_getElem?_append_right _ _ _ (by rw [c_58_len]; omega),
        show i - 1856 - c_58.length = i - 1888 by rw [c_58_len]; omega]
    exact get_c_59 i (by omega) h2
private abbrev cj_0_30 : List Nat := RiscvArtifact.code_join_0_30
private theorem cj_0_30_len : cj_0_30.length = 64 := by
  show (c_60 ++ c_61).length = 64; rw [List.length_append, c_60_len, c_61_len]
private theorem get_cj_0_30 (i : Nat) (h1 : 1920 ≤ i) (h2 : i < 1984) :
    cj_0_30[i - 1920]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1952
  · rw [show cj_0_30 = c_60 ++ c_61 from rfl, list_getElem?_append_left _ _ _ (by rw [c_60_len]; omega)]
    exact get_c_60 i h1 hlt
  · rw [show cj_0_30 = c_60 ++ c_61 from rfl, list_getElem?_append_right _ _ _ (by rw [c_60_len]; omega),
        show i - 1920 - c_60.length = i - 1952 by rw [c_60_len]; omega]
    exact get_c_61 i (by omega) h2
private abbrev cj_0_31 : List Nat := RiscvArtifact.code_join_0_31
private theorem cj_0_31_len : cj_0_31.length = 64 := by
  show (c_62 ++ c_63).length = 64; rw [List.length_append, c_62_len, c_63_len]
private theorem get_cj_0_31 (i : Nat) (h1 : 1984 ≤ i) (h2 : i < 2048) :
    cj_0_31[i - 1984]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2016
  · rw [show cj_0_31 = c_62 ++ c_63 from rfl, list_getElem?_append_left _ _ _ (by rw [c_62_len]; omega)]
    exact get_c_62 i h1 hlt
  · rw [show cj_0_31 = c_62 ++ c_63 from rfl, list_getElem?_append_right _ _ _ (by rw [c_62_len]; omega),
        show i - 1984 - c_62.length = i - 2016 by rw [c_62_len]; omega]
    exact get_c_63 i (by omega) h2
private abbrev cj_0_32 : List Nat := RiscvArtifact.code_join_0_32
private theorem cj_0_32_len : cj_0_32.length = 64 := by
  show (c_64 ++ c_65).length = 64; rw [List.length_append, c_64_len, c_65_len]
private theorem get_cj_0_32 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2112) :
    cj_0_32[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2080
  · rw [show cj_0_32 = c_64 ++ c_65 from rfl, list_getElem?_append_left _ _ _ (by rw [c_64_len]; omega)]
    exact get_c_64 i h1 hlt
  · rw [show cj_0_32 = c_64 ++ c_65 from rfl, list_getElem?_append_right _ _ _ (by rw [c_64_len]; omega),
        show i - 2048 - c_64.length = i - 2080 by rw [c_64_len]; omega]
    exact get_c_65 i (by omega) h2
private abbrev cj_0_33 : List Nat := RiscvArtifact.code_join_0_33
private theorem cj_0_33_len : cj_0_33.length = 64 := by
  show (c_66 ++ c_67).length = 64; rw [List.length_append, c_66_len, c_67_len]
private theorem get_cj_0_33 (i : Nat) (h1 : 2112 ≤ i) (h2 : i < 2176) :
    cj_0_33[i - 2112]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2144
  · rw [show cj_0_33 = c_66 ++ c_67 from rfl, list_getElem?_append_left _ _ _ (by rw [c_66_len]; omega)]
    exact get_c_66 i h1 hlt
  · rw [show cj_0_33 = c_66 ++ c_67 from rfl, list_getElem?_append_right _ _ _ (by rw [c_66_len]; omega),
        show i - 2112 - c_66.length = i - 2144 by rw [c_66_len]; omega]
    exact get_c_67 i (by omega) h2
private abbrev cj_0_34 : List Nat := RiscvArtifact.code_join_0_34
private theorem cj_0_34_len : cj_0_34.length = 64 := by
  show (c_68 ++ c_69).length = 64; rw [List.length_append, c_68_len, c_69_len]
private theorem get_cj_0_34 (i : Nat) (h1 : 2176 ≤ i) (h2 : i < 2240) :
    cj_0_34[i - 2176]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2208
  · rw [show cj_0_34 = c_68 ++ c_69 from rfl, list_getElem?_append_left _ _ _ (by rw [c_68_len]; omega)]
    exact get_c_68 i h1 hlt
  · rw [show cj_0_34 = c_68 ++ c_69 from rfl, list_getElem?_append_right _ _ _ (by rw [c_68_len]; omega),
        show i - 2176 - c_68.length = i - 2208 by rw [c_68_len]; omega]
    exact get_c_69 i (by omega) h2
private abbrev cj_0_35 : List Nat := RiscvArtifact.code_join_0_35
private theorem cj_0_35_len : cj_0_35.length = 64 := by
  show (c_70 ++ c_71).length = 64; rw [List.length_append, c_70_len, c_71_len]
private theorem get_cj_0_35 (i : Nat) (h1 : 2240 ≤ i) (h2 : i < 2304) :
    cj_0_35[i - 2240]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2272
  · rw [show cj_0_35 = c_70 ++ c_71 from rfl, list_getElem?_append_left _ _ _ (by rw [c_70_len]; omega)]
    exact get_c_70 i h1 hlt
  · rw [show cj_0_35 = c_70 ++ c_71 from rfl, list_getElem?_append_right _ _ _ (by rw [c_70_len]; omega),
        show i - 2240 - c_70.length = i - 2272 by rw [c_70_len]; omega]
    exact get_c_71 i (by omega) h2
private abbrev cj_0_36 : List Nat := RiscvArtifact.code_join_0_36
private theorem cj_0_36_len : cj_0_36.length = 64 := by
  show (c_72 ++ c_73).length = 64; rw [List.length_append, c_72_len, c_73_len]
private theorem get_cj_0_36 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2368) :
    cj_0_36[i - 2304]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2336
  · rw [show cj_0_36 = c_72 ++ c_73 from rfl, list_getElem?_append_left _ _ _ (by rw [c_72_len]; omega)]
    exact get_c_72 i h1 hlt
  · rw [show cj_0_36 = c_72 ++ c_73 from rfl, list_getElem?_append_right _ _ _ (by rw [c_72_len]; omega),
        show i - 2304 - c_72.length = i - 2336 by rw [c_72_len]; omega]
    exact get_c_73 i (by omega) h2
private abbrev cj_0_37 : List Nat := RiscvArtifact.code_join_0_37
private theorem cj_0_37_len : cj_0_37.length = 64 := by
  show (c_74 ++ c_75).length = 64; rw [List.length_append, c_74_len, c_75_len]
private theorem get_cj_0_37 (i : Nat) (h1 : 2368 ≤ i) (h2 : i < 2432) :
    cj_0_37[i - 2368]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2400
  · rw [show cj_0_37 = c_74 ++ c_75 from rfl, list_getElem?_append_left _ _ _ (by rw [c_74_len]; omega)]
    exact get_c_74 i h1 hlt
  · rw [show cj_0_37 = c_74 ++ c_75 from rfl, list_getElem?_append_right _ _ _ (by rw [c_74_len]; omega),
        show i - 2368 - c_74.length = i - 2400 by rw [c_74_len]; omega]
    exact get_c_75 i (by omega) h2
private abbrev cj_0_38 : List Nat := RiscvArtifact.code_join_0_38
private theorem cj_0_38_len : cj_0_38.length = 64 := by
  show (c_76 ++ c_77).length = 64; rw [List.length_append, c_76_len, c_77_len]
private theorem get_cj_0_38 (i : Nat) (h1 : 2432 ≤ i) (h2 : i < 2496) :
    cj_0_38[i - 2432]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2464
  · rw [show cj_0_38 = c_76 ++ c_77 from rfl, list_getElem?_append_left _ _ _ (by rw [c_76_len]; omega)]
    exact get_c_76 i h1 hlt
  · rw [show cj_0_38 = c_76 ++ c_77 from rfl, list_getElem?_append_right _ _ _ (by rw [c_76_len]; omega),
        show i - 2432 - c_76.length = i - 2464 by rw [c_76_len]; omega]
    exact get_c_77 i (by omega) h2
private abbrev cj_0_39 : List Nat := RiscvArtifact.code_join_0_39
private theorem cj_0_39_len : cj_0_39.length = 64 := by
  show (c_78 ++ c_79).length = 64; rw [List.length_append, c_78_len, c_79_len]
private theorem get_cj_0_39 (i : Nat) (h1 : 2496 ≤ i) (h2 : i < 2560) :
    cj_0_39[i - 2496]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2528
  · rw [show cj_0_39 = c_78 ++ c_79 from rfl, list_getElem?_append_left _ _ _ (by rw [c_78_len]; omega)]
    exact get_c_78 i h1 hlt
  · rw [show cj_0_39 = c_78 ++ c_79 from rfl, list_getElem?_append_right _ _ _ (by rw [c_78_len]; omega),
        show i - 2496 - c_78.length = i - 2528 by rw [c_78_len]; omega]
    exact get_c_79 i (by omega) h2
private abbrev cj_0_40 : List Nat := RiscvArtifact.code_join_0_40
private theorem cj_0_40_len : cj_0_40.length = 64 := by
  show (c_80 ++ c_81).length = 64; rw [List.length_append, c_80_len, c_81_len]
private theorem get_cj_0_40 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2624) :
    cj_0_40[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2592
  · rw [show cj_0_40 = c_80 ++ c_81 from rfl, list_getElem?_append_left _ _ _ (by rw [c_80_len]; omega)]
    exact get_c_80 i h1 hlt
  · rw [show cj_0_40 = c_80 ++ c_81 from rfl, list_getElem?_append_right _ _ _ (by rw [c_80_len]; omega),
        show i - 2560 - c_80.length = i - 2592 by rw [c_80_len]; omega]
    exact get_c_81 i (by omega) h2
private abbrev cj_0_41 : List Nat := RiscvArtifact.code_join_0_41
private theorem cj_0_41_len : cj_0_41.length = 64 := by
  show (c_82 ++ c_83).length = 64; rw [List.length_append, c_82_len, c_83_len]
private theorem get_cj_0_41 (i : Nat) (h1 : 2624 ≤ i) (h2 : i < 2688) :
    cj_0_41[i - 2624]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2656
  · rw [show cj_0_41 = c_82 ++ c_83 from rfl, list_getElem?_append_left _ _ _ (by rw [c_82_len]; omega)]
    exact get_c_82 i h1 hlt
  · rw [show cj_0_41 = c_82 ++ c_83 from rfl, list_getElem?_append_right _ _ _ (by rw [c_82_len]; omega),
        show i - 2624 - c_82.length = i - 2656 by rw [c_82_len]; omega]
    exact get_c_83 i (by omega) h2
private abbrev cj_0_42 : List Nat := RiscvArtifact.code_join_0_42
private theorem cj_0_42_len : cj_0_42.length = 64 := by
  show (c_84 ++ c_85).length = 64; rw [List.length_append, c_84_len, c_85_len]
private theorem get_cj_0_42 (i : Nat) (h1 : 2688 ≤ i) (h2 : i < 2752) :
    cj_0_42[i - 2688]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2720
  · rw [show cj_0_42 = c_84 ++ c_85 from rfl, list_getElem?_append_left _ _ _ (by rw [c_84_len]; omega)]
    exact get_c_84 i h1 hlt
  · rw [show cj_0_42 = c_84 ++ c_85 from rfl, list_getElem?_append_right _ _ _ (by rw [c_84_len]; omega),
        show i - 2688 - c_84.length = i - 2720 by rw [c_84_len]; omega]
    exact get_c_85 i (by omega) h2
private abbrev cj_0_43 : List Nat := RiscvArtifact.code_join_0_43
private theorem cj_0_43_len : cj_0_43.length = 64 := by
  show (c_86 ++ c_87).length = 64; rw [List.length_append, c_86_len, c_87_len]
private theorem get_cj_0_43 (i : Nat) (h1 : 2752 ≤ i) (h2 : i < 2816) :
    cj_0_43[i - 2752]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2784
  · rw [show cj_0_43 = c_86 ++ c_87 from rfl, list_getElem?_append_left _ _ _ (by rw [c_86_len]; omega)]
    exact get_c_86 i h1 hlt
  · rw [show cj_0_43 = c_86 ++ c_87 from rfl, list_getElem?_append_right _ _ _ (by rw [c_86_len]; omega),
        show i - 2752 - c_86.length = i - 2784 by rw [c_86_len]; omega]
    exact get_c_87 i (by omega) h2
private abbrev cj_0_44 : List Nat := RiscvArtifact.code_join_0_44
private theorem cj_0_44_len : cj_0_44.length = 64 := by
  show (c_88 ++ c_89).length = 64; rw [List.length_append, c_88_len, c_89_len]
private theorem get_cj_0_44 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 2880) :
    cj_0_44[i - 2816]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2848
  · rw [show cj_0_44 = c_88 ++ c_89 from rfl, list_getElem?_append_left _ _ _ (by rw [c_88_len]; omega)]
    exact get_c_88 i h1 hlt
  · rw [show cj_0_44 = c_88 ++ c_89 from rfl, list_getElem?_append_right _ _ _ (by rw [c_88_len]; omega),
        show i - 2816 - c_88.length = i - 2848 by rw [c_88_len]; omega]
    exact get_c_89 i (by omega) h2
private abbrev cj_0_45 : List Nat := RiscvArtifact.code_join_0_45
private theorem cj_0_45_len : cj_0_45.length = 64 := by
  show (c_90 ++ c_91).length = 64; rw [List.length_append, c_90_len, c_91_len]
private theorem get_cj_0_45 (i : Nat) (h1 : 2880 ≤ i) (h2 : i < 2944) :
    cj_0_45[i - 2880]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2912
  · rw [show cj_0_45 = c_90 ++ c_91 from rfl, list_getElem?_append_left _ _ _ (by rw [c_90_len]; omega)]
    exact get_c_90 i h1 hlt
  · rw [show cj_0_45 = c_90 ++ c_91 from rfl, list_getElem?_append_right _ _ _ (by rw [c_90_len]; omega),
        show i - 2880 - c_90.length = i - 2912 by rw [c_90_len]; omega]
    exact get_c_91 i (by omega) h2
private abbrev cj_0_46 : List Nat := RiscvArtifact.code_join_0_46
private theorem cj_0_46_len : cj_0_46.length = 64 := by
  show (c_92 ++ c_93).length = 64; rw [List.length_append, c_92_len, c_93_len]
private theorem get_cj_0_46 (i : Nat) (h1 : 2944 ≤ i) (h2 : i < 3008) :
    cj_0_46[i - 2944]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2976
  · rw [show cj_0_46 = c_92 ++ c_93 from rfl, list_getElem?_append_left _ _ _ (by rw [c_92_len]; omega)]
    exact get_c_92 i h1 hlt
  · rw [show cj_0_46 = c_92 ++ c_93 from rfl, list_getElem?_append_right _ _ _ (by rw [c_92_len]; omega),
        show i - 2944 - c_92.length = i - 2976 by rw [c_92_len]; omega]
    exact get_c_93 i (by omega) h2
private abbrev cj_0_47 : List Nat := RiscvArtifact.code_join_0_47
private theorem cj_0_47_len : cj_0_47.length = 64 := by
  show (c_94 ++ c_95).length = 64; rw [List.length_append, c_94_len, c_95_len]
private theorem get_cj_0_47 (i : Nat) (h1 : 3008 ≤ i) (h2 : i < 3072) :
    cj_0_47[i - 3008]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3040
  · rw [show cj_0_47 = c_94 ++ c_95 from rfl, list_getElem?_append_left _ _ _ (by rw [c_94_len]; omega)]
    exact get_c_94 i h1 hlt
  · rw [show cj_0_47 = c_94 ++ c_95 from rfl, list_getElem?_append_right _ _ _ (by rw [c_94_len]; omega),
        show i - 3008 - c_94.length = i - 3040 by rw [c_94_len]; omega]
    exact get_c_95 i (by omega) h2
private abbrev cj_0_48 : List Nat := RiscvArtifact.code_join_0_48
private theorem cj_0_48_len : cj_0_48.length = 64 := by
  show (c_96 ++ c_97).length = 64; rw [List.length_append, c_96_len, c_97_len]
private theorem get_cj_0_48 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3136) :
    cj_0_48[i - 3072]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3104
  · rw [show cj_0_48 = c_96 ++ c_97 from rfl, list_getElem?_append_left _ _ _ (by rw [c_96_len]; omega)]
    exact get_c_96 i h1 hlt
  · rw [show cj_0_48 = c_96 ++ c_97 from rfl, list_getElem?_append_right _ _ _ (by rw [c_96_len]; omega),
        show i - 3072 - c_96.length = i - 3104 by rw [c_96_len]; omega]
    exact get_c_97 i (by omega) h2
private abbrev cj_0_49 : List Nat := RiscvArtifact.code_join_0_49
private theorem cj_0_49_len : cj_0_49.length = 64 := by
  show (c_98 ++ c_99).length = 64; rw [List.length_append, c_98_len, c_99_len]
private theorem get_cj_0_49 (i : Nat) (h1 : 3136 ≤ i) (h2 : i < 3200) :
    cj_0_49[i - 3136]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3168
  · rw [show cj_0_49 = c_98 ++ c_99 from rfl, list_getElem?_append_left _ _ _ (by rw [c_98_len]; omega)]
    exact get_c_98 i h1 hlt
  · rw [show cj_0_49 = c_98 ++ c_99 from rfl, list_getElem?_append_right _ _ _ (by rw [c_98_len]; omega),
        show i - 3136 - c_98.length = i - 3168 by rw [c_98_len]; omega]
    exact get_c_99 i (by omega) h2
private abbrev cj_0_50 : List Nat := RiscvArtifact.code_join_0_50
private theorem cj_0_50_len : cj_0_50.length = 64 := by
  show (c_100 ++ c_101).length = 64; rw [List.length_append, c_100_len, c_101_len]
private theorem get_cj_0_50 (i : Nat) (h1 : 3200 ≤ i) (h2 : i < 3264) :
    cj_0_50[i - 3200]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3232
  · rw [show cj_0_50 = c_100 ++ c_101 from rfl, list_getElem?_append_left _ _ _ (by rw [c_100_len]; omega)]
    exact get_c_100 i h1 hlt
  · rw [show cj_0_50 = c_100 ++ c_101 from rfl, list_getElem?_append_right _ _ _ (by rw [c_100_len]; omega),
        show i - 3200 - c_100.length = i - 3232 by rw [c_100_len]; omega]
    exact get_c_101 i (by omega) h2
private abbrev cj_0_51 : List Nat := RiscvArtifact.code_join_0_51
private theorem cj_0_51_len : cj_0_51.length = 64 := by
  show (c_102 ++ c_103).length = 64; rw [List.length_append, c_102_len, c_103_len]
private theorem get_cj_0_51 (i : Nat) (h1 : 3264 ≤ i) (h2 : i < 3328) :
    cj_0_51[i - 3264]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3296
  · rw [show cj_0_51 = c_102 ++ c_103 from rfl, list_getElem?_append_left _ _ _ (by rw [c_102_len]; omega)]
    exact get_c_102 i h1 hlt
  · rw [show cj_0_51 = c_102 ++ c_103 from rfl, list_getElem?_append_right _ _ _ (by rw [c_102_len]; omega),
        show i - 3264 - c_102.length = i - 3296 by rw [c_102_len]; omega]
    exact get_c_103 i (by omega) h2
private abbrev cj_0_52 : List Nat := RiscvArtifact.code_join_0_52
private theorem cj_0_52_len : cj_0_52.length = 64 := by
  show (c_104 ++ c_105).length = 64; rw [List.length_append, c_104_len, c_105_len]
private theorem get_cj_0_52 (i : Nat) (h1 : 3328 ≤ i) (h2 : i < 3392) :
    cj_0_52[i - 3328]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3360
  · rw [show cj_0_52 = c_104 ++ c_105 from rfl, list_getElem?_append_left _ _ _ (by rw [c_104_len]; omega)]
    exact get_c_104 i h1 hlt
  · rw [show cj_0_52 = c_104 ++ c_105 from rfl, list_getElem?_append_right _ _ _ (by rw [c_104_len]; omega),
        show i - 3328 - c_104.length = i - 3360 by rw [c_104_len]; omega]
    exact get_c_105 i (by omega) h2
private abbrev cj_0_53 : List Nat := RiscvArtifact.code_join_0_53
private theorem cj_0_53_len : cj_0_53.length = 64 := by
  show (c_106 ++ c_107).length = 64; rw [List.length_append, c_106_len, c_107_len]
private theorem get_cj_0_53 (i : Nat) (h1 : 3392 ≤ i) (h2 : i < 3456) :
    cj_0_53[i - 3392]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3424
  · rw [show cj_0_53 = c_106 ++ c_107 from rfl, list_getElem?_append_left _ _ _ (by rw [c_106_len]; omega)]
    exact get_c_106 i h1 hlt
  · rw [show cj_0_53 = c_106 ++ c_107 from rfl, list_getElem?_append_right _ _ _ (by rw [c_106_len]; omega),
        show i - 3392 - c_106.length = i - 3424 by rw [c_106_len]; omega]
    exact get_c_107 i (by omega) h2
private abbrev cj_0_54 : List Nat := RiscvArtifact.code_join_0_54
private theorem cj_0_54_len : cj_0_54.length = 64 := by
  show (c_108 ++ c_109).length = 64; rw [List.length_append, c_108_len, c_109_len]
private theorem get_cj_0_54 (i : Nat) (h1 : 3456 ≤ i) (h2 : i < 3520) :
    cj_0_54[i - 3456]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3488
  · rw [show cj_0_54 = c_108 ++ c_109 from rfl, list_getElem?_append_left _ _ _ (by rw [c_108_len]; omega)]
    exact get_c_108 i h1 hlt
  · rw [show cj_0_54 = c_108 ++ c_109 from rfl, list_getElem?_append_right _ _ _ (by rw [c_108_len]; omega),
        show i - 3456 - c_108.length = i - 3488 by rw [c_108_len]; omega]
    exact get_c_109 i (by omega) h2
private abbrev cj_0_55 : List Nat := RiscvArtifact.code_join_0_55
private theorem cj_0_55_len : cj_0_55.length = 64 := by
  show (c_110 ++ c_111).length = 64; rw [List.length_append, c_110_len, c_111_len]
private theorem get_cj_0_55 (i : Nat) (h1 : 3520 ≤ i) (h2 : i < 3584) :
    cj_0_55[i - 3520]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3552
  · rw [show cj_0_55 = c_110 ++ c_111 from rfl, list_getElem?_append_left _ _ _ (by rw [c_110_len]; omega)]
    exact get_c_110 i h1 hlt
  · rw [show cj_0_55 = c_110 ++ c_111 from rfl, list_getElem?_append_right _ _ _ (by rw [c_110_len]; omega),
        show i - 3520 - c_110.length = i - 3552 by rw [c_110_len]; omega]
    exact get_c_111 i (by omega) h2
private abbrev cj_0_56 : List Nat := RiscvArtifact.code_join_0_56
private theorem cj_0_56_len : cj_0_56.length = 64 := by
  show (c_112 ++ c_113).length = 64; rw [List.length_append, c_112_len, c_113_len]
private theorem get_cj_0_56 (i : Nat) (h1 : 3584 ≤ i) (h2 : i < 3648) :
    cj_0_56[i - 3584]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3616
  · rw [show cj_0_56 = c_112 ++ c_113 from rfl, list_getElem?_append_left _ _ _ (by rw [c_112_len]; omega)]
    exact get_c_112 i h1 hlt
  · rw [show cj_0_56 = c_112 ++ c_113 from rfl, list_getElem?_append_right _ _ _ (by rw [c_112_len]; omega),
        show i - 3584 - c_112.length = i - 3616 by rw [c_112_len]; omega]
    exact get_c_113 i (by omega) h2
private abbrev cj_0_57 : List Nat := RiscvArtifact.code_join_0_57
private theorem cj_0_57_len : cj_0_57.length = 64 := by
  show (c_114 ++ c_115).length = 64; rw [List.length_append, c_114_len, c_115_len]
private theorem get_cj_0_57 (i : Nat) (h1 : 3648 ≤ i) (h2 : i < 3712) :
    cj_0_57[i - 3648]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3680
  · rw [show cj_0_57 = c_114 ++ c_115 from rfl, list_getElem?_append_left _ _ _ (by rw [c_114_len]; omega)]
    exact get_c_114 i h1 hlt
  · rw [show cj_0_57 = c_114 ++ c_115 from rfl, list_getElem?_append_right _ _ _ (by rw [c_114_len]; omega),
        show i - 3648 - c_114.length = i - 3680 by rw [c_114_len]; omega]
    exact get_c_115 i (by omega) h2
private abbrev cj_0_58 : List Nat := RiscvArtifact.code_join_0_58
private theorem cj_0_58_len : cj_0_58.length = 64 := by
  show (c_116 ++ c_117).length = 64; rw [List.length_append, c_116_len, c_117_len]
private theorem get_cj_0_58 (i : Nat) (h1 : 3712 ≤ i) (h2 : i < 3776) :
    cj_0_58[i - 3712]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3744
  · rw [show cj_0_58 = c_116 ++ c_117 from rfl, list_getElem?_append_left _ _ _ (by rw [c_116_len]; omega)]
    exact get_c_116 i h1 hlt
  · rw [show cj_0_58 = c_116 ++ c_117 from rfl, list_getElem?_append_right _ _ _ (by rw [c_116_len]; omega),
        show i - 3712 - c_116.length = i - 3744 by rw [c_116_len]; omega]
    exact get_c_117 i (by omega) h2
private abbrev cj_0_59 : List Nat := RiscvArtifact.code_join_0_59
private theorem cj_0_59_len : cj_0_59.length = 52 := by
  show (c_118 ++ c_119).length = 52; rw [List.length_append, c_118_len, c_119_len]
private theorem get_cj_0_59 (i : Nat) (h1 : 3776 ≤ i) (h2 : i < 3828) :
    cj_0_59[i - 3776]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3808
  · rw [show cj_0_59 = c_118 ++ c_119 from rfl, list_getElem?_append_left _ _ _ (by rw [c_118_len]; omega)]
    exact get_c_118 i h1 hlt
  · rw [show cj_0_59 = c_118 ++ c_119 from rfl, list_getElem?_append_right _ _ _ (by rw [c_118_len]; omega),
        show i - 3776 - c_118.length = i - 3808 by rw [c_118_len]; omega]
    exact get_c_119 i (by omega) h2
private abbrev cj_1_0 : List Nat := RiscvArtifact.code_join_1_0
private theorem cj_1_0_len : cj_1_0.length = 128 := by
  show (cj_0_0 ++ cj_0_1).length = 128; rw [List.length_append, cj_0_0_len, cj_0_1_len]
private theorem get_cj_1_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 128) :
    cj_1_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 64
  · rw [show cj_1_0 = cj_0_0 ++ cj_0_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_0_len]; omega)]
    exact get_cj_0_0 i h1 hlt
  · rw [show cj_1_0 = cj_0_0 ++ cj_0_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_0_len]; omega),
        show i - 0 - cj_0_0.length = i - 64 by rw [cj_0_0_len]; omega]
    exact get_cj_0_1 i (by omega) h2
private abbrev cj_1_1 : List Nat := RiscvArtifact.code_join_1_1
private theorem cj_1_1_len : cj_1_1.length = 128 := by
  show (cj_0_2 ++ cj_0_3).length = 128; rw [List.length_append, cj_0_2_len, cj_0_3_len]
private theorem get_cj_1_1 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 256) :
    cj_1_1[i - 128]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 192
  · rw [show cj_1_1 = cj_0_2 ++ cj_0_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_2_len]; omega)]
    exact get_cj_0_2 i h1 hlt
  · rw [show cj_1_1 = cj_0_2 ++ cj_0_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_2_len]; omega),
        show i - 128 - cj_0_2.length = i - 192 by rw [cj_0_2_len]; omega]
    exact get_cj_0_3 i (by omega) h2
private abbrev cj_1_2 : List Nat := RiscvArtifact.code_join_1_2
private theorem cj_1_2_len : cj_1_2.length = 128 := by
  show (cj_0_4 ++ cj_0_5).length = 128; rw [List.length_append, cj_0_4_len, cj_0_5_len]
private theorem get_cj_1_2 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 384) :
    cj_1_2[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 320
  · rw [show cj_1_2 = cj_0_4 ++ cj_0_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_4_len]; omega)]
    exact get_cj_0_4 i h1 hlt
  · rw [show cj_1_2 = cj_0_4 ++ cj_0_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_4_len]; omega),
        show i - 256 - cj_0_4.length = i - 320 by rw [cj_0_4_len]; omega]
    exact get_cj_0_5 i (by omega) h2
private abbrev cj_1_3 : List Nat := RiscvArtifact.code_join_1_3
private theorem cj_1_3_len : cj_1_3.length = 128 := by
  show (cj_0_6 ++ cj_0_7).length = 128; rw [List.length_append, cj_0_6_len, cj_0_7_len]
private theorem get_cj_1_3 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 512) :
    cj_1_3[i - 384]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 448
  · rw [show cj_1_3 = cj_0_6 ++ cj_0_7 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_6_len]; omega)]
    exact get_cj_0_6 i h1 hlt
  · rw [show cj_1_3 = cj_0_6 ++ cj_0_7 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_6_len]; omega),
        show i - 384 - cj_0_6.length = i - 448 by rw [cj_0_6_len]; omega]
    exact get_cj_0_7 i (by omega) h2
private abbrev cj_1_4 : List Nat := RiscvArtifact.code_join_1_4
private theorem cj_1_4_len : cj_1_4.length = 128 := by
  show (cj_0_8 ++ cj_0_9).length = 128; rw [List.length_append, cj_0_8_len, cj_0_9_len]
private theorem get_cj_1_4 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 640) :
    cj_1_4[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 576
  · rw [show cj_1_4 = cj_0_8 ++ cj_0_9 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_8_len]; omega)]
    exact get_cj_0_8 i h1 hlt
  · rw [show cj_1_4 = cj_0_8 ++ cj_0_9 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_8_len]; omega),
        show i - 512 - cj_0_8.length = i - 576 by rw [cj_0_8_len]; omega]
    exact get_cj_0_9 i (by omega) h2
private abbrev cj_1_5 : List Nat := RiscvArtifact.code_join_1_5
private theorem cj_1_5_len : cj_1_5.length = 128 := by
  show (cj_0_10 ++ cj_0_11).length = 128; rw [List.length_append, cj_0_10_len, cj_0_11_len]
private theorem get_cj_1_5 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 768) :
    cj_1_5[i - 640]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 704
  · rw [show cj_1_5 = cj_0_10 ++ cj_0_11 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_10_len]; omega)]
    exact get_cj_0_10 i h1 hlt
  · rw [show cj_1_5 = cj_0_10 ++ cj_0_11 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_10_len]; omega),
        show i - 640 - cj_0_10.length = i - 704 by rw [cj_0_10_len]; omega]
    exact get_cj_0_11 i (by omega) h2
private abbrev cj_1_6 : List Nat := RiscvArtifact.code_join_1_6
private theorem cj_1_6_len : cj_1_6.length = 128 := by
  show (cj_0_12 ++ cj_0_13).length = 128; rw [List.length_append, cj_0_12_len, cj_0_13_len]
private theorem get_cj_1_6 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 896) :
    cj_1_6[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 832
  · rw [show cj_1_6 = cj_0_12 ++ cj_0_13 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_12_len]; omega)]
    exact get_cj_0_12 i h1 hlt
  · rw [show cj_1_6 = cj_0_12 ++ cj_0_13 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_12_len]; omega),
        show i - 768 - cj_0_12.length = i - 832 by rw [cj_0_12_len]; omega]
    exact get_cj_0_13 i (by omega) h2
private abbrev cj_1_7 : List Nat := RiscvArtifact.code_join_1_7
private theorem cj_1_7_len : cj_1_7.length = 128 := by
  show (cj_0_14 ++ cj_0_15).length = 128; rw [List.length_append, cj_0_14_len, cj_0_15_len]
private theorem get_cj_1_7 (i : Nat) (h1 : 896 ≤ i) (h2 : i < 1024) :
    cj_1_7[i - 896]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 960
  · rw [show cj_1_7 = cj_0_14 ++ cj_0_15 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_14_len]; omega)]
    exact get_cj_0_14 i h1 hlt
  · rw [show cj_1_7 = cj_0_14 ++ cj_0_15 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_14_len]; omega),
        show i - 896 - cj_0_14.length = i - 960 by rw [cj_0_14_len]; omega]
    exact get_cj_0_15 i (by omega) h2
private abbrev cj_1_8 : List Nat := RiscvArtifact.code_join_1_8
private theorem cj_1_8_len : cj_1_8.length = 128 := by
  show (cj_0_16 ++ cj_0_17).length = 128; rw [List.length_append, cj_0_16_len, cj_0_17_len]
private theorem get_cj_1_8 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1152) :
    cj_1_8[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1088
  · rw [show cj_1_8 = cj_0_16 ++ cj_0_17 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_16_len]; omega)]
    exact get_cj_0_16 i h1 hlt
  · rw [show cj_1_8 = cj_0_16 ++ cj_0_17 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_16_len]; omega),
        show i - 1024 - cj_0_16.length = i - 1088 by rw [cj_0_16_len]; omega]
    exact get_cj_0_17 i (by omega) h2
private abbrev cj_1_9 : List Nat := RiscvArtifact.code_join_1_9
private theorem cj_1_9_len : cj_1_9.length = 128 := by
  show (cj_0_18 ++ cj_0_19).length = 128; rw [List.length_append, cj_0_18_len, cj_0_19_len]
private theorem get_cj_1_9 (i : Nat) (h1 : 1152 ≤ i) (h2 : i < 1280) :
    cj_1_9[i - 1152]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1216
  · rw [show cj_1_9 = cj_0_18 ++ cj_0_19 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_18_len]; omega)]
    exact get_cj_0_18 i h1 hlt
  · rw [show cj_1_9 = cj_0_18 ++ cj_0_19 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_18_len]; omega),
        show i - 1152 - cj_0_18.length = i - 1216 by rw [cj_0_18_len]; omega]
    exact get_cj_0_19 i (by omega) h2
private abbrev cj_1_10 : List Nat := RiscvArtifact.code_join_1_10
private theorem cj_1_10_len : cj_1_10.length = 128 := by
  show (cj_0_20 ++ cj_0_21).length = 128; rw [List.length_append, cj_0_20_len, cj_0_21_len]
private theorem get_cj_1_10 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1408) :
    cj_1_10[i - 1280]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1344
  · rw [show cj_1_10 = cj_0_20 ++ cj_0_21 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_20_len]; omega)]
    exact get_cj_0_20 i h1 hlt
  · rw [show cj_1_10 = cj_0_20 ++ cj_0_21 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_20_len]; omega),
        show i - 1280 - cj_0_20.length = i - 1344 by rw [cj_0_20_len]; omega]
    exact get_cj_0_21 i (by omega) h2
private abbrev cj_1_11 : List Nat := RiscvArtifact.code_join_1_11
private theorem cj_1_11_len : cj_1_11.length = 128 := by
  show (cj_0_22 ++ cj_0_23).length = 128; rw [List.length_append, cj_0_22_len, cj_0_23_len]
private theorem get_cj_1_11 (i : Nat) (h1 : 1408 ≤ i) (h2 : i < 1536) :
    cj_1_11[i - 1408]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1472
  · rw [show cj_1_11 = cj_0_22 ++ cj_0_23 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_22_len]; omega)]
    exact get_cj_0_22 i h1 hlt
  · rw [show cj_1_11 = cj_0_22 ++ cj_0_23 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_22_len]; omega),
        show i - 1408 - cj_0_22.length = i - 1472 by rw [cj_0_22_len]; omega]
    exact get_cj_0_23 i (by omega) h2
private abbrev cj_1_12 : List Nat := RiscvArtifact.code_join_1_12
private theorem cj_1_12_len : cj_1_12.length = 128 := by
  show (cj_0_24 ++ cj_0_25).length = 128; rw [List.length_append, cj_0_24_len, cj_0_25_len]
private theorem get_cj_1_12 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1664) :
    cj_1_12[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1600
  · rw [show cj_1_12 = cj_0_24 ++ cj_0_25 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_24_len]; omega)]
    exact get_cj_0_24 i h1 hlt
  · rw [show cj_1_12 = cj_0_24 ++ cj_0_25 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_24_len]; omega),
        show i - 1536 - cj_0_24.length = i - 1600 by rw [cj_0_24_len]; omega]
    exact get_cj_0_25 i (by omega) h2
private abbrev cj_1_13 : List Nat := RiscvArtifact.code_join_1_13
private theorem cj_1_13_len : cj_1_13.length = 128 := by
  show (cj_0_26 ++ cj_0_27).length = 128; rw [List.length_append, cj_0_26_len, cj_0_27_len]
private theorem get_cj_1_13 (i : Nat) (h1 : 1664 ≤ i) (h2 : i < 1792) :
    cj_1_13[i - 1664]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1728
  · rw [show cj_1_13 = cj_0_26 ++ cj_0_27 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_26_len]; omega)]
    exact get_cj_0_26 i h1 hlt
  · rw [show cj_1_13 = cj_0_26 ++ cj_0_27 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_26_len]; omega),
        show i - 1664 - cj_0_26.length = i - 1728 by rw [cj_0_26_len]; omega]
    exact get_cj_0_27 i (by omega) h2
private abbrev cj_1_14 : List Nat := RiscvArtifact.code_join_1_14
private theorem cj_1_14_len : cj_1_14.length = 128 := by
  show (cj_0_28 ++ cj_0_29).length = 128; rw [List.length_append, cj_0_28_len, cj_0_29_len]
private theorem get_cj_1_14 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 1920) :
    cj_1_14[i - 1792]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1856
  · rw [show cj_1_14 = cj_0_28 ++ cj_0_29 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_28_len]; omega)]
    exact get_cj_0_28 i h1 hlt
  · rw [show cj_1_14 = cj_0_28 ++ cj_0_29 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_28_len]; omega),
        show i - 1792 - cj_0_28.length = i - 1856 by rw [cj_0_28_len]; omega]
    exact get_cj_0_29 i (by omega) h2
private abbrev cj_1_15 : List Nat := RiscvArtifact.code_join_1_15
private theorem cj_1_15_len : cj_1_15.length = 128 := by
  show (cj_0_30 ++ cj_0_31).length = 128; rw [List.length_append, cj_0_30_len, cj_0_31_len]
private theorem get_cj_1_15 (i : Nat) (h1 : 1920 ≤ i) (h2 : i < 2048) :
    cj_1_15[i - 1920]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1984
  · rw [show cj_1_15 = cj_0_30 ++ cj_0_31 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_30_len]; omega)]
    exact get_cj_0_30 i h1 hlt
  · rw [show cj_1_15 = cj_0_30 ++ cj_0_31 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_30_len]; omega),
        show i - 1920 - cj_0_30.length = i - 1984 by rw [cj_0_30_len]; omega]
    exact get_cj_0_31 i (by omega) h2
private abbrev cj_1_16 : List Nat := RiscvArtifact.code_join_1_16
private theorem cj_1_16_len : cj_1_16.length = 128 := by
  show (cj_0_32 ++ cj_0_33).length = 128; rw [List.length_append, cj_0_32_len, cj_0_33_len]
private theorem get_cj_1_16 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2176) :
    cj_1_16[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2112
  · rw [show cj_1_16 = cj_0_32 ++ cj_0_33 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_32_len]; omega)]
    exact get_cj_0_32 i h1 hlt
  · rw [show cj_1_16 = cj_0_32 ++ cj_0_33 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_32_len]; omega),
        show i - 2048 - cj_0_32.length = i - 2112 by rw [cj_0_32_len]; omega]
    exact get_cj_0_33 i (by omega) h2
private abbrev cj_1_17 : List Nat := RiscvArtifact.code_join_1_17
private theorem cj_1_17_len : cj_1_17.length = 128 := by
  show (cj_0_34 ++ cj_0_35).length = 128; rw [List.length_append, cj_0_34_len, cj_0_35_len]
private theorem get_cj_1_17 (i : Nat) (h1 : 2176 ≤ i) (h2 : i < 2304) :
    cj_1_17[i - 2176]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2240
  · rw [show cj_1_17 = cj_0_34 ++ cj_0_35 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_34_len]; omega)]
    exact get_cj_0_34 i h1 hlt
  · rw [show cj_1_17 = cj_0_34 ++ cj_0_35 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_34_len]; omega),
        show i - 2176 - cj_0_34.length = i - 2240 by rw [cj_0_34_len]; omega]
    exact get_cj_0_35 i (by omega) h2
private abbrev cj_1_18 : List Nat := RiscvArtifact.code_join_1_18
private theorem cj_1_18_len : cj_1_18.length = 128 := by
  show (cj_0_36 ++ cj_0_37).length = 128; rw [List.length_append, cj_0_36_len, cj_0_37_len]
private theorem get_cj_1_18 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2432) :
    cj_1_18[i - 2304]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2368
  · rw [show cj_1_18 = cj_0_36 ++ cj_0_37 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_36_len]; omega)]
    exact get_cj_0_36 i h1 hlt
  · rw [show cj_1_18 = cj_0_36 ++ cj_0_37 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_36_len]; omega),
        show i - 2304 - cj_0_36.length = i - 2368 by rw [cj_0_36_len]; omega]
    exact get_cj_0_37 i (by omega) h2
private abbrev cj_1_19 : List Nat := RiscvArtifact.code_join_1_19
private theorem cj_1_19_len : cj_1_19.length = 128 := by
  show (cj_0_38 ++ cj_0_39).length = 128; rw [List.length_append, cj_0_38_len, cj_0_39_len]
private theorem get_cj_1_19 (i : Nat) (h1 : 2432 ≤ i) (h2 : i < 2560) :
    cj_1_19[i - 2432]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2496
  · rw [show cj_1_19 = cj_0_38 ++ cj_0_39 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_38_len]; omega)]
    exact get_cj_0_38 i h1 hlt
  · rw [show cj_1_19 = cj_0_38 ++ cj_0_39 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_38_len]; omega),
        show i - 2432 - cj_0_38.length = i - 2496 by rw [cj_0_38_len]; omega]
    exact get_cj_0_39 i (by omega) h2
private abbrev cj_1_20 : List Nat := RiscvArtifact.code_join_1_20
private theorem cj_1_20_len : cj_1_20.length = 128 := by
  show (cj_0_40 ++ cj_0_41).length = 128; rw [List.length_append, cj_0_40_len, cj_0_41_len]
private theorem get_cj_1_20 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2688) :
    cj_1_20[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2624
  · rw [show cj_1_20 = cj_0_40 ++ cj_0_41 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_40_len]; omega)]
    exact get_cj_0_40 i h1 hlt
  · rw [show cj_1_20 = cj_0_40 ++ cj_0_41 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_40_len]; omega),
        show i - 2560 - cj_0_40.length = i - 2624 by rw [cj_0_40_len]; omega]
    exact get_cj_0_41 i (by omega) h2
private abbrev cj_1_21 : List Nat := RiscvArtifact.code_join_1_21
private theorem cj_1_21_len : cj_1_21.length = 128 := by
  show (cj_0_42 ++ cj_0_43).length = 128; rw [List.length_append, cj_0_42_len, cj_0_43_len]
private theorem get_cj_1_21 (i : Nat) (h1 : 2688 ≤ i) (h2 : i < 2816) :
    cj_1_21[i - 2688]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2752
  · rw [show cj_1_21 = cj_0_42 ++ cj_0_43 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_42_len]; omega)]
    exact get_cj_0_42 i h1 hlt
  · rw [show cj_1_21 = cj_0_42 ++ cj_0_43 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_42_len]; omega),
        show i - 2688 - cj_0_42.length = i - 2752 by rw [cj_0_42_len]; omega]
    exact get_cj_0_43 i (by omega) h2
private abbrev cj_1_22 : List Nat := RiscvArtifact.code_join_1_22
private theorem cj_1_22_len : cj_1_22.length = 128 := by
  show (cj_0_44 ++ cj_0_45).length = 128; rw [List.length_append, cj_0_44_len, cj_0_45_len]
private theorem get_cj_1_22 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 2944) :
    cj_1_22[i - 2816]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2880
  · rw [show cj_1_22 = cj_0_44 ++ cj_0_45 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_44_len]; omega)]
    exact get_cj_0_44 i h1 hlt
  · rw [show cj_1_22 = cj_0_44 ++ cj_0_45 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_44_len]; omega),
        show i - 2816 - cj_0_44.length = i - 2880 by rw [cj_0_44_len]; omega]
    exact get_cj_0_45 i (by omega) h2
private abbrev cj_1_23 : List Nat := RiscvArtifact.code_join_1_23
private theorem cj_1_23_len : cj_1_23.length = 128 := by
  show (cj_0_46 ++ cj_0_47).length = 128; rw [List.length_append, cj_0_46_len, cj_0_47_len]
private theorem get_cj_1_23 (i : Nat) (h1 : 2944 ≤ i) (h2 : i < 3072) :
    cj_1_23[i - 2944]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3008
  · rw [show cj_1_23 = cj_0_46 ++ cj_0_47 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_46_len]; omega)]
    exact get_cj_0_46 i h1 hlt
  · rw [show cj_1_23 = cj_0_46 ++ cj_0_47 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_46_len]; omega),
        show i - 2944 - cj_0_46.length = i - 3008 by rw [cj_0_46_len]; omega]
    exact get_cj_0_47 i (by omega) h2
private abbrev cj_1_24 : List Nat := RiscvArtifact.code_join_1_24
private theorem cj_1_24_len : cj_1_24.length = 128 := by
  show (cj_0_48 ++ cj_0_49).length = 128; rw [List.length_append, cj_0_48_len, cj_0_49_len]
private theorem get_cj_1_24 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3200) :
    cj_1_24[i - 3072]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3136
  · rw [show cj_1_24 = cj_0_48 ++ cj_0_49 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_48_len]; omega)]
    exact get_cj_0_48 i h1 hlt
  · rw [show cj_1_24 = cj_0_48 ++ cj_0_49 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_48_len]; omega),
        show i - 3072 - cj_0_48.length = i - 3136 by rw [cj_0_48_len]; omega]
    exact get_cj_0_49 i (by omega) h2
private abbrev cj_1_25 : List Nat := RiscvArtifact.code_join_1_25
private theorem cj_1_25_len : cj_1_25.length = 128 := by
  show (cj_0_50 ++ cj_0_51).length = 128; rw [List.length_append, cj_0_50_len, cj_0_51_len]
private theorem get_cj_1_25 (i : Nat) (h1 : 3200 ≤ i) (h2 : i < 3328) :
    cj_1_25[i - 3200]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3264
  · rw [show cj_1_25 = cj_0_50 ++ cj_0_51 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_50_len]; omega)]
    exact get_cj_0_50 i h1 hlt
  · rw [show cj_1_25 = cj_0_50 ++ cj_0_51 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_50_len]; omega),
        show i - 3200 - cj_0_50.length = i - 3264 by rw [cj_0_50_len]; omega]
    exact get_cj_0_51 i (by omega) h2
private abbrev cj_1_26 : List Nat := RiscvArtifact.code_join_1_26
private theorem cj_1_26_len : cj_1_26.length = 128 := by
  show (cj_0_52 ++ cj_0_53).length = 128; rw [List.length_append, cj_0_52_len, cj_0_53_len]
private theorem get_cj_1_26 (i : Nat) (h1 : 3328 ≤ i) (h2 : i < 3456) :
    cj_1_26[i - 3328]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3392
  · rw [show cj_1_26 = cj_0_52 ++ cj_0_53 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_52_len]; omega)]
    exact get_cj_0_52 i h1 hlt
  · rw [show cj_1_26 = cj_0_52 ++ cj_0_53 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_52_len]; omega),
        show i - 3328 - cj_0_52.length = i - 3392 by rw [cj_0_52_len]; omega]
    exact get_cj_0_53 i (by omega) h2
private abbrev cj_1_27 : List Nat := RiscvArtifact.code_join_1_27
private theorem cj_1_27_len : cj_1_27.length = 128 := by
  show (cj_0_54 ++ cj_0_55).length = 128; rw [List.length_append, cj_0_54_len, cj_0_55_len]
private theorem get_cj_1_27 (i : Nat) (h1 : 3456 ≤ i) (h2 : i < 3584) :
    cj_1_27[i - 3456]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3520
  · rw [show cj_1_27 = cj_0_54 ++ cj_0_55 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_54_len]; omega)]
    exact get_cj_0_54 i h1 hlt
  · rw [show cj_1_27 = cj_0_54 ++ cj_0_55 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_54_len]; omega),
        show i - 3456 - cj_0_54.length = i - 3520 by rw [cj_0_54_len]; omega]
    exact get_cj_0_55 i (by omega) h2
private abbrev cj_1_28 : List Nat := RiscvArtifact.code_join_1_28
private theorem cj_1_28_len : cj_1_28.length = 128 := by
  show (cj_0_56 ++ cj_0_57).length = 128; rw [List.length_append, cj_0_56_len, cj_0_57_len]
private theorem get_cj_1_28 (i : Nat) (h1 : 3584 ≤ i) (h2 : i < 3712) :
    cj_1_28[i - 3584]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3648
  · rw [show cj_1_28 = cj_0_56 ++ cj_0_57 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_56_len]; omega)]
    exact get_cj_0_56 i h1 hlt
  · rw [show cj_1_28 = cj_0_56 ++ cj_0_57 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_56_len]; omega),
        show i - 3584 - cj_0_56.length = i - 3648 by rw [cj_0_56_len]; omega]
    exact get_cj_0_57 i (by omega) h2
private abbrev cj_1_29 : List Nat := RiscvArtifact.code_join_1_29
private theorem cj_1_29_len : cj_1_29.length = 116 := by
  show (cj_0_58 ++ cj_0_59).length = 116; rw [List.length_append, cj_0_58_len, cj_0_59_len]
private theorem get_cj_1_29 (i : Nat) (h1 : 3712 ≤ i) (h2 : i < 3828) :
    cj_1_29[i - 3712]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3776
  · rw [show cj_1_29 = cj_0_58 ++ cj_0_59 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_58_len]; omega)]
    exact get_cj_0_58 i h1 hlt
  · rw [show cj_1_29 = cj_0_58 ++ cj_0_59 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_58_len]; omega),
        show i - 3712 - cj_0_58.length = i - 3776 by rw [cj_0_58_len]; omega]
    exact get_cj_0_59 i (by omega) h2
private abbrev cj_2_0 : List Nat := RiscvArtifact.code_join_2_0
private theorem cj_2_0_len : cj_2_0.length = 256 := by
  show (cj_1_0 ++ cj_1_1).length = 256; rw [List.length_append, cj_1_0_len, cj_1_1_len]
private theorem get_cj_2_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 256) :
    cj_2_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 128
  · rw [show cj_2_0 = cj_1_0 ++ cj_1_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_0_len]; omega)]
    exact get_cj_1_0 i h1 hlt
  · rw [show cj_2_0 = cj_1_0 ++ cj_1_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_0_len]; omega),
        show i - 0 - cj_1_0.length = i - 128 by rw [cj_1_0_len]; omega]
    exact get_cj_1_1 i (by omega) h2
private abbrev cj_2_1 : List Nat := RiscvArtifact.code_join_2_1
private theorem cj_2_1_len : cj_2_1.length = 256 := by
  show (cj_1_2 ++ cj_1_3).length = 256; rw [List.length_append, cj_1_2_len, cj_1_3_len]
private theorem get_cj_2_1 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 512) :
    cj_2_1[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 384
  · rw [show cj_2_1 = cj_1_2 ++ cj_1_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_2_len]; omega)]
    exact get_cj_1_2 i h1 hlt
  · rw [show cj_2_1 = cj_1_2 ++ cj_1_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_2_len]; omega),
        show i - 256 - cj_1_2.length = i - 384 by rw [cj_1_2_len]; omega]
    exact get_cj_1_3 i (by omega) h2
private abbrev cj_2_2 : List Nat := RiscvArtifact.code_join_2_2
private theorem cj_2_2_len : cj_2_2.length = 256 := by
  show (cj_1_4 ++ cj_1_5).length = 256; rw [List.length_append, cj_1_4_len, cj_1_5_len]
private theorem get_cj_2_2 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 768) :
    cj_2_2[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 640
  · rw [show cj_2_2 = cj_1_4 ++ cj_1_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_4_len]; omega)]
    exact get_cj_1_4 i h1 hlt
  · rw [show cj_2_2 = cj_1_4 ++ cj_1_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_4_len]; omega),
        show i - 512 - cj_1_4.length = i - 640 by rw [cj_1_4_len]; omega]
    exact get_cj_1_5 i (by omega) h2
private abbrev cj_2_3 : List Nat := RiscvArtifact.code_join_2_3
private theorem cj_2_3_len : cj_2_3.length = 256 := by
  show (cj_1_6 ++ cj_1_7).length = 256; rw [List.length_append, cj_1_6_len, cj_1_7_len]
private theorem get_cj_2_3 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 1024) :
    cj_2_3[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 896
  · rw [show cj_2_3 = cj_1_6 ++ cj_1_7 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_6_len]; omega)]
    exact get_cj_1_6 i h1 hlt
  · rw [show cj_2_3 = cj_1_6 ++ cj_1_7 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_6_len]; omega),
        show i - 768 - cj_1_6.length = i - 896 by rw [cj_1_6_len]; omega]
    exact get_cj_1_7 i (by omega) h2
private abbrev cj_2_4 : List Nat := RiscvArtifact.code_join_2_4
private theorem cj_2_4_len : cj_2_4.length = 256 := by
  show (cj_1_8 ++ cj_1_9).length = 256; rw [List.length_append, cj_1_8_len, cj_1_9_len]
private theorem get_cj_2_4 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1280) :
    cj_2_4[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1152
  · rw [show cj_2_4 = cj_1_8 ++ cj_1_9 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_8_len]; omega)]
    exact get_cj_1_8 i h1 hlt
  · rw [show cj_2_4 = cj_1_8 ++ cj_1_9 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_8_len]; omega),
        show i - 1024 - cj_1_8.length = i - 1152 by rw [cj_1_8_len]; omega]
    exact get_cj_1_9 i (by omega) h2
private abbrev cj_2_5 : List Nat := RiscvArtifact.code_join_2_5
private theorem cj_2_5_len : cj_2_5.length = 256 := by
  show (cj_1_10 ++ cj_1_11).length = 256; rw [List.length_append, cj_1_10_len, cj_1_11_len]
private theorem get_cj_2_5 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1536) :
    cj_2_5[i - 1280]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1408
  · rw [show cj_2_5 = cj_1_10 ++ cj_1_11 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_10_len]; omega)]
    exact get_cj_1_10 i h1 hlt
  · rw [show cj_2_5 = cj_1_10 ++ cj_1_11 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_10_len]; omega),
        show i - 1280 - cj_1_10.length = i - 1408 by rw [cj_1_10_len]; omega]
    exact get_cj_1_11 i (by omega) h2
private abbrev cj_2_6 : List Nat := RiscvArtifact.code_join_2_6
private theorem cj_2_6_len : cj_2_6.length = 256 := by
  show (cj_1_12 ++ cj_1_13).length = 256; rw [List.length_append, cj_1_12_len, cj_1_13_len]
private theorem get_cj_2_6 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1792) :
    cj_2_6[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1664
  · rw [show cj_2_6 = cj_1_12 ++ cj_1_13 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_12_len]; omega)]
    exact get_cj_1_12 i h1 hlt
  · rw [show cj_2_6 = cj_1_12 ++ cj_1_13 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_12_len]; omega),
        show i - 1536 - cj_1_12.length = i - 1664 by rw [cj_1_12_len]; omega]
    exact get_cj_1_13 i (by omega) h2
private abbrev cj_2_7 : List Nat := RiscvArtifact.code_join_2_7
private theorem cj_2_7_len : cj_2_7.length = 256 := by
  show (cj_1_14 ++ cj_1_15).length = 256; rw [List.length_append, cj_1_14_len, cj_1_15_len]
private theorem get_cj_2_7 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 2048) :
    cj_2_7[i - 1792]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1920
  · rw [show cj_2_7 = cj_1_14 ++ cj_1_15 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_14_len]; omega)]
    exact get_cj_1_14 i h1 hlt
  · rw [show cj_2_7 = cj_1_14 ++ cj_1_15 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_14_len]; omega),
        show i - 1792 - cj_1_14.length = i - 1920 by rw [cj_1_14_len]; omega]
    exact get_cj_1_15 i (by omega) h2
private abbrev cj_2_8 : List Nat := RiscvArtifact.code_join_2_8
private theorem cj_2_8_len : cj_2_8.length = 256 := by
  show (cj_1_16 ++ cj_1_17).length = 256; rw [List.length_append, cj_1_16_len, cj_1_17_len]
private theorem get_cj_2_8 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2304) :
    cj_2_8[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2176
  · rw [show cj_2_8 = cj_1_16 ++ cj_1_17 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_16_len]; omega)]
    exact get_cj_1_16 i h1 hlt
  · rw [show cj_2_8 = cj_1_16 ++ cj_1_17 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_16_len]; omega),
        show i - 2048 - cj_1_16.length = i - 2176 by rw [cj_1_16_len]; omega]
    exact get_cj_1_17 i (by omega) h2
private abbrev cj_2_9 : List Nat := RiscvArtifact.code_join_2_9
private theorem cj_2_9_len : cj_2_9.length = 256 := by
  show (cj_1_18 ++ cj_1_19).length = 256; rw [List.length_append, cj_1_18_len, cj_1_19_len]
private theorem get_cj_2_9 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2560) :
    cj_2_9[i - 2304]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2432
  · rw [show cj_2_9 = cj_1_18 ++ cj_1_19 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_18_len]; omega)]
    exact get_cj_1_18 i h1 hlt
  · rw [show cj_2_9 = cj_1_18 ++ cj_1_19 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_18_len]; omega),
        show i - 2304 - cj_1_18.length = i - 2432 by rw [cj_1_18_len]; omega]
    exact get_cj_1_19 i (by omega) h2
private abbrev cj_2_10 : List Nat := RiscvArtifact.code_join_2_10
private theorem cj_2_10_len : cj_2_10.length = 256 := by
  show (cj_1_20 ++ cj_1_21).length = 256; rw [List.length_append, cj_1_20_len, cj_1_21_len]
private theorem get_cj_2_10 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2816) :
    cj_2_10[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2688
  · rw [show cj_2_10 = cj_1_20 ++ cj_1_21 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_20_len]; omega)]
    exact get_cj_1_20 i h1 hlt
  · rw [show cj_2_10 = cj_1_20 ++ cj_1_21 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_20_len]; omega),
        show i - 2560 - cj_1_20.length = i - 2688 by rw [cj_1_20_len]; omega]
    exact get_cj_1_21 i (by omega) h2
private abbrev cj_2_11 : List Nat := RiscvArtifact.code_join_2_11
private theorem cj_2_11_len : cj_2_11.length = 256 := by
  show (cj_1_22 ++ cj_1_23).length = 256; rw [List.length_append, cj_1_22_len, cj_1_23_len]
private theorem get_cj_2_11 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 3072) :
    cj_2_11[i - 2816]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2944
  · rw [show cj_2_11 = cj_1_22 ++ cj_1_23 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_22_len]; omega)]
    exact get_cj_1_22 i h1 hlt
  · rw [show cj_2_11 = cj_1_22 ++ cj_1_23 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_22_len]; omega),
        show i - 2816 - cj_1_22.length = i - 2944 by rw [cj_1_22_len]; omega]
    exact get_cj_1_23 i (by omega) h2
private abbrev cj_2_12 : List Nat := RiscvArtifact.code_join_2_12
private theorem cj_2_12_len : cj_2_12.length = 256 := by
  show (cj_1_24 ++ cj_1_25).length = 256; rw [List.length_append, cj_1_24_len, cj_1_25_len]
private theorem get_cj_2_12 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3328) :
    cj_2_12[i - 3072]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3200
  · rw [show cj_2_12 = cj_1_24 ++ cj_1_25 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_24_len]; omega)]
    exact get_cj_1_24 i h1 hlt
  · rw [show cj_2_12 = cj_1_24 ++ cj_1_25 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_24_len]; omega),
        show i - 3072 - cj_1_24.length = i - 3200 by rw [cj_1_24_len]; omega]
    exact get_cj_1_25 i (by omega) h2
private abbrev cj_2_13 : List Nat := RiscvArtifact.code_join_2_13
private theorem cj_2_13_len : cj_2_13.length = 256 := by
  show (cj_1_26 ++ cj_1_27).length = 256; rw [List.length_append, cj_1_26_len, cj_1_27_len]
private theorem get_cj_2_13 (i : Nat) (h1 : 3328 ≤ i) (h2 : i < 3584) :
    cj_2_13[i - 3328]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3456
  · rw [show cj_2_13 = cj_1_26 ++ cj_1_27 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_26_len]; omega)]
    exact get_cj_1_26 i h1 hlt
  · rw [show cj_2_13 = cj_1_26 ++ cj_1_27 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_26_len]; omega),
        show i - 3328 - cj_1_26.length = i - 3456 by rw [cj_1_26_len]; omega]
    exact get_cj_1_27 i (by omega) h2
private abbrev cj_2_14 : List Nat := RiscvArtifact.code_join_2_14
private theorem cj_2_14_len : cj_2_14.length = 244 := by
  show (cj_1_28 ++ cj_1_29).length = 244; rw [List.length_append, cj_1_28_len, cj_1_29_len]
private theorem get_cj_2_14 (i : Nat) (h1 : 3584 ≤ i) (h2 : i < 3828) :
    cj_2_14[i - 3584]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3712
  · rw [show cj_2_14 = cj_1_28 ++ cj_1_29 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_28_len]; omega)]
    exact get_cj_1_28 i h1 hlt
  · rw [show cj_2_14 = cj_1_28 ++ cj_1_29 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_28_len]; omega),
        show i - 3584 - cj_1_28.length = i - 3712 by rw [cj_1_28_len]; omega]
    exact get_cj_1_29 i (by omega) h2
private abbrev cj_3_0 : List Nat := RiscvArtifact.code_join_3_0
private theorem cj_3_0_len : cj_3_0.length = 512 := by
  show (cj_2_0 ++ cj_2_1).length = 512; rw [List.length_append, cj_2_0_len, cj_2_1_len]
private theorem get_cj_3_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 512) :
    cj_3_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 256
  · rw [show cj_3_0 = cj_2_0 ++ cj_2_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_0_len]; omega)]
    exact get_cj_2_0 i h1 hlt
  · rw [show cj_3_0 = cj_2_0 ++ cj_2_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_0_len]; omega),
        show i - 0 - cj_2_0.length = i - 256 by rw [cj_2_0_len]; omega]
    exact get_cj_2_1 i (by omega) h2
private abbrev cj_3_1 : List Nat := RiscvArtifact.code_join_3_1
private theorem cj_3_1_len : cj_3_1.length = 512 := by
  show (cj_2_2 ++ cj_2_3).length = 512; rw [List.length_append, cj_2_2_len, cj_2_3_len]
private theorem get_cj_3_1 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 1024) :
    cj_3_1[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 768
  · rw [show cj_3_1 = cj_2_2 ++ cj_2_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_2_len]; omega)]
    exact get_cj_2_2 i h1 hlt
  · rw [show cj_3_1 = cj_2_2 ++ cj_2_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_2_len]; omega),
        show i - 512 - cj_2_2.length = i - 768 by rw [cj_2_2_len]; omega]
    exact get_cj_2_3 i (by omega) h2
private abbrev cj_3_2 : List Nat := RiscvArtifact.code_join_3_2
private theorem cj_3_2_len : cj_3_2.length = 512 := by
  show (cj_2_4 ++ cj_2_5).length = 512; rw [List.length_append, cj_2_4_len, cj_2_5_len]
private theorem get_cj_3_2 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1536) :
    cj_3_2[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1280
  · rw [show cj_3_2 = cj_2_4 ++ cj_2_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_4_len]; omega)]
    exact get_cj_2_4 i h1 hlt
  · rw [show cj_3_2 = cj_2_4 ++ cj_2_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_4_len]; omega),
        show i - 1024 - cj_2_4.length = i - 1280 by rw [cj_2_4_len]; omega]
    exact get_cj_2_5 i (by omega) h2
private abbrev cj_3_3 : List Nat := RiscvArtifact.code_join_3_3
private theorem cj_3_3_len : cj_3_3.length = 512 := by
  show (cj_2_6 ++ cj_2_7).length = 512; rw [List.length_append, cj_2_6_len, cj_2_7_len]
private theorem get_cj_3_3 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 2048) :
    cj_3_3[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1792
  · rw [show cj_3_3 = cj_2_6 ++ cj_2_7 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_6_len]; omega)]
    exact get_cj_2_6 i h1 hlt
  · rw [show cj_3_3 = cj_2_6 ++ cj_2_7 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_6_len]; omega),
        show i - 1536 - cj_2_6.length = i - 1792 by rw [cj_2_6_len]; omega]
    exact get_cj_2_7 i (by omega) h2
private abbrev cj_3_4 : List Nat := RiscvArtifact.code_join_3_4
private theorem cj_3_4_len : cj_3_4.length = 512 := by
  show (cj_2_8 ++ cj_2_9).length = 512; rw [List.length_append, cj_2_8_len, cj_2_9_len]
private theorem get_cj_3_4 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2560) :
    cj_3_4[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2304
  · rw [show cj_3_4 = cj_2_8 ++ cj_2_9 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_8_len]; omega)]
    exact get_cj_2_8 i h1 hlt
  · rw [show cj_3_4 = cj_2_8 ++ cj_2_9 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_8_len]; omega),
        show i - 2048 - cj_2_8.length = i - 2304 by rw [cj_2_8_len]; omega]
    exact get_cj_2_9 i (by omega) h2
private abbrev cj_3_5 : List Nat := RiscvArtifact.code_join_3_5
private theorem cj_3_5_len : cj_3_5.length = 512 := by
  show (cj_2_10 ++ cj_2_11).length = 512; rw [List.length_append, cj_2_10_len, cj_2_11_len]
private theorem get_cj_3_5 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 3072) :
    cj_3_5[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2816
  · rw [show cj_3_5 = cj_2_10 ++ cj_2_11 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_10_len]; omega)]
    exact get_cj_2_10 i h1 hlt
  · rw [show cj_3_5 = cj_2_10 ++ cj_2_11 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_10_len]; omega),
        show i - 2560 - cj_2_10.length = i - 2816 by rw [cj_2_10_len]; omega]
    exact get_cj_2_11 i (by omega) h2
private abbrev cj_3_6 : List Nat := RiscvArtifact.code_join_3_6
private theorem cj_3_6_len : cj_3_6.length = 512 := by
  show (cj_2_12 ++ cj_2_13).length = 512; rw [List.length_append, cj_2_12_len, cj_2_13_len]
private theorem get_cj_3_6 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3584) :
    cj_3_6[i - 3072]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3328
  · rw [show cj_3_6 = cj_2_12 ++ cj_2_13 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_12_len]; omega)]
    exact get_cj_2_12 i h1 hlt
  · rw [show cj_3_6 = cj_2_12 ++ cj_2_13 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_12_len]; omega),
        show i - 3072 - cj_2_12.length = i - 3328 by rw [cj_2_12_len]; omega]
    exact get_cj_2_13 i (by omega) h2
private abbrev cj_4_0 : List Nat := RiscvArtifact.code_join_4_0
private theorem cj_4_0_len : cj_4_0.length = 1024 := by
  show (cj_3_0 ++ cj_3_1).length = 1024; rw [List.length_append, cj_3_0_len, cj_3_1_len]
private theorem get_cj_4_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 1024) :
    cj_4_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 512
  · rw [show cj_4_0 = cj_3_0 ++ cj_3_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_3_0_len]; omega)]
    exact get_cj_3_0 i h1 hlt
  · rw [show cj_4_0 = cj_3_0 ++ cj_3_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_3_0_len]; omega),
        show i - 0 - cj_3_0.length = i - 512 by rw [cj_3_0_len]; omega]
    exact get_cj_3_1 i (by omega) h2
private abbrev cj_4_1 : List Nat := RiscvArtifact.code_join_4_1
private theorem cj_4_1_len : cj_4_1.length = 1024 := by
  show (cj_3_2 ++ cj_3_3).length = 1024; rw [List.length_append, cj_3_2_len, cj_3_3_len]
private theorem get_cj_4_1 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 2048) :
    cj_4_1[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1536
  · rw [show cj_4_1 = cj_3_2 ++ cj_3_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_3_2_len]; omega)]
    exact get_cj_3_2 i h1 hlt
  · rw [show cj_4_1 = cj_3_2 ++ cj_3_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_3_2_len]; omega),
        show i - 1024 - cj_3_2.length = i - 1536 by rw [cj_3_2_len]; omega]
    exact get_cj_3_3 i (by omega) h2
private abbrev cj_4_2 : List Nat := RiscvArtifact.code_join_4_2
private theorem cj_4_2_len : cj_4_2.length = 1024 := by
  show (cj_3_4 ++ cj_3_5).length = 1024; rw [List.length_append, cj_3_4_len, cj_3_5_len]
private theorem get_cj_4_2 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 3072) :
    cj_4_2[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2560
  · rw [show cj_4_2 = cj_3_4 ++ cj_3_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_3_4_len]; omega)]
    exact get_cj_3_4 i h1 hlt
  · rw [show cj_4_2 = cj_3_4 ++ cj_3_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_3_4_len]; omega),
        show i - 2048 - cj_3_4.length = i - 2560 by rw [cj_3_4_len]; omega]
    exact get_cj_3_5 i (by omega) h2
private abbrev cj_4_3 : List Nat := RiscvArtifact.code_join_4_3
private theorem cj_4_3_len : cj_4_3.length = 756 := by
  show (cj_3_6 ++ cj_2_14).length = 756; rw [List.length_append, cj_3_6_len, cj_2_14_len]
private theorem get_cj_4_3 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3828) :
    cj_4_3[i - 3072]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3584
  · rw [show cj_4_3 = cj_3_6 ++ cj_2_14 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_3_6_len]; omega)]
    exact get_cj_3_6 i h1 hlt
  · rw [show cj_4_3 = cj_3_6 ++ cj_2_14 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_3_6_len]; omega),
        show i - 3072 - cj_3_6.length = i - 3584 by rw [cj_3_6_len]; omega]
    exact get_cj_2_14 i (by omega) h2
private abbrev cj_5_0 : List Nat := RiscvArtifact.code_join_5_0
private theorem cj_5_0_len : cj_5_0.length = 2048 := by
  show (cj_4_0 ++ cj_4_1).length = 2048; rw [List.length_append, cj_4_0_len, cj_4_1_len]
private theorem get_cj_5_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 2048) :
    cj_5_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1024
  · rw [show cj_5_0 = cj_4_0 ++ cj_4_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_4_0_len]; omega)]
    exact get_cj_4_0 i h1 hlt
  · rw [show cj_5_0 = cj_4_0 ++ cj_4_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_4_0_len]; omega),
        show i - 0 - cj_4_0.length = i - 1024 by rw [cj_4_0_len]; omega]
    exact get_cj_4_1 i (by omega) h2
private abbrev cj_5_1 : List Nat := RiscvArtifact.code_join_5_1
private theorem cj_5_1_len : cj_5_1.length = 1780 := by
  show (cj_4_2 ++ cj_4_3).length = 1780; rw [List.length_append, cj_4_2_len, cj_4_3_len]
private theorem get_cj_5_1 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 3828) :
    cj_5_1[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3072
  · rw [show cj_5_1 = cj_4_2 ++ cj_4_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_4_2_len]; omega)]
    exact get_cj_4_2 i h1 hlt
  · rw [show cj_5_1 = cj_4_2 ++ cj_4_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_4_2_len]; omega),
        show i - 2048 - cj_4_2.length = i - 3072 by rw [cj_4_2_len]; omega]
    exact get_cj_4_3 i (by omega) h2
private abbrev cj_6_0 : List Nat := RiscvArtifact.code_join_6_0
private theorem cj_6_0_len : cj_6_0.length = 3828 := by
  show (cj_5_0 ++ cj_5_1).length = 3828; rw [List.length_append, cj_5_0_len, cj_5_1_len]
private theorem get_cj_6_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 3828) :
    cj_6_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2048
  · rw [show cj_6_0 = cj_5_0 ++ cj_5_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_5_0_len]; omega)]
    exact get_cj_5_0 i h1 hlt
  · rw [show cj_6_0 = cj_5_0 ++ cj_5_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_5_0_len]; omega),
        show i - 0 - cj_5_0.length = i - 2048 by rw [cj_5_0_len]; omega]
    exact get_cj_5_1 i (by omega) h2

theorem image_code_eq : image.code = cj_6_0.map (BitVec.ofNat 32) := rfl
theorem image_code_len : image.code.length = codeLen := by
  rw [image_code_eq, List.length_map, cj_6_0_len]; rfl

theorem root_getElem?_eq (i : Nat) (hi : i < codeLen) :
    (image.code[i]?).bind decodeInstruction = ((getChunk (i / 32))[i % 32]?).bind (fun w => decodeInstruction (BitVec.ofNat 32 w)) := by
  rw [image_code_eq, List.getElem?_map, show i = i - 0 from rfl, get_cj_6_0 i (Nat.zero_le _) hi]
  cases (getChunk (i / 32))[i % 32]? <;> rfl

end HermiteSVP.Gen
