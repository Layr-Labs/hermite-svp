import RiscvMachine
import RiscvArtifact

/-! Exact RV64IM image (2873 instrs + 8192 data bytes) and balanced 32-element
code & data fetch trees for `dim-32` DP-Tree AEPS (`L = 30`, 3-opcode engine). -/
namespace HermiteSVP.Gen

open Riscv RiscvZkvm.Rv64

def image : Riscv.Image := RiscvArtifact.image
def codeLen : Nat := 2873
def dataLen : Nat := 8192
def defaultLd : Nat := 30

private theorem list_getElem?_append_left (l1 l2 : List Nat) (i : Nat) (h : i < l1.length) :
    (l1 ++ l2)[i]? = l1[i]? := List.getElem?_append_left h
private theorem list_getElem?_append_right (l1 l2 : List Nat) (i : Nat) (h : l1.length ≤ i) :
    (l1 ++ l2)[i]? = l2[i - l1.length]? := List.getElem?_append_right h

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
private theorem c_89_len : c_89.length = 25 := rfl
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
  | _ => []
private theorem get_c_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 32) :
    c_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 0 := by omega
  have hr : i % 32 = i - 0 := by omega
  rw [hq, hr]; rfl
private theorem get_c_1 (i : Nat) (h1 : 32 ≤ i) (h2 : i < 64) :
    c_1[i - 32]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 1 := by omega
  have hr : i % 32 = i - 32 := by omega
  rw [hq, hr]; rfl
private theorem get_c_2 (i : Nat) (h1 : 64 ≤ i) (h2 : i < 96) :
    c_2[i - 64]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 2 := by omega
  have hr : i % 32 = i - 64 := by omega
  rw [hq, hr]; rfl
private theorem get_c_3 (i : Nat) (h1 : 96 ≤ i) (h2 : i < 128) :
    c_3[i - 96]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 3 := by omega
  have hr : i % 32 = i - 96 := by omega
  rw [hq, hr]; rfl
private theorem get_c_4 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 160) :
    c_4[i - 128]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 4 := by omega
  have hr : i % 32 = i - 128 := by omega
  rw [hq, hr]; rfl
private theorem get_c_5 (i : Nat) (h1 : 160 ≤ i) (h2 : i < 192) :
    c_5[i - 160]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 5 := by omega
  have hr : i % 32 = i - 160 := by omega
  rw [hq, hr]; rfl
private theorem get_c_6 (i : Nat) (h1 : 192 ≤ i) (h2 : i < 224) :
    c_6[i - 192]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 6 := by omega
  have hr : i % 32 = i - 192 := by omega
  rw [hq, hr]; rfl
private theorem get_c_7 (i : Nat) (h1 : 224 ≤ i) (h2 : i < 256) :
    c_7[i - 224]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 7 := by omega
  have hr : i % 32 = i - 224 := by omega
  rw [hq, hr]; rfl
private theorem get_c_8 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 288) :
    c_8[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 8 := by omega
  have hr : i % 32 = i - 256 := by omega
  rw [hq, hr]; rfl
private theorem get_c_9 (i : Nat) (h1 : 288 ≤ i) (h2 : i < 320) :
    c_9[i - 288]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 9 := by omega
  have hr : i % 32 = i - 288 := by omega
  rw [hq, hr]; rfl
private theorem get_c_10 (i : Nat) (h1 : 320 ≤ i) (h2 : i < 352) :
    c_10[i - 320]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 10 := by omega
  have hr : i % 32 = i - 320 := by omega
  rw [hq, hr]; rfl
private theorem get_c_11 (i : Nat) (h1 : 352 ≤ i) (h2 : i < 384) :
    c_11[i - 352]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 11 := by omega
  have hr : i % 32 = i - 352 := by omega
  rw [hq, hr]; rfl
private theorem get_c_12 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 416) :
    c_12[i - 384]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 12 := by omega
  have hr : i % 32 = i - 384 := by omega
  rw [hq, hr]; rfl
private theorem get_c_13 (i : Nat) (h1 : 416 ≤ i) (h2 : i < 448) :
    c_13[i - 416]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 13 := by omega
  have hr : i % 32 = i - 416 := by omega
  rw [hq, hr]; rfl
private theorem get_c_14 (i : Nat) (h1 : 448 ≤ i) (h2 : i < 480) :
    c_14[i - 448]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 14 := by omega
  have hr : i % 32 = i - 448 := by omega
  rw [hq, hr]; rfl
private theorem get_c_15 (i : Nat) (h1 : 480 ≤ i) (h2 : i < 512) :
    c_15[i - 480]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 15 := by omega
  have hr : i % 32 = i - 480 := by omega
  rw [hq, hr]; rfl
private theorem get_c_16 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 544) :
    c_16[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 16 := by omega
  have hr : i % 32 = i - 512 := by omega
  rw [hq, hr]; rfl
private theorem get_c_17 (i : Nat) (h1 : 544 ≤ i) (h2 : i < 576) :
    c_17[i - 544]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 17 := by omega
  have hr : i % 32 = i - 544 := by omega
  rw [hq, hr]; rfl
private theorem get_c_18 (i : Nat) (h1 : 576 ≤ i) (h2 : i < 608) :
    c_18[i - 576]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 18 := by omega
  have hr : i % 32 = i - 576 := by omega
  rw [hq, hr]; rfl
private theorem get_c_19 (i : Nat) (h1 : 608 ≤ i) (h2 : i < 640) :
    c_19[i - 608]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 19 := by omega
  have hr : i % 32 = i - 608 := by omega
  rw [hq, hr]; rfl
private theorem get_c_20 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 672) :
    c_20[i - 640]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 20 := by omega
  have hr : i % 32 = i - 640 := by omega
  rw [hq, hr]; rfl
private theorem get_c_21 (i : Nat) (h1 : 672 ≤ i) (h2 : i < 704) :
    c_21[i - 672]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 21 := by omega
  have hr : i % 32 = i - 672 := by omega
  rw [hq, hr]; rfl
private theorem get_c_22 (i : Nat) (h1 : 704 ≤ i) (h2 : i < 736) :
    c_22[i - 704]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 22 := by omega
  have hr : i % 32 = i - 704 := by omega
  rw [hq, hr]; rfl
private theorem get_c_23 (i : Nat) (h1 : 736 ≤ i) (h2 : i < 768) :
    c_23[i - 736]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 23 := by omega
  have hr : i % 32 = i - 736 := by omega
  rw [hq, hr]; rfl
private theorem get_c_24 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 800) :
    c_24[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 24 := by omega
  have hr : i % 32 = i - 768 := by omega
  rw [hq, hr]; rfl
private theorem get_c_25 (i : Nat) (h1 : 800 ≤ i) (h2 : i < 832) :
    c_25[i - 800]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 25 := by omega
  have hr : i % 32 = i - 800 := by omega
  rw [hq, hr]; rfl
private theorem get_c_26 (i : Nat) (h1 : 832 ≤ i) (h2 : i < 864) :
    c_26[i - 832]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 26 := by omega
  have hr : i % 32 = i - 832 := by omega
  rw [hq, hr]; rfl
private theorem get_c_27 (i : Nat) (h1 : 864 ≤ i) (h2 : i < 896) :
    c_27[i - 864]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 27 := by omega
  have hr : i % 32 = i - 864 := by omega
  rw [hq, hr]; rfl
private theorem get_c_28 (i : Nat) (h1 : 896 ≤ i) (h2 : i < 928) :
    c_28[i - 896]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 28 := by omega
  have hr : i % 32 = i - 896 := by omega
  rw [hq, hr]; rfl
private theorem get_c_29 (i : Nat) (h1 : 928 ≤ i) (h2 : i < 960) :
    c_29[i - 928]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 29 := by omega
  have hr : i % 32 = i - 928 := by omega
  rw [hq, hr]; rfl
private theorem get_c_30 (i : Nat) (h1 : 960 ≤ i) (h2 : i < 992) :
    c_30[i - 960]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 30 := by omega
  have hr : i % 32 = i - 960 := by omega
  rw [hq, hr]; rfl
private theorem get_c_31 (i : Nat) (h1 : 992 ≤ i) (h2 : i < 1024) :
    c_31[i - 992]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 31 := by omega
  have hr : i % 32 = i - 992 := by omega
  rw [hq, hr]; rfl
private theorem get_c_32 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1056) :
    c_32[i - 1024]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 32 := by omega
  have hr : i % 32 = i - 1024 := by omega
  rw [hq, hr]; rfl
private theorem get_c_33 (i : Nat) (h1 : 1056 ≤ i) (h2 : i < 1088) :
    c_33[i - 1056]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 33 := by omega
  have hr : i % 32 = i - 1056 := by omega
  rw [hq, hr]; rfl
private theorem get_c_34 (i : Nat) (h1 : 1088 ≤ i) (h2 : i < 1120) :
    c_34[i - 1088]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 34 := by omega
  have hr : i % 32 = i - 1088 := by omega
  rw [hq, hr]; rfl
private theorem get_c_35 (i : Nat) (h1 : 1120 ≤ i) (h2 : i < 1152) :
    c_35[i - 1120]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 35 := by omega
  have hr : i % 32 = i - 1120 := by omega
  rw [hq, hr]; rfl
private theorem get_c_36 (i : Nat) (h1 : 1152 ≤ i) (h2 : i < 1184) :
    c_36[i - 1152]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 36 := by omega
  have hr : i % 32 = i - 1152 := by omega
  rw [hq, hr]; rfl
private theorem get_c_37 (i : Nat) (h1 : 1184 ≤ i) (h2 : i < 1216) :
    c_37[i - 1184]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 37 := by omega
  have hr : i % 32 = i - 1184 := by omega
  rw [hq, hr]; rfl
private theorem get_c_38 (i : Nat) (h1 : 1216 ≤ i) (h2 : i < 1248) :
    c_38[i - 1216]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 38 := by omega
  have hr : i % 32 = i - 1216 := by omega
  rw [hq, hr]; rfl
private theorem get_c_39 (i : Nat) (h1 : 1248 ≤ i) (h2 : i < 1280) :
    c_39[i - 1248]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 39 := by omega
  have hr : i % 32 = i - 1248 := by omega
  rw [hq, hr]; rfl
private theorem get_c_40 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1312) :
    c_40[i - 1280]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 40 := by omega
  have hr : i % 32 = i - 1280 := by omega
  rw [hq, hr]; rfl
private theorem get_c_41 (i : Nat) (h1 : 1312 ≤ i) (h2 : i < 1344) :
    c_41[i - 1312]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 41 := by omega
  have hr : i % 32 = i - 1312 := by omega
  rw [hq, hr]; rfl
private theorem get_c_42 (i : Nat) (h1 : 1344 ≤ i) (h2 : i < 1376) :
    c_42[i - 1344]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 42 := by omega
  have hr : i % 32 = i - 1344 := by omega
  rw [hq, hr]; rfl
private theorem get_c_43 (i : Nat) (h1 : 1376 ≤ i) (h2 : i < 1408) :
    c_43[i - 1376]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 43 := by omega
  have hr : i % 32 = i - 1376 := by omega
  rw [hq, hr]; rfl
private theorem get_c_44 (i : Nat) (h1 : 1408 ≤ i) (h2 : i < 1440) :
    c_44[i - 1408]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 44 := by omega
  have hr : i % 32 = i - 1408 := by omega
  rw [hq, hr]; rfl
private theorem get_c_45 (i : Nat) (h1 : 1440 ≤ i) (h2 : i < 1472) :
    c_45[i - 1440]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 45 := by omega
  have hr : i % 32 = i - 1440 := by omega
  rw [hq, hr]; rfl
private theorem get_c_46 (i : Nat) (h1 : 1472 ≤ i) (h2 : i < 1504) :
    c_46[i - 1472]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 46 := by omega
  have hr : i % 32 = i - 1472 := by omega
  rw [hq, hr]; rfl
private theorem get_c_47 (i : Nat) (h1 : 1504 ≤ i) (h2 : i < 1536) :
    c_47[i - 1504]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 47 := by omega
  have hr : i % 32 = i - 1504 := by omega
  rw [hq, hr]; rfl
private theorem get_c_48 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1568) :
    c_48[i - 1536]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 48 := by omega
  have hr : i % 32 = i - 1536 := by omega
  rw [hq, hr]; rfl
private theorem get_c_49 (i : Nat) (h1 : 1568 ≤ i) (h2 : i < 1600) :
    c_49[i - 1568]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 49 := by omega
  have hr : i % 32 = i - 1568 := by omega
  rw [hq, hr]; rfl
private theorem get_c_50 (i : Nat) (h1 : 1600 ≤ i) (h2 : i < 1632) :
    c_50[i - 1600]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 50 := by omega
  have hr : i % 32 = i - 1600 := by omega
  rw [hq, hr]; rfl
private theorem get_c_51 (i : Nat) (h1 : 1632 ≤ i) (h2 : i < 1664) :
    c_51[i - 1632]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 51 := by omega
  have hr : i % 32 = i - 1632 := by omega
  rw [hq, hr]; rfl
private theorem get_c_52 (i : Nat) (h1 : 1664 ≤ i) (h2 : i < 1696) :
    c_52[i - 1664]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 52 := by omega
  have hr : i % 32 = i - 1664 := by omega
  rw [hq, hr]; rfl
private theorem get_c_53 (i : Nat) (h1 : 1696 ≤ i) (h2 : i < 1728) :
    c_53[i - 1696]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 53 := by omega
  have hr : i % 32 = i - 1696 := by omega
  rw [hq, hr]; rfl
private theorem get_c_54 (i : Nat) (h1 : 1728 ≤ i) (h2 : i < 1760) :
    c_54[i - 1728]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 54 := by omega
  have hr : i % 32 = i - 1728 := by omega
  rw [hq, hr]; rfl
private theorem get_c_55 (i : Nat) (h1 : 1760 ≤ i) (h2 : i < 1792) :
    c_55[i - 1760]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 55 := by omega
  have hr : i % 32 = i - 1760 := by omega
  rw [hq, hr]; rfl
private theorem get_c_56 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 1824) :
    c_56[i - 1792]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 56 := by omega
  have hr : i % 32 = i - 1792 := by omega
  rw [hq, hr]; rfl
private theorem get_c_57 (i : Nat) (h1 : 1824 ≤ i) (h2 : i < 1856) :
    c_57[i - 1824]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 57 := by omega
  have hr : i % 32 = i - 1824 := by omega
  rw [hq, hr]; rfl
private theorem get_c_58 (i : Nat) (h1 : 1856 ≤ i) (h2 : i < 1888) :
    c_58[i - 1856]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 58 := by omega
  have hr : i % 32 = i - 1856 := by omega
  rw [hq, hr]; rfl
private theorem get_c_59 (i : Nat) (h1 : 1888 ≤ i) (h2 : i < 1920) :
    c_59[i - 1888]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 59 := by omega
  have hr : i % 32 = i - 1888 := by omega
  rw [hq, hr]; rfl
private theorem get_c_60 (i : Nat) (h1 : 1920 ≤ i) (h2 : i < 1952) :
    c_60[i - 1920]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 60 := by omega
  have hr : i % 32 = i - 1920 := by omega
  rw [hq, hr]; rfl
private theorem get_c_61 (i : Nat) (h1 : 1952 ≤ i) (h2 : i < 1984) :
    c_61[i - 1952]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 61 := by omega
  have hr : i % 32 = i - 1952 := by omega
  rw [hq, hr]; rfl
private theorem get_c_62 (i : Nat) (h1 : 1984 ≤ i) (h2 : i < 2016) :
    c_62[i - 1984]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 62 := by omega
  have hr : i % 32 = i - 1984 := by omega
  rw [hq, hr]; rfl
private theorem get_c_63 (i : Nat) (h1 : 2016 ≤ i) (h2 : i < 2048) :
    c_63[i - 2016]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 63 := by omega
  have hr : i % 32 = i - 2016 := by omega
  rw [hq, hr]; rfl
private theorem get_c_64 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2080) :
    c_64[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 64 := by omega
  have hr : i % 32 = i - 2048 := by omega
  rw [hq, hr]; rfl
private theorem get_c_65 (i : Nat) (h1 : 2080 ≤ i) (h2 : i < 2112) :
    c_65[i - 2080]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 65 := by omega
  have hr : i % 32 = i - 2080 := by omega
  rw [hq, hr]; rfl
private theorem get_c_66 (i : Nat) (h1 : 2112 ≤ i) (h2 : i < 2144) :
    c_66[i - 2112]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 66 := by omega
  have hr : i % 32 = i - 2112 := by omega
  rw [hq, hr]; rfl
private theorem get_c_67 (i : Nat) (h1 : 2144 ≤ i) (h2 : i < 2176) :
    c_67[i - 2144]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 67 := by omega
  have hr : i % 32 = i - 2144 := by omega
  rw [hq, hr]; rfl
private theorem get_c_68 (i : Nat) (h1 : 2176 ≤ i) (h2 : i < 2208) :
    c_68[i - 2176]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 68 := by omega
  have hr : i % 32 = i - 2176 := by omega
  rw [hq, hr]; rfl
private theorem get_c_69 (i : Nat) (h1 : 2208 ≤ i) (h2 : i < 2240) :
    c_69[i - 2208]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 69 := by omega
  have hr : i % 32 = i - 2208 := by omega
  rw [hq, hr]; rfl
private theorem get_c_70 (i : Nat) (h1 : 2240 ≤ i) (h2 : i < 2272) :
    c_70[i - 2240]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 70 := by omega
  have hr : i % 32 = i - 2240 := by omega
  rw [hq, hr]; rfl
private theorem get_c_71 (i : Nat) (h1 : 2272 ≤ i) (h2 : i < 2304) :
    c_71[i - 2272]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 71 := by omega
  have hr : i % 32 = i - 2272 := by omega
  rw [hq, hr]; rfl
private theorem get_c_72 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2336) :
    c_72[i - 2304]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 72 := by omega
  have hr : i % 32 = i - 2304 := by omega
  rw [hq, hr]; rfl
private theorem get_c_73 (i : Nat) (h1 : 2336 ≤ i) (h2 : i < 2368) :
    c_73[i - 2336]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 73 := by omega
  have hr : i % 32 = i - 2336 := by omega
  rw [hq, hr]; rfl
private theorem get_c_74 (i : Nat) (h1 : 2368 ≤ i) (h2 : i < 2400) :
    c_74[i - 2368]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 74 := by omega
  have hr : i % 32 = i - 2368 := by omega
  rw [hq, hr]; rfl
private theorem get_c_75 (i : Nat) (h1 : 2400 ≤ i) (h2 : i < 2432) :
    c_75[i - 2400]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 75 := by omega
  have hr : i % 32 = i - 2400 := by omega
  rw [hq, hr]; rfl
private theorem get_c_76 (i : Nat) (h1 : 2432 ≤ i) (h2 : i < 2464) :
    c_76[i - 2432]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 76 := by omega
  have hr : i % 32 = i - 2432 := by omega
  rw [hq, hr]; rfl
private theorem get_c_77 (i : Nat) (h1 : 2464 ≤ i) (h2 : i < 2496) :
    c_77[i - 2464]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 77 := by omega
  have hr : i % 32 = i - 2464 := by omega
  rw [hq, hr]; rfl
private theorem get_c_78 (i : Nat) (h1 : 2496 ≤ i) (h2 : i < 2528) :
    c_78[i - 2496]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 78 := by omega
  have hr : i % 32 = i - 2496 := by omega
  rw [hq, hr]; rfl
private theorem get_c_79 (i : Nat) (h1 : 2528 ≤ i) (h2 : i < 2560) :
    c_79[i - 2528]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 79 := by omega
  have hr : i % 32 = i - 2528 := by omega
  rw [hq, hr]; rfl
private theorem get_c_80 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2592) :
    c_80[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 80 := by omega
  have hr : i % 32 = i - 2560 := by omega
  rw [hq, hr]; rfl
private theorem get_c_81 (i : Nat) (h1 : 2592 ≤ i) (h2 : i < 2624) :
    c_81[i - 2592]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 81 := by omega
  have hr : i % 32 = i - 2592 := by omega
  rw [hq, hr]; rfl
private theorem get_c_82 (i : Nat) (h1 : 2624 ≤ i) (h2 : i < 2656) :
    c_82[i - 2624]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 82 := by omega
  have hr : i % 32 = i - 2624 := by omega
  rw [hq, hr]; rfl
private theorem get_c_83 (i : Nat) (h1 : 2656 ≤ i) (h2 : i < 2688) :
    c_83[i - 2656]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 83 := by omega
  have hr : i % 32 = i - 2656 := by omega
  rw [hq, hr]; rfl
private theorem get_c_84 (i : Nat) (h1 : 2688 ≤ i) (h2 : i < 2720) :
    c_84[i - 2688]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 84 := by omega
  have hr : i % 32 = i - 2688 := by omega
  rw [hq, hr]; rfl
private theorem get_c_85 (i : Nat) (h1 : 2720 ≤ i) (h2 : i < 2752) :
    c_85[i - 2720]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 85 := by omega
  have hr : i % 32 = i - 2720 := by omega
  rw [hq, hr]; rfl
private theorem get_c_86 (i : Nat) (h1 : 2752 ≤ i) (h2 : i < 2784) :
    c_86[i - 2752]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 86 := by omega
  have hr : i % 32 = i - 2752 := by omega
  rw [hq, hr]; rfl
private theorem get_c_87 (i : Nat) (h1 : 2784 ≤ i) (h2 : i < 2816) :
    c_87[i - 2784]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 87 := by omega
  have hr : i % 32 = i - 2784 := by omega
  rw [hq, hr]; rfl
private theorem get_c_88 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 2848) :
    c_88[i - 2816]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 88 := by omega
  have hr : i % 32 = i - 2816 := by omega
  rw [hq, hr]; rfl
private theorem get_c_89 (i : Nat) (h1 : 2848 ≤ i) (h2 : i < 2873) :
    c_89[i - 2848]? = (getChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 89 := by omega
  have hr : i % 32 = i - 2848 := by omega
  rw [hq, hr]; rfl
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
private theorem cj_0_44_len : cj_0_44.length = 57 := by
  show (c_88 ++ c_89).length = 57; rw [List.length_append, c_88_len, c_89_len]
private theorem get_cj_0_44 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 2873) :
    cj_0_44[i - 2816]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2848
  · rw [show cj_0_44 = c_88 ++ c_89 from rfl, list_getElem?_append_left _ _ _ (by rw [c_88_len]; omega)]
    exact get_c_88 i h1 hlt
  · rw [show cj_0_44 = c_88 ++ c_89 from rfl, list_getElem?_append_right _ _ _ (by rw [c_88_len]; omega),
        show i - 2816 - c_88.length = i - 2848 by rw [c_88_len]; omega]
    exact get_c_89 i (by omega) h2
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
private theorem cj_3_5_len : cj_3_5.length = 313 := by
  show (cj_2_10 ++ cj_0_44).length = 313; rw [List.length_append, cj_2_10_len, cj_0_44_len]
private theorem get_cj_3_5 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2873) :
    cj_3_5[i - 2560]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2816
  · rw [show cj_3_5 = cj_2_10 ++ cj_0_44 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_10_len]; omega)]
    exact get_cj_2_10 i h1 hlt
  · rw [show cj_3_5 = cj_2_10 ++ cj_0_44 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_10_len]; omega),
        show i - 2560 - cj_2_10.length = i - 2816 by rw [cj_2_10_len]; omega]
    exact get_cj_0_44 i (by omega) h2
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
private theorem cj_4_2_len : cj_4_2.length = 825 := by
  show (cj_3_4 ++ cj_3_5).length = 825; rw [List.length_append, cj_3_4_len, cj_3_5_len]
private theorem get_cj_4_2 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2873) :
    cj_4_2[i - 2048]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2560
  · rw [show cj_4_2 = cj_3_4 ++ cj_3_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_3_4_len]; omega)]
    exact get_cj_3_4 i h1 hlt
  · rw [show cj_4_2 = cj_3_4 ++ cj_3_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_3_4_len]; omega),
        show i - 2048 - cj_3_4.length = i - 2560 by rw [cj_3_4_len]; omega]
    exact get_cj_3_5 i (by omega) h2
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
private abbrev cj_6_0 : List Nat := RiscvArtifact.code_join_6_0
private theorem cj_6_0_len : cj_6_0.length = 2873 := by
  show (cj_5_0 ++ cj_4_2).length = 2873; rw [List.length_append, cj_5_0_len, cj_4_2_len]
private theorem get_cj_6_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 2873) :
    cj_6_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2048
  · rw [show cj_6_0 = cj_5_0 ++ cj_4_2 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_5_0_len]; omega)]
    exact get_cj_5_0 i h1 hlt
  · rw [show cj_6_0 = cj_5_0 ++ cj_4_2 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_5_0_len]; omega),
        show i - 0 - cj_5_0.length = i - 2048 by rw [cj_5_0_len]; omega]
    exact get_cj_4_2 i (by omega) h2

theorem image_code_eq : image.code = cj_6_0.map (BitVec.ofNat 32) := by
  dsimp only [image, RiscvArtifact.image, cj_6_0]
theorem image_code_len : image.code.length = codeLen := by
  rw [image_code_eq, List.length_map, cj_6_0_len]; rfl

theorem root_getElem?_eq (i : Nat) (hi : i < codeLen) :
    (image.code[i]?).bind decodeInstruction = ((getChunk (i / 32))[i % 32]?).bind (fun w => decodeInstruction (BitVec.ofNat 32 w)) := by
  rw [image_code_eq, List.getElem?_map, show i = i - 0 from rfl, get_cj_6_0 i (Nat.zero_le _) hi]
  cases (getChunk (i / 32))[i % 32]? <;> rfl


private abbrev d_0 : List Nat := RiscvArtifact.data_0
private theorem d_0_len : d_0.length = 32 := rfl
private abbrev d_1 : List Nat := RiscvArtifact.data_1
private theorem d_1_len : d_1.length = 32 := rfl
private abbrev d_2 : List Nat := RiscvArtifact.data_2
private theorem d_2_len : d_2.length = 32 := rfl
private abbrev d_3 : List Nat := RiscvArtifact.data_3
private theorem d_3_len : d_3.length = 32 := rfl
private abbrev d_4 : List Nat := RiscvArtifact.data_4
private theorem d_4_len : d_4.length = 32 := rfl
private abbrev d_5 : List Nat := RiscvArtifact.data_5
private theorem d_5_len : d_5.length = 32 := rfl
private abbrev d_6 : List Nat := RiscvArtifact.data_6
private theorem d_6_len : d_6.length = 32 := rfl
private abbrev d_7 : List Nat := RiscvArtifact.data_7
private theorem d_7_len : d_7.length = 32 := rfl
private abbrev d_8 : List Nat := RiscvArtifact.data_8
private theorem d_8_len : d_8.length = 32 := rfl
private abbrev d_9 : List Nat := RiscvArtifact.data_9
private theorem d_9_len : d_9.length = 32 := rfl
private abbrev d_10 : List Nat := RiscvArtifact.data_10
private theorem d_10_len : d_10.length = 32 := rfl
private abbrev d_11 : List Nat := RiscvArtifact.data_11
private theorem d_11_len : d_11.length = 32 := rfl
private abbrev d_12 : List Nat := RiscvArtifact.data_12
private theorem d_12_len : d_12.length = 32 := rfl
private abbrev d_13 : List Nat := RiscvArtifact.data_13
private theorem d_13_len : d_13.length = 32 := rfl
private abbrev d_14 : List Nat := RiscvArtifact.data_14
private theorem d_14_len : d_14.length = 32 := rfl
private abbrev d_15 : List Nat := RiscvArtifact.data_15
private theorem d_15_len : d_15.length = 32 := rfl
private abbrev d_16 : List Nat := RiscvArtifact.data_16
private theorem d_16_len : d_16.length = 32 := rfl
private abbrev d_17 : List Nat := RiscvArtifact.data_17
private theorem d_17_len : d_17.length = 32 := rfl
private abbrev d_18 : List Nat := RiscvArtifact.data_18
private theorem d_18_len : d_18.length = 32 := rfl
private abbrev d_19 : List Nat := RiscvArtifact.data_19
private theorem d_19_len : d_19.length = 32 := rfl
private abbrev d_20 : List Nat := RiscvArtifact.data_20
private theorem d_20_len : d_20.length = 32 := rfl
private abbrev d_21 : List Nat := RiscvArtifact.data_21
private theorem d_21_len : d_21.length = 32 := rfl
private abbrev d_22 : List Nat := RiscvArtifact.data_22
private theorem d_22_len : d_22.length = 32 := rfl
private abbrev d_23 : List Nat := RiscvArtifact.data_23
private theorem d_23_len : d_23.length = 32 := rfl
private abbrev d_24 : List Nat := RiscvArtifact.data_24
private theorem d_24_len : d_24.length = 32 := rfl
private abbrev d_25 : List Nat := RiscvArtifact.data_25
private theorem d_25_len : d_25.length = 32 := rfl
private abbrev d_26 : List Nat := RiscvArtifact.data_26
private theorem d_26_len : d_26.length = 32 := rfl
private abbrev d_27 : List Nat := RiscvArtifact.data_27
private theorem d_27_len : d_27.length = 32 := rfl
private abbrev d_28 : List Nat := RiscvArtifact.data_28
private theorem d_28_len : d_28.length = 32 := rfl
private abbrev d_29 : List Nat := RiscvArtifact.data_29
private theorem d_29_len : d_29.length = 32 := rfl
private abbrev d_30 : List Nat := RiscvArtifact.data_30
private theorem d_30_len : d_30.length = 32 := rfl
private abbrev d_31 : List Nat := RiscvArtifact.data_31
private theorem d_31_len : d_31.length = 32 := rfl
private abbrev d_32 : List Nat := RiscvArtifact.data_32
private theorem d_32_len : d_32.length = 32 := rfl
private abbrev d_33 : List Nat := RiscvArtifact.data_33
private theorem d_33_len : d_33.length = 32 := rfl
private abbrev d_34 : List Nat := RiscvArtifact.data_34
private theorem d_34_len : d_34.length = 32 := rfl
private abbrev d_35 : List Nat := RiscvArtifact.data_35
private theorem d_35_len : d_35.length = 32 := rfl
private abbrev d_36 : List Nat := RiscvArtifact.data_36
private theorem d_36_len : d_36.length = 32 := rfl
private abbrev d_37 : List Nat := RiscvArtifact.data_37
private theorem d_37_len : d_37.length = 32 := rfl
private abbrev d_38 : List Nat := RiscvArtifact.data_38
private theorem d_38_len : d_38.length = 32 := rfl
private abbrev d_39 : List Nat := RiscvArtifact.data_39
private theorem d_39_len : d_39.length = 32 := rfl
private abbrev d_40 : List Nat := RiscvArtifact.data_40
private theorem d_40_len : d_40.length = 32 := rfl
private abbrev d_41 : List Nat := RiscvArtifact.data_41
private theorem d_41_len : d_41.length = 32 := rfl
private abbrev d_42 : List Nat := RiscvArtifact.data_42
private theorem d_42_len : d_42.length = 32 := rfl
private abbrev d_43 : List Nat := RiscvArtifact.data_43
private theorem d_43_len : d_43.length = 32 := rfl
private abbrev d_44 : List Nat := RiscvArtifact.data_44
private theorem d_44_len : d_44.length = 32 := rfl
private abbrev d_45 : List Nat := RiscvArtifact.data_45
private theorem d_45_len : d_45.length = 32 := rfl
private abbrev d_46 : List Nat := RiscvArtifact.data_46
private theorem d_46_len : d_46.length = 32 := rfl
private abbrev d_47 : List Nat := RiscvArtifact.data_47
private theorem d_47_len : d_47.length = 32 := rfl
private abbrev d_48 : List Nat := RiscvArtifact.data_48
private theorem d_48_len : d_48.length = 32 := rfl
private abbrev d_49 : List Nat := RiscvArtifact.data_49
private theorem d_49_len : d_49.length = 32 := rfl
private abbrev d_50 : List Nat := RiscvArtifact.data_50
private theorem d_50_len : d_50.length = 32 := rfl
private abbrev d_51 : List Nat := RiscvArtifact.data_51
private theorem d_51_len : d_51.length = 32 := rfl
private abbrev d_52 : List Nat := RiscvArtifact.data_52
private theorem d_52_len : d_52.length = 32 := rfl
private abbrev d_53 : List Nat := RiscvArtifact.data_53
private theorem d_53_len : d_53.length = 32 := rfl
private abbrev d_54 : List Nat := RiscvArtifact.data_54
private theorem d_54_len : d_54.length = 32 := rfl
private abbrev d_55 : List Nat := RiscvArtifact.data_55
private theorem d_55_len : d_55.length = 32 := rfl
private abbrev d_56 : List Nat := RiscvArtifact.data_56
private theorem d_56_len : d_56.length = 32 := rfl
private abbrev d_57 : List Nat := RiscvArtifact.data_57
private theorem d_57_len : d_57.length = 32 := rfl
private abbrev d_58 : List Nat := RiscvArtifact.data_58
private theorem d_58_len : d_58.length = 32 := rfl
private abbrev d_59 : List Nat := RiscvArtifact.data_59
private theorem d_59_len : d_59.length = 32 := rfl
private abbrev d_60 : List Nat := RiscvArtifact.data_60
private theorem d_60_len : d_60.length = 32 := rfl
private abbrev d_61 : List Nat := RiscvArtifact.data_61
private theorem d_61_len : d_61.length = 32 := rfl
private abbrev d_62 : List Nat := RiscvArtifact.data_62
private theorem d_62_len : d_62.length = 32 := rfl
private abbrev d_63 : List Nat := RiscvArtifact.data_63
private theorem d_63_len : d_63.length = 32 := rfl
private abbrev d_64 : List Nat := RiscvArtifact.data_64
private theorem d_64_len : d_64.length = 32 := rfl
private abbrev d_65 : List Nat := RiscvArtifact.data_65
private theorem d_65_len : d_65.length = 32 := rfl
private abbrev d_66 : List Nat := RiscvArtifact.data_66
private theorem d_66_len : d_66.length = 32 := rfl
private abbrev d_67 : List Nat := RiscvArtifact.data_67
private theorem d_67_len : d_67.length = 32 := rfl
private abbrev d_68 : List Nat := RiscvArtifact.data_68
private theorem d_68_len : d_68.length = 32 := rfl
private abbrev d_69 : List Nat := RiscvArtifact.data_69
private theorem d_69_len : d_69.length = 32 := rfl
private abbrev d_70 : List Nat := RiscvArtifact.data_70
private theorem d_70_len : d_70.length = 32 := rfl
private abbrev d_71 : List Nat := RiscvArtifact.data_71
private theorem d_71_len : d_71.length = 32 := rfl
private abbrev d_72 : List Nat := RiscvArtifact.data_72
private theorem d_72_len : d_72.length = 32 := rfl
private abbrev d_73 : List Nat := RiscvArtifact.data_73
private theorem d_73_len : d_73.length = 32 := rfl
private abbrev d_74 : List Nat := RiscvArtifact.data_74
private theorem d_74_len : d_74.length = 32 := rfl
private abbrev d_75 : List Nat := RiscvArtifact.data_75
private theorem d_75_len : d_75.length = 32 := rfl
private abbrev d_76 : List Nat := RiscvArtifact.data_76
private theorem d_76_len : d_76.length = 32 := rfl
private abbrev d_77 : List Nat := RiscvArtifact.data_77
private theorem d_77_len : d_77.length = 32 := rfl
private abbrev d_78 : List Nat := RiscvArtifact.data_78
private theorem d_78_len : d_78.length = 32 := rfl
private abbrev d_79 : List Nat := RiscvArtifact.data_79
private theorem d_79_len : d_79.length = 32 := rfl
private abbrev d_80 : List Nat := RiscvArtifact.data_80
private theorem d_80_len : d_80.length = 32 := rfl
private abbrev d_81 : List Nat := RiscvArtifact.data_81
private theorem d_81_len : d_81.length = 32 := rfl
private abbrev d_82 : List Nat := RiscvArtifact.data_82
private theorem d_82_len : d_82.length = 32 := rfl
private abbrev d_83 : List Nat := RiscvArtifact.data_83
private theorem d_83_len : d_83.length = 32 := rfl
private abbrev d_84 : List Nat := RiscvArtifact.data_84
private theorem d_84_len : d_84.length = 32 := rfl
private abbrev d_85 : List Nat := RiscvArtifact.data_85
private theorem d_85_len : d_85.length = 32 := rfl
private abbrev d_86 : List Nat := RiscvArtifact.data_86
private theorem d_86_len : d_86.length = 32 := rfl
private abbrev d_87 : List Nat := RiscvArtifact.data_87
private theorem d_87_len : d_87.length = 32 := rfl
private abbrev d_88 : List Nat := RiscvArtifact.data_88
private theorem d_88_len : d_88.length = 32 := rfl
private abbrev d_89 : List Nat := RiscvArtifact.data_89
private theorem d_89_len : d_89.length = 32 := rfl
private abbrev d_90 : List Nat := RiscvArtifact.data_90
private theorem d_90_len : d_90.length = 32 := rfl
private abbrev d_91 : List Nat := RiscvArtifact.data_91
private theorem d_91_len : d_91.length = 32 := rfl
private abbrev d_92 : List Nat := RiscvArtifact.data_92
private theorem d_92_len : d_92.length = 32 := rfl
private abbrev d_93 : List Nat := RiscvArtifact.data_93
private theorem d_93_len : d_93.length = 32 := rfl
private abbrev d_94 : List Nat := RiscvArtifact.data_94
private theorem d_94_len : d_94.length = 32 := rfl
private abbrev d_95 : List Nat := RiscvArtifact.data_95
private theorem d_95_len : d_95.length = 32 := rfl
private abbrev d_96 : List Nat := RiscvArtifact.data_96
private theorem d_96_len : d_96.length = 32 := rfl
private abbrev d_97 : List Nat := RiscvArtifact.data_97
private theorem d_97_len : d_97.length = 32 := rfl
private abbrev d_98 : List Nat := RiscvArtifact.data_98
private theorem d_98_len : d_98.length = 32 := rfl
private abbrev d_99 : List Nat := RiscvArtifact.data_99
private theorem d_99_len : d_99.length = 32 := rfl
private abbrev d_100 : List Nat := RiscvArtifact.data_100
private theorem d_100_len : d_100.length = 32 := rfl
private abbrev d_101 : List Nat := RiscvArtifact.data_101
private theorem d_101_len : d_101.length = 32 := rfl
private abbrev d_102 : List Nat := RiscvArtifact.data_102
private theorem d_102_len : d_102.length = 32 := rfl
private abbrev d_103 : List Nat := RiscvArtifact.data_103
private theorem d_103_len : d_103.length = 32 := rfl
private abbrev d_104 : List Nat := RiscvArtifact.data_104
private theorem d_104_len : d_104.length = 32 := rfl
private abbrev d_105 : List Nat := RiscvArtifact.data_105
private theorem d_105_len : d_105.length = 32 := rfl
private abbrev d_106 : List Nat := RiscvArtifact.data_106
private theorem d_106_len : d_106.length = 32 := rfl
private abbrev d_107 : List Nat := RiscvArtifact.data_107
private theorem d_107_len : d_107.length = 32 := rfl
private abbrev d_108 : List Nat := RiscvArtifact.data_108
private theorem d_108_len : d_108.length = 32 := rfl
private abbrev d_109 : List Nat := RiscvArtifact.data_109
private theorem d_109_len : d_109.length = 32 := rfl
private abbrev d_110 : List Nat := RiscvArtifact.data_110
private theorem d_110_len : d_110.length = 32 := rfl
private abbrev d_111 : List Nat := RiscvArtifact.data_111
private theorem d_111_len : d_111.length = 32 := rfl
private abbrev d_112 : List Nat := RiscvArtifact.data_112
private theorem d_112_len : d_112.length = 32 := rfl
private abbrev d_113 : List Nat := RiscvArtifact.data_113
private theorem d_113_len : d_113.length = 32 := rfl
private abbrev d_114 : List Nat := RiscvArtifact.data_114
private theorem d_114_len : d_114.length = 32 := rfl
private abbrev d_115 : List Nat := RiscvArtifact.data_115
private theorem d_115_len : d_115.length = 32 := rfl
private abbrev d_116 : List Nat := RiscvArtifact.data_116
private theorem d_116_len : d_116.length = 32 := rfl
private abbrev d_117 : List Nat := RiscvArtifact.data_117
private theorem d_117_len : d_117.length = 32 := rfl
private abbrev d_118 : List Nat := RiscvArtifact.data_118
private theorem d_118_len : d_118.length = 32 := rfl
private abbrev d_119 : List Nat := RiscvArtifact.data_119
private theorem d_119_len : d_119.length = 32 := rfl
private abbrev d_120 : List Nat := RiscvArtifact.data_120
private theorem d_120_len : d_120.length = 32 := rfl
private abbrev d_121 : List Nat := RiscvArtifact.data_121
private theorem d_121_len : d_121.length = 32 := rfl
private abbrev d_122 : List Nat := RiscvArtifact.data_122
private theorem d_122_len : d_122.length = 32 := rfl
private abbrev d_123 : List Nat := RiscvArtifact.data_123
private theorem d_123_len : d_123.length = 32 := rfl
private abbrev d_124 : List Nat := RiscvArtifact.data_124
private theorem d_124_len : d_124.length = 32 := rfl
private abbrev d_125 : List Nat := RiscvArtifact.data_125
private theorem d_125_len : d_125.length = 32 := rfl
private abbrev d_126 : List Nat := RiscvArtifact.data_126
private theorem d_126_len : d_126.length = 32 := rfl
private abbrev d_127 : List Nat := RiscvArtifact.data_127
private theorem d_127_len : d_127.length = 32 := rfl
private abbrev d_128 : List Nat := RiscvArtifact.data_128
private theorem d_128_len : d_128.length = 32 := rfl
private abbrev d_129 : List Nat := RiscvArtifact.data_129
private theorem d_129_len : d_129.length = 32 := rfl
private abbrev d_130 : List Nat := RiscvArtifact.data_130
private theorem d_130_len : d_130.length = 32 := rfl
private abbrev d_131 : List Nat := RiscvArtifact.data_131
private theorem d_131_len : d_131.length = 32 := rfl
private abbrev d_132 : List Nat := RiscvArtifact.data_132
private theorem d_132_len : d_132.length = 32 := rfl
private abbrev d_133 : List Nat := RiscvArtifact.data_133
private theorem d_133_len : d_133.length = 32 := rfl
private abbrev d_134 : List Nat := RiscvArtifact.data_134
private theorem d_134_len : d_134.length = 32 := rfl
private abbrev d_135 : List Nat := RiscvArtifact.data_135
private theorem d_135_len : d_135.length = 32 := rfl
private abbrev d_136 : List Nat := RiscvArtifact.data_136
private theorem d_136_len : d_136.length = 32 := rfl
private abbrev d_137 : List Nat := RiscvArtifact.data_137
private theorem d_137_len : d_137.length = 32 := rfl
private abbrev d_138 : List Nat := RiscvArtifact.data_138
private theorem d_138_len : d_138.length = 32 := rfl
private abbrev d_139 : List Nat := RiscvArtifact.data_139
private theorem d_139_len : d_139.length = 32 := rfl
private abbrev d_140 : List Nat := RiscvArtifact.data_140
private theorem d_140_len : d_140.length = 32 := rfl
private abbrev d_141 : List Nat := RiscvArtifact.data_141
private theorem d_141_len : d_141.length = 32 := rfl
private abbrev d_142 : List Nat := RiscvArtifact.data_142
private theorem d_142_len : d_142.length = 32 := rfl
private abbrev d_143 : List Nat := RiscvArtifact.data_143
private theorem d_143_len : d_143.length = 32 := rfl
private abbrev d_144 : List Nat := RiscvArtifact.data_144
private theorem d_144_len : d_144.length = 32 := rfl
private abbrev d_145 : List Nat := RiscvArtifact.data_145
private theorem d_145_len : d_145.length = 32 := rfl
private abbrev d_146 : List Nat := RiscvArtifact.data_146
private theorem d_146_len : d_146.length = 32 := rfl
private abbrev d_147 : List Nat := RiscvArtifact.data_147
private theorem d_147_len : d_147.length = 32 := rfl
private abbrev d_148 : List Nat := RiscvArtifact.data_148
private theorem d_148_len : d_148.length = 32 := rfl
private abbrev d_149 : List Nat := RiscvArtifact.data_149
private theorem d_149_len : d_149.length = 32 := rfl
private abbrev d_150 : List Nat := RiscvArtifact.data_150
private theorem d_150_len : d_150.length = 32 := rfl
private abbrev d_151 : List Nat := RiscvArtifact.data_151
private theorem d_151_len : d_151.length = 32 := rfl
private abbrev d_152 : List Nat := RiscvArtifact.data_152
private theorem d_152_len : d_152.length = 32 := rfl
private abbrev d_153 : List Nat := RiscvArtifact.data_153
private theorem d_153_len : d_153.length = 32 := rfl
private abbrev d_154 : List Nat := RiscvArtifact.data_154
private theorem d_154_len : d_154.length = 32 := rfl
private abbrev d_155 : List Nat := RiscvArtifact.data_155
private theorem d_155_len : d_155.length = 32 := rfl
private abbrev d_156 : List Nat := RiscvArtifact.data_156
private theorem d_156_len : d_156.length = 32 := rfl
private abbrev d_157 : List Nat := RiscvArtifact.data_157
private theorem d_157_len : d_157.length = 32 := rfl
private abbrev d_158 : List Nat := RiscvArtifact.data_158
private theorem d_158_len : d_158.length = 32 := rfl
private abbrev d_159 : List Nat := RiscvArtifact.data_159
private theorem d_159_len : d_159.length = 32 := rfl
private abbrev d_160 : List Nat := RiscvArtifact.data_160
private theorem d_160_len : d_160.length = 32 := rfl
private abbrev d_161 : List Nat := RiscvArtifact.data_161
private theorem d_161_len : d_161.length = 32 := rfl
private abbrev d_162 : List Nat := RiscvArtifact.data_162
private theorem d_162_len : d_162.length = 32 := rfl
private abbrev d_163 : List Nat := RiscvArtifact.data_163
private theorem d_163_len : d_163.length = 32 := rfl
private abbrev d_164 : List Nat := RiscvArtifact.data_164
private theorem d_164_len : d_164.length = 32 := rfl
private abbrev d_165 : List Nat := RiscvArtifact.data_165
private theorem d_165_len : d_165.length = 32 := rfl
private abbrev d_166 : List Nat := RiscvArtifact.data_166
private theorem d_166_len : d_166.length = 32 := rfl
private abbrev d_167 : List Nat := RiscvArtifact.data_167
private theorem d_167_len : d_167.length = 32 := rfl
private abbrev d_168 : List Nat := RiscvArtifact.data_168
private theorem d_168_len : d_168.length = 32 := rfl
private abbrev d_169 : List Nat := RiscvArtifact.data_169
private theorem d_169_len : d_169.length = 32 := rfl
private abbrev d_170 : List Nat := RiscvArtifact.data_170
private theorem d_170_len : d_170.length = 32 := rfl
private abbrev d_171 : List Nat := RiscvArtifact.data_171
private theorem d_171_len : d_171.length = 32 := rfl
private abbrev d_172 : List Nat := RiscvArtifact.data_172
private theorem d_172_len : d_172.length = 32 := rfl
private abbrev d_173 : List Nat := RiscvArtifact.data_173
private theorem d_173_len : d_173.length = 32 := rfl
private abbrev d_174 : List Nat := RiscvArtifact.data_174
private theorem d_174_len : d_174.length = 32 := rfl
private abbrev d_175 : List Nat := RiscvArtifact.data_175
private theorem d_175_len : d_175.length = 32 := rfl
private abbrev d_176 : List Nat := RiscvArtifact.data_176
private theorem d_176_len : d_176.length = 32 := rfl
private abbrev d_177 : List Nat := RiscvArtifact.data_177
private theorem d_177_len : d_177.length = 32 := rfl
private abbrev d_178 : List Nat := RiscvArtifact.data_178
private theorem d_178_len : d_178.length = 32 := rfl
private abbrev d_179 : List Nat := RiscvArtifact.data_179
private theorem d_179_len : d_179.length = 32 := rfl
private abbrev d_180 : List Nat := RiscvArtifact.data_180
private theorem d_180_len : d_180.length = 32 := rfl
private abbrev d_181 : List Nat := RiscvArtifact.data_181
private theorem d_181_len : d_181.length = 32 := rfl
private abbrev d_182 : List Nat := RiscvArtifact.data_182
private theorem d_182_len : d_182.length = 32 := rfl
private abbrev d_183 : List Nat := RiscvArtifact.data_183
private theorem d_183_len : d_183.length = 32 := rfl
private abbrev d_184 : List Nat := RiscvArtifact.data_184
private theorem d_184_len : d_184.length = 32 := rfl
private abbrev d_185 : List Nat := RiscvArtifact.data_185
private theorem d_185_len : d_185.length = 32 := rfl
private abbrev d_186 : List Nat := RiscvArtifact.data_186
private theorem d_186_len : d_186.length = 32 := rfl
private abbrev d_187 : List Nat := RiscvArtifact.data_187
private theorem d_187_len : d_187.length = 32 := rfl
private abbrev d_188 : List Nat := RiscvArtifact.data_188
private theorem d_188_len : d_188.length = 32 := rfl
private abbrev d_189 : List Nat := RiscvArtifact.data_189
private theorem d_189_len : d_189.length = 32 := rfl
private abbrev d_190 : List Nat := RiscvArtifact.data_190
private theorem d_190_len : d_190.length = 32 := rfl
private abbrev d_191 : List Nat := RiscvArtifact.data_191
private theorem d_191_len : d_191.length = 32 := rfl
private abbrev d_192 : List Nat := RiscvArtifact.data_192
private theorem d_192_len : d_192.length = 32 := rfl
private abbrev d_193 : List Nat := RiscvArtifact.data_193
private theorem d_193_len : d_193.length = 32 := rfl
private abbrev d_194 : List Nat := RiscvArtifact.data_194
private theorem d_194_len : d_194.length = 32 := rfl
private abbrev d_195 : List Nat := RiscvArtifact.data_195
private theorem d_195_len : d_195.length = 32 := rfl
private abbrev d_196 : List Nat := RiscvArtifact.data_196
private theorem d_196_len : d_196.length = 32 := rfl
private abbrev d_197 : List Nat := RiscvArtifact.data_197
private theorem d_197_len : d_197.length = 32 := rfl
private abbrev d_198 : List Nat := RiscvArtifact.data_198
private theorem d_198_len : d_198.length = 32 := rfl
private abbrev d_199 : List Nat := RiscvArtifact.data_199
private theorem d_199_len : d_199.length = 32 := rfl
private abbrev d_200 : List Nat := RiscvArtifact.data_200
private theorem d_200_len : d_200.length = 32 := rfl
private abbrev d_201 : List Nat := RiscvArtifact.data_201
private theorem d_201_len : d_201.length = 32 := rfl
private abbrev d_202 : List Nat := RiscvArtifact.data_202
private theorem d_202_len : d_202.length = 32 := rfl
private abbrev d_203 : List Nat := RiscvArtifact.data_203
private theorem d_203_len : d_203.length = 32 := rfl
private abbrev d_204 : List Nat := RiscvArtifact.data_204
private theorem d_204_len : d_204.length = 32 := rfl
private abbrev d_205 : List Nat := RiscvArtifact.data_205
private theorem d_205_len : d_205.length = 32 := rfl
private abbrev d_206 : List Nat := RiscvArtifact.data_206
private theorem d_206_len : d_206.length = 32 := rfl
private abbrev d_207 : List Nat := RiscvArtifact.data_207
private theorem d_207_len : d_207.length = 32 := rfl
private abbrev d_208 : List Nat := RiscvArtifact.data_208
private theorem d_208_len : d_208.length = 32 := rfl
private abbrev d_209 : List Nat := RiscvArtifact.data_209
private theorem d_209_len : d_209.length = 32 := rfl
private abbrev d_210 : List Nat := RiscvArtifact.data_210
private theorem d_210_len : d_210.length = 32 := rfl
private abbrev d_211 : List Nat := RiscvArtifact.data_211
private theorem d_211_len : d_211.length = 32 := rfl
private abbrev d_212 : List Nat := RiscvArtifact.data_212
private theorem d_212_len : d_212.length = 32 := rfl
private abbrev d_213 : List Nat := RiscvArtifact.data_213
private theorem d_213_len : d_213.length = 32 := rfl
private abbrev d_214 : List Nat := RiscvArtifact.data_214
private theorem d_214_len : d_214.length = 32 := rfl
private abbrev d_215 : List Nat := RiscvArtifact.data_215
private theorem d_215_len : d_215.length = 32 := rfl
private abbrev d_216 : List Nat := RiscvArtifact.data_216
private theorem d_216_len : d_216.length = 32 := rfl
private abbrev d_217 : List Nat := RiscvArtifact.data_217
private theorem d_217_len : d_217.length = 32 := rfl
private abbrev d_218 : List Nat := RiscvArtifact.data_218
private theorem d_218_len : d_218.length = 32 := rfl
private abbrev d_219 : List Nat := RiscvArtifact.data_219
private theorem d_219_len : d_219.length = 32 := rfl
private abbrev d_220 : List Nat := RiscvArtifact.data_220
private theorem d_220_len : d_220.length = 32 := rfl
private abbrev d_221 : List Nat := RiscvArtifact.data_221
private theorem d_221_len : d_221.length = 32 := rfl
private abbrev d_222 : List Nat := RiscvArtifact.data_222
private theorem d_222_len : d_222.length = 32 := rfl
private abbrev d_223 : List Nat := RiscvArtifact.data_223
private theorem d_223_len : d_223.length = 32 := rfl
private abbrev d_224 : List Nat := RiscvArtifact.data_224
private theorem d_224_len : d_224.length = 32 := rfl
private abbrev d_225 : List Nat := RiscvArtifact.data_225
private theorem d_225_len : d_225.length = 32 := rfl
private abbrev d_226 : List Nat := RiscvArtifact.data_226
private theorem d_226_len : d_226.length = 32 := rfl
private abbrev d_227 : List Nat := RiscvArtifact.data_227
private theorem d_227_len : d_227.length = 32 := rfl
private abbrev d_228 : List Nat := RiscvArtifact.data_228
private theorem d_228_len : d_228.length = 32 := rfl
private abbrev d_229 : List Nat := RiscvArtifact.data_229
private theorem d_229_len : d_229.length = 32 := rfl
private abbrev d_230 : List Nat := RiscvArtifact.data_230
private theorem d_230_len : d_230.length = 32 := rfl
private abbrev d_231 : List Nat := RiscvArtifact.data_231
private theorem d_231_len : d_231.length = 32 := rfl
private abbrev d_232 : List Nat := RiscvArtifact.data_232
private theorem d_232_len : d_232.length = 32 := rfl
private abbrev d_233 : List Nat := RiscvArtifact.data_233
private theorem d_233_len : d_233.length = 32 := rfl
private abbrev d_234 : List Nat := RiscvArtifact.data_234
private theorem d_234_len : d_234.length = 32 := rfl
private abbrev d_235 : List Nat := RiscvArtifact.data_235
private theorem d_235_len : d_235.length = 32 := rfl
private abbrev d_236 : List Nat := RiscvArtifact.data_236
private theorem d_236_len : d_236.length = 32 := rfl
private abbrev d_237 : List Nat := RiscvArtifact.data_237
private theorem d_237_len : d_237.length = 32 := rfl
private abbrev d_238 : List Nat := RiscvArtifact.data_238
private theorem d_238_len : d_238.length = 32 := rfl
private abbrev d_239 : List Nat := RiscvArtifact.data_239
private theorem d_239_len : d_239.length = 32 := rfl
private abbrev d_240 : List Nat := RiscvArtifact.data_240
private theorem d_240_len : d_240.length = 32 := rfl
private abbrev d_241 : List Nat := RiscvArtifact.data_241
private theorem d_241_len : d_241.length = 32 := rfl
private abbrev d_242 : List Nat := RiscvArtifact.data_242
private theorem d_242_len : d_242.length = 32 := rfl
private abbrev d_243 : List Nat := RiscvArtifact.data_243
private theorem d_243_len : d_243.length = 32 := rfl
private abbrev d_244 : List Nat := RiscvArtifact.data_244
private theorem d_244_len : d_244.length = 32 := rfl
private abbrev d_245 : List Nat := RiscvArtifact.data_245
private theorem d_245_len : d_245.length = 32 := rfl
private abbrev d_246 : List Nat := RiscvArtifact.data_246
private theorem d_246_len : d_246.length = 32 := rfl
private abbrev d_247 : List Nat := RiscvArtifact.data_247
private theorem d_247_len : d_247.length = 32 := rfl
private abbrev d_248 : List Nat := RiscvArtifact.data_248
private theorem d_248_len : d_248.length = 32 := rfl
private abbrev d_249 : List Nat := RiscvArtifact.data_249
private theorem d_249_len : d_249.length = 32 := rfl
private abbrev d_250 : List Nat := RiscvArtifact.data_250
private theorem d_250_len : d_250.length = 32 := rfl
private abbrev d_251 : List Nat := RiscvArtifact.data_251
private theorem d_251_len : d_251.length = 32 := rfl
private abbrev d_252 : List Nat := RiscvArtifact.data_252
private theorem d_252_len : d_252.length = 32 := rfl
private abbrev d_253 : List Nat := RiscvArtifact.data_253
private theorem d_253_len : d_253.length = 32 := rfl
private abbrev d_254 : List Nat := RiscvArtifact.data_254
private theorem d_254_len : d_254.length = 32 := rfl
private abbrev d_255 : List Nat := RiscvArtifact.data_255
private theorem d_255_len : d_255.length = 32 := rfl
private def getDataChunkB0 : Nat → List Nat
  | 0 => d_0
  | 1 => d_1
  | 2 => d_2
  | 3 => d_3
  | 4 => d_4
  | 5 => d_5
  | 6 => d_6
  | 7 => d_7
  | 8 => d_8
  | 9 => d_9
  | 10 => d_10
  | 11 => d_11
  | 12 => d_12
  | 13 => d_13
  | 14 => d_14
  | 15 => d_15
  | _ => []
private def getDataChunkB1 : Nat → List Nat
  | 0 => d_16
  | 1 => d_17
  | 2 => d_18
  | 3 => d_19
  | 4 => d_20
  | 5 => d_21
  | 6 => d_22
  | 7 => d_23
  | 8 => d_24
  | 9 => d_25
  | 10 => d_26
  | 11 => d_27
  | 12 => d_28
  | 13 => d_29
  | 14 => d_30
  | 15 => d_31
  | _ => []
private def getDataChunkB2 : Nat → List Nat
  | 0 => d_32
  | 1 => d_33
  | 2 => d_34
  | 3 => d_35
  | 4 => d_36
  | 5 => d_37
  | 6 => d_38
  | 7 => d_39
  | 8 => d_40
  | 9 => d_41
  | 10 => d_42
  | 11 => d_43
  | 12 => d_44
  | 13 => d_45
  | 14 => d_46
  | 15 => d_47
  | _ => []
private def getDataChunkB3 : Nat → List Nat
  | 0 => d_48
  | 1 => d_49
  | 2 => d_50
  | 3 => d_51
  | 4 => d_52
  | 5 => d_53
  | 6 => d_54
  | 7 => d_55
  | 8 => d_56
  | 9 => d_57
  | 10 => d_58
  | 11 => d_59
  | 12 => d_60
  | 13 => d_61
  | 14 => d_62
  | 15 => d_63
  | _ => []
private def getDataChunkB4 : Nat → List Nat
  | 0 => d_64
  | 1 => d_65
  | 2 => d_66
  | 3 => d_67
  | 4 => d_68
  | 5 => d_69
  | 6 => d_70
  | 7 => d_71
  | 8 => d_72
  | 9 => d_73
  | 10 => d_74
  | 11 => d_75
  | 12 => d_76
  | 13 => d_77
  | 14 => d_78
  | 15 => d_79
  | _ => []
private def getDataChunkB5 : Nat → List Nat
  | 0 => d_80
  | 1 => d_81
  | 2 => d_82
  | 3 => d_83
  | 4 => d_84
  | 5 => d_85
  | 6 => d_86
  | 7 => d_87
  | 8 => d_88
  | 9 => d_89
  | 10 => d_90
  | 11 => d_91
  | 12 => d_92
  | 13 => d_93
  | 14 => d_94
  | 15 => d_95
  | _ => []
private def getDataChunkB6 : Nat → List Nat
  | 0 => d_96
  | 1 => d_97
  | 2 => d_98
  | 3 => d_99
  | 4 => d_100
  | 5 => d_101
  | 6 => d_102
  | 7 => d_103
  | 8 => d_104
  | 9 => d_105
  | 10 => d_106
  | 11 => d_107
  | 12 => d_108
  | 13 => d_109
  | 14 => d_110
  | 15 => d_111
  | _ => []
private def getDataChunkB7 : Nat → List Nat
  | 0 => d_112
  | 1 => d_113
  | 2 => d_114
  | 3 => d_115
  | 4 => d_116
  | 5 => d_117
  | 6 => d_118
  | 7 => d_119
  | 8 => d_120
  | 9 => d_121
  | 10 => d_122
  | 11 => d_123
  | 12 => d_124
  | 13 => d_125
  | 14 => d_126
  | 15 => d_127
  | _ => []
private def getDataChunkB8 : Nat → List Nat
  | 0 => d_128
  | 1 => d_129
  | 2 => d_130
  | 3 => d_131
  | 4 => d_132
  | 5 => d_133
  | 6 => d_134
  | 7 => d_135
  | 8 => d_136
  | 9 => d_137
  | 10 => d_138
  | 11 => d_139
  | 12 => d_140
  | 13 => d_141
  | 14 => d_142
  | 15 => d_143
  | _ => []
private def getDataChunkB9 : Nat → List Nat
  | 0 => d_144
  | 1 => d_145
  | 2 => d_146
  | 3 => d_147
  | 4 => d_148
  | 5 => d_149
  | 6 => d_150
  | 7 => d_151
  | 8 => d_152
  | 9 => d_153
  | 10 => d_154
  | 11 => d_155
  | 12 => d_156
  | 13 => d_157
  | 14 => d_158
  | 15 => d_159
  | _ => []
private def getDataChunkB10 : Nat → List Nat
  | 0 => d_160
  | 1 => d_161
  | 2 => d_162
  | 3 => d_163
  | 4 => d_164
  | 5 => d_165
  | 6 => d_166
  | 7 => d_167
  | 8 => d_168
  | 9 => d_169
  | 10 => d_170
  | 11 => d_171
  | 12 => d_172
  | 13 => d_173
  | 14 => d_174
  | 15 => d_175
  | _ => []
private def getDataChunkB11 : Nat → List Nat
  | 0 => d_176
  | 1 => d_177
  | 2 => d_178
  | 3 => d_179
  | 4 => d_180
  | 5 => d_181
  | 6 => d_182
  | 7 => d_183
  | 8 => d_184
  | 9 => d_185
  | 10 => d_186
  | 11 => d_187
  | 12 => d_188
  | 13 => d_189
  | 14 => d_190
  | 15 => d_191
  | _ => []
private def getDataChunkB12 : Nat → List Nat
  | 0 => d_192
  | 1 => d_193
  | 2 => d_194
  | 3 => d_195
  | 4 => d_196
  | 5 => d_197
  | 6 => d_198
  | 7 => d_199
  | 8 => d_200
  | 9 => d_201
  | 10 => d_202
  | 11 => d_203
  | 12 => d_204
  | 13 => d_205
  | 14 => d_206
  | 15 => d_207
  | _ => []
private def getDataChunkB13 : Nat → List Nat
  | 0 => d_208
  | 1 => d_209
  | 2 => d_210
  | 3 => d_211
  | 4 => d_212
  | 5 => d_213
  | 6 => d_214
  | 7 => d_215
  | 8 => d_216
  | 9 => d_217
  | 10 => d_218
  | 11 => d_219
  | 12 => d_220
  | 13 => d_221
  | 14 => d_222
  | 15 => d_223
  | _ => []
private def getDataChunkB14 : Nat → List Nat
  | 0 => d_224
  | 1 => d_225
  | 2 => d_226
  | 3 => d_227
  | 4 => d_228
  | 5 => d_229
  | 6 => d_230
  | 7 => d_231
  | 8 => d_232
  | 9 => d_233
  | 10 => d_234
  | 11 => d_235
  | 12 => d_236
  | 13 => d_237
  | 14 => d_238
  | 15 => d_239
  | _ => []
private def getDataChunkB15 : Nat → List Nat
  | 0 => d_240
  | 1 => d_241
  | 2 => d_242
  | 3 => d_243
  | 4 => d_244
  | 5 => d_245
  | 6 => d_246
  | 7 => d_247
  | 8 => d_248
  | 9 => d_249
  | 10 => d_250
  | 11 => d_251
  | 12 => d_252
  | 13 => d_253
  | 14 => d_254
  | 15 => d_255
  | _ => []
def getDataChunk (q : Nat) : List Nat :=
  match q / 16 with
  | 0 => getDataChunkB0 (q % 16)
  | 1 => getDataChunkB1 (q % 16)
  | 2 => getDataChunkB2 (q % 16)
  | 3 => getDataChunkB3 (q % 16)
  | 4 => getDataChunkB4 (q % 16)
  | 5 => getDataChunkB5 (q % 16)
  | 6 => getDataChunkB6 (q % 16)
  | 7 => getDataChunkB7 (q % 16)
  | 8 => getDataChunkB8 (q % 16)
  | 9 => getDataChunkB9 (q % 16)
  | 10 => getDataChunkB10 (q % 16)
  | 11 => getDataChunkB11 (q % 16)
  | 12 => getDataChunkB12 (q % 16)
  | 13 => getDataChunkB13 (q % 16)
  | 14 => getDataChunkB14 (q % 16)
  | 15 => getDataChunkB15 (q % 16)
  | _ => []
private theorem get_d_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 32) :
    d_0[i - 0]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 0 := by omega
  have hr : i % 32 = i - 0 := by omega
  rw [hq, hr]; rfl
private theorem get_d_1 (i : Nat) (h1 : 32 ≤ i) (h2 : i < 64) :
    d_1[i - 32]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 1 := by omega
  have hr : i % 32 = i - 32 := by omega
  rw [hq, hr]; rfl
private theorem get_d_2 (i : Nat) (h1 : 64 ≤ i) (h2 : i < 96) :
    d_2[i - 64]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 2 := by omega
  have hr : i % 32 = i - 64 := by omega
  rw [hq, hr]; rfl
private theorem get_d_3 (i : Nat) (h1 : 96 ≤ i) (h2 : i < 128) :
    d_3[i - 96]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 3 := by omega
  have hr : i % 32 = i - 96 := by omega
  rw [hq, hr]; rfl
private theorem get_d_4 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 160) :
    d_4[i - 128]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 4 := by omega
  have hr : i % 32 = i - 128 := by omega
  rw [hq, hr]; rfl
private theorem get_d_5 (i : Nat) (h1 : 160 ≤ i) (h2 : i < 192) :
    d_5[i - 160]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 5 := by omega
  have hr : i % 32 = i - 160 := by omega
  rw [hq, hr]; rfl
private theorem get_d_6 (i : Nat) (h1 : 192 ≤ i) (h2 : i < 224) :
    d_6[i - 192]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 6 := by omega
  have hr : i % 32 = i - 192 := by omega
  rw [hq, hr]; rfl
private theorem get_d_7 (i : Nat) (h1 : 224 ≤ i) (h2 : i < 256) :
    d_7[i - 224]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 7 := by omega
  have hr : i % 32 = i - 224 := by omega
  rw [hq, hr]; rfl
private theorem get_d_8 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 288) :
    d_8[i - 256]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 8 := by omega
  have hr : i % 32 = i - 256 := by omega
  rw [hq, hr]; rfl
private theorem get_d_9 (i : Nat) (h1 : 288 ≤ i) (h2 : i < 320) :
    d_9[i - 288]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 9 := by omega
  have hr : i % 32 = i - 288 := by omega
  rw [hq, hr]; rfl
private theorem get_d_10 (i : Nat) (h1 : 320 ≤ i) (h2 : i < 352) :
    d_10[i - 320]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 10 := by omega
  have hr : i % 32 = i - 320 := by omega
  rw [hq, hr]; rfl
private theorem get_d_11 (i : Nat) (h1 : 352 ≤ i) (h2 : i < 384) :
    d_11[i - 352]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 11 := by omega
  have hr : i % 32 = i - 352 := by omega
  rw [hq, hr]; rfl
private theorem get_d_12 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 416) :
    d_12[i - 384]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 12 := by omega
  have hr : i % 32 = i - 384 := by omega
  rw [hq, hr]; rfl
private theorem get_d_13 (i : Nat) (h1 : 416 ≤ i) (h2 : i < 448) :
    d_13[i - 416]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 13 := by omega
  have hr : i % 32 = i - 416 := by omega
  rw [hq, hr]; rfl
private theorem get_d_14 (i : Nat) (h1 : 448 ≤ i) (h2 : i < 480) :
    d_14[i - 448]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 14 := by omega
  have hr : i % 32 = i - 448 := by omega
  rw [hq, hr]; rfl
private theorem get_d_15 (i : Nat) (h1 : 480 ≤ i) (h2 : i < 512) :
    d_15[i - 480]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 15 := by omega
  have hr : i % 32 = i - 480 := by omega
  rw [hq, hr]; rfl
private theorem get_d_16 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 544) :
    d_16[i - 512]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 16 := by omega
  have hr : i % 32 = i - 512 := by omega
  rw [hq, hr]; rfl
private theorem get_d_17 (i : Nat) (h1 : 544 ≤ i) (h2 : i < 576) :
    d_17[i - 544]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 17 := by omega
  have hr : i % 32 = i - 544 := by omega
  rw [hq, hr]; rfl
private theorem get_d_18 (i : Nat) (h1 : 576 ≤ i) (h2 : i < 608) :
    d_18[i - 576]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 18 := by omega
  have hr : i % 32 = i - 576 := by omega
  rw [hq, hr]; rfl
private theorem get_d_19 (i : Nat) (h1 : 608 ≤ i) (h2 : i < 640) :
    d_19[i - 608]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 19 := by omega
  have hr : i % 32 = i - 608 := by omega
  rw [hq, hr]; rfl
private theorem get_d_20 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 672) :
    d_20[i - 640]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 20 := by omega
  have hr : i % 32 = i - 640 := by omega
  rw [hq, hr]; rfl
private theorem get_d_21 (i : Nat) (h1 : 672 ≤ i) (h2 : i < 704) :
    d_21[i - 672]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 21 := by omega
  have hr : i % 32 = i - 672 := by omega
  rw [hq, hr]; rfl
private theorem get_d_22 (i : Nat) (h1 : 704 ≤ i) (h2 : i < 736) :
    d_22[i - 704]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 22 := by omega
  have hr : i % 32 = i - 704 := by omega
  rw [hq, hr]; rfl
private theorem get_d_23 (i : Nat) (h1 : 736 ≤ i) (h2 : i < 768) :
    d_23[i - 736]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 23 := by omega
  have hr : i % 32 = i - 736 := by omega
  rw [hq, hr]; rfl
private theorem get_d_24 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 800) :
    d_24[i - 768]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 24 := by omega
  have hr : i % 32 = i - 768 := by omega
  rw [hq, hr]; rfl
private theorem get_d_25 (i : Nat) (h1 : 800 ≤ i) (h2 : i < 832) :
    d_25[i - 800]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 25 := by omega
  have hr : i % 32 = i - 800 := by omega
  rw [hq, hr]; rfl
private theorem get_d_26 (i : Nat) (h1 : 832 ≤ i) (h2 : i < 864) :
    d_26[i - 832]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 26 := by omega
  have hr : i % 32 = i - 832 := by omega
  rw [hq, hr]; rfl
private theorem get_d_27 (i : Nat) (h1 : 864 ≤ i) (h2 : i < 896) :
    d_27[i - 864]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 27 := by omega
  have hr : i % 32 = i - 864 := by omega
  rw [hq, hr]; rfl
private theorem get_d_28 (i : Nat) (h1 : 896 ≤ i) (h2 : i < 928) :
    d_28[i - 896]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 28 := by omega
  have hr : i % 32 = i - 896 := by omega
  rw [hq, hr]; rfl
private theorem get_d_29 (i : Nat) (h1 : 928 ≤ i) (h2 : i < 960) :
    d_29[i - 928]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 29 := by omega
  have hr : i % 32 = i - 928 := by omega
  rw [hq, hr]; rfl
private theorem get_d_30 (i : Nat) (h1 : 960 ≤ i) (h2 : i < 992) :
    d_30[i - 960]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 30 := by omega
  have hr : i % 32 = i - 960 := by omega
  rw [hq, hr]; rfl
private theorem get_d_31 (i : Nat) (h1 : 992 ≤ i) (h2 : i < 1024) :
    d_31[i - 992]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 31 := by omega
  have hr : i % 32 = i - 992 := by omega
  rw [hq, hr]; rfl
private theorem get_d_32 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1056) :
    d_32[i - 1024]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 32 := by omega
  have hr : i % 32 = i - 1024 := by omega
  rw [hq, hr]; rfl
private theorem get_d_33 (i : Nat) (h1 : 1056 ≤ i) (h2 : i < 1088) :
    d_33[i - 1056]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 33 := by omega
  have hr : i % 32 = i - 1056 := by omega
  rw [hq, hr]; rfl
private theorem get_d_34 (i : Nat) (h1 : 1088 ≤ i) (h2 : i < 1120) :
    d_34[i - 1088]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 34 := by omega
  have hr : i % 32 = i - 1088 := by omega
  rw [hq, hr]; rfl
private theorem get_d_35 (i : Nat) (h1 : 1120 ≤ i) (h2 : i < 1152) :
    d_35[i - 1120]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 35 := by omega
  have hr : i % 32 = i - 1120 := by omega
  rw [hq, hr]; rfl
private theorem get_d_36 (i : Nat) (h1 : 1152 ≤ i) (h2 : i < 1184) :
    d_36[i - 1152]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 36 := by omega
  have hr : i % 32 = i - 1152 := by omega
  rw [hq, hr]; rfl
private theorem get_d_37 (i : Nat) (h1 : 1184 ≤ i) (h2 : i < 1216) :
    d_37[i - 1184]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 37 := by omega
  have hr : i % 32 = i - 1184 := by omega
  rw [hq, hr]; rfl
private theorem get_d_38 (i : Nat) (h1 : 1216 ≤ i) (h2 : i < 1248) :
    d_38[i - 1216]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 38 := by omega
  have hr : i % 32 = i - 1216 := by omega
  rw [hq, hr]; rfl
private theorem get_d_39 (i : Nat) (h1 : 1248 ≤ i) (h2 : i < 1280) :
    d_39[i - 1248]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 39 := by omega
  have hr : i % 32 = i - 1248 := by omega
  rw [hq, hr]; rfl
private theorem get_d_40 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1312) :
    d_40[i - 1280]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 40 := by omega
  have hr : i % 32 = i - 1280 := by omega
  rw [hq, hr]; rfl
private theorem get_d_41 (i : Nat) (h1 : 1312 ≤ i) (h2 : i < 1344) :
    d_41[i - 1312]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 41 := by omega
  have hr : i % 32 = i - 1312 := by omega
  rw [hq, hr]; rfl
private theorem get_d_42 (i : Nat) (h1 : 1344 ≤ i) (h2 : i < 1376) :
    d_42[i - 1344]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 42 := by omega
  have hr : i % 32 = i - 1344 := by omega
  rw [hq, hr]; rfl
private theorem get_d_43 (i : Nat) (h1 : 1376 ≤ i) (h2 : i < 1408) :
    d_43[i - 1376]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 43 := by omega
  have hr : i % 32 = i - 1376 := by omega
  rw [hq, hr]; rfl
private theorem get_d_44 (i : Nat) (h1 : 1408 ≤ i) (h2 : i < 1440) :
    d_44[i - 1408]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 44 := by omega
  have hr : i % 32 = i - 1408 := by omega
  rw [hq, hr]; rfl
private theorem get_d_45 (i : Nat) (h1 : 1440 ≤ i) (h2 : i < 1472) :
    d_45[i - 1440]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 45 := by omega
  have hr : i % 32 = i - 1440 := by omega
  rw [hq, hr]; rfl
private theorem get_d_46 (i : Nat) (h1 : 1472 ≤ i) (h2 : i < 1504) :
    d_46[i - 1472]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 46 := by omega
  have hr : i % 32 = i - 1472 := by omega
  rw [hq, hr]; rfl
private theorem get_d_47 (i : Nat) (h1 : 1504 ≤ i) (h2 : i < 1536) :
    d_47[i - 1504]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 47 := by omega
  have hr : i % 32 = i - 1504 := by omega
  rw [hq, hr]; rfl
private theorem get_d_48 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1568) :
    d_48[i - 1536]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 48 := by omega
  have hr : i % 32 = i - 1536 := by omega
  rw [hq, hr]; rfl
private theorem get_d_49 (i : Nat) (h1 : 1568 ≤ i) (h2 : i < 1600) :
    d_49[i - 1568]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 49 := by omega
  have hr : i % 32 = i - 1568 := by omega
  rw [hq, hr]; rfl
private theorem get_d_50 (i : Nat) (h1 : 1600 ≤ i) (h2 : i < 1632) :
    d_50[i - 1600]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 50 := by omega
  have hr : i % 32 = i - 1600 := by omega
  rw [hq, hr]; rfl
private theorem get_d_51 (i : Nat) (h1 : 1632 ≤ i) (h2 : i < 1664) :
    d_51[i - 1632]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 51 := by omega
  have hr : i % 32 = i - 1632 := by omega
  rw [hq, hr]; rfl
private theorem get_d_52 (i : Nat) (h1 : 1664 ≤ i) (h2 : i < 1696) :
    d_52[i - 1664]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 52 := by omega
  have hr : i % 32 = i - 1664 := by omega
  rw [hq, hr]; rfl
private theorem get_d_53 (i : Nat) (h1 : 1696 ≤ i) (h2 : i < 1728) :
    d_53[i - 1696]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 53 := by omega
  have hr : i % 32 = i - 1696 := by omega
  rw [hq, hr]; rfl
private theorem get_d_54 (i : Nat) (h1 : 1728 ≤ i) (h2 : i < 1760) :
    d_54[i - 1728]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 54 := by omega
  have hr : i % 32 = i - 1728 := by omega
  rw [hq, hr]; rfl
private theorem get_d_55 (i : Nat) (h1 : 1760 ≤ i) (h2 : i < 1792) :
    d_55[i - 1760]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 55 := by omega
  have hr : i % 32 = i - 1760 := by omega
  rw [hq, hr]; rfl
private theorem get_d_56 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 1824) :
    d_56[i - 1792]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 56 := by omega
  have hr : i % 32 = i - 1792 := by omega
  rw [hq, hr]; rfl
private theorem get_d_57 (i : Nat) (h1 : 1824 ≤ i) (h2 : i < 1856) :
    d_57[i - 1824]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 57 := by omega
  have hr : i % 32 = i - 1824 := by omega
  rw [hq, hr]; rfl
private theorem get_d_58 (i : Nat) (h1 : 1856 ≤ i) (h2 : i < 1888) :
    d_58[i - 1856]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 58 := by omega
  have hr : i % 32 = i - 1856 := by omega
  rw [hq, hr]; rfl
private theorem get_d_59 (i : Nat) (h1 : 1888 ≤ i) (h2 : i < 1920) :
    d_59[i - 1888]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 59 := by omega
  have hr : i % 32 = i - 1888 := by omega
  rw [hq, hr]; rfl
private theorem get_d_60 (i : Nat) (h1 : 1920 ≤ i) (h2 : i < 1952) :
    d_60[i - 1920]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 60 := by omega
  have hr : i % 32 = i - 1920 := by omega
  rw [hq, hr]; rfl
private theorem get_d_61 (i : Nat) (h1 : 1952 ≤ i) (h2 : i < 1984) :
    d_61[i - 1952]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 61 := by omega
  have hr : i % 32 = i - 1952 := by omega
  rw [hq, hr]; rfl
private theorem get_d_62 (i : Nat) (h1 : 1984 ≤ i) (h2 : i < 2016) :
    d_62[i - 1984]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 62 := by omega
  have hr : i % 32 = i - 1984 := by omega
  rw [hq, hr]; rfl
private theorem get_d_63 (i : Nat) (h1 : 2016 ≤ i) (h2 : i < 2048) :
    d_63[i - 2016]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 63 := by omega
  have hr : i % 32 = i - 2016 := by omega
  rw [hq, hr]; rfl
private theorem get_d_64 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2080) :
    d_64[i - 2048]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 64 := by omega
  have hr : i % 32 = i - 2048 := by omega
  rw [hq, hr]; rfl
private theorem get_d_65 (i : Nat) (h1 : 2080 ≤ i) (h2 : i < 2112) :
    d_65[i - 2080]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 65 := by omega
  have hr : i % 32 = i - 2080 := by omega
  rw [hq, hr]; rfl
private theorem get_d_66 (i : Nat) (h1 : 2112 ≤ i) (h2 : i < 2144) :
    d_66[i - 2112]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 66 := by omega
  have hr : i % 32 = i - 2112 := by omega
  rw [hq, hr]; rfl
private theorem get_d_67 (i : Nat) (h1 : 2144 ≤ i) (h2 : i < 2176) :
    d_67[i - 2144]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 67 := by omega
  have hr : i % 32 = i - 2144 := by omega
  rw [hq, hr]; rfl
private theorem get_d_68 (i : Nat) (h1 : 2176 ≤ i) (h2 : i < 2208) :
    d_68[i - 2176]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 68 := by omega
  have hr : i % 32 = i - 2176 := by omega
  rw [hq, hr]; rfl
private theorem get_d_69 (i : Nat) (h1 : 2208 ≤ i) (h2 : i < 2240) :
    d_69[i - 2208]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 69 := by omega
  have hr : i % 32 = i - 2208 := by omega
  rw [hq, hr]; rfl
private theorem get_d_70 (i : Nat) (h1 : 2240 ≤ i) (h2 : i < 2272) :
    d_70[i - 2240]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 70 := by omega
  have hr : i % 32 = i - 2240 := by omega
  rw [hq, hr]; rfl
private theorem get_d_71 (i : Nat) (h1 : 2272 ≤ i) (h2 : i < 2304) :
    d_71[i - 2272]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 71 := by omega
  have hr : i % 32 = i - 2272 := by omega
  rw [hq, hr]; rfl
private theorem get_d_72 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2336) :
    d_72[i - 2304]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 72 := by omega
  have hr : i % 32 = i - 2304 := by omega
  rw [hq, hr]; rfl
private theorem get_d_73 (i : Nat) (h1 : 2336 ≤ i) (h2 : i < 2368) :
    d_73[i - 2336]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 73 := by omega
  have hr : i % 32 = i - 2336 := by omega
  rw [hq, hr]; rfl
private theorem get_d_74 (i : Nat) (h1 : 2368 ≤ i) (h2 : i < 2400) :
    d_74[i - 2368]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 74 := by omega
  have hr : i % 32 = i - 2368 := by omega
  rw [hq, hr]; rfl
private theorem get_d_75 (i : Nat) (h1 : 2400 ≤ i) (h2 : i < 2432) :
    d_75[i - 2400]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 75 := by omega
  have hr : i % 32 = i - 2400 := by omega
  rw [hq, hr]; rfl
private theorem get_d_76 (i : Nat) (h1 : 2432 ≤ i) (h2 : i < 2464) :
    d_76[i - 2432]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 76 := by omega
  have hr : i % 32 = i - 2432 := by omega
  rw [hq, hr]; rfl
private theorem get_d_77 (i : Nat) (h1 : 2464 ≤ i) (h2 : i < 2496) :
    d_77[i - 2464]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 77 := by omega
  have hr : i % 32 = i - 2464 := by omega
  rw [hq, hr]; rfl
private theorem get_d_78 (i : Nat) (h1 : 2496 ≤ i) (h2 : i < 2528) :
    d_78[i - 2496]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 78 := by omega
  have hr : i % 32 = i - 2496 := by omega
  rw [hq, hr]; rfl
private theorem get_d_79 (i : Nat) (h1 : 2528 ≤ i) (h2 : i < 2560) :
    d_79[i - 2528]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 79 := by omega
  have hr : i % 32 = i - 2528 := by omega
  rw [hq, hr]; rfl
private theorem get_d_80 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2592) :
    d_80[i - 2560]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 80 := by omega
  have hr : i % 32 = i - 2560 := by omega
  rw [hq, hr]; rfl
private theorem get_d_81 (i : Nat) (h1 : 2592 ≤ i) (h2 : i < 2624) :
    d_81[i - 2592]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 81 := by omega
  have hr : i % 32 = i - 2592 := by omega
  rw [hq, hr]; rfl
private theorem get_d_82 (i : Nat) (h1 : 2624 ≤ i) (h2 : i < 2656) :
    d_82[i - 2624]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 82 := by omega
  have hr : i % 32 = i - 2624 := by omega
  rw [hq, hr]; rfl
private theorem get_d_83 (i : Nat) (h1 : 2656 ≤ i) (h2 : i < 2688) :
    d_83[i - 2656]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 83 := by omega
  have hr : i % 32 = i - 2656 := by omega
  rw [hq, hr]; rfl
private theorem get_d_84 (i : Nat) (h1 : 2688 ≤ i) (h2 : i < 2720) :
    d_84[i - 2688]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 84 := by omega
  have hr : i % 32 = i - 2688 := by omega
  rw [hq, hr]; rfl
private theorem get_d_85 (i : Nat) (h1 : 2720 ≤ i) (h2 : i < 2752) :
    d_85[i - 2720]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 85 := by omega
  have hr : i % 32 = i - 2720 := by omega
  rw [hq, hr]; rfl
private theorem get_d_86 (i : Nat) (h1 : 2752 ≤ i) (h2 : i < 2784) :
    d_86[i - 2752]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 86 := by omega
  have hr : i % 32 = i - 2752 := by omega
  rw [hq, hr]; rfl
private theorem get_d_87 (i : Nat) (h1 : 2784 ≤ i) (h2 : i < 2816) :
    d_87[i - 2784]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 87 := by omega
  have hr : i % 32 = i - 2784 := by omega
  rw [hq, hr]; rfl
private theorem get_d_88 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 2848) :
    d_88[i - 2816]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 88 := by omega
  have hr : i % 32 = i - 2816 := by omega
  rw [hq, hr]; rfl
private theorem get_d_89 (i : Nat) (h1 : 2848 ≤ i) (h2 : i < 2880) :
    d_89[i - 2848]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 89 := by omega
  have hr : i % 32 = i - 2848 := by omega
  rw [hq, hr]; rfl
private theorem get_d_90 (i : Nat) (h1 : 2880 ≤ i) (h2 : i < 2912) :
    d_90[i - 2880]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 90 := by omega
  have hr : i % 32 = i - 2880 := by omega
  rw [hq, hr]; rfl
private theorem get_d_91 (i : Nat) (h1 : 2912 ≤ i) (h2 : i < 2944) :
    d_91[i - 2912]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 91 := by omega
  have hr : i % 32 = i - 2912 := by omega
  rw [hq, hr]; rfl
private theorem get_d_92 (i : Nat) (h1 : 2944 ≤ i) (h2 : i < 2976) :
    d_92[i - 2944]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 92 := by omega
  have hr : i % 32 = i - 2944 := by omega
  rw [hq, hr]; rfl
private theorem get_d_93 (i : Nat) (h1 : 2976 ≤ i) (h2 : i < 3008) :
    d_93[i - 2976]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 93 := by omega
  have hr : i % 32 = i - 2976 := by omega
  rw [hq, hr]; rfl
private theorem get_d_94 (i : Nat) (h1 : 3008 ≤ i) (h2 : i < 3040) :
    d_94[i - 3008]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 94 := by omega
  have hr : i % 32 = i - 3008 := by omega
  rw [hq, hr]; rfl
private theorem get_d_95 (i : Nat) (h1 : 3040 ≤ i) (h2 : i < 3072) :
    d_95[i - 3040]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 95 := by omega
  have hr : i % 32 = i - 3040 := by omega
  rw [hq, hr]; rfl
private theorem get_d_96 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3104) :
    d_96[i - 3072]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 96 := by omega
  have hr : i % 32 = i - 3072 := by omega
  rw [hq, hr]; rfl
private theorem get_d_97 (i : Nat) (h1 : 3104 ≤ i) (h2 : i < 3136) :
    d_97[i - 3104]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 97 := by omega
  have hr : i % 32 = i - 3104 := by omega
  rw [hq, hr]; rfl
private theorem get_d_98 (i : Nat) (h1 : 3136 ≤ i) (h2 : i < 3168) :
    d_98[i - 3136]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 98 := by omega
  have hr : i % 32 = i - 3136 := by omega
  rw [hq, hr]; rfl
private theorem get_d_99 (i : Nat) (h1 : 3168 ≤ i) (h2 : i < 3200) :
    d_99[i - 3168]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 99 := by omega
  have hr : i % 32 = i - 3168 := by omega
  rw [hq, hr]; rfl
private theorem get_d_100 (i : Nat) (h1 : 3200 ≤ i) (h2 : i < 3232) :
    d_100[i - 3200]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 100 := by omega
  have hr : i % 32 = i - 3200 := by omega
  rw [hq, hr]; rfl
private theorem get_d_101 (i : Nat) (h1 : 3232 ≤ i) (h2 : i < 3264) :
    d_101[i - 3232]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 101 := by omega
  have hr : i % 32 = i - 3232 := by omega
  rw [hq, hr]; rfl
private theorem get_d_102 (i : Nat) (h1 : 3264 ≤ i) (h2 : i < 3296) :
    d_102[i - 3264]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 102 := by omega
  have hr : i % 32 = i - 3264 := by omega
  rw [hq, hr]; rfl
private theorem get_d_103 (i : Nat) (h1 : 3296 ≤ i) (h2 : i < 3328) :
    d_103[i - 3296]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 103 := by omega
  have hr : i % 32 = i - 3296 := by omega
  rw [hq, hr]; rfl
private theorem get_d_104 (i : Nat) (h1 : 3328 ≤ i) (h2 : i < 3360) :
    d_104[i - 3328]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 104 := by omega
  have hr : i % 32 = i - 3328 := by omega
  rw [hq, hr]; rfl
private theorem get_d_105 (i : Nat) (h1 : 3360 ≤ i) (h2 : i < 3392) :
    d_105[i - 3360]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 105 := by omega
  have hr : i % 32 = i - 3360 := by omega
  rw [hq, hr]; rfl
private theorem get_d_106 (i : Nat) (h1 : 3392 ≤ i) (h2 : i < 3424) :
    d_106[i - 3392]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 106 := by omega
  have hr : i % 32 = i - 3392 := by omega
  rw [hq, hr]; rfl
private theorem get_d_107 (i : Nat) (h1 : 3424 ≤ i) (h2 : i < 3456) :
    d_107[i - 3424]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 107 := by omega
  have hr : i % 32 = i - 3424 := by omega
  rw [hq, hr]; rfl
private theorem get_d_108 (i : Nat) (h1 : 3456 ≤ i) (h2 : i < 3488) :
    d_108[i - 3456]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 108 := by omega
  have hr : i % 32 = i - 3456 := by omega
  rw [hq, hr]; rfl
private theorem get_d_109 (i : Nat) (h1 : 3488 ≤ i) (h2 : i < 3520) :
    d_109[i - 3488]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 109 := by omega
  have hr : i % 32 = i - 3488 := by omega
  rw [hq, hr]; rfl
private theorem get_d_110 (i : Nat) (h1 : 3520 ≤ i) (h2 : i < 3552) :
    d_110[i - 3520]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 110 := by omega
  have hr : i % 32 = i - 3520 := by omega
  rw [hq, hr]; rfl
private theorem get_d_111 (i : Nat) (h1 : 3552 ≤ i) (h2 : i < 3584) :
    d_111[i - 3552]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 111 := by omega
  have hr : i % 32 = i - 3552 := by omega
  rw [hq, hr]; rfl
private theorem get_d_112 (i : Nat) (h1 : 3584 ≤ i) (h2 : i < 3616) :
    d_112[i - 3584]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 112 := by omega
  have hr : i % 32 = i - 3584 := by omega
  rw [hq, hr]; rfl
private theorem get_d_113 (i : Nat) (h1 : 3616 ≤ i) (h2 : i < 3648) :
    d_113[i - 3616]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 113 := by omega
  have hr : i % 32 = i - 3616 := by omega
  rw [hq, hr]; rfl
private theorem get_d_114 (i : Nat) (h1 : 3648 ≤ i) (h2 : i < 3680) :
    d_114[i - 3648]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 114 := by omega
  have hr : i % 32 = i - 3648 := by omega
  rw [hq, hr]; rfl
private theorem get_d_115 (i : Nat) (h1 : 3680 ≤ i) (h2 : i < 3712) :
    d_115[i - 3680]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 115 := by omega
  have hr : i % 32 = i - 3680 := by omega
  rw [hq, hr]; rfl
private theorem get_d_116 (i : Nat) (h1 : 3712 ≤ i) (h2 : i < 3744) :
    d_116[i - 3712]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 116 := by omega
  have hr : i % 32 = i - 3712 := by omega
  rw [hq, hr]; rfl
private theorem get_d_117 (i : Nat) (h1 : 3744 ≤ i) (h2 : i < 3776) :
    d_117[i - 3744]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 117 := by omega
  have hr : i % 32 = i - 3744 := by omega
  rw [hq, hr]; rfl
private theorem get_d_118 (i : Nat) (h1 : 3776 ≤ i) (h2 : i < 3808) :
    d_118[i - 3776]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 118 := by omega
  have hr : i % 32 = i - 3776 := by omega
  rw [hq, hr]; rfl
private theorem get_d_119 (i : Nat) (h1 : 3808 ≤ i) (h2 : i < 3840) :
    d_119[i - 3808]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 119 := by omega
  have hr : i % 32 = i - 3808 := by omega
  rw [hq, hr]; rfl
private theorem get_d_120 (i : Nat) (h1 : 3840 ≤ i) (h2 : i < 3872) :
    d_120[i - 3840]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 120 := by omega
  have hr : i % 32 = i - 3840 := by omega
  rw [hq, hr]; rfl
private theorem get_d_121 (i : Nat) (h1 : 3872 ≤ i) (h2 : i < 3904) :
    d_121[i - 3872]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 121 := by omega
  have hr : i % 32 = i - 3872 := by omega
  rw [hq, hr]; rfl
private theorem get_d_122 (i : Nat) (h1 : 3904 ≤ i) (h2 : i < 3936) :
    d_122[i - 3904]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 122 := by omega
  have hr : i % 32 = i - 3904 := by omega
  rw [hq, hr]; rfl
private theorem get_d_123 (i : Nat) (h1 : 3936 ≤ i) (h2 : i < 3968) :
    d_123[i - 3936]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 123 := by omega
  have hr : i % 32 = i - 3936 := by omega
  rw [hq, hr]; rfl
private theorem get_d_124 (i : Nat) (h1 : 3968 ≤ i) (h2 : i < 4000) :
    d_124[i - 3968]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 124 := by omega
  have hr : i % 32 = i - 3968 := by omega
  rw [hq, hr]; rfl
private theorem get_d_125 (i : Nat) (h1 : 4000 ≤ i) (h2 : i < 4032) :
    d_125[i - 4000]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 125 := by omega
  have hr : i % 32 = i - 4000 := by omega
  rw [hq, hr]; rfl
private theorem get_d_126 (i : Nat) (h1 : 4032 ≤ i) (h2 : i < 4064) :
    d_126[i - 4032]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 126 := by omega
  have hr : i % 32 = i - 4032 := by omega
  rw [hq, hr]; rfl
private theorem get_d_127 (i : Nat) (h1 : 4064 ≤ i) (h2 : i < 4096) :
    d_127[i - 4064]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 127 := by omega
  have hr : i % 32 = i - 4064 := by omega
  rw [hq, hr]; rfl
private theorem get_d_128 (i : Nat) (h1 : 4096 ≤ i) (h2 : i < 4128) :
    d_128[i - 4096]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 128 := by omega
  have hr : i % 32 = i - 4096 := by omega
  rw [hq, hr]; rfl
private theorem get_d_129 (i : Nat) (h1 : 4128 ≤ i) (h2 : i < 4160) :
    d_129[i - 4128]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 129 := by omega
  have hr : i % 32 = i - 4128 := by omega
  rw [hq, hr]; rfl
private theorem get_d_130 (i : Nat) (h1 : 4160 ≤ i) (h2 : i < 4192) :
    d_130[i - 4160]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 130 := by omega
  have hr : i % 32 = i - 4160 := by omega
  rw [hq, hr]; rfl
private theorem get_d_131 (i : Nat) (h1 : 4192 ≤ i) (h2 : i < 4224) :
    d_131[i - 4192]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 131 := by omega
  have hr : i % 32 = i - 4192 := by omega
  rw [hq, hr]; rfl
private theorem get_d_132 (i : Nat) (h1 : 4224 ≤ i) (h2 : i < 4256) :
    d_132[i - 4224]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 132 := by omega
  have hr : i % 32 = i - 4224 := by omega
  rw [hq, hr]; rfl
private theorem get_d_133 (i : Nat) (h1 : 4256 ≤ i) (h2 : i < 4288) :
    d_133[i - 4256]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 133 := by omega
  have hr : i % 32 = i - 4256 := by omega
  rw [hq, hr]; rfl
private theorem get_d_134 (i : Nat) (h1 : 4288 ≤ i) (h2 : i < 4320) :
    d_134[i - 4288]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 134 := by omega
  have hr : i % 32 = i - 4288 := by omega
  rw [hq, hr]; rfl
private theorem get_d_135 (i : Nat) (h1 : 4320 ≤ i) (h2 : i < 4352) :
    d_135[i - 4320]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 135 := by omega
  have hr : i % 32 = i - 4320 := by omega
  rw [hq, hr]; rfl
private theorem get_d_136 (i : Nat) (h1 : 4352 ≤ i) (h2 : i < 4384) :
    d_136[i - 4352]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 136 := by omega
  have hr : i % 32 = i - 4352 := by omega
  rw [hq, hr]; rfl
private theorem get_d_137 (i : Nat) (h1 : 4384 ≤ i) (h2 : i < 4416) :
    d_137[i - 4384]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 137 := by omega
  have hr : i % 32 = i - 4384 := by omega
  rw [hq, hr]; rfl
private theorem get_d_138 (i : Nat) (h1 : 4416 ≤ i) (h2 : i < 4448) :
    d_138[i - 4416]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 138 := by omega
  have hr : i % 32 = i - 4416 := by omega
  rw [hq, hr]; rfl
private theorem get_d_139 (i : Nat) (h1 : 4448 ≤ i) (h2 : i < 4480) :
    d_139[i - 4448]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 139 := by omega
  have hr : i % 32 = i - 4448 := by omega
  rw [hq, hr]; rfl
private theorem get_d_140 (i : Nat) (h1 : 4480 ≤ i) (h2 : i < 4512) :
    d_140[i - 4480]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 140 := by omega
  have hr : i % 32 = i - 4480 := by omega
  rw [hq, hr]; rfl
private theorem get_d_141 (i : Nat) (h1 : 4512 ≤ i) (h2 : i < 4544) :
    d_141[i - 4512]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 141 := by omega
  have hr : i % 32 = i - 4512 := by omega
  rw [hq, hr]; rfl
private theorem get_d_142 (i : Nat) (h1 : 4544 ≤ i) (h2 : i < 4576) :
    d_142[i - 4544]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 142 := by omega
  have hr : i % 32 = i - 4544 := by omega
  rw [hq, hr]; rfl
private theorem get_d_143 (i : Nat) (h1 : 4576 ≤ i) (h2 : i < 4608) :
    d_143[i - 4576]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 143 := by omega
  have hr : i % 32 = i - 4576 := by omega
  rw [hq, hr]; rfl
private theorem get_d_144 (i : Nat) (h1 : 4608 ≤ i) (h2 : i < 4640) :
    d_144[i - 4608]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 144 := by omega
  have hr : i % 32 = i - 4608 := by omega
  rw [hq, hr]; rfl
private theorem get_d_145 (i : Nat) (h1 : 4640 ≤ i) (h2 : i < 4672) :
    d_145[i - 4640]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 145 := by omega
  have hr : i % 32 = i - 4640 := by omega
  rw [hq, hr]; rfl
private theorem get_d_146 (i : Nat) (h1 : 4672 ≤ i) (h2 : i < 4704) :
    d_146[i - 4672]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 146 := by omega
  have hr : i % 32 = i - 4672 := by omega
  rw [hq, hr]; rfl
private theorem get_d_147 (i : Nat) (h1 : 4704 ≤ i) (h2 : i < 4736) :
    d_147[i - 4704]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 147 := by omega
  have hr : i % 32 = i - 4704 := by omega
  rw [hq, hr]; rfl
private theorem get_d_148 (i : Nat) (h1 : 4736 ≤ i) (h2 : i < 4768) :
    d_148[i - 4736]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 148 := by omega
  have hr : i % 32 = i - 4736 := by omega
  rw [hq, hr]; rfl
private theorem get_d_149 (i : Nat) (h1 : 4768 ≤ i) (h2 : i < 4800) :
    d_149[i - 4768]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 149 := by omega
  have hr : i % 32 = i - 4768 := by omega
  rw [hq, hr]; rfl
private theorem get_d_150 (i : Nat) (h1 : 4800 ≤ i) (h2 : i < 4832) :
    d_150[i - 4800]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 150 := by omega
  have hr : i % 32 = i - 4800 := by omega
  rw [hq, hr]; rfl
private theorem get_d_151 (i : Nat) (h1 : 4832 ≤ i) (h2 : i < 4864) :
    d_151[i - 4832]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 151 := by omega
  have hr : i % 32 = i - 4832 := by omega
  rw [hq, hr]; rfl
private theorem get_d_152 (i : Nat) (h1 : 4864 ≤ i) (h2 : i < 4896) :
    d_152[i - 4864]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 152 := by omega
  have hr : i % 32 = i - 4864 := by omega
  rw [hq, hr]; rfl
private theorem get_d_153 (i : Nat) (h1 : 4896 ≤ i) (h2 : i < 4928) :
    d_153[i - 4896]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 153 := by omega
  have hr : i % 32 = i - 4896 := by omega
  rw [hq, hr]; rfl
private theorem get_d_154 (i : Nat) (h1 : 4928 ≤ i) (h2 : i < 4960) :
    d_154[i - 4928]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 154 := by omega
  have hr : i % 32 = i - 4928 := by omega
  rw [hq, hr]; rfl
private theorem get_d_155 (i : Nat) (h1 : 4960 ≤ i) (h2 : i < 4992) :
    d_155[i - 4960]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 155 := by omega
  have hr : i % 32 = i - 4960 := by omega
  rw [hq, hr]; rfl
private theorem get_d_156 (i : Nat) (h1 : 4992 ≤ i) (h2 : i < 5024) :
    d_156[i - 4992]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 156 := by omega
  have hr : i % 32 = i - 4992 := by omega
  rw [hq, hr]; rfl
private theorem get_d_157 (i : Nat) (h1 : 5024 ≤ i) (h2 : i < 5056) :
    d_157[i - 5024]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 157 := by omega
  have hr : i % 32 = i - 5024 := by omega
  rw [hq, hr]; rfl
private theorem get_d_158 (i : Nat) (h1 : 5056 ≤ i) (h2 : i < 5088) :
    d_158[i - 5056]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 158 := by omega
  have hr : i % 32 = i - 5056 := by omega
  rw [hq, hr]; rfl
private theorem get_d_159 (i : Nat) (h1 : 5088 ≤ i) (h2 : i < 5120) :
    d_159[i - 5088]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 159 := by omega
  have hr : i % 32 = i - 5088 := by omega
  rw [hq, hr]; rfl
private theorem get_d_160 (i : Nat) (h1 : 5120 ≤ i) (h2 : i < 5152) :
    d_160[i - 5120]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 160 := by omega
  have hr : i % 32 = i - 5120 := by omega
  rw [hq, hr]; rfl
private theorem get_d_161 (i : Nat) (h1 : 5152 ≤ i) (h2 : i < 5184) :
    d_161[i - 5152]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 161 := by omega
  have hr : i % 32 = i - 5152 := by omega
  rw [hq, hr]; rfl
private theorem get_d_162 (i : Nat) (h1 : 5184 ≤ i) (h2 : i < 5216) :
    d_162[i - 5184]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 162 := by omega
  have hr : i % 32 = i - 5184 := by omega
  rw [hq, hr]; rfl
private theorem get_d_163 (i : Nat) (h1 : 5216 ≤ i) (h2 : i < 5248) :
    d_163[i - 5216]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 163 := by omega
  have hr : i % 32 = i - 5216 := by omega
  rw [hq, hr]; rfl
private theorem get_d_164 (i : Nat) (h1 : 5248 ≤ i) (h2 : i < 5280) :
    d_164[i - 5248]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 164 := by omega
  have hr : i % 32 = i - 5248 := by omega
  rw [hq, hr]; rfl
private theorem get_d_165 (i : Nat) (h1 : 5280 ≤ i) (h2 : i < 5312) :
    d_165[i - 5280]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 165 := by omega
  have hr : i % 32 = i - 5280 := by omega
  rw [hq, hr]; rfl
private theorem get_d_166 (i : Nat) (h1 : 5312 ≤ i) (h2 : i < 5344) :
    d_166[i - 5312]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 166 := by omega
  have hr : i % 32 = i - 5312 := by omega
  rw [hq, hr]; rfl
private theorem get_d_167 (i : Nat) (h1 : 5344 ≤ i) (h2 : i < 5376) :
    d_167[i - 5344]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 167 := by omega
  have hr : i % 32 = i - 5344 := by omega
  rw [hq, hr]; rfl
private theorem get_d_168 (i : Nat) (h1 : 5376 ≤ i) (h2 : i < 5408) :
    d_168[i - 5376]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 168 := by omega
  have hr : i % 32 = i - 5376 := by omega
  rw [hq, hr]; rfl
private theorem get_d_169 (i : Nat) (h1 : 5408 ≤ i) (h2 : i < 5440) :
    d_169[i - 5408]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 169 := by omega
  have hr : i % 32 = i - 5408 := by omega
  rw [hq, hr]; rfl
private theorem get_d_170 (i : Nat) (h1 : 5440 ≤ i) (h2 : i < 5472) :
    d_170[i - 5440]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 170 := by omega
  have hr : i % 32 = i - 5440 := by omega
  rw [hq, hr]; rfl
private theorem get_d_171 (i : Nat) (h1 : 5472 ≤ i) (h2 : i < 5504) :
    d_171[i - 5472]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 171 := by omega
  have hr : i % 32 = i - 5472 := by omega
  rw [hq, hr]; rfl
private theorem get_d_172 (i : Nat) (h1 : 5504 ≤ i) (h2 : i < 5536) :
    d_172[i - 5504]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 172 := by omega
  have hr : i % 32 = i - 5504 := by omega
  rw [hq, hr]; rfl
private theorem get_d_173 (i : Nat) (h1 : 5536 ≤ i) (h2 : i < 5568) :
    d_173[i - 5536]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 173 := by omega
  have hr : i % 32 = i - 5536 := by omega
  rw [hq, hr]; rfl
private theorem get_d_174 (i : Nat) (h1 : 5568 ≤ i) (h2 : i < 5600) :
    d_174[i - 5568]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 174 := by omega
  have hr : i % 32 = i - 5568 := by omega
  rw [hq, hr]; rfl
private theorem get_d_175 (i : Nat) (h1 : 5600 ≤ i) (h2 : i < 5632) :
    d_175[i - 5600]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 175 := by omega
  have hr : i % 32 = i - 5600 := by omega
  rw [hq, hr]; rfl
private theorem get_d_176 (i : Nat) (h1 : 5632 ≤ i) (h2 : i < 5664) :
    d_176[i - 5632]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 176 := by omega
  have hr : i % 32 = i - 5632 := by omega
  rw [hq, hr]; rfl
private theorem get_d_177 (i : Nat) (h1 : 5664 ≤ i) (h2 : i < 5696) :
    d_177[i - 5664]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 177 := by omega
  have hr : i % 32 = i - 5664 := by omega
  rw [hq, hr]; rfl
private theorem get_d_178 (i : Nat) (h1 : 5696 ≤ i) (h2 : i < 5728) :
    d_178[i - 5696]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 178 := by omega
  have hr : i % 32 = i - 5696 := by omega
  rw [hq, hr]; rfl
private theorem get_d_179 (i : Nat) (h1 : 5728 ≤ i) (h2 : i < 5760) :
    d_179[i - 5728]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 179 := by omega
  have hr : i % 32 = i - 5728 := by omega
  rw [hq, hr]; rfl
private theorem get_d_180 (i : Nat) (h1 : 5760 ≤ i) (h2 : i < 5792) :
    d_180[i - 5760]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 180 := by omega
  have hr : i % 32 = i - 5760 := by omega
  rw [hq, hr]; rfl
private theorem get_d_181 (i : Nat) (h1 : 5792 ≤ i) (h2 : i < 5824) :
    d_181[i - 5792]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 181 := by omega
  have hr : i % 32 = i - 5792 := by omega
  rw [hq, hr]; rfl
private theorem get_d_182 (i : Nat) (h1 : 5824 ≤ i) (h2 : i < 5856) :
    d_182[i - 5824]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 182 := by omega
  have hr : i % 32 = i - 5824 := by omega
  rw [hq, hr]; rfl
private theorem get_d_183 (i : Nat) (h1 : 5856 ≤ i) (h2 : i < 5888) :
    d_183[i - 5856]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 183 := by omega
  have hr : i % 32 = i - 5856 := by omega
  rw [hq, hr]; rfl
private theorem get_d_184 (i : Nat) (h1 : 5888 ≤ i) (h2 : i < 5920) :
    d_184[i - 5888]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 184 := by omega
  have hr : i % 32 = i - 5888 := by omega
  rw [hq, hr]; rfl
private theorem get_d_185 (i : Nat) (h1 : 5920 ≤ i) (h2 : i < 5952) :
    d_185[i - 5920]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 185 := by omega
  have hr : i % 32 = i - 5920 := by omega
  rw [hq, hr]; rfl
private theorem get_d_186 (i : Nat) (h1 : 5952 ≤ i) (h2 : i < 5984) :
    d_186[i - 5952]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 186 := by omega
  have hr : i % 32 = i - 5952 := by omega
  rw [hq, hr]; rfl
private theorem get_d_187 (i : Nat) (h1 : 5984 ≤ i) (h2 : i < 6016) :
    d_187[i - 5984]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 187 := by omega
  have hr : i % 32 = i - 5984 := by omega
  rw [hq, hr]; rfl
private theorem get_d_188 (i : Nat) (h1 : 6016 ≤ i) (h2 : i < 6048) :
    d_188[i - 6016]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 188 := by omega
  have hr : i % 32 = i - 6016 := by omega
  rw [hq, hr]; rfl
private theorem get_d_189 (i : Nat) (h1 : 6048 ≤ i) (h2 : i < 6080) :
    d_189[i - 6048]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 189 := by omega
  have hr : i % 32 = i - 6048 := by omega
  rw [hq, hr]; rfl
private theorem get_d_190 (i : Nat) (h1 : 6080 ≤ i) (h2 : i < 6112) :
    d_190[i - 6080]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 190 := by omega
  have hr : i % 32 = i - 6080 := by omega
  rw [hq, hr]; rfl
private theorem get_d_191 (i : Nat) (h1 : 6112 ≤ i) (h2 : i < 6144) :
    d_191[i - 6112]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 191 := by omega
  have hr : i % 32 = i - 6112 := by omega
  rw [hq, hr]; rfl
private theorem get_d_192 (i : Nat) (h1 : 6144 ≤ i) (h2 : i < 6176) :
    d_192[i - 6144]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 192 := by omega
  have hr : i % 32 = i - 6144 := by omega
  rw [hq, hr]; rfl
private theorem get_d_193 (i : Nat) (h1 : 6176 ≤ i) (h2 : i < 6208) :
    d_193[i - 6176]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 193 := by omega
  have hr : i % 32 = i - 6176 := by omega
  rw [hq, hr]; rfl
private theorem get_d_194 (i : Nat) (h1 : 6208 ≤ i) (h2 : i < 6240) :
    d_194[i - 6208]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 194 := by omega
  have hr : i % 32 = i - 6208 := by omega
  rw [hq, hr]; rfl
private theorem get_d_195 (i : Nat) (h1 : 6240 ≤ i) (h2 : i < 6272) :
    d_195[i - 6240]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 195 := by omega
  have hr : i % 32 = i - 6240 := by omega
  rw [hq, hr]; rfl
private theorem get_d_196 (i : Nat) (h1 : 6272 ≤ i) (h2 : i < 6304) :
    d_196[i - 6272]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 196 := by omega
  have hr : i % 32 = i - 6272 := by omega
  rw [hq, hr]; rfl
private theorem get_d_197 (i : Nat) (h1 : 6304 ≤ i) (h2 : i < 6336) :
    d_197[i - 6304]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 197 := by omega
  have hr : i % 32 = i - 6304 := by omega
  rw [hq, hr]; rfl
private theorem get_d_198 (i : Nat) (h1 : 6336 ≤ i) (h2 : i < 6368) :
    d_198[i - 6336]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 198 := by omega
  have hr : i % 32 = i - 6336 := by omega
  rw [hq, hr]; rfl
private theorem get_d_199 (i : Nat) (h1 : 6368 ≤ i) (h2 : i < 6400) :
    d_199[i - 6368]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 199 := by omega
  have hr : i % 32 = i - 6368 := by omega
  rw [hq, hr]; rfl
private theorem get_d_200 (i : Nat) (h1 : 6400 ≤ i) (h2 : i < 6432) :
    d_200[i - 6400]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 200 := by omega
  have hr : i % 32 = i - 6400 := by omega
  rw [hq, hr]; rfl
private theorem get_d_201 (i : Nat) (h1 : 6432 ≤ i) (h2 : i < 6464) :
    d_201[i - 6432]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 201 := by omega
  have hr : i % 32 = i - 6432 := by omega
  rw [hq, hr]; rfl
private theorem get_d_202 (i : Nat) (h1 : 6464 ≤ i) (h2 : i < 6496) :
    d_202[i - 6464]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 202 := by omega
  have hr : i % 32 = i - 6464 := by omega
  rw [hq, hr]; rfl
private theorem get_d_203 (i : Nat) (h1 : 6496 ≤ i) (h2 : i < 6528) :
    d_203[i - 6496]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 203 := by omega
  have hr : i % 32 = i - 6496 := by omega
  rw [hq, hr]; rfl
private theorem get_d_204 (i : Nat) (h1 : 6528 ≤ i) (h2 : i < 6560) :
    d_204[i - 6528]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 204 := by omega
  have hr : i % 32 = i - 6528 := by omega
  rw [hq, hr]; rfl
private theorem get_d_205 (i : Nat) (h1 : 6560 ≤ i) (h2 : i < 6592) :
    d_205[i - 6560]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 205 := by omega
  have hr : i % 32 = i - 6560 := by omega
  rw [hq, hr]; rfl
private theorem get_d_206 (i : Nat) (h1 : 6592 ≤ i) (h2 : i < 6624) :
    d_206[i - 6592]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 206 := by omega
  have hr : i % 32 = i - 6592 := by omega
  rw [hq, hr]; rfl
private theorem get_d_207 (i : Nat) (h1 : 6624 ≤ i) (h2 : i < 6656) :
    d_207[i - 6624]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 207 := by omega
  have hr : i % 32 = i - 6624 := by omega
  rw [hq, hr]; rfl
private theorem get_d_208 (i : Nat) (h1 : 6656 ≤ i) (h2 : i < 6688) :
    d_208[i - 6656]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 208 := by omega
  have hr : i % 32 = i - 6656 := by omega
  rw [hq, hr]; rfl
private theorem get_d_209 (i : Nat) (h1 : 6688 ≤ i) (h2 : i < 6720) :
    d_209[i - 6688]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 209 := by omega
  have hr : i % 32 = i - 6688 := by omega
  rw [hq, hr]; rfl
private theorem get_d_210 (i : Nat) (h1 : 6720 ≤ i) (h2 : i < 6752) :
    d_210[i - 6720]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 210 := by omega
  have hr : i % 32 = i - 6720 := by omega
  rw [hq, hr]; rfl
private theorem get_d_211 (i : Nat) (h1 : 6752 ≤ i) (h2 : i < 6784) :
    d_211[i - 6752]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 211 := by omega
  have hr : i % 32 = i - 6752 := by omega
  rw [hq, hr]; rfl
private theorem get_d_212 (i : Nat) (h1 : 6784 ≤ i) (h2 : i < 6816) :
    d_212[i - 6784]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 212 := by omega
  have hr : i % 32 = i - 6784 := by omega
  rw [hq, hr]; rfl
private theorem get_d_213 (i : Nat) (h1 : 6816 ≤ i) (h2 : i < 6848) :
    d_213[i - 6816]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 213 := by omega
  have hr : i % 32 = i - 6816 := by omega
  rw [hq, hr]; rfl
private theorem get_d_214 (i : Nat) (h1 : 6848 ≤ i) (h2 : i < 6880) :
    d_214[i - 6848]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 214 := by omega
  have hr : i % 32 = i - 6848 := by omega
  rw [hq, hr]; rfl
private theorem get_d_215 (i : Nat) (h1 : 6880 ≤ i) (h2 : i < 6912) :
    d_215[i - 6880]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 215 := by omega
  have hr : i % 32 = i - 6880 := by omega
  rw [hq, hr]; rfl
private theorem get_d_216 (i : Nat) (h1 : 6912 ≤ i) (h2 : i < 6944) :
    d_216[i - 6912]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 216 := by omega
  have hr : i % 32 = i - 6912 := by omega
  rw [hq, hr]; rfl
private theorem get_d_217 (i : Nat) (h1 : 6944 ≤ i) (h2 : i < 6976) :
    d_217[i - 6944]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 217 := by omega
  have hr : i % 32 = i - 6944 := by omega
  rw [hq, hr]; rfl
private theorem get_d_218 (i : Nat) (h1 : 6976 ≤ i) (h2 : i < 7008) :
    d_218[i - 6976]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 218 := by omega
  have hr : i % 32 = i - 6976 := by omega
  rw [hq, hr]; rfl
private theorem get_d_219 (i : Nat) (h1 : 7008 ≤ i) (h2 : i < 7040) :
    d_219[i - 7008]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 219 := by omega
  have hr : i % 32 = i - 7008 := by omega
  rw [hq, hr]; rfl
private theorem get_d_220 (i : Nat) (h1 : 7040 ≤ i) (h2 : i < 7072) :
    d_220[i - 7040]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 220 := by omega
  have hr : i % 32 = i - 7040 := by omega
  rw [hq, hr]; rfl
private theorem get_d_221 (i : Nat) (h1 : 7072 ≤ i) (h2 : i < 7104) :
    d_221[i - 7072]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 221 := by omega
  have hr : i % 32 = i - 7072 := by omega
  rw [hq, hr]; rfl
private theorem get_d_222 (i : Nat) (h1 : 7104 ≤ i) (h2 : i < 7136) :
    d_222[i - 7104]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 222 := by omega
  have hr : i % 32 = i - 7104 := by omega
  rw [hq, hr]; rfl
private theorem get_d_223 (i : Nat) (h1 : 7136 ≤ i) (h2 : i < 7168) :
    d_223[i - 7136]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 223 := by omega
  have hr : i % 32 = i - 7136 := by omega
  rw [hq, hr]; rfl
private theorem get_d_224 (i : Nat) (h1 : 7168 ≤ i) (h2 : i < 7200) :
    d_224[i - 7168]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 224 := by omega
  have hr : i % 32 = i - 7168 := by omega
  rw [hq, hr]; rfl
private theorem get_d_225 (i : Nat) (h1 : 7200 ≤ i) (h2 : i < 7232) :
    d_225[i - 7200]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 225 := by omega
  have hr : i % 32 = i - 7200 := by omega
  rw [hq, hr]; rfl
private theorem get_d_226 (i : Nat) (h1 : 7232 ≤ i) (h2 : i < 7264) :
    d_226[i - 7232]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 226 := by omega
  have hr : i % 32 = i - 7232 := by omega
  rw [hq, hr]; rfl
private theorem get_d_227 (i : Nat) (h1 : 7264 ≤ i) (h2 : i < 7296) :
    d_227[i - 7264]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 227 := by omega
  have hr : i % 32 = i - 7264 := by omega
  rw [hq, hr]; rfl
private theorem get_d_228 (i : Nat) (h1 : 7296 ≤ i) (h2 : i < 7328) :
    d_228[i - 7296]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 228 := by omega
  have hr : i % 32 = i - 7296 := by omega
  rw [hq, hr]; rfl
private theorem get_d_229 (i : Nat) (h1 : 7328 ≤ i) (h2 : i < 7360) :
    d_229[i - 7328]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 229 := by omega
  have hr : i % 32 = i - 7328 := by omega
  rw [hq, hr]; rfl
private theorem get_d_230 (i : Nat) (h1 : 7360 ≤ i) (h2 : i < 7392) :
    d_230[i - 7360]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 230 := by omega
  have hr : i % 32 = i - 7360 := by omega
  rw [hq, hr]; rfl
private theorem get_d_231 (i : Nat) (h1 : 7392 ≤ i) (h2 : i < 7424) :
    d_231[i - 7392]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 231 := by omega
  have hr : i % 32 = i - 7392 := by omega
  rw [hq, hr]; rfl
private theorem get_d_232 (i : Nat) (h1 : 7424 ≤ i) (h2 : i < 7456) :
    d_232[i - 7424]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 232 := by omega
  have hr : i % 32 = i - 7424 := by omega
  rw [hq, hr]; rfl
private theorem get_d_233 (i : Nat) (h1 : 7456 ≤ i) (h2 : i < 7488) :
    d_233[i - 7456]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 233 := by omega
  have hr : i % 32 = i - 7456 := by omega
  rw [hq, hr]; rfl
private theorem get_d_234 (i : Nat) (h1 : 7488 ≤ i) (h2 : i < 7520) :
    d_234[i - 7488]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 234 := by omega
  have hr : i % 32 = i - 7488 := by omega
  rw [hq, hr]; rfl
private theorem get_d_235 (i : Nat) (h1 : 7520 ≤ i) (h2 : i < 7552) :
    d_235[i - 7520]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 235 := by omega
  have hr : i % 32 = i - 7520 := by omega
  rw [hq, hr]; rfl
private theorem get_d_236 (i : Nat) (h1 : 7552 ≤ i) (h2 : i < 7584) :
    d_236[i - 7552]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 236 := by omega
  have hr : i % 32 = i - 7552 := by omega
  rw [hq, hr]; rfl
private theorem get_d_237 (i : Nat) (h1 : 7584 ≤ i) (h2 : i < 7616) :
    d_237[i - 7584]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 237 := by omega
  have hr : i % 32 = i - 7584 := by omega
  rw [hq, hr]; rfl
private theorem get_d_238 (i : Nat) (h1 : 7616 ≤ i) (h2 : i < 7648) :
    d_238[i - 7616]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 238 := by omega
  have hr : i % 32 = i - 7616 := by omega
  rw [hq, hr]; rfl
private theorem get_d_239 (i : Nat) (h1 : 7648 ≤ i) (h2 : i < 7680) :
    d_239[i - 7648]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 239 := by omega
  have hr : i % 32 = i - 7648 := by omega
  rw [hq, hr]; rfl
private theorem get_d_240 (i : Nat) (h1 : 7680 ≤ i) (h2 : i < 7712) :
    d_240[i - 7680]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 240 := by omega
  have hr : i % 32 = i - 7680 := by omega
  rw [hq, hr]; rfl
private theorem get_d_241 (i : Nat) (h1 : 7712 ≤ i) (h2 : i < 7744) :
    d_241[i - 7712]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 241 := by omega
  have hr : i % 32 = i - 7712 := by omega
  rw [hq, hr]; rfl
private theorem get_d_242 (i : Nat) (h1 : 7744 ≤ i) (h2 : i < 7776) :
    d_242[i - 7744]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 242 := by omega
  have hr : i % 32 = i - 7744 := by omega
  rw [hq, hr]; rfl
private theorem get_d_243 (i : Nat) (h1 : 7776 ≤ i) (h2 : i < 7808) :
    d_243[i - 7776]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 243 := by omega
  have hr : i % 32 = i - 7776 := by omega
  rw [hq, hr]; rfl
private theorem get_d_244 (i : Nat) (h1 : 7808 ≤ i) (h2 : i < 7840) :
    d_244[i - 7808]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 244 := by omega
  have hr : i % 32 = i - 7808 := by omega
  rw [hq, hr]; rfl
private theorem get_d_245 (i : Nat) (h1 : 7840 ≤ i) (h2 : i < 7872) :
    d_245[i - 7840]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 245 := by omega
  have hr : i % 32 = i - 7840 := by omega
  rw [hq, hr]; rfl
private theorem get_d_246 (i : Nat) (h1 : 7872 ≤ i) (h2 : i < 7904) :
    d_246[i - 7872]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 246 := by omega
  have hr : i % 32 = i - 7872 := by omega
  rw [hq, hr]; rfl
private theorem get_d_247 (i : Nat) (h1 : 7904 ≤ i) (h2 : i < 7936) :
    d_247[i - 7904]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 247 := by omega
  have hr : i % 32 = i - 7904 := by omega
  rw [hq, hr]; rfl
private theorem get_d_248 (i : Nat) (h1 : 7936 ≤ i) (h2 : i < 7968) :
    d_248[i - 7936]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 248 := by omega
  have hr : i % 32 = i - 7936 := by omega
  rw [hq, hr]; rfl
private theorem get_d_249 (i : Nat) (h1 : 7968 ≤ i) (h2 : i < 8000) :
    d_249[i - 7968]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 249 := by omega
  have hr : i % 32 = i - 7968 := by omega
  rw [hq, hr]; rfl
private theorem get_d_250 (i : Nat) (h1 : 8000 ≤ i) (h2 : i < 8032) :
    d_250[i - 8000]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 250 := by omega
  have hr : i % 32 = i - 8000 := by omega
  rw [hq, hr]; rfl
private theorem get_d_251 (i : Nat) (h1 : 8032 ≤ i) (h2 : i < 8064) :
    d_251[i - 8032]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 251 := by omega
  have hr : i % 32 = i - 8032 := by omega
  rw [hq, hr]; rfl
private theorem get_d_252 (i : Nat) (h1 : 8064 ≤ i) (h2 : i < 8096) :
    d_252[i - 8064]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 252 := by omega
  have hr : i % 32 = i - 8064 := by omega
  rw [hq, hr]; rfl
private theorem get_d_253 (i : Nat) (h1 : 8096 ≤ i) (h2 : i < 8128) :
    d_253[i - 8096]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 253 := by omega
  have hr : i % 32 = i - 8096 := by omega
  rw [hq, hr]; rfl
private theorem get_d_254 (i : Nat) (h1 : 8128 ≤ i) (h2 : i < 8160) :
    d_254[i - 8128]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 254 := by omega
  have hr : i % 32 = i - 8128 := by omega
  rw [hq, hr]; rfl
private theorem get_d_255 (i : Nat) (h1 : 8160 ≤ i) (h2 : i < 8192) :
    d_255[i - 8160]? = (getDataChunk (i / 32))[i % 32]? := by
  have hq : i / 32 = 255 := by omega
  have hr : i % 32 = i - 8160 := by omega
  rw [hq, hr]; rfl
private abbrev dj_0_0 : List Nat := RiscvArtifact.data_join_0_0
private theorem dj_0_0_len : dj_0_0.length = 64 := by
  show (d_0 ++ d_1).length = 64; rw [List.length_append, d_0_len, d_1_len]
private theorem get_dj_0_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 64) :
    dj_0_0[i - 0]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 32
  · rw [show dj_0_0 = d_0 ++ d_1 from rfl, list_getElem?_append_left _ _ _ (by rw [d_0_len]; omega)]
    exact get_d_0 i h1 hlt
  · rw [show dj_0_0 = d_0 ++ d_1 from rfl, list_getElem?_append_right _ _ _ (by rw [d_0_len]; omega),
        show i - 0 - d_0.length = i - 32 by rw [d_0_len]; omega]
    exact get_d_1 i (by omega) h2
private abbrev dj_0_1 : List Nat := RiscvArtifact.data_join_0_1
private theorem dj_0_1_len : dj_0_1.length = 64 := by
  show (d_2 ++ d_3).length = 64; rw [List.length_append, d_2_len, d_3_len]
private theorem get_dj_0_1 (i : Nat) (h1 : 64 ≤ i) (h2 : i < 128) :
    dj_0_1[i - 64]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 96
  · rw [show dj_0_1 = d_2 ++ d_3 from rfl, list_getElem?_append_left _ _ _ (by rw [d_2_len]; omega)]
    exact get_d_2 i h1 hlt
  · rw [show dj_0_1 = d_2 ++ d_3 from rfl, list_getElem?_append_right _ _ _ (by rw [d_2_len]; omega),
        show i - 64 - d_2.length = i - 96 by rw [d_2_len]; omega]
    exact get_d_3 i (by omega) h2
private abbrev dj_0_2 : List Nat := RiscvArtifact.data_join_0_2
private theorem dj_0_2_len : dj_0_2.length = 64 := by
  show (d_4 ++ d_5).length = 64; rw [List.length_append, d_4_len, d_5_len]
private theorem get_dj_0_2 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 192) :
    dj_0_2[i - 128]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 160
  · rw [show dj_0_2 = d_4 ++ d_5 from rfl, list_getElem?_append_left _ _ _ (by rw [d_4_len]; omega)]
    exact get_d_4 i h1 hlt
  · rw [show dj_0_2 = d_4 ++ d_5 from rfl, list_getElem?_append_right _ _ _ (by rw [d_4_len]; omega),
        show i - 128 - d_4.length = i - 160 by rw [d_4_len]; omega]
    exact get_d_5 i (by omega) h2
private abbrev dj_0_3 : List Nat := RiscvArtifact.data_join_0_3
private theorem dj_0_3_len : dj_0_3.length = 64 := by
  show (d_6 ++ d_7).length = 64; rw [List.length_append, d_6_len, d_7_len]
private theorem get_dj_0_3 (i : Nat) (h1 : 192 ≤ i) (h2 : i < 256) :
    dj_0_3[i - 192]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 224
  · rw [show dj_0_3 = d_6 ++ d_7 from rfl, list_getElem?_append_left _ _ _ (by rw [d_6_len]; omega)]
    exact get_d_6 i h1 hlt
  · rw [show dj_0_3 = d_6 ++ d_7 from rfl, list_getElem?_append_right _ _ _ (by rw [d_6_len]; omega),
        show i - 192 - d_6.length = i - 224 by rw [d_6_len]; omega]
    exact get_d_7 i (by omega) h2
private abbrev dj_0_4 : List Nat := RiscvArtifact.data_join_0_4
private theorem dj_0_4_len : dj_0_4.length = 64 := by
  show (d_8 ++ d_9).length = 64; rw [List.length_append, d_8_len, d_9_len]
private theorem get_dj_0_4 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 320) :
    dj_0_4[i - 256]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 288
  · rw [show dj_0_4 = d_8 ++ d_9 from rfl, list_getElem?_append_left _ _ _ (by rw [d_8_len]; omega)]
    exact get_d_8 i h1 hlt
  · rw [show dj_0_4 = d_8 ++ d_9 from rfl, list_getElem?_append_right _ _ _ (by rw [d_8_len]; omega),
        show i - 256 - d_8.length = i - 288 by rw [d_8_len]; omega]
    exact get_d_9 i (by omega) h2
private abbrev dj_0_5 : List Nat := RiscvArtifact.data_join_0_5
private theorem dj_0_5_len : dj_0_5.length = 64 := by
  show (d_10 ++ d_11).length = 64; rw [List.length_append, d_10_len, d_11_len]
private theorem get_dj_0_5 (i : Nat) (h1 : 320 ≤ i) (h2 : i < 384) :
    dj_0_5[i - 320]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 352
  · rw [show dj_0_5 = d_10 ++ d_11 from rfl, list_getElem?_append_left _ _ _ (by rw [d_10_len]; omega)]
    exact get_d_10 i h1 hlt
  · rw [show dj_0_5 = d_10 ++ d_11 from rfl, list_getElem?_append_right _ _ _ (by rw [d_10_len]; omega),
        show i - 320 - d_10.length = i - 352 by rw [d_10_len]; omega]
    exact get_d_11 i (by omega) h2
private abbrev dj_0_6 : List Nat := RiscvArtifact.data_join_0_6
private theorem dj_0_6_len : dj_0_6.length = 64 := by
  show (d_12 ++ d_13).length = 64; rw [List.length_append, d_12_len, d_13_len]
private theorem get_dj_0_6 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 448) :
    dj_0_6[i - 384]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 416
  · rw [show dj_0_6 = d_12 ++ d_13 from rfl, list_getElem?_append_left _ _ _ (by rw [d_12_len]; omega)]
    exact get_d_12 i h1 hlt
  · rw [show dj_0_6 = d_12 ++ d_13 from rfl, list_getElem?_append_right _ _ _ (by rw [d_12_len]; omega),
        show i - 384 - d_12.length = i - 416 by rw [d_12_len]; omega]
    exact get_d_13 i (by omega) h2
private abbrev dj_0_7 : List Nat := RiscvArtifact.data_join_0_7
private theorem dj_0_7_len : dj_0_7.length = 64 := by
  show (d_14 ++ d_15).length = 64; rw [List.length_append, d_14_len, d_15_len]
private theorem get_dj_0_7 (i : Nat) (h1 : 448 ≤ i) (h2 : i < 512) :
    dj_0_7[i - 448]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 480
  · rw [show dj_0_7 = d_14 ++ d_15 from rfl, list_getElem?_append_left _ _ _ (by rw [d_14_len]; omega)]
    exact get_d_14 i h1 hlt
  · rw [show dj_0_7 = d_14 ++ d_15 from rfl, list_getElem?_append_right _ _ _ (by rw [d_14_len]; omega),
        show i - 448 - d_14.length = i - 480 by rw [d_14_len]; omega]
    exact get_d_15 i (by omega) h2
private abbrev dj_0_8 : List Nat := RiscvArtifact.data_join_0_8
private theorem dj_0_8_len : dj_0_8.length = 64 := by
  show (d_16 ++ d_17).length = 64; rw [List.length_append, d_16_len, d_17_len]
private theorem get_dj_0_8 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 576) :
    dj_0_8[i - 512]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 544
  · rw [show dj_0_8 = d_16 ++ d_17 from rfl, list_getElem?_append_left _ _ _ (by rw [d_16_len]; omega)]
    exact get_d_16 i h1 hlt
  · rw [show dj_0_8 = d_16 ++ d_17 from rfl, list_getElem?_append_right _ _ _ (by rw [d_16_len]; omega),
        show i - 512 - d_16.length = i - 544 by rw [d_16_len]; omega]
    exact get_d_17 i (by omega) h2
private abbrev dj_0_9 : List Nat := RiscvArtifact.data_join_0_9
private theorem dj_0_9_len : dj_0_9.length = 64 := by
  show (d_18 ++ d_19).length = 64; rw [List.length_append, d_18_len, d_19_len]
private theorem get_dj_0_9 (i : Nat) (h1 : 576 ≤ i) (h2 : i < 640) :
    dj_0_9[i - 576]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 608
  · rw [show dj_0_9 = d_18 ++ d_19 from rfl, list_getElem?_append_left _ _ _ (by rw [d_18_len]; omega)]
    exact get_d_18 i h1 hlt
  · rw [show dj_0_9 = d_18 ++ d_19 from rfl, list_getElem?_append_right _ _ _ (by rw [d_18_len]; omega),
        show i - 576 - d_18.length = i - 608 by rw [d_18_len]; omega]
    exact get_d_19 i (by omega) h2
private abbrev dj_0_10 : List Nat := RiscvArtifact.data_join_0_10
private theorem dj_0_10_len : dj_0_10.length = 64 := by
  show (d_20 ++ d_21).length = 64; rw [List.length_append, d_20_len, d_21_len]
private theorem get_dj_0_10 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 704) :
    dj_0_10[i - 640]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 672
  · rw [show dj_0_10 = d_20 ++ d_21 from rfl, list_getElem?_append_left _ _ _ (by rw [d_20_len]; omega)]
    exact get_d_20 i h1 hlt
  · rw [show dj_0_10 = d_20 ++ d_21 from rfl, list_getElem?_append_right _ _ _ (by rw [d_20_len]; omega),
        show i - 640 - d_20.length = i - 672 by rw [d_20_len]; omega]
    exact get_d_21 i (by omega) h2
private abbrev dj_0_11 : List Nat := RiscvArtifact.data_join_0_11
private theorem dj_0_11_len : dj_0_11.length = 64 := by
  show (d_22 ++ d_23).length = 64; rw [List.length_append, d_22_len, d_23_len]
private theorem get_dj_0_11 (i : Nat) (h1 : 704 ≤ i) (h2 : i < 768) :
    dj_0_11[i - 704]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 736
  · rw [show dj_0_11 = d_22 ++ d_23 from rfl, list_getElem?_append_left _ _ _ (by rw [d_22_len]; omega)]
    exact get_d_22 i h1 hlt
  · rw [show dj_0_11 = d_22 ++ d_23 from rfl, list_getElem?_append_right _ _ _ (by rw [d_22_len]; omega),
        show i - 704 - d_22.length = i - 736 by rw [d_22_len]; omega]
    exact get_d_23 i (by omega) h2
private abbrev dj_0_12 : List Nat := RiscvArtifact.data_join_0_12
private theorem dj_0_12_len : dj_0_12.length = 64 := by
  show (d_24 ++ d_25).length = 64; rw [List.length_append, d_24_len, d_25_len]
private theorem get_dj_0_12 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 832) :
    dj_0_12[i - 768]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 800
  · rw [show dj_0_12 = d_24 ++ d_25 from rfl, list_getElem?_append_left _ _ _ (by rw [d_24_len]; omega)]
    exact get_d_24 i h1 hlt
  · rw [show dj_0_12 = d_24 ++ d_25 from rfl, list_getElem?_append_right _ _ _ (by rw [d_24_len]; omega),
        show i - 768 - d_24.length = i - 800 by rw [d_24_len]; omega]
    exact get_d_25 i (by omega) h2
private abbrev dj_0_13 : List Nat := RiscvArtifact.data_join_0_13
private theorem dj_0_13_len : dj_0_13.length = 64 := by
  show (d_26 ++ d_27).length = 64; rw [List.length_append, d_26_len, d_27_len]
private theorem get_dj_0_13 (i : Nat) (h1 : 832 ≤ i) (h2 : i < 896) :
    dj_0_13[i - 832]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 864
  · rw [show dj_0_13 = d_26 ++ d_27 from rfl, list_getElem?_append_left _ _ _ (by rw [d_26_len]; omega)]
    exact get_d_26 i h1 hlt
  · rw [show dj_0_13 = d_26 ++ d_27 from rfl, list_getElem?_append_right _ _ _ (by rw [d_26_len]; omega),
        show i - 832 - d_26.length = i - 864 by rw [d_26_len]; omega]
    exact get_d_27 i (by omega) h2
private abbrev dj_0_14 : List Nat := RiscvArtifact.data_join_0_14
private theorem dj_0_14_len : dj_0_14.length = 64 := by
  show (d_28 ++ d_29).length = 64; rw [List.length_append, d_28_len, d_29_len]
private theorem get_dj_0_14 (i : Nat) (h1 : 896 ≤ i) (h2 : i < 960) :
    dj_0_14[i - 896]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 928
  · rw [show dj_0_14 = d_28 ++ d_29 from rfl, list_getElem?_append_left _ _ _ (by rw [d_28_len]; omega)]
    exact get_d_28 i h1 hlt
  · rw [show dj_0_14 = d_28 ++ d_29 from rfl, list_getElem?_append_right _ _ _ (by rw [d_28_len]; omega),
        show i - 896 - d_28.length = i - 928 by rw [d_28_len]; omega]
    exact get_d_29 i (by omega) h2
private abbrev dj_0_15 : List Nat := RiscvArtifact.data_join_0_15
private theorem dj_0_15_len : dj_0_15.length = 64 := by
  show (d_30 ++ d_31).length = 64; rw [List.length_append, d_30_len, d_31_len]
private theorem get_dj_0_15 (i : Nat) (h1 : 960 ≤ i) (h2 : i < 1024) :
    dj_0_15[i - 960]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 992
  · rw [show dj_0_15 = d_30 ++ d_31 from rfl, list_getElem?_append_left _ _ _ (by rw [d_30_len]; omega)]
    exact get_d_30 i h1 hlt
  · rw [show dj_0_15 = d_30 ++ d_31 from rfl, list_getElem?_append_right _ _ _ (by rw [d_30_len]; omega),
        show i - 960 - d_30.length = i - 992 by rw [d_30_len]; omega]
    exact get_d_31 i (by omega) h2
private abbrev dj_0_16 : List Nat := RiscvArtifact.data_join_0_16
private theorem dj_0_16_len : dj_0_16.length = 64 := by
  show (d_32 ++ d_33).length = 64; rw [List.length_append, d_32_len, d_33_len]
private theorem get_dj_0_16 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1088) :
    dj_0_16[i - 1024]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1056
  · rw [show dj_0_16 = d_32 ++ d_33 from rfl, list_getElem?_append_left _ _ _ (by rw [d_32_len]; omega)]
    exact get_d_32 i h1 hlt
  · rw [show dj_0_16 = d_32 ++ d_33 from rfl, list_getElem?_append_right _ _ _ (by rw [d_32_len]; omega),
        show i - 1024 - d_32.length = i - 1056 by rw [d_32_len]; omega]
    exact get_d_33 i (by omega) h2
private abbrev dj_0_17 : List Nat := RiscvArtifact.data_join_0_17
private theorem dj_0_17_len : dj_0_17.length = 64 := by
  show (d_34 ++ d_35).length = 64; rw [List.length_append, d_34_len, d_35_len]
private theorem get_dj_0_17 (i : Nat) (h1 : 1088 ≤ i) (h2 : i < 1152) :
    dj_0_17[i - 1088]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1120
  · rw [show dj_0_17 = d_34 ++ d_35 from rfl, list_getElem?_append_left _ _ _ (by rw [d_34_len]; omega)]
    exact get_d_34 i h1 hlt
  · rw [show dj_0_17 = d_34 ++ d_35 from rfl, list_getElem?_append_right _ _ _ (by rw [d_34_len]; omega),
        show i - 1088 - d_34.length = i - 1120 by rw [d_34_len]; omega]
    exact get_d_35 i (by omega) h2
private abbrev dj_0_18 : List Nat := RiscvArtifact.data_join_0_18
private theorem dj_0_18_len : dj_0_18.length = 64 := by
  show (d_36 ++ d_37).length = 64; rw [List.length_append, d_36_len, d_37_len]
private theorem get_dj_0_18 (i : Nat) (h1 : 1152 ≤ i) (h2 : i < 1216) :
    dj_0_18[i - 1152]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1184
  · rw [show dj_0_18 = d_36 ++ d_37 from rfl, list_getElem?_append_left _ _ _ (by rw [d_36_len]; omega)]
    exact get_d_36 i h1 hlt
  · rw [show dj_0_18 = d_36 ++ d_37 from rfl, list_getElem?_append_right _ _ _ (by rw [d_36_len]; omega),
        show i - 1152 - d_36.length = i - 1184 by rw [d_36_len]; omega]
    exact get_d_37 i (by omega) h2
private abbrev dj_0_19 : List Nat := RiscvArtifact.data_join_0_19
private theorem dj_0_19_len : dj_0_19.length = 64 := by
  show (d_38 ++ d_39).length = 64; rw [List.length_append, d_38_len, d_39_len]
private theorem get_dj_0_19 (i : Nat) (h1 : 1216 ≤ i) (h2 : i < 1280) :
    dj_0_19[i - 1216]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1248
  · rw [show dj_0_19 = d_38 ++ d_39 from rfl, list_getElem?_append_left _ _ _ (by rw [d_38_len]; omega)]
    exact get_d_38 i h1 hlt
  · rw [show dj_0_19 = d_38 ++ d_39 from rfl, list_getElem?_append_right _ _ _ (by rw [d_38_len]; omega),
        show i - 1216 - d_38.length = i - 1248 by rw [d_38_len]; omega]
    exact get_d_39 i (by omega) h2
private abbrev dj_0_20 : List Nat := RiscvArtifact.data_join_0_20
private theorem dj_0_20_len : dj_0_20.length = 64 := by
  show (d_40 ++ d_41).length = 64; rw [List.length_append, d_40_len, d_41_len]
private theorem get_dj_0_20 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1344) :
    dj_0_20[i - 1280]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1312
  · rw [show dj_0_20 = d_40 ++ d_41 from rfl, list_getElem?_append_left _ _ _ (by rw [d_40_len]; omega)]
    exact get_d_40 i h1 hlt
  · rw [show dj_0_20 = d_40 ++ d_41 from rfl, list_getElem?_append_right _ _ _ (by rw [d_40_len]; omega),
        show i - 1280 - d_40.length = i - 1312 by rw [d_40_len]; omega]
    exact get_d_41 i (by omega) h2
private abbrev dj_0_21 : List Nat := RiscvArtifact.data_join_0_21
private theorem dj_0_21_len : dj_0_21.length = 64 := by
  show (d_42 ++ d_43).length = 64; rw [List.length_append, d_42_len, d_43_len]
private theorem get_dj_0_21 (i : Nat) (h1 : 1344 ≤ i) (h2 : i < 1408) :
    dj_0_21[i - 1344]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1376
  · rw [show dj_0_21 = d_42 ++ d_43 from rfl, list_getElem?_append_left _ _ _ (by rw [d_42_len]; omega)]
    exact get_d_42 i h1 hlt
  · rw [show dj_0_21 = d_42 ++ d_43 from rfl, list_getElem?_append_right _ _ _ (by rw [d_42_len]; omega),
        show i - 1344 - d_42.length = i - 1376 by rw [d_42_len]; omega]
    exact get_d_43 i (by omega) h2
private abbrev dj_0_22 : List Nat := RiscvArtifact.data_join_0_22
private theorem dj_0_22_len : dj_0_22.length = 64 := by
  show (d_44 ++ d_45).length = 64; rw [List.length_append, d_44_len, d_45_len]
private theorem get_dj_0_22 (i : Nat) (h1 : 1408 ≤ i) (h2 : i < 1472) :
    dj_0_22[i - 1408]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1440
  · rw [show dj_0_22 = d_44 ++ d_45 from rfl, list_getElem?_append_left _ _ _ (by rw [d_44_len]; omega)]
    exact get_d_44 i h1 hlt
  · rw [show dj_0_22 = d_44 ++ d_45 from rfl, list_getElem?_append_right _ _ _ (by rw [d_44_len]; omega),
        show i - 1408 - d_44.length = i - 1440 by rw [d_44_len]; omega]
    exact get_d_45 i (by omega) h2
private abbrev dj_0_23 : List Nat := RiscvArtifact.data_join_0_23
private theorem dj_0_23_len : dj_0_23.length = 64 := by
  show (d_46 ++ d_47).length = 64; rw [List.length_append, d_46_len, d_47_len]
private theorem get_dj_0_23 (i : Nat) (h1 : 1472 ≤ i) (h2 : i < 1536) :
    dj_0_23[i - 1472]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1504
  · rw [show dj_0_23 = d_46 ++ d_47 from rfl, list_getElem?_append_left _ _ _ (by rw [d_46_len]; omega)]
    exact get_d_46 i h1 hlt
  · rw [show dj_0_23 = d_46 ++ d_47 from rfl, list_getElem?_append_right _ _ _ (by rw [d_46_len]; omega),
        show i - 1472 - d_46.length = i - 1504 by rw [d_46_len]; omega]
    exact get_d_47 i (by omega) h2
private abbrev dj_0_24 : List Nat := RiscvArtifact.data_join_0_24
private theorem dj_0_24_len : dj_0_24.length = 64 := by
  show (d_48 ++ d_49).length = 64; rw [List.length_append, d_48_len, d_49_len]
private theorem get_dj_0_24 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1600) :
    dj_0_24[i - 1536]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1568
  · rw [show dj_0_24 = d_48 ++ d_49 from rfl, list_getElem?_append_left _ _ _ (by rw [d_48_len]; omega)]
    exact get_d_48 i h1 hlt
  · rw [show dj_0_24 = d_48 ++ d_49 from rfl, list_getElem?_append_right _ _ _ (by rw [d_48_len]; omega),
        show i - 1536 - d_48.length = i - 1568 by rw [d_48_len]; omega]
    exact get_d_49 i (by omega) h2
private abbrev dj_0_25 : List Nat := RiscvArtifact.data_join_0_25
private theorem dj_0_25_len : dj_0_25.length = 64 := by
  show (d_50 ++ d_51).length = 64; rw [List.length_append, d_50_len, d_51_len]
private theorem get_dj_0_25 (i : Nat) (h1 : 1600 ≤ i) (h2 : i < 1664) :
    dj_0_25[i - 1600]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1632
  · rw [show dj_0_25 = d_50 ++ d_51 from rfl, list_getElem?_append_left _ _ _ (by rw [d_50_len]; omega)]
    exact get_d_50 i h1 hlt
  · rw [show dj_0_25 = d_50 ++ d_51 from rfl, list_getElem?_append_right _ _ _ (by rw [d_50_len]; omega),
        show i - 1600 - d_50.length = i - 1632 by rw [d_50_len]; omega]
    exact get_d_51 i (by omega) h2
private abbrev dj_0_26 : List Nat := RiscvArtifact.data_join_0_26
private theorem dj_0_26_len : dj_0_26.length = 64 := by
  show (d_52 ++ d_53).length = 64; rw [List.length_append, d_52_len, d_53_len]
private theorem get_dj_0_26 (i : Nat) (h1 : 1664 ≤ i) (h2 : i < 1728) :
    dj_0_26[i - 1664]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1696
  · rw [show dj_0_26 = d_52 ++ d_53 from rfl, list_getElem?_append_left _ _ _ (by rw [d_52_len]; omega)]
    exact get_d_52 i h1 hlt
  · rw [show dj_0_26 = d_52 ++ d_53 from rfl, list_getElem?_append_right _ _ _ (by rw [d_52_len]; omega),
        show i - 1664 - d_52.length = i - 1696 by rw [d_52_len]; omega]
    exact get_d_53 i (by omega) h2
private abbrev dj_0_27 : List Nat := RiscvArtifact.data_join_0_27
private theorem dj_0_27_len : dj_0_27.length = 64 := by
  show (d_54 ++ d_55).length = 64; rw [List.length_append, d_54_len, d_55_len]
private theorem get_dj_0_27 (i : Nat) (h1 : 1728 ≤ i) (h2 : i < 1792) :
    dj_0_27[i - 1728]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1760
  · rw [show dj_0_27 = d_54 ++ d_55 from rfl, list_getElem?_append_left _ _ _ (by rw [d_54_len]; omega)]
    exact get_d_54 i h1 hlt
  · rw [show dj_0_27 = d_54 ++ d_55 from rfl, list_getElem?_append_right _ _ _ (by rw [d_54_len]; omega),
        show i - 1728 - d_54.length = i - 1760 by rw [d_54_len]; omega]
    exact get_d_55 i (by omega) h2
private abbrev dj_0_28 : List Nat := RiscvArtifact.data_join_0_28
private theorem dj_0_28_len : dj_0_28.length = 64 := by
  show (d_56 ++ d_57).length = 64; rw [List.length_append, d_56_len, d_57_len]
private theorem get_dj_0_28 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 1856) :
    dj_0_28[i - 1792]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1824
  · rw [show dj_0_28 = d_56 ++ d_57 from rfl, list_getElem?_append_left _ _ _ (by rw [d_56_len]; omega)]
    exact get_d_56 i h1 hlt
  · rw [show dj_0_28 = d_56 ++ d_57 from rfl, list_getElem?_append_right _ _ _ (by rw [d_56_len]; omega),
        show i - 1792 - d_56.length = i - 1824 by rw [d_56_len]; omega]
    exact get_d_57 i (by omega) h2
private abbrev dj_0_29 : List Nat := RiscvArtifact.data_join_0_29
private theorem dj_0_29_len : dj_0_29.length = 64 := by
  show (d_58 ++ d_59).length = 64; rw [List.length_append, d_58_len, d_59_len]
private theorem get_dj_0_29 (i : Nat) (h1 : 1856 ≤ i) (h2 : i < 1920) :
    dj_0_29[i - 1856]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1888
  · rw [show dj_0_29 = d_58 ++ d_59 from rfl, list_getElem?_append_left _ _ _ (by rw [d_58_len]; omega)]
    exact get_d_58 i h1 hlt
  · rw [show dj_0_29 = d_58 ++ d_59 from rfl, list_getElem?_append_right _ _ _ (by rw [d_58_len]; omega),
        show i - 1856 - d_58.length = i - 1888 by rw [d_58_len]; omega]
    exact get_d_59 i (by omega) h2
private abbrev dj_0_30 : List Nat := RiscvArtifact.data_join_0_30
private theorem dj_0_30_len : dj_0_30.length = 64 := by
  show (d_60 ++ d_61).length = 64; rw [List.length_append, d_60_len, d_61_len]
private theorem get_dj_0_30 (i : Nat) (h1 : 1920 ≤ i) (h2 : i < 1984) :
    dj_0_30[i - 1920]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1952
  · rw [show dj_0_30 = d_60 ++ d_61 from rfl, list_getElem?_append_left _ _ _ (by rw [d_60_len]; omega)]
    exact get_d_60 i h1 hlt
  · rw [show dj_0_30 = d_60 ++ d_61 from rfl, list_getElem?_append_right _ _ _ (by rw [d_60_len]; omega),
        show i - 1920 - d_60.length = i - 1952 by rw [d_60_len]; omega]
    exact get_d_61 i (by omega) h2
private abbrev dj_0_31 : List Nat := RiscvArtifact.data_join_0_31
private theorem dj_0_31_len : dj_0_31.length = 64 := by
  show (d_62 ++ d_63).length = 64; rw [List.length_append, d_62_len, d_63_len]
private theorem get_dj_0_31 (i : Nat) (h1 : 1984 ≤ i) (h2 : i < 2048) :
    dj_0_31[i - 1984]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2016
  · rw [show dj_0_31 = d_62 ++ d_63 from rfl, list_getElem?_append_left _ _ _ (by rw [d_62_len]; omega)]
    exact get_d_62 i h1 hlt
  · rw [show dj_0_31 = d_62 ++ d_63 from rfl, list_getElem?_append_right _ _ _ (by rw [d_62_len]; omega),
        show i - 1984 - d_62.length = i - 2016 by rw [d_62_len]; omega]
    exact get_d_63 i (by omega) h2
private abbrev dj_0_32 : List Nat := RiscvArtifact.data_join_0_32
private theorem dj_0_32_len : dj_0_32.length = 64 := by
  show (d_64 ++ d_65).length = 64; rw [List.length_append, d_64_len, d_65_len]
private theorem get_dj_0_32 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2112) :
    dj_0_32[i - 2048]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2080
  · rw [show dj_0_32 = d_64 ++ d_65 from rfl, list_getElem?_append_left _ _ _ (by rw [d_64_len]; omega)]
    exact get_d_64 i h1 hlt
  · rw [show dj_0_32 = d_64 ++ d_65 from rfl, list_getElem?_append_right _ _ _ (by rw [d_64_len]; omega),
        show i - 2048 - d_64.length = i - 2080 by rw [d_64_len]; omega]
    exact get_d_65 i (by omega) h2
private abbrev dj_0_33 : List Nat := RiscvArtifact.data_join_0_33
private theorem dj_0_33_len : dj_0_33.length = 64 := by
  show (d_66 ++ d_67).length = 64; rw [List.length_append, d_66_len, d_67_len]
private theorem get_dj_0_33 (i : Nat) (h1 : 2112 ≤ i) (h2 : i < 2176) :
    dj_0_33[i - 2112]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2144
  · rw [show dj_0_33 = d_66 ++ d_67 from rfl, list_getElem?_append_left _ _ _ (by rw [d_66_len]; omega)]
    exact get_d_66 i h1 hlt
  · rw [show dj_0_33 = d_66 ++ d_67 from rfl, list_getElem?_append_right _ _ _ (by rw [d_66_len]; omega),
        show i - 2112 - d_66.length = i - 2144 by rw [d_66_len]; omega]
    exact get_d_67 i (by omega) h2
private abbrev dj_0_34 : List Nat := RiscvArtifact.data_join_0_34
private theorem dj_0_34_len : dj_0_34.length = 64 := by
  show (d_68 ++ d_69).length = 64; rw [List.length_append, d_68_len, d_69_len]
private theorem get_dj_0_34 (i : Nat) (h1 : 2176 ≤ i) (h2 : i < 2240) :
    dj_0_34[i - 2176]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2208
  · rw [show dj_0_34 = d_68 ++ d_69 from rfl, list_getElem?_append_left _ _ _ (by rw [d_68_len]; omega)]
    exact get_d_68 i h1 hlt
  · rw [show dj_0_34 = d_68 ++ d_69 from rfl, list_getElem?_append_right _ _ _ (by rw [d_68_len]; omega),
        show i - 2176 - d_68.length = i - 2208 by rw [d_68_len]; omega]
    exact get_d_69 i (by omega) h2
private abbrev dj_0_35 : List Nat := RiscvArtifact.data_join_0_35
private theorem dj_0_35_len : dj_0_35.length = 64 := by
  show (d_70 ++ d_71).length = 64; rw [List.length_append, d_70_len, d_71_len]
private theorem get_dj_0_35 (i : Nat) (h1 : 2240 ≤ i) (h2 : i < 2304) :
    dj_0_35[i - 2240]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2272
  · rw [show dj_0_35 = d_70 ++ d_71 from rfl, list_getElem?_append_left _ _ _ (by rw [d_70_len]; omega)]
    exact get_d_70 i h1 hlt
  · rw [show dj_0_35 = d_70 ++ d_71 from rfl, list_getElem?_append_right _ _ _ (by rw [d_70_len]; omega),
        show i - 2240 - d_70.length = i - 2272 by rw [d_70_len]; omega]
    exact get_d_71 i (by omega) h2
private abbrev dj_0_36 : List Nat := RiscvArtifact.data_join_0_36
private theorem dj_0_36_len : dj_0_36.length = 64 := by
  show (d_72 ++ d_73).length = 64; rw [List.length_append, d_72_len, d_73_len]
private theorem get_dj_0_36 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2368) :
    dj_0_36[i - 2304]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2336
  · rw [show dj_0_36 = d_72 ++ d_73 from rfl, list_getElem?_append_left _ _ _ (by rw [d_72_len]; omega)]
    exact get_d_72 i h1 hlt
  · rw [show dj_0_36 = d_72 ++ d_73 from rfl, list_getElem?_append_right _ _ _ (by rw [d_72_len]; omega),
        show i - 2304 - d_72.length = i - 2336 by rw [d_72_len]; omega]
    exact get_d_73 i (by omega) h2
private abbrev dj_0_37 : List Nat := RiscvArtifact.data_join_0_37
private theorem dj_0_37_len : dj_0_37.length = 64 := by
  show (d_74 ++ d_75).length = 64; rw [List.length_append, d_74_len, d_75_len]
private theorem get_dj_0_37 (i : Nat) (h1 : 2368 ≤ i) (h2 : i < 2432) :
    dj_0_37[i - 2368]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2400
  · rw [show dj_0_37 = d_74 ++ d_75 from rfl, list_getElem?_append_left _ _ _ (by rw [d_74_len]; omega)]
    exact get_d_74 i h1 hlt
  · rw [show dj_0_37 = d_74 ++ d_75 from rfl, list_getElem?_append_right _ _ _ (by rw [d_74_len]; omega),
        show i - 2368 - d_74.length = i - 2400 by rw [d_74_len]; omega]
    exact get_d_75 i (by omega) h2
private abbrev dj_0_38 : List Nat := RiscvArtifact.data_join_0_38
private theorem dj_0_38_len : dj_0_38.length = 64 := by
  show (d_76 ++ d_77).length = 64; rw [List.length_append, d_76_len, d_77_len]
private theorem get_dj_0_38 (i : Nat) (h1 : 2432 ≤ i) (h2 : i < 2496) :
    dj_0_38[i - 2432]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2464
  · rw [show dj_0_38 = d_76 ++ d_77 from rfl, list_getElem?_append_left _ _ _ (by rw [d_76_len]; omega)]
    exact get_d_76 i h1 hlt
  · rw [show dj_0_38 = d_76 ++ d_77 from rfl, list_getElem?_append_right _ _ _ (by rw [d_76_len]; omega),
        show i - 2432 - d_76.length = i - 2464 by rw [d_76_len]; omega]
    exact get_d_77 i (by omega) h2
private abbrev dj_0_39 : List Nat := RiscvArtifact.data_join_0_39
private theorem dj_0_39_len : dj_0_39.length = 64 := by
  show (d_78 ++ d_79).length = 64; rw [List.length_append, d_78_len, d_79_len]
private theorem get_dj_0_39 (i : Nat) (h1 : 2496 ≤ i) (h2 : i < 2560) :
    dj_0_39[i - 2496]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2528
  · rw [show dj_0_39 = d_78 ++ d_79 from rfl, list_getElem?_append_left _ _ _ (by rw [d_78_len]; omega)]
    exact get_d_78 i h1 hlt
  · rw [show dj_0_39 = d_78 ++ d_79 from rfl, list_getElem?_append_right _ _ _ (by rw [d_78_len]; omega),
        show i - 2496 - d_78.length = i - 2528 by rw [d_78_len]; omega]
    exact get_d_79 i (by omega) h2
private abbrev dj_0_40 : List Nat := RiscvArtifact.data_join_0_40
private theorem dj_0_40_len : dj_0_40.length = 64 := by
  show (d_80 ++ d_81).length = 64; rw [List.length_append, d_80_len, d_81_len]
private theorem get_dj_0_40 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2624) :
    dj_0_40[i - 2560]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2592
  · rw [show dj_0_40 = d_80 ++ d_81 from rfl, list_getElem?_append_left _ _ _ (by rw [d_80_len]; omega)]
    exact get_d_80 i h1 hlt
  · rw [show dj_0_40 = d_80 ++ d_81 from rfl, list_getElem?_append_right _ _ _ (by rw [d_80_len]; omega),
        show i - 2560 - d_80.length = i - 2592 by rw [d_80_len]; omega]
    exact get_d_81 i (by omega) h2
private abbrev dj_0_41 : List Nat := RiscvArtifact.data_join_0_41
private theorem dj_0_41_len : dj_0_41.length = 64 := by
  show (d_82 ++ d_83).length = 64; rw [List.length_append, d_82_len, d_83_len]
private theorem get_dj_0_41 (i : Nat) (h1 : 2624 ≤ i) (h2 : i < 2688) :
    dj_0_41[i - 2624]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2656
  · rw [show dj_0_41 = d_82 ++ d_83 from rfl, list_getElem?_append_left _ _ _ (by rw [d_82_len]; omega)]
    exact get_d_82 i h1 hlt
  · rw [show dj_0_41 = d_82 ++ d_83 from rfl, list_getElem?_append_right _ _ _ (by rw [d_82_len]; omega),
        show i - 2624 - d_82.length = i - 2656 by rw [d_82_len]; omega]
    exact get_d_83 i (by omega) h2
private abbrev dj_0_42 : List Nat := RiscvArtifact.data_join_0_42
private theorem dj_0_42_len : dj_0_42.length = 64 := by
  show (d_84 ++ d_85).length = 64; rw [List.length_append, d_84_len, d_85_len]
private theorem get_dj_0_42 (i : Nat) (h1 : 2688 ≤ i) (h2 : i < 2752) :
    dj_0_42[i - 2688]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2720
  · rw [show dj_0_42 = d_84 ++ d_85 from rfl, list_getElem?_append_left _ _ _ (by rw [d_84_len]; omega)]
    exact get_d_84 i h1 hlt
  · rw [show dj_0_42 = d_84 ++ d_85 from rfl, list_getElem?_append_right _ _ _ (by rw [d_84_len]; omega),
        show i - 2688 - d_84.length = i - 2720 by rw [d_84_len]; omega]
    exact get_d_85 i (by omega) h2
private abbrev dj_0_43 : List Nat := RiscvArtifact.data_join_0_43
private theorem dj_0_43_len : dj_0_43.length = 64 := by
  show (d_86 ++ d_87).length = 64; rw [List.length_append, d_86_len, d_87_len]
private theorem get_dj_0_43 (i : Nat) (h1 : 2752 ≤ i) (h2 : i < 2816) :
    dj_0_43[i - 2752]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2784
  · rw [show dj_0_43 = d_86 ++ d_87 from rfl, list_getElem?_append_left _ _ _ (by rw [d_86_len]; omega)]
    exact get_d_86 i h1 hlt
  · rw [show dj_0_43 = d_86 ++ d_87 from rfl, list_getElem?_append_right _ _ _ (by rw [d_86_len]; omega),
        show i - 2752 - d_86.length = i - 2784 by rw [d_86_len]; omega]
    exact get_d_87 i (by omega) h2
private abbrev dj_0_44 : List Nat := RiscvArtifact.data_join_0_44
private theorem dj_0_44_len : dj_0_44.length = 64 := by
  show (d_88 ++ d_89).length = 64; rw [List.length_append, d_88_len, d_89_len]
private theorem get_dj_0_44 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 2880) :
    dj_0_44[i - 2816]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2848
  · rw [show dj_0_44 = d_88 ++ d_89 from rfl, list_getElem?_append_left _ _ _ (by rw [d_88_len]; omega)]
    exact get_d_88 i h1 hlt
  · rw [show dj_0_44 = d_88 ++ d_89 from rfl, list_getElem?_append_right _ _ _ (by rw [d_88_len]; omega),
        show i - 2816 - d_88.length = i - 2848 by rw [d_88_len]; omega]
    exact get_d_89 i (by omega) h2
private abbrev dj_0_45 : List Nat := RiscvArtifact.data_join_0_45
private theorem dj_0_45_len : dj_0_45.length = 64 := by
  show (d_90 ++ d_91).length = 64; rw [List.length_append, d_90_len, d_91_len]
private theorem get_dj_0_45 (i : Nat) (h1 : 2880 ≤ i) (h2 : i < 2944) :
    dj_0_45[i - 2880]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2912
  · rw [show dj_0_45 = d_90 ++ d_91 from rfl, list_getElem?_append_left _ _ _ (by rw [d_90_len]; omega)]
    exact get_d_90 i h1 hlt
  · rw [show dj_0_45 = d_90 ++ d_91 from rfl, list_getElem?_append_right _ _ _ (by rw [d_90_len]; omega),
        show i - 2880 - d_90.length = i - 2912 by rw [d_90_len]; omega]
    exact get_d_91 i (by omega) h2
private abbrev dj_0_46 : List Nat := RiscvArtifact.data_join_0_46
private theorem dj_0_46_len : dj_0_46.length = 64 := by
  show (d_92 ++ d_93).length = 64; rw [List.length_append, d_92_len, d_93_len]
private theorem get_dj_0_46 (i : Nat) (h1 : 2944 ≤ i) (h2 : i < 3008) :
    dj_0_46[i - 2944]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2976
  · rw [show dj_0_46 = d_92 ++ d_93 from rfl, list_getElem?_append_left _ _ _ (by rw [d_92_len]; omega)]
    exact get_d_92 i h1 hlt
  · rw [show dj_0_46 = d_92 ++ d_93 from rfl, list_getElem?_append_right _ _ _ (by rw [d_92_len]; omega),
        show i - 2944 - d_92.length = i - 2976 by rw [d_92_len]; omega]
    exact get_d_93 i (by omega) h2
private abbrev dj_0_47 : List Nat := RiscvArtifact.data_join_0_47
private theorem dj_0_47_len : dj_0_47.length = 64 := by
  show (d_94 ++ d_95).length = 64; rw [List.length_append, d_94_len, d_95_len]
private theorem get_dj_0_47 (i : Nat) (h1 : 3008 ≤ i) (h2 : i < 3072) :
    dj_0_47[i - 3008]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3040
  · rw [show dj_0_47 = d_94 ++ d_95 from rfl, list_getElem?_append_left _ _ _ (by rw [d_94_len]; omega)]
    exact get_d_94 i h1 hlt
  · rw [show dj_0_47 = d_94 ++ d_95 from rfl, list_getElem?_append_right _ _ _ (by rw [d_94_len]; omega),
        show i - 3008 - d_94.length = i - 3040 by rw [d_94_len]; omega]
    exact get_d_95 i (by omega) h2
private abbrev dj_0_48 : List Nat := RiscvArtifact.data_join_0_48
private theorem dj_0_48_len : dj_0_48.length = 64 := by
  show (d_96 ++ d_97).length = 64; rw [List.length_append, d_96_len, d_97_len]
private theorem get_dj_0_48 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3136) :
    dj_0_48[i - 3072]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3104
  · rw [show dj_0_48 = d_96 ++ d_97 from rfl, list_getElem?_append_left _ _ _ (by rw [d_96_len]; omega)]
    exact get_d_96 i h1 hlt
  · rw [show dj_0_48 = d_96 ++ d_97 from rfl, list_getElem?_append_right _ _ _ (by rw [d_96_len]; omega),
        show i - 3072 - d_96.length = i - 3104 by rw [d_96_len]; omega]
    exact get_d_97 i (by omega) h2
private abbrev dj_0_49 : List Nat := RiscvArtifact.data_join_0_49
private theorem dj_0_49_len : dj_0_49.length = 64 := by
  show (d_98 ++ d_99).length = 64; rw [List.length_append, d_98_len, d_99_len]
private theorem get_dj_0_49 (i : Nat) (h1 : 3136 ≤ i) (h2 : i < 3200) :
    dj_0_49[i - 3136]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3168
  · rw [show dj_0_49 = d_98 ++ d_99 from rfl, list_getElem?_append_left _ _ _ (by rw [d_98_len]; omega)]
    exact get_d_98 i h1 hlt
  · rw [show dj_0_49 = d_98 ++ d_99 from rfl, list_getElem?_append_right _ _ _ (by rw [d_98_len]; omega),
        show i - 3136 - d_98.length = i - 3168 by rw [d_98_len]; omega]
    exact get_d_99 i (by omega) h2
private abbrev dj_0_50 : List Nat := RiscvArtifact.data_join_0_50
private theorem dj_0_50_len : dj_0_50.length = 64 := by
  show (d_100 ++ d_101).length = 64; rw [List.length_append, d_100_len, d_101_len]
private theorem get_dj_0_50 (i : Nat) (h1 : 3200 ≤ i) (h2 : i < 3264) :
    dj_0_50[i - 3200]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3232
  · rw [show dj_0_50 = d_100 ++ d_101 from rfl, list_getElem?_append_left _ _ _ (by rw [d_100_len]; omega)]
    exact get_d_100 i h1 hlt
  · rw [show dj_0_50 = d_100 ++ d_101 from rfl, list_getElem?_append_right _ _ _ (by rw [d_100_len]; omega),
        show i - 3200 - d_100.length = i - 3232 by rw [d_100_len]; omega]
    exact get_d_101 i (by omega) h2
private abbrev dj_0_51 : List Nat := RiscvArtifact.data_join_0_51
private theorem dj_0_51_len : dj_0_51.length = 64 := by
  show (d_102 ++ d_103).length = 64; rw [List.length_append, d_102_len, d_103_len]
private theorem get_dj_0_51 (i : Nat) (h1 : 3264 ≤ i) (h2 : i < 3328) :
    dj_0_51[i - 3264]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3296
  · rw [show dj_0_51 = d_102 ++ d_103 from rfl, list_getElem?_append_left _ _ _ (by rw [d_102_len]; omega)]
    exact get_d_102 i h1 hlt
  · rw [show dj_0_51 = d_102 ++ d_103 from rfl, list_getElem?_append_right _ _ _ (by rw [d_102_len]; omega),
        show i - 3264 - d_102.length = i - 3296 by rw [d_102_len]; omega]
    exact get_d_103 i (by omega) h2
private abbrev dj_0_52 : List Nat := RiscvArtifact.data_join_0_52
private theorem dj_0_52_len : dj_0_52.length = 64 := by
  show (d_104 ++ d_105).length = 64; rw [List.length_append, d_104_len, d_105_len]
private theorem get_dj_0_52 (i : Nat) (h1 : 3328 ≤ i) (h2 : i < 3392) :
    dj_0_52[i - 3328]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3360
  · rw [show dj_0_52 = d_104 ++ d_105 from rfl, list_getElem?_append_left _ _ _ (by rw [d_104_len]; omega)]
    exact get_d_104 i h1 hlt
  · rw [show dj_0_52 = d_104 ++ d_105 from rfl, list_getElem?_append_right _ _ _ (by rw [d_104_len]; omega),
        show i - 3328 - d_104.length = i - 3360 by rw [d_104_len]; omega]
    exact get_d_105 i (by omega) h2
private abbrev dj_0_53 : List Nat := RiscvArtifact.data_join_0_53
private theorem dj_0_53_len : dj_0_53.length = 64 := by
  show (d_106 ++ d_107).length = 64; rw [List.length_append, d_106_len, d_107_len]
private theorem get_dj_0_53 (i : Nat) (h1 : 3392 ≤ i) (h2 : i < 3456) :
    dj_0_53[i - 3392]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3424
  · rw [show dj_0_53 = d_106 ++ d_107 from rfl, list_getElem?_append_left _ _ _ (by rw [d_106_len]; omega)]
    exact get_d_106 i h1 hlt
  · rw [show dj_0_53 = d_106 ++ d_107 from rfl, list_getElem?_append_right _ _ _ (by rw [d_106_len]; omega),
        show i - 3392 - d_106.length = i - 3424 by rw [d_106_len]; omega]
    exact get_d_107 i (by omega) h2
private abbrev dj_0_54 : List Nat := RiscvArtifact.data_join_0_54
private theorem dj_0_54_len : dj_0_54.length = 64 := by
  show (d_108 ++ d_109).length = 64; rw [List.length_append, d_108_len, d_109_len]
private theorem get_dj_0_54 (i : Nat) (h1 : 3456 ≤ i) (h2 : i < 3520) :
    dj_0_54[i - 3456]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3488
  · rw [show dj_0_54 = d_108 ++ d_109 from rfl, list_getElem?_append_left _ _ _ (by rw [d_108_len]; omega)]
    exact get_d_108 i h1 hlt
  · rw [show dj_0_54 = d_108 ++ d_109 from rfl, list_getElem?_append_right _ _ _ (by rw [d_108_len]; omega),
        show i - 3456 - d_108.length = i - 3488 by rw [d_108_len]; omega]
    exact get_d_109 i (by omega) h2
private abbrev dj_0_55 : List Nat := RiscvArtifact.data_join_0_55
private theorem dj_0_55_len : dj_0_55.length = 64 := by
  show (d_110 ++ d_111).length = 64; rw [List.length_append, d_110_len, d_111_len]
private theorem get_dj_0_55 (i : Nat) (h1 : 3520 ≤ i) (h2 : i < 3584) :
    dj_0_55[i - 3520]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3552
  · rw [show dj_0_55 = d_110 ++ d_111 from rfl, list_getElem?_append_left _ _ _ (by rw [d_110_len]; omega)]
    exact get_d_110 i h1 hlt
  · rw [show dj_0_55 = d_110 ++ d_111 from rfl, list_getElem?_append_right _ _ _ (by rw [d_110_len]; omega),
        show i - 3520 - d_110.length = i - 3552 by rw [d_110_len]; omega]
    exact get_d_111 i (by omega) h2
private abbrev dj_0_56 : List Nat := RiscvArtifact.data_join_0_56
private theorem dj_0_56_len : dj_0_56.length = 64 := by
  show (d_112 ++ d_113).length = 64; rw [List.length_append, d_112_len, d_113_len]
private theorem get_dj_0_56 (i : Nat) (h1 : 3584 ≤ i) (h2 : i < 3648) :
    dj_0_56[i - 3584]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3616
  · rw [show dj_0_56 = d_112 ++ d_113 from rfl, list_getElem?_append_left _ _ _ (by rw [d_112_len]; omega)]
    exact get_d_112 i h1 hlt
  · rw [show dj_0_56 = d_112 ++ d_113 from rfl, list_getElem?_append_right _ _ _ (by rw [d_112_len]; omega),
        show i - 3584 - d_112.length = i - 3616 by rw [d_112_len]; omega]
    exact get_d_113 i (by omega) h2
private abbrev dj_0_57 : List Nat := RiscvArtifact.data_join_0_57
private theorem dj_0_57_len : dj_0_57.length = 64 := by
  show (d_114 ++ d_115).length = 64; rw [List.length_append, d_114_len, d_115_len]
private theorem get_dj_0_57 (i : Nat) (h1 : 3648 ≤ i) (h2 : i < 3712) :
    dj_0_57[i - 3648]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3680
  · rw [show dj_0_57 = d_114 ++ d_115 from rfl, list_getElem?_append_left _ _ _ (by rw [d_114_len]; omega)]
    exact get_d_114 i h1 hlt
  · rw [show dj_0_57 = d_114 ++ d_115 from rfl, list_getElem?_append_right _ _ _ (by rw [d_114_len]; omega),
        show i - 3648 - d_114.length = i - 3680 by rw [d_114_len]; omega]
    exact get_d_115 i (by omega) h2
private abbrev dj_0_58 : List Nat := RiscvArtifact.data_join_0_58
private theorem dj_0_58_len : dj_0_58.length = 64 := by
  show (d_116 ++ d_117).length = 64; rw [List.length_append, d_116_len, d_117_len]
private theorem get_dj_0_58 (i : Nat) (h1 : 3712 ≤ i) (h2 : i < 3776) :
    dj_0_58[i - 3712]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3744
  · rw [show dj_0_58 = d_116 ++ d_117 from rfl, list_getElem?_append_left _ _ _ (by rw [d_116_len]; omega)]
    exact get_d_116 i h1 hlt
  · rw [show dj_0_58 = d_116 ++ d_117 from rfl, list_getElem?_append_right _ _ _ (by rw [d_116_len]; omega),
        show i - 3712 - d_116.length = i - 3744 by rw [d_116_len]; omega]
    exact get_d_117 i (by omega) h2
private abbrev dj_0_59 : List Nat := RiscvArtifact.data_join_0_59
private theorem dj_0_59_len : dj_0_59.length = 64 := by
  show (d_118 ++ d_119).length = 64; rw [List.length_append, d_118_len, d_119_len]
private theorem get_dj_0_59 (i : Nat) (h1 : 3776 ≤ i) (h2 : i < 3840) :
    dj_0_59[i - 3776]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3808
  · rw [show dj_0_59 = d_118 ++ d_119 from rfl, list_getElem?_append_left _ _ _ (by rw [d_118_len]; omega)]
    exact get_d_118 i h1 hlt
  · rw [show dj_0_59 = d_118 ++ d_119 from rfl, list_getElem?_append_right _ _ _ (by rw [d_118_len]; omega),
        show i - 3776 - d_118.length = i - 3808 by rw [d_118_len]; omega]
    exact get_d_119 i (by omega) h2
private abbrev dj_0_60 : List Nat := RiscvArtifact.data_join_0_60
private theorem dj_0_60_len : dj_0_60.length = 64 := by
  show (d_120 ++ d_121).length = 64; rw [List.length_append, d_120_len, d_121_len]
private theorem get_dj_0_60 (i : Nat) (h1 : 3840 ≤ i) (h2 : i < 3904) :
    dj_0_60[i - 3840]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3872
  · rw [show dj_0_60 = d_120 ++ d_121 from rfl, list_getElem?_append_left _ _ _ (by rw [d_120_len]; omega)]
    exact get_d_120 i h1 hlt
  · rw [show dj_0_60 = d_120 ++ d_121 from rfl, list_getElem?_append_right _ _ _ (by rw [d_120_len]; omega),
        show i - 3840 - d_120.length = i - 3872 by rw [d_120_len]; omega]
    exact get_d_121 i (by omega) h2
private abbrev dj_0_61 : List Nat := RiscvArtifact.data_join_0_61
private theorem dj_0_61_len : dj_0_61.length = 64 := by
  show (d_122 ++ d_123).length = 64; rw [List.length_append, d_122_len, d_123_len]
private theorem get_dj_0_61 (i : Nat) (h1 : 3904 ≤ i) (h2 : i < 3968) :
    dj_0_61[i - 3904]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3936
  · rw [show dj_0_61 = d_122 ++ d_123 from rfl, list_getElem?_append_left _ _ _ (by rw [d_122_len]; omega)]
    exact get_d_122 i h1 hlt
  · rw [show dj_0_61 = d_122 ++ d_123 from rfl, list_getElem?_append_right _ _ _ (by rw [d_122_len]; omega),
        show i - 3904 - d_122.length = i - 3936 by rw [d_122_len]; omega]
    exact get_d_123 i (by omega) h2
private abbrev dj_0_62 : List Nat := RiscvArtifact.data_join_0_62
private theorem dj_0_62_len : dj_0_62.length = 64 := by
  show (d_124 ++ d_125).length = 64; rw [List.length_append, d_124_len, d_125_len]
private theorem get_dj_0_62 (i : Nat) (h1 : 3968 ≤ i) (h2 : i < 4032) :
    dj_0_62[i - 3968]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4000
  · rw [show dj_0_62 = d_124 ++ d_125 from rfl, list_getElem?_append_left _ _ _ (by rw [d_124_len]; omega)]
    exact get_d_124 i h1 hlt
  · rw [show dj_0_62 = d_124 ++ d_125 from rfl, list_getElem?_append_right _ _ _ (by rw [d_124_len]; omega),
        show i - 3968 - d_124.length = i - 4000 by rw [d_124_len]; omega]
    exact get_d_125 i (by omega) h2
private abbrev dj_0_63 : List Nat := RiscvArtifact.data_join_0_63
private theorem dj_0_63_len : dj_0_63.length = 64 := by
  show (d_126 ++ d_127).length = 64; rw [List.length_append, d_126_len, d_127_len]
private theorem get_dj_0_63 (i : Nat) (h1 : 4032 ≤ i) (h2 : i < 4096) :
    dj_0_63[i - 4032]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4064
  · rw [show dj_0_63 = d_126 ++ d_127 from rfl, list_getElem?_append_left _ _ _ (by rw [d_126_len]; omega)]
    exact get_d_126 i h1 hlt
  · rw [show dj_0_63 = d_126 ++ d_127 from rfl, list_getElem?_append_right _ _ _ (by rw [d_126_len]; omega),
        show i - 4032 - d_126.length = i - 4064 by rw [d_126_len]; omega]
    exact get_d_127 i (by omega) h2
private abbrev dj_0_64 : List Nat := RiscvArtifact.data_join_0_64
private theorem dj_0_64_len : dj_0_64.length = 64 := by
  show (d_128 ++ d_129).length = 64; rw [List.length_append, d_128_len, d_129_len]
private theorem get_dj_0_64 (i : Nat) (h1 : 4096 ≤ i) (h2 : i < 4160) :
    dj_0_64[i - 4096]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4128
  · rw [show dj_0_64 = d_128 ++ d_129 from rfl, list_getElem?_append_left _ _ _ (by rw [d_128_len]; omega)]
    exact get_d_128 i h1 hlt
  · rw [show dj_0_64 = d_128 ++ d_129 from rfl, list_getElem?_append_right _ _ _ (by rw [d_128_len]; omega),
        show i - 4096 - d_128.length = i - 4128 by rw [d_128_len]; omega]
    exact get_d_129 i (by omega) h2
private abbrev dj_0_65 : List Nat := RiscvArtifact.data_join_0_65
private theorem dj_0_65_len : dj_0_65.length = 64 := by
  show (d_130 ++ d_131).length = 64; rw [List.length_append, d_130_len, d_131_len]
private theorem get_dj_0_65 (i : Nat) (h1 : 4160 ≤ i) (h2 : i < 4224) :
    dj_0_65[i - 4160]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4192
  · rw [show dj_0_65 = d_130 ++ d_131 from rfl, list_getElem?_append_left _ _ _ (by rw [d_130_len]; omega)]
    exact get_d_130 i h1 hlt
  · rw [show dj_0_65 = d_130 ++ d_131 from rfl, list_getElem?_append_right _ _ _ (by rw [d_130_len]; omega),
        show i - 4160 - d_130.length = i - 4192 by rw [d_130_len]; omega]
    exact get_d_131 i (by omega) h2
private abbrev dj_0_66 : List Nat := RiscvArtifact.data_join_0_66
private theorem dj_0_66_len : dj_0_66.length = 64 := by
  show (d_132 ++ d_133).length = 64; rw [List.length_append, d_132_len, d_133_len]
private theorem get_dj_0_66 (i : Nat) (h1 : 4224 ≤ i) (h2 : i < 4288) :
    dj_0_66[i - 4224]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4256
  · rw [show dj_0_66 = d_132 ++ d_133 from rfl, list_getElem?_append_left _ _ _ (by rw [d_132_len]; omega)]
    exact get_d_132 i h1 hlt
  · rw [show dj_0_66 = d_132 ++ d_133 from rfl, list_getElem?_append_right _ _ _ (by rw [d_132_len]; omega),
        show i - 4224 - d_132.length = i - 4256 by rw [d_132_len]; omega]
    exact get_d_133 i (by omega) h2
private abbrev dj_0_67 : List Nat := RiscvArtifact.data_join_0_67
private theorem dj_0_67_len : dj_0_67.length = 64 := by
  show (d_134 ++ d_135).length = 64; rw [List.length_append, d_134_len, d_135_len]
private theorem get_dj_0_67 (i : Nat) (h1 : 4288 ≤ i) (h2 : i < 4352) :
    dj_0_67[i - 4288]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4320
  · rw [show dj_0_67 = d_134 ++ d_135 from rfl, list_getElem?_append_left _ _ _ (by rw [d_134_len]; omega)]
    exact get_d_134 i h1 hlt
  · rw [show dj_0_67 = d_134 ++ d_135 from rfl, list_getElem?_append_right _ _ _ (by rw [d_134_len]; omega),
        show i - 4288 - d_134.length = i - 4320 by rw [d_134_len]; omega]
    exact get_d_135 i (by omega) h2
private abbrev dj_0_68 : List Nat := RiscvArtifact.data_join_0_68
private theorem dj_0_68_len : dj_0_68.length = 64 := by
  show (d_136 ++ d_137).length = 64; rw [List.length_append, d_136_len, d_137_len]
private theorem get_dj_0_68 (i : Nat) (h1 : 4352 ≤ i) (h2 : i < 4416) :
    dj_0_68[i - 4352]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4384
  · rw [show dj_0_68 = d_136 ++ d_137 from rfl, list_getElem?_append_left _ _ _ (by rw [d_136_len]; omega)]
    exact get_d_136 i h1 hlt
  · rw [show dj_0_68 = d_136 ++ d_137 from rfl, list_getElem?_append_right _ _ _ (by rw [d_136_len]; omega),
        show i - 4352 - d_136.length = i - 4384 by rw [d_136_len]; omega]
    exact get_d_137 i (by omega) h2
private abbrev dj_0_69 : List Nat := RiscvArtifact.data_join_0_69
private theorem dj_0_69_len : dj_0_69.length = 64 := by
  show (d_138 ++ d_139).length = 64; rw [List.length_append, d_138_len, d_139_len]
private theorem get_dj_0_69 (i : Nat) (h1 : 4416 ≤ i) (h2 : i < 4480) :
    dj_0_69[i - 4416]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4448
  · rw [show dj_0_69 = d_138 ++ d_139 from rfl, list_getElem?_append_left _ _ _ (by rw [d_138_len]; omega)]
    exact get_d_138 i h1 hlt
  · rw [show dj_0_69 = d_138 ++ d_139 from rfl, list_getElem?_append_right _ _ _ (by rw [d_138_len]; omega),
        show i - 4416 - d_138.length = i - 4448 by rw [d_138_len]; omega]
    exact get_d_139 i (by omega) h2
private abbrev dj_0_70 : List Nat := RiscvArtifact.data_join_0_70
private theorem dj_0_70_len : dj_0_70.length = 64 := by
  show (d_140 ++ d_141).length = 64; rw [List.length_append, d_140_len, d_141_len]
private theorem get_dj_0_70 (i : Nat) (h1 : 4480 ≤ i) (h2 : i < 4544) :
    dj_0_70[i - 4480]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4512
  · rw [show dj_0_70 = d_140 ++ d_141 from rfl, list_getElem?_append_left _ _ _ (by rw [d_140_len]; omega)]
    exact get_d_140 i h1 hlt
  · rw [show dj_0_70 = d_140 ++ d_141 from rfl, list_getElem?_append_right _ _ _ (by rw [d_140_len]; omega),
        show i - 4480 - d_140.length = i - 4512 by rw [d_140_len]; omega]
    exact get_d_141 i (by omega) h2
private abbrev dj_0_71 : List Nat := RiscvArtifact.data_join_0_71
private theorem dj_0_71_len : dj_0_71.length = 64 := by
  show (d_142 ++ d_143).length = 64; rw [List.length_append, d_142_len, d_143_len]
private theorem get_dj_0_71 (i : Nat) (h1 : 4544 ≤ i) (h2 : i < 4608) :
    dj_0_71[i - 4544]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4576
  · rw [show dj_0_71 = d_142 ++ d_143 from rfl, list_getElem?_append_left _ _ _ (by rw [d_142_len]; omega)]
    exact get_d_142 i h1 hlt
  · rw [show dj_0_71 = d_142 ++ d_143 from rfl, list_getElem?_append_right _ _ _ (by rw [d_142_len]; omega),
        show i - 4544 - d_142.length = i - 4576 by rw [d_142_len]; omega]
    exact get_d_143 i (by omega) h2
private abbrev dj_0_72 : List Nat := RiscvArtifact.data_join_0_72
private theorem dj_0_72_len : dj_0_72.length = 64 := by
  show (d_144 ++ d_145).length = 64; rw [List.length_append, d_144_len, d_145_len]
private theorem get_dj_0_72 (i : Nat) (h1 : 4608 ≤ i) (h2 : i < 4672) :
    dj_0_72[i - 4608]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4640
  · rw [show dj_0_72 = d_144 ++ d_145 from rfl, list_getElem?_append_left _ _ _ (by rw [d_144_len]; omega)]
    exact get_d_144 i h1 hlt
  · rw [show dj_0_72 = d_144 ++ d_145 from rfl, list_getElem?_append_right _ _ _ (by rw [d_144_len]; omega),
        show i - 4608 - d_144.length = i - 4640 by rw [d_144_len]; omega]
    exact get_d_145 i (by omega) h2
private abbrev dj_0_73 : List Nat := RiscvArtifact.data_join_0_73
private theorem dj_0_73_len : dj_0_73.length = 64 := by
  show (d_146 ++ d_147).length = 64; rw [List.length_append, d_146_len, d_147_len]
private theorem get_dj_0_73 (i : Nat) (h1 : 4672 ≤ i) (h2 : i < 4736) :
    dj_0_73[i - 4672]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4704
  · rw [show dj_0_73 = d_146 ++ d_147 from rfl, list_getElem?_append_left _ _ _ (by rw [d_146_len]; omega)]
    exact get_d_146 i h1 hlt
  · rw [show dj_0_73 = d_146 ++ d_147 from rfl, list_getElem?_append_right _ _ _ (by rw [d_146_len]; omega),
        show i - 4672 - d_146.length = i - 4704 by rw [d_146_len]; omega]
    exact get_d_147 i (by omega) h2
private abbrev dj_0_74 : List Nat := RiscvArtifact.data_join_0_74
private theorem dj_0_74_len : dj_0_74.length = 64 := by
  show (d_148 ++ d_149).length = 64; rw [List.length_append, d_148_len, d_149_len]
private theorem get_dj_0_74 (i : Nat) (h1 : 4736 ≤ i) (h2 : i < 4800) :
    dj_0_74[i - 4736]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4768
  · rw [show dj_0_74 = d_148 ++ d_149 from rfl, list_getElem?_append_left _ _ _ (by rw [d_148_len]; omega)]
    exact get_d_148 i h1 hlt
  · rw [show dj_0_74 = d_148 ++ d_149 from rfl, list_getElem?_append_right _ _ _ (by rw [d_148_len]; omega),
        show i - 4736 - d_148.length = i - 4768 by rw [d_148_len]; omega]
    exact get_d_149 i (by omega) h2
private abbrev dj_0_75 : List Nat := RiscvArtifact.data_join_0_75
private theorem dj_0_75_len : dj_0_75.length = 64 := by
  show (d_150 ++ d_151).length = 64; rw [List.length_append, d_150_len, d_151_len]
private theorem get_dj_0_75 (i : Nat) (h1 : 4800 ≤ i) (h2 : i < 4864) :
    dj_0_75[i - 4800]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4832
  · rw [show dj_0_75 = d_150 ++ d_151 from rfl, list_getElem?_append_left _ _ _ (by rw [d_150_len]; omega)]
    exact get_d_150 i h1 hlt
  · rw [show dj_0_75 = d_150 ++ d_151 from rfl, list_getElem?_append_right _ _ _ (by rw [d_150_len]; omega),
        show i - 4800 - d_150.length = i - 4832 by rw [d_150_len]; omega]
    exact get_d_151 i (by omega) h2
private abbrev dj_0_76 : List Nat := RiscvArtifact.data_join_0_76
private theorem dj_0_76_len : dj_0_76.length = 64 := by
  show (d_152 ++ d_153).length = 64; rw [List.length_append, d_152_len, d_153_len]
private theorem get_dj_0_76 (i : Nat) (h1 : 4864 ≤ i) (h2 : i < 4928) :
    dj_0_76[i - 4864]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4896
  · rw [show dj_0_76 = d_152 ++ d_153 from rfl, list_getElem?_append_left _ _ _ (by rw [d_152_len]; omega)]
    exact get_d_152 i h1 hlt
  · rw [show dj_0_76 = d_152 ++ d_153 from rfl, list_getElem?_append_right _ _ _ (by rw [d_152_len]; omega),
        show i - 4864 - d_152.length = i - 4896 by rw [d_152_len]; omega]
    exact get_d_153 i (by omega) h2
private abbrev dj_0_77 : List Nat := RiscvArtifact.data_join_0_77
private theorem dj_0_77_len : dj_0_77.length = 64 := by
  show (d_154 ++ d_155).length = 64; rw [List.length_append, d_154_len, d_155_len]
private theorem get_dj_0_77 (i : Nat) (h1 : 4928 ≤ i) (h2 : i < 4992) :
    dj_0_77[i - 4928]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4960
  · rw [show dj_0_77 = d_154 ++ d_155 from rfl, list_getElem?_append_left _ _ _ (by rw [d_154_len]; omega)]
    exact get_d_154 i h1 hlt
  · rw [show dj_0_77 = d_154 ++ d_155 from rfl, list_getElem?_append_right _ _ _ (by rw [d_154_len]; omega),
        show i - 4928 - d_154.length = i - 4960 by rw [d_154_len]; omega]
    exact get_d_155 i (by omega) h2
private abbrev dj_0_78 : List Nat := RiscvArtifact.data_join_0_78
private theorem dj_0_78_len : dj_0_78.length = 64 := by
  show (d_156 ++ d_157).length = 64; rw [List.length_append, d_156_len, d_157_len]
private theorem get_dj_0_78 (i : Nat) (h1 : 4992 ≤ i) (h2 : i < 5056) :
    dj_0_78[i - 4992]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5024
  · rw [show dj_0_78 = d_156 ++ d_157 from rfl, list_getElem?_append_left _ _ _ (by rw [d_156_len]; omega)]
    exact get_d_156 i h1 hlt
  · rw [show dj_0_78 = d_156 ++ d_157 from rfl, list_getElem?_append_right _ _ _ (by rw [d_156_len]; omega),
        show i - 4992 - d_156.length = i - 5024 by rw [d_156_len]; omega]
    exact get_d_157 i (by omega) h2
private abbrev dj_0_79 : List Nat := RiscvArtifact.data_join_0_79
private theorem dj_0_79_len : dj_0_79.length = 64 := by
  show (d_158 ++ d_159).length = 64; rw [List.length_append, d_158_len, d_159_len]
private theorem get_dj_0_79 (i : Nat) (h1 : 5056 ≤ i) (h2 : i < 5120) :
    dj_0_79[i - 5056]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5088
  · rw [show dj_0_79 = d_158 ++ d_159 from rfl, list_getElem?_append_left _ _ _ (by rw [d_158_len]; omega)]
    exact get_d_158 i h1 hlt
  · rw [show dj_0_79 = d_158 ++ d_159 from rfl, list_getElem?_append_right _ _ _ (by rw [d_158_len]; omega),
        show i - 5056 - d_158.length = i - 5088 by rw [d_158_len]; omega]
    exact get_d_159 i (by omega) h2
private abbrev dj_0_80 : List Nat := RiscvArtifact.data_join_0_80
private theorem dj_0_80_len : dj_0_80.length = 64 := by
  show (d_160 ++ d_161).length = 64; rw [List.length_append, d_160_len, d_161_len]
private theorem get_dj_0_80 (i : Nat) (h1 : 5120 ≤ i) (h2 : i < 5184) :
    dj_0_80[i - 5120]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5152
  · rw [show dj_0_80 = d_160 ++ d_161 from rfl, list_getElem?_append_left _ _ _ (by rw [d_160_len]; omega)]
    exact get_d_160 i h1 hlt
  · rw [show dj_0_80 = d_160 ++ d_161 from rfl, list_getElem?_append_right _ _ _ (by rw [d_160_len]; omega),
        show i - 5120 - d_160.length = i - 5152 by rw [d_160_len]; omega]
    exact get_d_161 i (by omega) h2
private abbrev dj_0_81 : List Nat := RiscvArtifact.data_join_0_81
private theorem dj_0_81_len : dj_0_81.length = 64 := by
  show (d_162 ++ d_163).length = 64; rw [List.length_append, d_162_len, d_163_len]
private theorem get_dj_0_81 (i : Nat) (h1 : 5184 ≤ i) (h2 : i < 5248) :
    dj_0_81[i - 5184]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5216
  · rw [show dj_0_81 = d_162 ++ d_163 from rfl, list_getElem?_append_left _ _ _ (by rw [d_162_len]; omega)]
    exact get_d_162 i h1 hlt
  · rw [show dj_0_81 = d_162 ++ d_163 from rfl, list_getElem?_append_right _ _ _ (by rw [d_162_len]; omega),
        show i - 5184 - d_162.length = i - 5216 by rw [d_162_len]; omega]
    exact get_d_163 i (by omega) h2
private abbrev dj_0_82 : List Nat := RiscvArtifact.data_join_0_82
private theorem dj_0_82_len : dj_0_82.length = 64 := by
  show (d_164 ++ d_165).length = 64; rw [List.length_append, d_164_len, d_165_len]
private theorem get_dj_0_82 (i : Nat) (h1 : 5248 ≤ i) (h2 : i < 5312) :
    dj_0_82[i - 5248]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5280
  · rw [show dj_0_82 = d_164 ++ d_165 from rfl, list_getElem?_append_left _ _ _ (by rw [d_164_len]; omega)]
    exact get_d_164 i h1 hlt
  · rw [show dj_0_82 = d_164 ++ d_165 from rfl, list_getElem?_append_right _ _ _ (by rw [d_164_len]; omega),
        show i - 5248 - d_164.length = i - 5280 by rw [d_164_len]; omega]
    exact get_d_165 i (by omega) h2
private abbrev dj_0_83 : List Nat := RiscvArtifact.data_join_0_83
private theorem dj_0_83_len : dj_0_83.length = 64 := by
  show (d_166 ++ d_167).length = 64; rw [List.length_append, d_166_len, d_167_len]
private theorem get_dj_0_83 (i : Nat) (h1 : 5312 ≤ i) (h2 : i < 5376) :
    dj_0_83[i - 5312]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5344
  · rw [show dj_0_83 = d_166 ++ d_167 from rfl, list_getElem?_append_left _ _ _ (by rw [d_166_len]; omega)]
    exact get_d_166 i h1 hlt
  · rw [show dj_0_83 = d_166 ++ d_167 from rfl, list_getElem?_append_right _ _ _ (by rw [d_166_len]; omega),
        show i - 5312 - d_166.length = i - 5344 by rw [d_166_len]; omega]
    exact get_d_167 i (by omega) h2
private abbrev dj_0_84 : List Nat := RiscvArtifact.data_join_0_84
private theorem dj_0_84_len : dj_0_84.length = 64 := by
  show (d_168 ++ d_169).length = 64; rw [List.length_append, d_168_len, d_169_len]
private theorem get_dj_0_84 (i : Nat) (h1 : 5376 ≤ i) (h2 : i < 5440) :
    dj_0_84[i - 5376]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5408
  · rw [show dj_0_84 = d_168 ++ d_169 from rfl, list_getElem?_append_left _ _ _ (by rw [d_168_len]; omega)]
    exact get_d_168 i h1 hlt
  · rw [show dj_0_84 = d_168 ++ d_169 from rfl, list_getElem?_append_right _ _ _ (by rw [d_168_len]; omega),
        show i - 5376 - d_168.length = i - 5408 by rw [d_168_len]; omega]
    exact get_d_169 i (by omega) h2
private abbrev dj_0_85 : List Nat := RiscvArtifact.data_join_0_85
private theorem dj_0_85_len : dj_0_85.length = 64 := by
  show (d_170 ++ d_171).length = 64; rw [List.length_append, d_170_len, d_171_len]
private theorem get_dj_0_85 (i : Nat) (h1 : 5440 ≤ i) (h2 : i < 5504) :
    dj_0_85[i - 5440]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5472
  · rw [show dj_0_85 = d_170 ++ d_171 from rfl, list_getElem?_append_left _ _ _ (by rw [d_170_len]; omega)]
    exact get_d_170 i h1 hlt
  · rw [show dj_0_85 = d_170 ++ d_171 from rfl, list_getElem?_append_right _ _ _ (by rw [d_170_len]; omega),
        show i - 5440 - d_170.length = i - 5472 by rw [d_170_len]; omega]
    exact get_d_171 i (by omega) h2
private abbrev dj_0_86 : List Nat := RiscvArtifact.data_join_0_86
private theorem dj_0_86_len : dj_0_86.length = 64 := by
  show (d_172 ++ d_173).length = 64; rw [List.length_append, d_172_len, d_173_len]
private theorem get_dj_0_86 (i : Nat) (h1 : 5504 ≤ i) (h2 : i < 5568) :
    dj_0_86[i - 5504]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5536
  · rw [show dj_0_86 = d_172 ++ d_173 from rfl, list_getElem?_append_left _ _ _ (by rw [d_172_len]; omega)]
    exact get_d_172 i h1 hlt
  · rw [show dj_0_86 = d_172 ++ d_173 from rfl, list_getElem?_append_right _ _ _ (by rw [d_172_len]; omega),
        show i - 5504 - d_172.length = i - 5536 by rw [d_172_len]; omega]
    exact get_d_173 i (by omega) h2
private abbrev dj_0_87 : List Nat := RiscvArtifact.data_join_0_87
private theorem dj_0_87_len : dj_0_87.length = 64 := by
  show (d_174 ++ d_175).length = 64; rw [List.length_append, d_174_len, d_175_len]
private theorem get_dj_0_87 (i : Nat) (h1 : 5568 ≤ i) (h2 : i < 5632) :
    dj_0_87[i - 5568]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5600
  · rw [show dj_0_87 = d_174 ++ d_175 from rfl, list_getElem?_append_left _ _ _ (by rw [d_174_len]; omega)]
    exact get_d_174 i h1 hlt
  · rw [show dj_0_87 = d_174 ++ d_175 from rfl, list_getElem?_append_right _ _ _ (by rw [d_174_len]; omega),
        show i - 5568 - d_174.length = i - 5600 by rw [d_174_len]; omega]
    exact get_d_175 i (by omega) h2
private abbrev dj_0_88 : List Nat := RiscvArtifact.data_join_0_88
private theorem dj_0_88_len : dj_0_88.length = 64 := by
  show (d_176 ++ d_177).length = 64; rw [List.length_append, d_176_len, d_177_len]
private theorem get_dj_0_88 (i : Nat) (h1 : 5632 ≤ i) (h2 : i < 5696) :
    dj_0_88[i - 5632]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5664
  · rw [show dj_0_88 = d_176 ++ d_177 from rfl, list_getElem?_append_left _ _ _ (by rw [d_176_len]; omega)]
    exact get_d_176 i h1 hlt
  · rw [show dj_0_88 = d_176 ++ d_177 from rfl, list_getElem?_append_right _ _ _ (by rw [d_176_len]; omega),
        show i - 5632 - d_176.length = i - 5664 by rw [d_176_len]; omega]
    exact get_d_177 i (by omega) h2
private abbrev dj_0_89 : List Nat := RiscvArtifact.data_join_0_89
private theorem dj_0_89_len : dj_0_89.length = 64 := by
  show (d_178 ++ d_179).length = 64; rw [List.length_append, d_178_len, d_179_len]
private theorem get_dj_0_89 (i : Nat) (h1 : 5696 ≤ i) (h2 : i < 5760) :
    dj_0_89[i - 5696]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5728
  · rw [show dj_0_89 = d_178 ++ d_179 from rfl, list_getElem?_append_left _ _ _ (by rw [d_178_len]; omega)]
    exact get_d_178 i h1 hlt
  · rw [show dj_0_89 = d_178 ++ d_179 from rfl, list_getElem?_append_right _ _ _ (by rw [d_178_len]; omega),
        show i - 5696 - d_178.length = i - 5728 by rw [d_178_len]; omega]
    exact get_d_179 i (by omega) h2
private abbrev dj_0_90 : List Nat := RiscvArtifact.data_join_0_90
private theorem dj_0_90_len : dj_0_90.length = 64 := by
  show (d_180 ++ d_181).length = 64; rw [List.length_append, d_180_len, d_181_len]
private theorem get_dj_0_90 (i : Nat) (h1 : 5760 ≤ i) (h2 : i < 5824) :
    dj_0_90[i - 5760]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5792
  · rw [show dj_0_90 = d_180 ++ d_181 from rfl, list_getElem?_append_left _ _ _ (by rw [d_180_len]; omega)]
    exact get_d_180 i h1 hlt
  · rw [show dj_0_90 = d_180 ++ d_181 from rfl, list_getElem?_append_right _ _ _ (by rw [d_180_len]; omega),
        show i - 5760 - d_180.length = i - 5792 by rw [d_180_len]; omega]
    exact get_d_181 i (by omega) h2
private abbrev dj_0_91 : List Nat := RiscvArtifact.data_join_0_91
private theorem dj_0_91_len : dj_0_91.length = 64 := by
  show (d_182 ++ d_183).length = 64; rw [List.length_append, d_182_len, d_183_len]
private theorem get_dj_0_91 (i : Nat) (h1 : 5824 ≤ i) (h2 : i < 5888) :
    dj_0_91[i - 5824]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5856
  · rw [show dj_0_91 = d_182 ++ d_183 from rfl, list_getElem?_append_left _ _ _ (by rw [d_182_len]; omega)]
    exact get_d_182 i h1 hlt
  · rw [show dj_0_91 = d_182 ++ d_183 from rfl, list_getElem?_append_right _ _ _ (by rw [d_182_len]; omega),
        show i - 5824 - d_182.length = i - 5856 by rw [d_182_len]; omega]
    exact get_d_183 i (by omega) h2
private abbrev dj_0_92 : List Nat := RiscvArtifact.data_join_0_92
private theorem dj_0_92_len : dj_0_92.length = 64 := by
  show (d_184 ++ d_185).length = 64; rw [List.length_append, d_184_len, d_185_len]
private theorem get_dj_0_92 (i : Nat) (h1 : 5888 ≤ i) (h2 : i < 5952) :
    dj_0_92[i - 5888]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5920
  · rw [show dj_0_92 = d_184 ++ d_185 from rfl, list_getElem?_append_left _ _ _ (by rw [d_184_len]; omega)]
    exact get_d_184 i h1 hlt
  · rw [show dj_0_92 = d_184 ++ d_185 from rfl, list_getElem?_append_right _ _ _ (by rw [d_184_len]; omega),
        show i - 5888 - d_184.length = i - 5920 by rw [d_184_len]; omega]
    exact get_d_185 i (by omega) h2
private abbrev dj_0_93 : List Nat := RiscvArtifact.data_join_0_93
private theorem dj_0_93_len : dj_0_93.length = 64 := by
  show (d_186 ++ d_187).length = 64; rw [List.length_append, d_186_len, d_187_len]
private theorem get_dj_0_93 (i : Nat) (h1 : 5952 ≤ i) (h2 : i < 6016) :
    dj_0_93[i - 5952]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5984
  · rw [show dj_0_93 = d_186 ++ d_187 from rfl, list_getElem?_append_left _ _ _ (by rw [d_186_len]; omega)]
    exact get_d_186 i h1 hlt
  · rw [show dj_0_93 = d_186 ++ d_187 from rfl, list_getElem?_append_right _ _ _ (by rw [d_186_len]; omega),
        show i - 5952 - d_186.length = i - 5984 by rw [d_186_len]; omega]
    exact get_d_187 i (by omega) h2
private abbrev dj_0_94 : List Nat := RiscvArtifact.data_join_0_94
private theorem dj_0_94_len : dj_0_94.length = 64 := by
  show (d_188 ++ d_189).length = 64; rw [List.length_append, d_188_len, d_189_len]
private theorem get_dj_0_94 (i : Nat) (h1 : 6016 ≤ i) (h2 : i < 6080) :
    dj_0_94[i - 6016]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6048
  · rw [show dj_0_94 = d_188 ++ d_189 from rfl, list_getElem?_append_left _ _ _ (by rw [d_188_len]; omega)]
    exact get_d_188 i h1 hlt
  · rw [show dj_0_94 = d_188 ++ d_189 from rfl, list_getElem?_append_right _ _ _ (by rw [d_188_len]; omega),
        show i - 6016 - d_188.length = i - 6048 by rw [d_188_len]; omega]
    exact get_d_189 i (by omega) h2
private abbrev dj_0_95 : List Nat := RiscvArtifact.data_join_0_95
private theorem dj_0_95_len : dj_0_95.length = 64 := by
  show (d_190 ++ d_191).length = 64; rw [List.length_append, d_190_len, d_191_len]
private theorem get_dj_0_95 (i : Nat) (h1 : 6080 ≤ i) (h2 : i < 6144) :
    dj_0_95[i - 6080]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6112
  · rw [show dj_0_95 = d_190 ++ d_191 from rfl, list_getElem?_append_left _ _ _ (by rw [d_190_len]; omega)]
    exact get_d_190 i h1 hlt
  · rw [show dj_0_95 = d_190 ++ d_191 from rfl, list_getElem?_append_right _ _ _ (by rw [d_190_len]; omega),
        show i - 6080 - d_190.length = i - 6112 by rw [d_190_len]; omega]
    exact get_d_191 i (by omega) h2
private abbrev dj_0_96 : List Nat := RiscvArtifact.data_join_0_96
private theorem dj_0_96_len : dj_0_96.length = 64 := by
  show (d_192 ++ d_193).length = 64; rw [List.length_append, d_192_len, d_193_len]
private theorem get_dj_0_96 (i : Nat) (h1 : 6144 ≤ i) (h2 : i < 6208) :
    dj_0_96[i - 6144]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6176
  · rw [show dj_0_96 = d_192 ++ d_193 from rfl, list_getElem?_append_left _ _ _ (by rw [d_192_len]; omega)]
    exact get_d_192 i h1 hlt
  · rw [show dj_0_96 = d_192 ++ d_193 from rfl, list_getElem?_append_right _ _ _ (by rw [d_192_len]; omega),
        show i - 6144 - d_192.length = i - 6176 by rw [d_192_len]; omega]
    exact get_d_193 i (by omega) h2
private abbrev dj_0_97 : List Nat := RiscvArtifact.data_join_0_97
private theorem dj_0_97_len : dj_0_97.length = 64 := by
  show (d_194 ++ d_195).length = 64; rw [List.length_append, d_194_len, d_195_len]
private theorem get_dj_0_97 (i : Nat) (h1 : 6208 ≤ i) (h2 : i < 6272) :
    dj_0_97[i - 6208]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6240
  · rw [show dj_0_97 = d_194 ++ d_195 from rfl, list_getElem?_append_left _ _ _ (by rw [d_194_len]; omega)]
    exact get_d_194 i h1 hlt
  · rw [show dj_0_97 = d_194 ++ d_195 from rfl, list_getElem?_append_right _ _ _ (by rw [d_194_len]; omega),
        show i - 6208 - d_194.length = i - 6240 by rw [d_194_len]; omega]
    exact get_d_195 i (by omega) h2
private abbrev dj_0_98 : List Nat := RiscvArtifact.data_join_0_98
private theorem dj_0_98_len : dj_0_98.length = 64 := by
  show (d_196 ++ d_197).length = 64; rw [List.length_append, d_196_len, d_197_len]
private theorem get_dj_0_98 (i : Nat) (h1 : 6272 ≤ i) (h2 : i < 6336) :
    dj_0_98[i - 6272]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6304
  · rw [show dj_0_98 = d_196 ++ d_197 from rfl, list_getElem?_append_left _ _ _ (by rw [d_196_len]; omega)]
    exact get_d_196 i h1 hlt
  · rw [show dj_0_98 = d_196 ++ d_197 from rfl, list_getElem?_append_right _ _ _ (by rw [d_196_len]; omega),
        show i - 6272 - d_196.length = i - 6304 by rw [d_196_len]; omega]
    exact get_d_197 i (by omega) h2
private abbrev dj_0_99 : List Nat := RiscvArtifact.data_join_0_99
private theorem dj_0_99_len : dj_0_99.length = 64 := by
  show (d_198 ++ d_199).length = 64; rw [List.length_append, d_198_len, d_199_len]
private theorem get_dj_0_99 (i : Nat) (h1 : 6336 ≤ i) (h2 : i < 6400) :
    dj_0_99[i - 6336]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6368
  · rw [show dj_0_99 = d_198 ++ d_199 from rfl, list_getElem?_append_left _ _ _ (by rw [d_198_len]; omega)]
    exact get_d_198 i h1 hlt
  · rw [show dj_0_99 = d_198 ++ d_199 from rfl, list_getElem?_append_right _ _ _ (by rw [d_198_len]; omega),
        show i - 6336 - d_198.length = i - 6368 by rw [d_198_len]; omega]
    exact get_d_199 i (by omega) h2
private abbrev dj_0_100 : List Nat := RiscvArtifact.data_join_0_100
private theorem dj_0_100_len : dj_0_100.length = 64 := by
  show (d_200 ++ d_201).length = 64; rw [List.length_append, d_200_len, d_201_len]
private theorem get_dj_0_100 (i : Nat) (h1 : 6400 ≤ i) (h2 : i < 6464) :
    dj_0_100[i - 6400]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6432
  · rw [show dj_0_100 = d_200 ++ d_201 from rfl, list_getElem?_append_left _ _ _ (by rw [d_200_len]; omega)]
    exact get_d_200 i h1 hlt
  · rw [show dj_0_100 = d_200 ++ d_201 from rfl, list_getElem?_append_right _ _ _ (by rw [d_200_len]; omega),
        show i - 6400 - d_200.length = i - 6432 by rw [d_200_len]; omega]
    exact get_d_201 i (by omega) h2
private abbrev dj_0_101 : List Nat := RiscvArtifact.data_join_0_101
private theorem dj_0_101_len : dj_0_101.length = 64 := by
  show (d_202 ++ d_203).length = 64; rw [List.length_append, d_202_len, d_203_len]
private theorem get_dj_0_101 (i : Nat) (h1 : 6464 ≤ i) (h2 : i < 6528) :
    dj_0_101[i - 6464]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6496
  · rw [show dj_0_101 = d_202 ++ d_203 from rfl, list_getElem?_append_left _ _ _ (by rw [d_202_len]; omega)]
    exact get_d_202 i h1 hlt
  · rw [show dj_0_101 = d_202 ++ d_203 from rfl, list_getElem?_append_right _ _ _ (by rw [d_202_len]; omega),
        show i - 6464 - d_202.length = i - 6496 by rw [d_202_len]; omega]
    exact get_d_203 i (by omega) h2
private abbrev dj_0_102 : List Nat := RiscvArtifact.data_join_0_102
private theorem dj_0_102_len : dj_0_102.length = 64 := by
  show (d_204 ++ d_205).length = 64; rw [List.length_append, d_204_len, d_205_len]
private theorem get_dj_0_102 (i : Nat) (h1 : 6528 ≤ i) (h2 : i < 6592) :
    dj_0_102[i - 6528]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6560
  · rw [show dj_0_102 = d_204 ++ d_205 from rfl, list_getElem?_append_left _ _ _ (by rw [d_204_len]; omega)]
    exact get_d_204 i h1 hlt
  · rw [show dj_0_102 = d_204 ++ d_205 from rfl, list_getElem?_append_right _ _ _ (by rw [d_204_len]; omega),
        show i - 6528 - d_204.length = i - 6560 by rw [d_204_len]; omega]
    exact get_d_205 i (by omega) h2
private abbrev dj_0_103 : List Nat := RiscvArtifact.data_join_0_103
private theorem dj_0_103_len : dj_0_103.length = 64 := by
  show (d_206 ++ d_207).length = 64; rw [List.length_append, d_206_len, d_207_len]
private theorem get_dj_0_103 (i : Nat) (h1 : 6592 ≤ i) (h2 : i < 6656) :
    dj_0_103[i - 6592]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6624
  · rw [show dj_0_103 = d_206 ++ d_207 from rfl, list_getElem?_append_left _ _ _ (by rw [d_206_len]; omega)]
    exact get_d_206 i h1 hlt
  · rw [show dj_0_103 = d_206 ++ d_207 from rfl, list_getElem?_append_right _ _ _ (by rw [d_206_len]; omega),
        show i - 6592 - d_206.length = i - 6624 by rw [d_206_len]; omega]
    exact get_d_207 i (by omega) h2
private abbrev dj_0_104 : List Nat := RiscvArtifact.data_join_0_104
private theorem dj_0_104_len : dj_0_104.length = 64 := by
  show (d_208 ++ d_209).length = 64; rw [List.length_append, d_208_len, d_209_len]
private theorem get_dj_0_104 (i : Nat) (h1 : 6656 ≤ i) (h2 : i < 6720) :
    dj_0_104[i - 6656]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6688
  · rw [show dj_0_104 = d_208 ++ d_209 from rfl, list_getElem?_append_left _ _ _ (by rw [d_208_len]; omega)]
    exact get_d_208 i h1 hlt
  · rw [show dj_0_104 = d_208 ++ d_209 from rfl, list_getElem?_append_right _ _ _ (by rw [d_208_len]; omega),
        show i - 6656 - d_208.length = i - 6688 by rw [d_208_len]; omega]
    exact get_d_209 i (by omega) h2
private abbrev dj_0_105 : List Nat := RiscvArtifact.data_join_0_105
private theorem dj_0_105_len : dj_0_105.length = 64 := by
  show (d_210 ++ d_211).length = 64; rw [List.length_append, d_210_len, d_211_len]
private theorem get_dj_0_105 (i : Nat) (h1 : 6720 ≤ i) (h2 : i < 6784) :
    dj_0_105[i - 6720]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6752
  · rw [show dj_0_105 = d_210 ++ d_211 from rfl, list_getElem?_append_left _ _ _ (by rw [d_210_len]; omega)]
    exact get_d_210 i h1 hlt
  · rw [show dj_0_105 = d_210 ++ d_211 from rfl, list_getElem?_append_right _ _ _ (by rw [d_210_len]; omega),
        show i - 6720 - d_210.length = i - 6752 by rw [d_210_len]; omega]
    exact get_d_211 i (by omega) h2
private abbrev dj_0_106 : List Nat := RiscvArtifact.data_join_0_106
private theorem dj_0_106_len : dj_0_106.length = 64 := by
  show (d_212 ++ d_213).length = 64; rw [List.length_append, d_212_len, d_213_len]
private theorem get_dj_0_106 (i : Nat) (h1 : 6784 ≤ i) (h2 : i < 6848) :
    dj_0_106[i - 6784]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6816
  · rw [show dj_0_106 = d_212 ++ d_213 from rfl, list_getElem?_append_left _ _ _ (by rw [d_212_len]; omega)]
    exact get_d_212 i h1 hlt
  · rw [show dj_0_106 = d_212 ++ d_213 from rfl, list_getElem?_append_right _ _ _ (by rw [d_212_len]; omega),
        show i - 6784 - d_212.length = i - 6816 by rw [d_212_len]; omega]
    exact get_d_213 i (by omega) h2
private abbrev dj_0_107 : List Nat := RiscvArtifact.data_join_0_107
private theorem dj_0_107_len : dj_0_107.length = 64 := by
  show (d_214 ++ d_215).length = 64; rw [List.length_append, d_214_len, d_215_len]
private theorem get_dj_0_107 (i : Nat) (h1 : 6848 ≤ i) (h2 : i < 6912) :
    dj_0_107[i - 6848]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6880
  · rw [show dj_0_107 = d_214 ++ d_215 from rfl, list_getElem?_append_left _ _ _ (by rw [d_214_len]; omega)]
    exact get_d_214 i h1 hlt
  · rw [show dj_0_107 = d_214 ++ d_215 from rfl, list_getElem?_append_right _ _ _ (by rw [d_214_len]; omega),
        show i - 6848 - d_214.length = i - 6880 by rw [d_214_len]; omega]
    exact get_d_215 i (by omega) h2
private abbrev dj_0_108 : List Nat := RiscvArtifact.data_join_0_108
private theorem dj_0_108_len : dj_0_108.length = 64 := by
  show (d_216 ++ d_217).length = 64; rw [List.length_append, d_216_len, d_217_len]
private theorem get_dj_0_108 (i : Nat) (h1 : 6912 ≤ i) (h2 : i < 6976) :
    dj_0_108[i - 6912]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6944
  · rw [show dj_0_108 = d_216 ++ d_217 from rfl, list_getElem?_append_left _ _ _ (by rw [d_216_len]; omega)]
    exact get_d_216 i h1 hlt
  · rw [show dj_0_108 = d_216 ++ d_217 from rfl, list_getElem?_append_right _ _ _ (by rw [d_216_len]; omega),
        show i - 6912 - d_216.length = i - 6944 by rw [d_216_len]; omega]
    exact get_d_217 i (by omega) h2
private abbrev dj_0_109 : List Nat := RiscvArtifact.data_join_0_109
private theorem dj_0_109_len : dj_0_109.length = 64 := by
  show (d_218 ++ d_219).length = 64; rw [List.length_append, d_218_len, d_219_len]
private theorem get_dj_0_109 (i : Nat) (h1 : 6976 ≤ i) (h2 : i < 7040) :
    dj_0_109[i - 6976]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7008
  · rw [show dj_0_109 = d_218 ++ d_219 from rfl, list_getElem?_append_left _ _ _ (by rw [d_218_len]; omega)]
    exact get_d_218 i h1 hlt
  · rw [show dj_0_109 = d_218 ++ d_219 from rfl, list_getElem?_append_right _ _ _ (by rw [d_218_len]; omega),
        show i - 6976 - d_218.length = i - 7008 by rw [d_218_len]; omega]
    exact get_d_219 i (by omega) h2
private abbrev dj_0_110 : List Nat := RiscvArtifact.data_join_0_110
private theorem dj_0_110_len : dj_0_110.length = 64 := by
  show (d_220 ++ d_221).length = 64; rw [List.length_append, d_220_len, d_221_len]
private theorem get_dj_0_110 (i : Nat) (h1 : 7040 ≤ i) (h2 : i < 7104) :
    dj_0_110[i - 7040]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7072
  · rw [show dj_0_110 = d_220 ++ d_221 from rfl, list_getElem?_append_left _ _ _ (by rw [d_220_len]; omega)]
    exact get_d_220 i h1 hlt
  · rw [show dj_0_110 = d_220 ++ d_221 from rfl, list_getElem?_append_right _ _ _ (by rw [d_220_len]; omega),
        show i - 7040 - d_220.length = i - 7072 by rw [d_220_len]; omega]
    exact get_d_221 i (by omega) h2
private abbrev dj_0_111 : List Nat := RiscvArtifact.data_join_0_111
private theorem dj_0_111_len : dj_0_111.length = 64 := by
  show (d_222 ++ d_223).length = 64; rw [List.length_append, d_222_len, d_223_len]
private theorem get_dj_0_111 (i : Nat) (h1 : 7104 ≤ i) (h2 : i < 7168) :
    dj_0_111[i - 7104]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7136
  · rw [show dj_0_111 = d_222 ++ d_223 from rfl, list_getElem?_append_left _ _ _ (by rw [d_222_len]; omega)]
    exact get_d_222 i h1 hlt
  · rw [show dj_0_111 = d_222 ++ d_223 from rfl, list_getElem?_append_right _ _ _ (by rw [d_222_len]; omega),
        show i - 7104 - d_222.length = i - 7136 by rw [d_222_len]; omega]
    exact get_d_223 i (by omega) h2
private abbrev dj_0_112 : List Nat := RiscvArtifact.data_join_0_112
private theorem dj_0_112_len : dj_0_112.length = 64 := by
  show (d_224 ++ d_225).length = 64; rw [List.length_append, d_224_len, d_225_len]
private theorem get_dj_0_112 (i : Nat) (h1 : 7168 ≤ i) (h2 : i < 7232) :
    dj_0_112[i - 7168]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7200
  · rw [show dj_0_112 = d_224 ++ d_225 from rfl, list_getElem?_append_left _ _ _ (by rw [d_224_len]; omega)]
    exact get_d_224 i h1 hlt
  · rw [show dj_0_112 = d_224 ++ d_225 from rfl, list_getElem?_append_right _ _ _ (by rw [d_224_len]; omega),
        show i - 7168 - d_224.length = i - 7200 by rw [d_224_len]; omega]
    exact get_d_225 i (by omega) h2
private abbrev dj_0_113 : List Nat := RiscvArtifact.data_join_0_113
private theorem dj_0_113_len : dj_0_113.length = 64 := by
  show (d_226 ++ d_227).length = 64; rw [List.length_append, d_226_len, d_227_len]
private theorem get_dj_0_113 (i : Nat) (h1 : 7232 ≤ i) (h2 : i < 7296) :
    dj_0_113[i - 7232]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7264
  · rw [show dj_0_113 = d_226 ++ d_227 from rfl, list_getElem?_append_left _ _ _ (by rw [d_226_len]; omega)]
    exact get_d_226 i h1 hlt
  · rw [show dj_0_113 = d_226 ++ d_227 from rfl, list_getElem?_append_right _ _ _ (by rw [d_226_len]; omega),
        show i - 7232 - d_226.length = i - 7264 by rw [d_226_len]; omega]
    exact get_d_227 i (by omega) h2
private abbrev dj_0_114 : List Nat := RiscvArtifact.data_join_0_114
private theorem dj_0_114_len : dj_0_114.length = 64 := by
  show (d_228 ++ d_229).length = 64; rw [List.length_append, d_228_len, d_229_len]
private theorem get_dj_0_114 (i : Nat) (h1 : 7296 ≤ i) (h2 : i < 7360) :
    dj_0_114[i - 7296]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7328
  · rw [show dj_0_114 = d_228 ++ d_229 from rfl, list_getElem?_append_left _ _ _ (by rw [d_228_len]; omega)]
    exact get_d_228 i h1 hlt
  · rw [show dj_0_114 = d_228 ++ d_229 from rfl, list_getElem?_append_right _ _ _ (by rw [d_228_len]; omega),
        show i - 7296 - d_228.length = i - 7328 by rw [d_228_len]; omega]
    exact get_d_229 i (by omega) h2
private abbrev dj_0_115 : List Nat := RiscvArtifact.data_join_0_115
private theorem dj_0_115_len : dj_0_115.length = 64 := by
  show (d_230 ++ d_231).length = 64; rw [List.length_append, d_230_len, d_231_len]
private theorem get_dj_0_115 (i : Nat) (h1 : 7360 ≤ i) (h2 : i < 7424) :
    dj_0_115[i - 7360]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7392
  · rw [show dj_0_115 = d_230 ++ d_231 from rfl, list_getElem?_append_left _ _ _ (by rw [d_230_len]; omega)]
    exact get_d_230 i h1 hlt
  · rw [show dj_0_115 = d_230 ++ d_231 from rfl, list_getElem?_append_right _ _ _ (by rw [d_230_len]; omega),
        show i - 7360 - d_230.length = i - 7392 by rw [d_230_len]; omega]
    exact get_d_231 i (by omega) h2
private abbrev dj_0_116 : List Nat := RiscvArtifact.data_join_0_116
private theorem dj_0_116_len : dj_0_116.length = 64 := by
  show (d_232 ++ d_233).length = 64; rw [List.length_append, d_232_len, d_233_len]
private theorem get_dj_0_116 (i : Nat) (h1 : 7424 ≤ i) (h2 : i < 7488) :
    dj_0_116[i - 7424]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7456
  · rw [show dj_0_116 = d_232 ++ d_233 from rfl, list_getElem?_append_left _ _ _ (by rw [d_232_len]; omega)]
    exact get_d_232 i h1 hlt
  · rw [show dj_0_116 = d_232 ++ d_233 from rfl, list_getElem?_append_right _ _ _ (by rw [d_232_len]; omega),
        show i - 7424 - d_232.length = i - 7456 by rw [d_232_len]; omega]
    exact get_d_233 i (by omega) h2
private abbrev dj_0_117 : List Nat := RiscvArtifact.data_join_0_117
private theorem dj_0_117_len : dj_0_117.length = 64 := by
  show (d_234 ++ d_235).length = 64; rw [List.length_append, d_234_len, d_235_len]
private theorem get_dj_0_117 (i : Nat) (h1 : 7488 ≤ i) (h2 : i < 7552) :
    dj_0_117[i - 7488]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7520
  · rw [show dj_0_117 = d_234 ++ d_235 from rfl, list_getElem?_append_left _ _ _ (by rw [d_234_len]; omega)]
    exact get_d_234 i h1 hlt
  · rw [show dj_0_117 = d_234 ++ d_235 from rfl, list_getElem?_append_right _ _ _ (by rw [d_234_len]; omega),
        show i - 7488 - d_234.length = i - 7520 by rw [d_234_len]; omega]
    exact get_d_235 i (by omega) h2
private abbrev dj_0_118 : List Nat := RiscvArtifact.data_join_0_118
private theorem dj_0_118_len : dj_0_118.length = 64 := by
  show (d_236 ++ d_237).length = 64; rw [List.length_append, d_236_len, d_237_len]
private theorem get_dj_0_118 (i : Nat) (h1 : 7552 ≤ i) (h2 : i < 7616) :
    dj_0_118[i - 7552]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7584
  · rw [show dj_0_118 = d_236 ++ d_237 from rfl, list_getElem?_append_left _ _ _ (by rw [d_236_len]; omega)]
    exact get_d_236 i h1 hlt
  · rw [show dj_0_118 = d_236 ++ d_237 from rfl, list_getElem?_append_right _ _ _ (by rw [d_236_len]; omega),
        show i - 7552 - d_236.length = i - 7584 by rw [d_236_len]; omega]
    exact get_d_237 i (by omega) h2
private abbrev dj_0_119 : List Nat := RiscvArtifact.data_join_0_119
private theorem dj_0_119_len : dj_0_119.length = 64 := by
  show (d_238 ++ d_239).length = 64; rw [List.length_append, d_238_len, d_239_len]
private theorem get_dj_0_119 (i : Nat) (h1 : 7616 ≤ i) (h2 : i < 7680) :
    dj_0_119[i - 7616]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7648
  · rw [show dj_0_119 = d_238 ++ d_239 from rfl, list_getElem?_append_left _ _ _ (by rw [d_238_len]; omega)]
    exact get_d_238 i h1 hlt
  · rw [show dj_0_119 = d_238 ++ d_239 from rfl, list_getElem?_append_right _ _ _ (by rw [d_238_len]; omega),
        show i - 7616 - d_238.length = i - 7648 by rw [d_238_len]; omega]
    exact get_d_239 i (by omega) h2
private abbrev dj_0_120 : List Nat := RiscvArtifact.data_join_0_120
private theorem dj_0_120_len : dj_0_120.length = 64 := by
  show (d_240 ++ d_241).length = 64; rw [List.length_append, d_240_len, d_241_len]
private theorem get_dj_0_120 (i : Nat) (h1 : 7680 ≤ i) (h2 : i < 7744) :
    dj_0_120[i - 7680]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7712
  · rw [show dj_0_120 = d_240 ++ d_241 from rfl, list_getElem?_append_left _ _ _ (by rw [d_240_len]; omega)]
    exact get_d_240 i h1 hlt
  · rw [show dj_0_120 = d_240 ++ d_241 from rfl, list_getElem?_append_right _ _ _ (by rw [d_240_len]; omega),
        show i - 7680 - d_240.length = i - 7712 by rw [d_240_len]; omega]
    exact get_d_241 i (by omega) h2
private abbrev dj_0_121 : List Nat := RiscvArtifact.data_join_0_121
private theorem dj_0_121_len : dj_0_121.length = 64 := by
  show (d_242 ++ d_243).length = 64; rw [List.length_append, d_242_len, d_243_len]
private theorem get_dj_0_121 (i : Nat) (h1 : 7744 ≤ i) (h2 : i < 7808) :
    dj_0_121[i - 7744]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7776
  · rw [show dj_0_121 = d_242 ++ d_243 from rfl, list_getElem?_append_left _ _ _ (by rw [d_242_len]; omega)]
    exact get_d_242 i h1 hlt
  · rw [show dj_0_121 = d_242 ++ d_243 from rfl, list_getElem?_append_right _ _ _ (by rw [d_242_len]; omega),
        show i - 7744 - d_242.length = i - 7776 by rw [d_242_len]; omega]
    exact get_d_243 i (by omega) h2
private abbrev dj_0_122 : List Nat := RiscvArtifact.data_join_0_122
private theorem dj_0_122_len : dj_0_122.length = 64 := by
  show (d_244 ++ d_245).length = 64; rw [List.length_append, d_244_len, d_245_len]
private theorem get_dj_0_122 (i : Nat) (h1 : 7808 ≤ i) (h2 : i < 7872) :
    dj_0_122[i - 7808]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7840
  · rw [show dj_0_122 = d_244 ++ d_245 from rfl, list_getElem?_append_left _ _ _ (by rw [d_244_len]; omega)]
    exact get_d_244 i h1 hlt
  · rw [show dj_0_122 = d_244 ++ d_245 from rfl, list_getElem?_append_right _ _ _ (by rw [d_244_len]; omega),
        show i - 7808 - d_244.length = i - 7840 by rw [d_244_len]; omega]
    exact get_d_245 i (by omega) h2
private abbrev dj_0_123 : List Nat := RiscvArtifact.data_join_0_123
private theorem dj_0_123_len : dj_0_123.length = 64 := by
  show (d_246 ++ d_247).length = 64; rw [List.length_append, d_246_len, d_247_len]
private theorem get_dj_0_123 (i : Nat) (h1 : 7872 ≤ i) (h2 : i < 7936) :
    dj_0_123[i - 7872]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7904
  · rw [show dj_0_123 = d_246 ++ d_247 from rfl, list_getElem?_append_left _ _ _ (by rw [d_246_len]; omega)]
    exact get_d_246 i h1 hlt
  · rw [show dj_0_123 = d_246 ++ d_247 from rfl, list_getElem?_append_right _ _ _ (by rw [d_246_len]; omega),
        show i - 7872 - d_246.length = i - 7904 by rw [d_246_len]; omega]
    exact get_d_247 i (by omega) h2
private abbrev dj_0_124 : List Nat := RiscvArtifact.data_join_0_124
private theorem dj_0_124_len : dj_0_124.length = 64 := by
  show (d_248 ++ d_249).length = 64; rw [List.length_append, d_248_len, d_249_len]
private theorem get_dj_0_124 (i : Nat) (h1 : 7936 ≤ i) (h2 : i < 8000) :
    dj_0_124[i - 7936]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7968
  · rw [show dj_0_124 = d_248 ++ d_249 from rfl, list_getElem?_append_left _ _ _ (by rw [d_248_len]; omega)]
    exact get_d_248 i h1 hlt
  · rw [show dj_0_124 = d_248 ++ d_249 from rfl, list_getElem?_append_right _ _ _ (by rw [d_248_len]; omega),
        show i - 7936 - d_248.length = i - 7968 by rw [d_248_len]; omega]
    exact get_d_249 i (by omega) h2
private abbrev dj_0_125 : List Nat := RiscvArtifact.data_join_0_125
private theorem dj_0_125_len : dj_0_125.length = 64 := by
  show (d_250 ++ d_251).length = 64; rw [List.length_append, d_250_len, d_251_len]
private theorem get_dj_0_125 (i : Nat) (h1 : 8000 ≤ i) (h2 : i < 8064) :
    dj_0_125[i - 8000]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 8032
  · rw [show dj_0_125 = d_250 ++ d_251 from rfl, list_getElem?_append_left _ _ _ (by rw [d_250_len]; omega)]
    exact get_d_250 i h1 hlt
  · rw [show dj_0_125 = d_250 ++ d_251 from rfl, list_getElem?_append_right _ _ _ (by rw [d_250_len]; omega),
        show i - 8000 - d_250.length = i - 8032 by rw [d_250_len]; omega]
    exact get_d_251 i (by omega) h2
private abbrev dj_0_126 : List Nat := RiscvArtifact.data_join_0_126
private theorem dj_0_126_len : dj_0_126.length = 64 := by
  show (d_252 ++ d_253).length = 64; rw [List.length_append, d_252_len, d_253_len]
private theorem get_dj_0_126 (i : Nat) (h1 : 8064 ≤ i) (h2 : i < 8128) :
    dj_0_126[i - 8064]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 8096
  · rw [show dj_0_126 = d_252 ++ d_253 from rfl, list_getElem?_append_left _ _ _ (by rw [d_252_len]; omega)]
    exact get_d_252 i h1 hlt
  · rw [show dj_0_126 = d_252 ++ d_253 from rfl, list_getElem?_append_right _ _ _ (by rw [d_252_len]; omega),
        show i - 8064 - d_252.length = i - 8096 by rw [d_252_len]; omega]
    exact get_d_253 i (by omega) h2
private abbrev dj_0_127 : List Nat := RiscvArtifact.data_join_0_127
private theorem dj_0_127_len : dj_0_127.length = 64 := by
  show (d_254 ++ d_255).length = 64; rw [List.length_append, d_254_len, d_255_len]
private theorem get_dj_0_127 (i : Nat) (h1 : 8128 ≤ i) (h2 : i < 8192) :
    dj_0_127[i - 8128]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 8160
  · rw [show dj_0_127 = d_254 ++ d_255 from rfl, list_getElem?_append_left _ _ _ (by rw [d_254_len]; omega)]
    exact get_d_254 i h1 hlt
  · rw [show dj_0_127 = d_254 ++ d_255 from rfl, list_getElem?_append_right _ _ _ (by rw [d_254_len]; omega),
        show i - 8128 - d_254.length = i - 8160 by rw [d_254_len]; omega]
    exact get_d_255 i (by omega) h2
private abbrev dj_1_0 : List Nat := RiscvArtifact.data_join_1_0
private theorem dj_1_0_len : dj_1_0.length = 128 := by
  show (dj_0_0 ++ dj_0_1).length = 128; rw [List.length_append, dj_0_0_len, dj_0_1_len]
private theorem get_dj_1_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 128) :
    dj_1_0[i - 0]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 64
  · rw [show dj_1_0 = dj_0_0 ++ dj_0_1 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_0_len]; omega)]
    exact get_dj_0_0 i h1 hlt
  · rw [show dj_1_0 = dj_0_0 ++ dj_0_1 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_0_len]; omega),
        show i - 0 - dj_0_0.length = i - 64 by rw [dj_0_0_len]; omega]
    exact get_dj_0_1 i (by omega) h2
private abbrev dj_1_1 : List Nat := RiscvArtifact.data_join_1_1
private theorem dj_1_1_len : dj_1_1.length = 128 := by
  show (dj_0_2 ++ dj_0_3).length = 128; rw [List.length_append, dj_0_2_len, dj_0_3_len]
private theorem get_dj_1_1 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 256) :
    dj_1_1[i - 128]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 192
  · rw [show dj_1_1 = dj_0_2 ++ dj_0_3 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_2_len]; omega)]
    exact get_dj_0_2 i h1 hlt
  · rw [show dj_1_1 = dj_0_2 ++ dj_0_3 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_2_len]; omega),
        show i - 128 - dj_0_2.length = i - 192 by rw [dj_0_2_len]; omega]
    exact get_dj_0_3 i (by omega) h2
private abbrev dj_1_2 : List Nat := RiscvArtifact.data_join_1_2
private theorem dj_1_2_len : dj_1_2.length = 128 := by
  show (dj_0_4 ++ dj_0_5).length = 128; rw [List.length_append, dj_0_4_len, dj_0_5_len]
private theorem get_dj_1_2 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 384) :
    dj_1_2[i - 256]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 320
  · rw [show dj_1_2 = dj_0_4 ++ dj_0_5 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_4_len]; omega)]
    exact get_dj_0_4 i h1 hlt
  · rw [show dj_1_2 = dj_0_4 ++ dj_0_5 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_4_len]; omega),
        show i - 256 - dj_0_4.length = i - 320 by rw [dj_0_4_len]; omega]
    exact get_dj_0_5 i (by omega) h2
private abbrev dj_1_3 : List Nat := RiscvArtifact.data_join_1_3
private theorem dj_1_3_len : dj_1_3.length = 128 := by
  show (dj_0_6 ++ dj_0_7).length = 128; rw [List.length_append, dj_0_6_len, dj_0_7_len]
private theorem get_dj_1_3 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 512) :
    dj_1_3[i - 384]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 448
  · rw [show dj_1_3 = dj_0_6 ++ dj_0_7 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_6_len]; omega)]
    exact get_dj_0_6 i h1 hlt
  · rw [show dj_1_3 = dj_0_6 ++ dj_0_7 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_6_len]; omega),
        show i - 384 - dj_0_6.length = i - 448 by rw [dj_0_6_len]; omega]
    exact get_dj_0_7 i (by omega) h2
private abbrev dj_1_4 : List Nat := RiscvArtifact.data_join_1_4
private theorem dj_1_4_len : dj_1_4.length = 128 := by
  show (dj_0_8 ++ dj_0_9).length = 128; rw [List.length_append, dj_0_8_len, dj_0_9_len]
private theorem get_dj_1_4 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 640) :
    dj_1_4[i - 512]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 576
  · rw [show dj_1_4 = dj_0_8 ++ dj_0_9 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_8_len]; omega)]
    exact get_dj_0_8 i h1 hlt
  · rw [show dj_1_4 = dj_0_8 ++ dj_0_9 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_8_len]; omega),
        show i - 512 - dj_0_8.length = i - 576 by rw [dj_0_8_len]; omega]
    exact get_dj_0_9 i (by omega) h2
private abbrev dj_1_5 : List Nat := RiscvArtifact.data_join_1_5
private theorem dj_1_5_len : dj_1_5.length = 128 := by
  show (dj_0_10 ++ dj_0_11).length = 128; rw [List.length_append, dj_0_10_len, dj_0_11_len]
private theorem get_dj_1_5 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 768) :
    dj_1_5[i - 640]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 704
  · rw [show dj_1_5 = dj_0_10 ++ dj_0_11 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_10_len]; omega)]
    exact get_dj_0_10 i h1 hlt
  · rw [show dj_1_5 = dj_0_10 ++ dj_0_11 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_10_len]; omega),
        show i - 640 - dj_0_10.length = i - 704 by rw [dj_0_10_len]; omega]
    exact get_dj_0_11 i (by omega) h2
private abbrev dj_1_6 : List Nat := RiscvArtifact.data_join_1_6
private theorem dj_1_6_len : dj_1_6.length = 128 := by
  show (dj_0_12 ++ dj_0_13).length = 128; rw [List.length_append, dj_0_12_len, dj_0_13_len]
private theorem get_dj_1_6 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 896) :
    dj_1_6[i - 768]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 832
  · rw [show dj_1_6 = dj_0_12 ++ dj_0_13 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_12_len]; omega)]
    exact get_dj_0_12 i h1 hlt
  · rw [show dj_1_6 = dj_0_12 ++ dj_0_13 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_12_len]; omega),
        show i - 768 - dj_0_12.length = i - 832 by rw [dj_0_12_len]; omega]
    exact get_dj_0_13 i (by omega) h2
private abbrev dj_1_7 : List Nat := RiscvArtifact.data_join_1_7
private theorem dj_1_7_len : dj_1_7.length = 128 := by
  show (dj_0_14 ++ dj_0_15).length = 128; rw [List.length_append, dj_0_14_len, dj_0_15_len]
private theorem get_dj_1_7 (i : Nat) (h1 : 896 ≤ i) (h2 : i < 1024) :
    dj_1_7[i - 896]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 960
  · rw [show dj_1_7 = dj_0_14 ++ dj_0_15 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_14_len]; omega)]
    exact get_dj_0_14 i h1 hlt
  · rw [show dj_1_7 = dj_0_14 ++ dj_0_15 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_14_len]; omega),
        show i - 896 - dj_0_14.length = i - 960 by rw [dj_0_14_len]; omega]
    exact get_dj_0_15 i (by omega) h2
private abbrev dj_1_8 : List Nat := RiscvArtifact.data_join_1_8
private theorem dj_1_8_len : dj_1_8.length = 128 := by
  show (dj_0_16 ++ dj_0_17).length = 128; rw [List.length_append, dj_0_16_len, dj_0_17_len]
private theorem get_dj_1_8 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1152) :
    dj_1_8[i - 1024]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1088
  · rw [show dj_1_8 = dj_0_16 ++ dj_0_17 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_16_len]; omega)]
    exact get_dj_0_16 i h1 hlt
  · rw [show dj_1_8 = dj_0_16 ++ dj_0_17 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_16_len]; omega),
        show i - 1024 - dj_0_16.length = i - 1088 by rw [dj_0_16_len]; omega]
    exact get_dj_0_17 i (by omega) h2
private abbrev dj_1_9 : List Nat := RiscvArtifact.data_join_1_9
private theorem dj_1_9_len : dj_1_9.length = 128 := by
  show (dj_0_18 ++ dj_0_19).length = 128; rw [List.length_append, dj_0_18_len, dj_0_19_len]
private theorem get_dj_1_9 (i : Nat) (h1 : 1152 ≤ i) (h2 : i < 1280) :
    dj_1_9[i - 1152]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1216
  · rw [show dj_1_9 = dj_0_18 ++ dj_0_19 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_18_len]; omega)]
    exact get_dj_0_18 i h1 hlt
  · rw [show dj_1_9 = dj_0_18 ++ dj_0_19 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_18_len]; omega),
        show i - 1152 - dj_0_18.length = i - 1216 by rw [dj_0_18_len]; omega]
    exact get_dj_0_19 i (by omega) h2
private abbrev dj_1_10 : List Nat := RiscvArtifact.data_join_1_10
private theorem dj_1_10_len : dj_1_10.length = 128 := by
  show (dj_0_20 ++ dj_0_21).length = 128; rw [List.length_append, dj_0_20_len, dj_0_21_len]
private theorem get_dj_1_10 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1408) :
    dj_1_10[i - 1280]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1344
  · rw [show dj_1_10 = dj_0_20 ++ dj_0_21 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_20_len]; omega)]
    exact get_dj_0_20 i h1 hlt
  · rw [show dj_1_10 = dj_0_20 ++ dj_0_21 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_20_len]; omega),
        show i - 1280 - dj_0_20.length = i - 1344 by rw [dj_0_20_len]; omega]
    exact get_dj_0_21 i (by omega) h2
private abbrev dj_1_11 : List Nat := RiscvArtifact.data_join_1_11
private theorem dj_1_11_len : dj_1_11.length = 128 := by
  show (dj_0_22 ++ dj_0_23).length = 128; rw [List.length_append, dj_0_22_len, dj_0_23_len]
private theorem get_dj_1_11 (i : Nat) (h1 : 1408 ≤ i) (h2 : i < 1536) :
    dj_1_11[i - 1408]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1472
  · rw [show dj_1_11 = dj_0_22 ++ dj_0_23 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_22_len]; omega)]
    exact get_dj_0_22 i h1 hlt
  · rw [show dj_1_11 = dj_0_22 ++ dj_0_23 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_22_len]; omega),
        show i - 1408 - dj_0_22.length = i - 1472 by rw [dj_0_22_len]; omega]
    exact get_dj_0_23 i (by omega) h2
private abbrev dj_1_12 : List Nat := RiscvArtifact.data_join_1_12
private theorem dj_1_12_len : dj_1_12.length = 128 := by
  show (dj_0_24 ++ dj_0_25).length = 128; rw [List.length_append, dj_0_24_len, dj_0_25_len]
private theorem get_dj_1_12 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1664) :
    dj_1_12[i - 1536]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1600
  · rw [show dj_1_12 = dj_0_24 ++ dj_0_25 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_24_len]; omega)]
    exact get_dj_0_24 i h1 hlt
  · rw [show dj_1_12 = dj_0_24 ++ dj_0_25 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_24_len]; omega),
        show i - 1536 - dj_0_24.length = i - 1600 by rw [dj_0_24_len]; omega]
    exact get_dj_0_25 i (by omega) h2
private abbrev dj_1_13 : List Nat := RiscvArtifact.data_join_1_13
private theorem dj_1_13_len : dj_1_13.length = 128 := by
  show (dj_0_26 ++ dj_0_27).length = 128; rw [List.length_append, dj_0_26_len, dj_0_27_len]
private theorem get_dj_1_13 (i : Nat) (h1 : 1664 ≤ i) (h2 : i < 1792) :
    dj_1_13[i - 1664]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1728
  · rw [show dj_1_13 = dj_0_26 ++ dj_0_27 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_26_len]; omega)]
    exact get_dj_0_26 i h1 hlt
  · rw [show dj_1_13 = dj_0_26 ++ dj_0_27 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_26_len]; omega),
        show i - 1664 - dj_0_26.length = i - 1728 by rw [dj_0_26_len]; omega]
    exact get_dj_0_27 i (by omega) h2
private abbrev dj_1_14 : List Nat := RiscvArtifact.data_join_1_14
private theorem dj_1_14_len : dj_1_14.length = 128 := by
  show (dj_0_28 ++ dj_0_29).length = 128; rw [List.length_append, dj_0_28_len, dj_0_29_len]
private theorem get_dj_1_14 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 1920) :
    dj_1_14[i - 1792]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1856
  · rw [show dj_1_14 = dj_0_28 ++ dj_0_29 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_28_len]; omega)]
    exact get_dj_0_28 i h1 hlt
  · rw [show dj_1_14 = dj_0_28 ++ dj_0_29 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_28_len]; omega),
        show i - 1792 - dj_0_28.length = i - 1856 by rw [dj_0_28_len]; omega]
    exact get_dj_0_29 i (by omega) h2
private abbrev dj_1_15 : List Nat := RiscvArtifact.data_join_1_15
private theorem dj_1_15_len : dj_1_15.length = 128 := by
  show (dj_0_30 ++ dj_0_31).length = 128; rw [List.length_append, dj_0_30_len, dj_0_31_len]
private theorem get_dj_1_15 (i : Nat) (h1 : 1920 ≤ i) (h2 : i < 2048) :
    dj_1_15[i - 1920]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1984
  · rw [show dj_1_15 = dj_0_30 ++ dj_0_31 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_30_len]; omega)]
    exact get_dj_0_30 i h1 hlt
  · rw [show dj_1_15 = dj_0_30 ++ dj_0_31 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_30_len]; omega),
        show i - 1920 - dj_0_30.length = i - 1984 by rw [dj_0_30_len]; omega]
    exact get_dj_0_31 i (by omega) h2
private abbrev dj_1_16 : List Nat := RiscvArtifact.data_join_1_16
private theorem dj_1_16_len : dj_1_16.length = 128 := by
  show (dj_0_32 ++ dj_0_33).length = 128; rw [List.length_append, dj_0_32_len, dj_0_33_len]
private theorem get_dj_1_16 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2176) :
    dj_1_16[i - 2048]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2112
  · rw [show dj_1_16 = dj_0_32 ++ dj_0_33 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_32_len]; omega)]
    exact get_dj_0_32 i h1 hlt
  · rw [show dj_1_16 = dj_0_32 ++ dj_0_33 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_32_len]; omega),
        show i - 2048 - dj_0_32.length = i - 2112 by rw [dj_0_32_len]; omega]
    exact get_dj_0_33 i (by omega) h2
private abbrev dj_1_17 : List Nat := RiscvArtifact.data_join_1_17
private theorem dj_1_17_len : dj_1_17.length = 128 := by
  show (dj_0_34 ++ dj_0_35).length = 128; rw [List.length_append, dj_0_34_len, dj_0_35_len]
private theorem get_dj_1_17 (i : Nat) (h1 : 2176 ≤ i) (h2 : i < 2304) :
    dj_1_17[i - 2176]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2240
  · rw [show dj_1_17 = dj_0_34 ++ dj_0_35 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_34_len]; omega)]
    exact get_dj_0_34 i h1 hlt
  · rw [show dj_1_17 = dj_0_34 ++ dj_0_35 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_34_len]; omega),
        show i - 2176 - dj_0_34.length = i - 2240 by rw [dj_0_34_len]; omega]
    exact get_dj_0_35 i (by omega) h2
private abbrev dj_1_18 : List Nat := RiscvArtifact.data_join_1_18
private theorem dj_1_18_len : dj_1_18.length = 128 := by
  show (dj_0_36 ++ dj_0_37).length = 128; rw [List.length_append, dj_0_36_len, dj_0_37_len]
private theorem get_dj_1_18 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2432) :
    dj_1_18[i - 2304]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2368
  · rw [show dj_1_18 = dj_0_36 ++ dj_0_37 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_36_len]; omega)]
    exact get_dj_0_36 i h1 hlt
  · rw [show dj_1_18 = dj_0_36 ++ dj_0_37 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_36_len]; omega),
        show i - 2304 - dj_0_36.length = i - 2368 by rw [dj_0_36_len]; omega]
    exact get_dj_0_37 i (by omega) h2
private abbrev dj_1_19 : List Nat := RiscvArtifact.data_join_1_19
private theorem dj_1_19_len : dj_1_19.length = 128 := by
  show (dj_0_38 ++ dj_0_39).length = 128; rw [List.length_append, dj_0_38_len, dj_0_39_len]
private theorem get_dj_1_19 (i : Nat) (h1 : 2432 ≤ i) (h2 : i < 2560) :
    dj_1_19[i - 2432]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2496
  · rw [show dj_1_19 = dj_0_38 ++ dj_0_39 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_38_len]; omega)]
    exact get_dj_0_38 i h1 hlt
  · rw [show dj_1_19 = dj_0_38 ++ dj_0_39 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_38_len]; omega),
        show i - 2432 - dj_0_38.length = i - 2496 by rw [dj_0_38_len]; omega]
    exact get_dj_0_39 i (by omega) h2
private abbrev dj_1_20 : List Nat := RiscvArtifact.data_join_1_20
private theorem dj_1_20_len : dj_1_20.length = 128 := by
  show (dj_0_40 ++ dj_0_41).length = 128; rw [List.length_append, dj_0_40_len, dj_0_41_len]
private theorem get_dj_1_20 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2688) :
    dj_1_20[i - 2560]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2624
  · rw [show dj_1_20 = dj_0_40 ++ dj_0_41 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_40_len]; omega)]
    exact get_dj_0_40 i h1 hlt
  · rw [show dj_1_20 = dj_0_40 ++ dj_0_41 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_40_len]; omega),
        show i - 2560 - dj_0_40.length = i - 2624 by rw [dj_0_40_len]; omega]
    exact get_dj_0_41 i (by omega) h2
private abbrev dj_1_21 : List Nat := RiscvArtifact.data_join_1_21
private theorem dj_1_21_len : dj_1_21.length = 128 := by
  show (dj_0_42 ++ dj_0_43).length = 128; rw [List.length_append, dj_0_42_len, dj_0_43_len]
private theorem get_dj_1_21 (i : Nat) (h1 : 2688 ≤ i) (h2 : i < 2816) :
    dj_1_21[i - 2688]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2752
  · rw [show dj_1_21 = dj_0_42 ++ dj_0_43 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_42_len]; omega)]
    exact get_dj_0_42 i h1 hlt
  · rw [show dj_1_21 = dj_0_42 ++ dj_0_43 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_42_len]; omega),
        show i - 2688 - dj_0_42.length = i - 2752 by rw [dj_0_42_len]; omega]
    exact get_dj_0_43 i (by omega) h2
private abbrev dj_1_22 : List Nat := RiscvArtifact.data_join_1_22
private theorem dj_1_22_len : dj_1_22.length = 128 := by
  show (dj_0_44 ++ dj_0_45).length = 128; rw [List.length_append, dj_0_44_len, dj_0_45_len]
private theorem get_dj_1_22 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 2944) :
    dj_1_22[i - 2816]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2880
  · rw [show dj_1_22 = dj_0_44 ++ dj_0_45 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_44_len]; omega)]
    exact get_dj_0_44 i h1 hlt
  · rw [show dj_1_22 = dj_0_44 ++ dj_0_45 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_44_len]; omega),
        show i - 2816 - dj_0_44.length = i - 2880 by rw [dj_0_44_len]; omega]
    exact get_dj_0_45 i (by omega) h2
private abbrev dj_1_23 : List Nat := RiscvArtifact.data_join_1_23
private theorem dj_1_23_len : dj_1_23.length = 128 := by
  show (dj_0_46 ++ dj_0_47).length = 128; rw [List.length_append, dj_0_46_len, dj_0_47_len]
private theorem get_dj_1_23 (i : Nat) (h1 : 2944 ≤ i) (h2 : i < 3072) :
    dj_1_23[i - 2944]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3008
  · rw [show dj_1_23 = dj_0_46 ++ dj_0_47 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_46_len]; omega)]
    exact get_dj_0_46 i h1 hlt
  · rw [show dj_1_23 = dj_0_46 ++ dj_0_47 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_46_len]; omega),
        show i - 2944 - dj_0_46.length = i - 3008 by rw [dj_0_46_len]; omega]
    exact get_dj_0_47 i (by omega) h2
private abbrev dj_1_24 : List Nat := RiscvArtifact.data_join_1_24
private theorem dj_1_24_len : dj_1_24.length = 128 := by
  show (dj_0_48 ++ dj_0_49).length = 128; rw [List.length_append, dj_0_48_len, dj_0_49_len]
private theorem get_dj_1_24 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3200) :
    dj_1_24[i - 3072]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3136
  · rw [show dj_1_24 = dj_0_48 ++ dj_0_49 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_48_len]; omega)]
    exact get_dj_0_48 i h1 hlt
  · rw [show dj_1_24 = dj_0_48 ++ dj_0_49 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_48_len]; omega),
        show i - 3072 - dj_0_48.length = i - 3136 by rw [dj_0_48_len]; omega]
    exact get_dj_0_49 i (by omega) h2
private abbrev dj_1_25 : List Nat := RiscvArtifact.data_join_1_25
private theorem dj_1_25_len : dj_1_25.length = 128 := by
  show (dj_0_50 ++ dj_0_51).length = 128; rw [List.length_append, dj_0_50_len, dj_0_51_len]
private theorem get_dj_1_25 (i : Nat) (h1 : 3200 ≤ i) (h2 : i < 3328) :
    dj_1_25[i - 3200]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3264
  · rw [show dj_1_25 = dj_0_50 ++ dj_0_51 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_50_len]; omega)]
    exact get_dj_0_50 i h1 hlt
  · rw [show dj_1_25 = dj_0_50 ++ dj_0_51 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_50_len]; omega),
        show i - 3200 - dj_0_50.length = i - 3264 by rw [dj_0_50_len]; omega]
    exact get_dj_0_51 i (by omega) h2
private abbrev dj_1_26 : List Nat := RiscvArtifact.data_join_1_26
private theorem dj_1_26_len : dj_1_26.length = 128 := by
  show (dj_0_52 ++ dj_0_53).length = 128; rw [List.length_append, dj_0_52_len, dj_0_53_len]
private theorem get_dj_1_26 (i : Nat) (h1 : 3328 ≤ i) (h2 : i < 3456) :
    dj_1_26[i - 3328]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3392
  · rw [show dj_1_26 = dj_0_52 ++ dj_0_53 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_52_len]; omega)]
    exact get_dj_0_52 i h1 hlt
  · rw [show dj_1_26 = dj_0_52 ++ dj_0_53 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_52_len]; omega),
        show i - 3328 - dj_0_52.length = i - 3392 by rw [dj_0_52_len]; omega]
    exact get_dj_0_53 i (by omega) h2
private abbrev dj_1_27 : List Nat := RiscvArtifact.data_join_1_27
private theorem dj_1_27_len : dj_1_27.length = 128 := by
  show (dj_0_54 ++ dj_0_55).length = 128; rw [List.length_append, dj_0_54_len, dj_0_55_len]
private theorem get_dj_1_27 (i : Nat) (h1 : 3456 ≤ i) (h2 : i < 3584) :
    dj_1_27[i - 3456]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3520
  · rw [show dj_1_27 = dj_0_54 ++ dj_0_55 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_54_len]; omega)]
    exact get_dj_0_54 i h1 hlt
  · rw [show dj_1_27 = dj_0_54 ++ dj_0_55 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_54_len]; omega),
        show i - 3456 - dj_0_54.length = i - 3520 by rw [dj_0_54_len]; omega]
    exact get_dj_0_55 i (by omega) h2
private abbrev dj_1_28 : List Nat := RiscvArtifact.data_join_1_28
private theorem dj_1_28_len : dj_1_28.length = 128 := by
  show (dj_0_56 ++ dj_0_57).length = 128; rw [List.length_append, dj_0_56_len, dj_0_57_len]
private theorem get_dj_1_28 (i : Nat) (h1 : 3584 ≤ i) (h2 : i < 3712) :
    dj_1_28[i - 3584]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3648
  · rw [show dj_1_28 = dj_0_56 ++ dj_0_57 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_56_len]; omega)]
    exact get_dj_0_56 i h1 hlt
  · rw [show dj_1_28 = dj_0_56 ++ dj_0_57 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_56_len]; omega),
        show i - 3584 - dj_0_56.length = i - 3648 by rw [dj_0_56_len]; omega]
    exact get_dj_0_57 i (by omega) h2
private abbrev dj_1_29 : List Nat := RiscvArtifact.data_join_1_29
private theorem dj_1_29_len : dj_1_29.length = 128 := by
  show (dj_0_58 ++ dj_0_59).length = 128; rw [List.length_append, dj_0_58_len, dj_0_59_len]
private theorem get_dj_1_29 (i : Nat) (h1 : 3712 ≤ i) (h2 : i < 3840) :
    dj_1_29[i - 3712]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3776
  · rw [show dj_1_29 = dj_0_58 ++ dj_0_59 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_58_len]; omega)]
    exact get_dj_0_58 i h1 hlt
  · rw [show dj_1_29 = dj_0_58 ++ dj_0_59 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_58_len]; omega),
        show i - 3712 - dj_0_58.length = i - 3776 by rw [dj_0_58_len]; omega]
    exact get_dj_0_59 i (by omega) h2
private abbrev dj_1_30 : List Nat := RiscvArtifact.data_join_1_30
private theorem dj_1_30_len : dj_1_30.length = 128 := by
  show (dj_0_60 ++ dj_0_61).length = 128; rw [List.length_append, dj_0_60_len, dj_0_61_len]
private theorem get_dj_1_30 (i : Nat) (h1 : 3840 ≤ i) (h2 : i < 3968) :
    dj_1_30[i - 3840]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3904
  · rw [show dj_1_30 = dj_0_60 ++ dj_0_61 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_60_len]; omega)]
    exact get_dj_0_60 i h1 hlt
  · rw [show dj_1_30 = dj_0_60 ++ dj_0_61 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_60_len]; omega),
        show i - 3840 - dj_0_60.length = i - 3904 by rw [dj_0_60_len]; omega]
    exact get_dj_0_61 i (by omega) h2
private abbrev dj_1_31 : List Nat := RiscvArtifact.data_join_1_31
private theorem dj_1_31_len : dj_1_31.length = 128 := by
  show (dj_0_62 ++ dj_0_63).length = 128; rw [List.length_append, dj_0_62_len, dj_0_63_len]
private theorem get_dj_1_31 (i : Nat) (h1 : 3968 ≤ i) (h2 : i < 4096) :
    dj_1_31[i - 3968]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4032
  · rw [show dj_1_31 = dj_0_62 ++ dj_0_63 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_62_len]; omega)]
    exact get_dj_0_62 i h1 hlt
  · rw [show dj_1_31 = dj_0_62 ++ dj_0_63 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_62_len]; omega),
        show i - 3968 - dj_0_62.length = i - 4032 by rw [dj_0_62_len]; omega]
    exact get_dj_0_63 i (by omega) h2
private abbrev dj_1_32 : List Nat := RiscvArtifact.data_join_1_32
private theorem dj_1_32_len : dj_1_32.length = 128 := by
  show (dj_0_64 ++ dj_0_65).length = 128; rw [List.length_append, dj_0_64_len, dj_0_65_len]
private theorem get_dj_1_32 (i : Nat) (h1 : 4096 ≤ i) (h2 : i < 4224) :
    dj_1_32[i - 4096]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4160
  · rw [show dj_1_32 = dj_0_64 ++ dj_0_65 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_64_len]; omega)]
    exact get_dj_0_64 i h1 hlt
  · rw [show dj_1_32 = dj_0_64 ++ dj_0_65 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_64_len]; omega),
        show i - 4096 - dj_0_64.length = i - 4160 by rw [dj_0_64_len]; omega]
    exact get_dj_0_65 i (by omega) h2
private abbrev dj_1_33 : List Nat := RiscvArtifact.data_join_1_33
private theorem dj_1_33_len : dj_1_33.length = 128 := by
  show (dj_0_66 ++ dj_0_67).length = 128; rw [List.length_append, dj_0_66_len, dj_0_67_len]
private theorem get_dj_1_33 (i : Nat) (h1 : 4224 ≤ i) (h2 : i < 4352) :
    dj_1_33[i - 4224]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4288
  · rw [show dj_1_33 = dj_0_66 ++ dj_0_67 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_66_len]; omega)]
    exact get_dj_0_66 i h1 hlt
  · rw [show dj_1_33 = dj_0_66 ++ dj_0_67 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_66_len]; omega),
        show i - 4224 - dj_0_66.length = i - 4288 by rw [dj_0_66_len]; omega]
    exact get_dj_0_67 i (by omega) h2
private abbrev dj_1_34 : List Nat := RiscvArtifact.data_join_1_34
private theorem dj_1_34_len : dj_1_34.length = 128 := by
  show (dj_0_68 ++ dj_0_69).length = 128; rw [List.length_append, dj_0_68_len, dj_0_69_len]
private theorem get_dj_1_34 (i : Nat) (h1 : 4352 ≤ i) (h2 : i < 4480) :
    dj_1_34[i - 4352]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4416
  · rw [show dj_1_34 = dj_0_68 ++ dj_0_69 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_68_len]; omega)]
    exact get_dj_0_68 i h1 hlt
  · rw [show dj_1_34 = dj_0_68 ++ dj_0_69 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_68_len]; omega),
        show i - 4352 - dj_0_68.length = i - 4416 by rw [dj_0_68_len]; omega]
    exact get_dj_0_69 i (by omega) h2
private abbrev dj_1_35 : List Nat := RiscvArtifact.data_join_1_35
private theorem dj_1_35_len : dj_1_35.length = 128 := by
  show (dj_0_70 ++ dj_0_71).length = 128; rw [List.length_append, dj_0_70_len, dj_0_71_len]
private theorem get_dj_1_35 (i : Nat) (h1 : 4480 ≤ i) (h2 : i < 4608) :
    dj_1_35[i - 4480]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4544
  · rw [show dj_1_35 = dj_0_70 ++ dj_0_71 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_70_len]; omega)]
    exact get_dj_0_70 i h1 hlt
  · rw [show dj_1_35 = dj_0_70 ++ dj_0_71 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_70_len]; omega),
        show i - 4480 - dj_0_70.length = i - 4544 by rw [dj_0_70_len]; omega]
    exact get_dj_0_71 i (by omega) h2
private abbrev dj_1_36 : List Nat := RiscvArtifact.data_join_1_36
private theorem dj_1_36_len : dj_1_36.length = 128 := by
  show (dj_0_72 ++ dj_0_73).length = 128; rw [List.length_append, dj_0_72_len, dj_0_73_len]
private theorem get_dj_1_36 (i : Nat) (h1 : 4608 ≤ i) (h2 : i < 4736) :
    dj_1_36[i - 4608]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4672
  · rw [show dj_1_36 = dj_0_72 ++ dj_0_73 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_72_len]; omega)]
    exact get_dj_0_72 i h1 hlt
  · rw [show dj_1_36 = dj_0_72 ++ dj_0_73 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_72_len]; omega),
        show i - 4608 - dj_0_72.length = i - 4672 by rw [dj_0_72_len]; omega]
    exact get_dj_0_73 i (by omega) h2
private abbrev dj_1_37 : List Nat := RiscvArtifact.data_join_1_37
private theorem dj_1_37_len : dj_1_37.length = 128 := by
  show (dj_0_74 ++ dj_0_75).length = 128; rw [List.length_append, dj_0_74_len, dj_0_75_len]
private theorem get_dj_1_37 (i : Nat) (h1 : 4736 ≤ i) (h2 : i < 4864) :
    dj_1_37[i - 4736]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4800
  · rw [show dj_1_37 = dj_0_74 ++ dj_0_75 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_74_len]; omega)]
    exact get_dj_0_74 i h1 hlt
  · rw [show dj_1_37 = dj_0_74 ++ dj_0_75 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_74_len]; omega),
        show i - 4736 - dj_0_74.length = i - 4800 by rw [dj_0_74_len]; omega]
    exact get_dj_0_75 i (by omega) h2
private abbrev dj_1_38 : List Nat := RiscvArtifact.data_join_1_38
private theorem dj_1_38_len : dj_1_38.length = 128 := by
  show (dj_0_76 ++ dj_0_77).length = 128; rw [List.length_append, dj_0_76_len, dj_0_77_len]
private theorem get_dj_1_38 (i : Nat) (h1 : 4864 ≤ i) (h2 : i < 4992) :
    dj_1_38[i - 4864]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4928
  · rw [show dj_1_38 = dj_0_76 ++ dj_0_77 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_76_len]; omega)]
    exact get_dj_0_76 i h1 hlt
  · rw [show dj_1_38 = dj_0_76 ++ dj_0_77 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_76_len]; omega),
        show i - 4864 - dj_0_76.length = i - 4928 by rw [dj_0_76_len]; omega]
    exact get_dj_0_77 i (by omega) h2
private abbrev dj_1_39 : List Nat := RiscvArtifact.data_join_1_39
private theorem dj_1_39_len : dj_1_39.length = 128 := by
  show (dj_0_78 ++ dj_0_79).length = 128; rw [List.length_append, dj_0_78_len, dj_0_79_len]
private theorem get_dj_1_39 (i : Nat) (h1 : 4992 ≤ i) (h2 : i < 5120) :
    dj_1_39[i - 4992]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5056
  · rw [show dj_1_39 = dj_0_78 ++ dj_0_79 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_78_len]; omega)]
    exact get_dj_0_78 i h1 hlt
  · rw [show dj_1_39 = dj_0_78 ++ dj_0_79 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_78_len]; omega),
        show i - 4992 - dj_0_78.length = i - 5056 by rw [dj_0_78_len]; omega]
    exact get_dj_0_79 i (by omega) h2
private abbrev dj_1_40 : List Nat := RiscvArtifact.data_join_1_40
private theorem dj_1_40_len : dj_1_40.length = 128 := by
  show (dj_0_80 ++ dj_0_81).length = 128; rw [List.length_append, dj_0_80_len, dj_0_81_len]
private theorem get_dj_1_40 (i : Nat) (h1 : 5120 ≤ i) (h2 : i < 5248) :
    dj_1_40[i - 5120]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5184
  · rw [show dj_1_40 = dj_0_80 ++ dj_0_81 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_80_len]; omega)]
    exact get_dj_0_80 i h1 hlt
  · rw [show dj_1_40 = dj_0_80 ++ dj_0_81 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_80_len]; omega),
        show i - 5120 - dj_0_80.length = i - 5184 by rw [dj_0_80_len]; omega]
    exact get_dj_0_81 i (by omega) h2
private abbrev dj_1_41 : List Nat := RiscvArtifact.data_join_1_41
private theorem dj_1_41_len : dj_1_41.length = 128 := by
  show (dj_0_82 ++ dj_0_83).length = 128; rw [List.length_append, dj_0_82_len, dj_0_83_len]
private theorem get_dj_1_41 (i : Nat) (h1 : 5248 ≤ i) (h2 : i < 5376) :
    dj_1_41[i - 5248]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5312
  · rw [show dj_1_41 = dj_0_82 ++ dj_0_83 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_82_len]; omega)]
    exact get_dj_0_82 i h1 hlt
  · rw [show dj_1_41 = dj_0_82 ++ dj_0_83 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_82_len]; omega),
        show i - 5248 - dj_0_82.length = i - 5312 by rw [dj_0_82_len]; omega]
    exact get_dj_0_83 i (by omega) h2
private abbrev dj_1_42 : List Nat := RiscvArtifact.data_join_1_42
private theorem dj_1_42_len : dj_1_42.length = 128 := by
  show (dj_0_84 ++ dj_0_85).length = 128; rw [List.length_append, dj_0_84_len, dj_0_85_len]
private theorem get_dj_1_42 (i : Nat) (h1 : 5376 ≤ i) (h2 : i < 5504) :
    dj_1_42[i - 5376]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5440
  · rw [show dj_1_42 = dj_0_84 ++ dj_0_85 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_84_len]; omega)]
    exact get_dj_0_84 i h1 hlt
  · rw [show dj_1_42 = dj_0_84 ++ dj_0_85 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_84_len]; omega),
        show i - 5376 - dj_0_84.length = i - 5440 by rw [dj_0_84_len]; omega]
    exact get_dj_0_85 i (by omega) h2
private abbrev dj_1_43 : List Nat := RiscvArtifact.data_join_1_43
private theorem dj_1_43_len : dj_1_43.length = 128 := by
  show (dj_0_86 ++ dj_0_87).length = 128; rw [List.length_append, dj_0_86_len, dj_0_87_len]
private theorem get_dj_1_43 (i : Nat) (h1 : 5504 ≤ i) (h2 : i < 5632) :
    dj_1_43[i - 5504]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5568
  · rw [show dj_1_43 = dj_0_86 ++ dj_0_87 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_86_len]; omega)]
    exact get_dj_0_86 i h1 hlt
  · rw [show dj_1_43 = dj_0_86 ++ dj_0_87 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_86_len]; omega),
        show i - 5504 - dj_0_86.length = i - 5568 by rw [dj_0_86_len]; omega]
    exact get_dj_0_87 i (by omega) h2
private abbrev dj_1_44 : List Nat := RiscvArtifact.data_join_1_44
private theorem dj_1_44_len : dj_1_44.length = 128 := by
  show (dj_0_88 ++ dj_0_89).length = 128; rw [List.length_append, dj_0_88_len, dj_0_89_len]
private theorem get_dj_1_44 (i : Nat) (h1 : 5632 ≤ i) (h2 : i < 5760) :
    dj_1_44[i - 5632]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5696
  · rw [show dj_1_44 = dj_0_88 ++ dj_0_89 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_88_len]; omega)]
    exact get_dj_0_88 i h1 hlt
  · rw [show dj_1_44 = dj_0_88 ++ dj_0_89 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_88_len]; omega),
        show i - 5632 - dj_0_88.length = i - 5696 by rw [dj_0_88_len]; omega]
    exact get_dj_0_89 i (by omega) h2
private abbrev dj_1_45 : List Nat := RiscvArtifact.data_join_1_45
private theorem dj_1_45_len : dj_1_45.length = 128 := by
  show (dj_0_90 ++ dj_0_91).length = 128; rw [List.length_append, dj_0_90_len, dj_0_91_len]
private theorem get_dj_1_45 (i : Nat) (h1 : 5760 ≤ i) (h2 : i < 5888) :
    dj_1_45[i - 5760]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5824
  · rw [show dj_1_45 = dj_0_90 ++ dj_0_91 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_90_len]; omega)]
    exact get_dj_0_90 i h1 hlt
  · rw [show dj_1_45 = dj_0_90 ++ dj_0_91 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_90_len]; omega),
        show i - 5760 - dj_0_90.length = i - 5824 by rw [dj_0_90_len]; omega]
    exact get_dj_0_91 i (by omega) h2
private abbrev dj_1_46 : List Nat := RiscvArtifact.data_join_1_46
private theorem dj_1_46_len : dj_1_46.length = 128 := by
  show (dj_0_92 ++ dj_0_93).length = 128; rw [List.length_append, dj_0_92_len, dj_0_93_len]
private theorem get_dj_1_46 (i : Nat) (h1 : 5888 ≤ i) (h2 : i < 6016) :
    dj_1_46[i - 5888]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5952
  · rw [show dj_1_46 = dj_0_92 ++ dj_0_93 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_92_len]; omega)]
    exact get_dj_0_92 i h1 hlt
  · rw [show dj_1_46 = dj_0_92 ++ dj_0_93 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_92_len]; omega),
        show i - 5888 - dj_0_92.length = i - 5952 by rw [dj_0_92_len]; omega]
    exact get_dj_0_93 i (by omega) h2
private abbrev dj_1_47 : List Nat := RiscvArtifact.data_join_1_47
private theorem dj_1_47_len : dj_1_47.length = 128 := by
  show (dj_0_94 ++ dj_0_95).length = 128; rw [List.length_append, dj_0_94_len, dj_0_95_len]
private theorem get_dj_1_47 (i : Nat) (h1 : 6016 ≤ i) (h2 : i < 6144) :
    dj_1_47[i - 6016]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6080
  · rw [show dj_1_47 = dj_0_94 ++ dj_0_95 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_94_len]; omega)]
    exact get_dj_0_94 i h1 hlt
  · rw [show dj_1_47 = dj_0_94 ++ dj_0_95 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_94_len]; omega),
        show i - 6016 - dj_0_94.length = i - 6080 by rw [dj_0_94_len]; omega]
    exact get_dj_0_95 i (by omega) h2
private abbrev dj_1_48 : List Nat := RiscvArtifact.data_join_1_48
private theorem dj_1_48_len : dj_1_48.length = 128 := by
  show (dj_0_96 ++ dj_0_97).length = 128; rw [List.length_append, dj_0_96_len, dj_0_97_len]
private theorem get_dj_1_48 (i : Nat) (h1 : 6144 ≤ i) (h2 : i < 6272) :
    dj_1_48[i - 6144]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6208
  · rw [show dj_1_48 = dj_0_96 ++ dj_0_97 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_96_len]; omega)]
    exact get_dj_0_96 i h1 hlt
  · rw [show dj_1_48 = dj_0_96 ++ dj_0_97 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_96_len]; omega),
        show i - 6144 - dj_0_96.length = i - 6208 by rw [dj_0_96_len]; omega]
    exact get_dj_0_97 i (by omega) h2
private abbrev dj_1_49 : List Nat := RiscvArtifact.data_join_1_49
private theorem dj_1_49_len : dj_1_49.length = 128 := by
  show (dj_0_98 ++ dj_0_99).length = 128; rw [List.length_append, dj_0_98_len, dj_0_99_len]
private theorem get_dj_1_49 (i : Nat) (h1 : 6272 ≤ i) (h2 : i < 6400) :
    dj_1_49[i - 6272]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6336
  · rw [show dj_1_49 = dj_0_98 ++ dj_0_99 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_98_len]; omega)]
    exact get_dj_0_98 i h1 hlt
  · rw [show dj_1_49 = dj_0_98 ++ dj_0_99 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_98_len]; omega),
        show i - 6272 - dj_0_98.length = i - 6336 by rw [dj_0_98_len]; omega]
    exact get_dj_0_99 i (by omega) h2
private abbrev dj_1_50 : List Nat := RiscvArtifact.data_join_1_50
private theorem dj_1_50_len : dj_1_50.length = 128 := by
  show (dj_0_100 ++ dj_0_101).length = 128; rw [List.length_append, dj_0_100_len, dj_0_101_len]
private theorem get_dj_1_50 (i : Nat) (h1 : 6400 ≤ i) (h2 : i < 6528) :
    dj_1_50[i - 6400]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6464
  · rw [show dj_1_50 = dj_0_100 ++ dj_0_101 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_100_len]; omega)]
    exact get_dj_0_100 i h1 hlt
  · rw [show dj_1_50 = dj_0_100 ++ dj_0_101 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_100_len]; omega),
        show i - 6400 - dj_0_100.length = i - 6464 by rw [dj_0_100_len]; omega]
    exact get_dj_0_101 i (by omega) h2
private abbrev dj_1_51 : List Nat := RiscvArtifact.data_join_1_51
private theorem dj_1_51_len : dj_1_51.length = 128 := by
  show (dj_0_102 ++ dj_0_103).length = 128; rw [List.length_append, dj_0_102_len, dj_0_103_len]
private theorem get_dj_1_51 (i : Nat) (h1 : 6528 ≤ i) (h2 : i < 6656) :
    dj_1_51[i - 6528]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6592
  · rw [show dj_1_51 = dj_0_102 ++ dj_0_103 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_102_len]; omega)]
    exact get_dj_0_102 i h1 hlt
  · rw [show dj_1_51 = dj_0_102 ++ dj_0_103 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_102_len]; omega),
        show i - 6528 - dj_0_102.length = i - 6592 by rw [dj_0_102_len]; omega]
    exact get_dj_0_103 i (by omega) h2
private abbrev dj_1_52 : List Nat := RiscvArtifact.data_join_1_52
private theorem dj_1_52_len : dj_1_52.length = 128 := by
  show (dj_0_104 ++ dj_0_105).length = 128; rw [List.length_append, dj_0_104_len, dj_0_105_len]
private theorem get_dj_1_52 (i : Nat) (h1 : 6656 ≤ i) (h2 : i < 6784) :
    dj_1_52[i - 6656]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6720
  · rw [show dj_1_52 = dj_0_104 ++ dj_0_105 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_104_len]; omega)]
    exact get_dj_0_104 i h1 hlt
  · rw [show dj_1_52 = dj_0_104 ++ dj_0_105 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_104_len]; omega),
        show i - 6656 - dj_0_104.length = i - 6720 by rw [dj_0_104_len]; omega]
    exact get_dj_0_105 i (by omega) h2
private abbrev dj_1_53 : List Nat := RiscvArtifact.data_join_1_53
private theorem dj_1_53_len : dj_1_53.length = 128 := by
  show (dj_0_106 ++ dj_0_107).length = 128; rw [List.length_append, dj_0_106_len, dj_0_107_len]
private theorem get_dj_1_53 (i : Nat) (h1 : 6784 ≤ i) (h2 : i < 6912) :
    dj_1_53[i - 6784]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6848
  · rw [show dj_1_53 = dj_0_106 ++ dj_0_107 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_106_len]; omega)]
    exact get_dj_0_106 i h1 hlt
  · rw [show dj_1_53 = dj_0_106 ++ dj_0_107 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_106_len]; omega),
        show i - 6784 - dj_0_106.length = i - 6848 by rw [dj_0_106_len]; omega]
    exact get_dj_0_107 i (by omega) h2
private abbrev dj_1_54 : List Nat := RiscvArtifact.data_join_1_54
private theorem dj_1_54_len : dj_1_54.length = 128 := by
  show (dj_0_108 ++ dj_0_109).length = 128; rw [List.length_append, dj_0_108_len, dj_0_109_len]
private theorem get_dj_1_54 (i : Nat) (h1 : 6912 ≤ i) (h2 : i < 7040) :
    dj_1_54[i - 6912]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6976
  · rw [show dj_1_54 = dj_0_108 ++ dj_0_109 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_108_len]; omega)]
    exact get_dj_0_108 i h1 hlt
  · rw [show dj_1_54 = dj_0_108 ++ dj_0_109 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_108_len]; omega),
        show i - 6912 - dj_0_108.length = i - 6976 by rw [dj_0_108_len]; omega]
    exact get_dj_0_109 i (by omega) h2
private abbrev dj_1_55 : List Nat := RiscvArtifact.data_join_1_55
private theorem dj_1_55_len : dj_1_55.length = 128 := by
  show (dj_0_110 ++ dj_0_111).length = 128; rw [List.length_append, dj_0_110_len, dj_0_111_len]
private theorem get_dj_1_55 (i : Nat) (h1 : 7040 ≤ i) (h2 : i < 7168) :
    dj_1_55[i - 7040]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7104
  · rw [show dj_1_55 = dj_0_110 ++ dj_0_111 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_110_len]; omega)]
    exact get_dj_0_110 i h1 hlt
  · rw [show dj_1_55 = dj_0_110 ++ dj_0_111 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_110_len]; omega),
        show i - 7040 - dj_0_110.length = i - 7104 by rw [dj_0_110_len]; omega]
    exact get_dj_0_111 i (by omega) h2
private abbrev dj_1_56 : List Nat := RiscvArtifact.data_join_1_56
private theorem dj_1_56_len : dj_1_56.length = 128 := by
  show (dj_0_112 ++ dj_0_113).length = 128; rw [List.length_append, dj_0_112_len, dj_0_113_len]
private theorem get_dj_1_56 (i : Nat) (h1 : 7168 ≤ i) (h2 : i < 7296) :
    dj_1_56[i - 7168]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7232
  · rw [show dj_1_56 = dj_0_112 ++ dj_0_113 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_112_len]; omega)]
    exact get_dj_0_112 i h1 hlt
  · rw [show dj_1_56 = dj_0_112 ++ dj_0_113 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_112_len]; omega),
        show i - 7168 - dj_0_112.length = i - 7232 by rw [dj_0_112_len]; omega]
    exact get_dj_0_113 i (by omega) h2
private abbrev dj_1_57 : List Nat := RiscvArtifact.data_join_1_57
private theorem dj_1_57_len : dj_1_57.length = 128 := by
  show (dj_0_114 ++ dj_0_115).length = 128; rw [List.length_append, dj_0_114_len, dj_0_115_len]
private theorem get_dj_1_57 (i : Nat) (h1 : 7296 ≤ i) (h2 : i < 7424) :
    dj_1_57[i - 7296]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7360
  · rw [show dj_1_57 = dj_0_114 ++ dj_0_115 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_114_len]; omega)]
    exact get_dj_0_114 i h1 hlt
  · rw [show dj_1_57 = dj_0_114 ++ dj_0_115 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_114_len]; omega),
        show i - 7296 - dj_0_114.length = i - 7360 by rw [dj_0_114_len]; omega]
    exact get_dj_0_115 i (by omega) h2
private abbrev dj_1_58 : List Nat := RiscvArtifact.data_join_1_58
private theorem dj_1_58_len : dj_1_58.length = 128 := by
  show (dj_0_116 ++ dj_0_117).length = 128; rw [List.length_append, dj_0_116_len, dj_0_117_len]
private theorem get_dj_1_58 (i : Nat) (h1 : 7424 ≤ i) (h2 : i < 7552) :
    dj_1_58[i - 7424]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7488
  · rw [show dj_1_58 = dj_0_116 ++ dj_0_117 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_116_len]; omega)]
    exact get_dj_0_116 i h1 hlt
  · rw [show dj_1_58 = dj_0_116 ++ dj_0_117 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_116_len]; omega),
        show i - 7424 - dj_0_116.length = i - 7488 by rw [dj_0_116_len]; omega]
    exact get_dj_0_117 i (by omega) h2
private abbrev dj_1_59 : List Nat := RiscvArtifact.data_join_1_59
private theorem dj_1_59_len : dj_1_59.length = 128 := by
  show (dj_0_118 ++ dj_0_119).length = 128; rw [List.length_append, dj_0_118_len, dj_0_119_len]
private theorem get_dj_1_59 (i : Nat) (h1 : 7552 ≤ i) (h2 : i < 7680) :
    dj_1_59[i - 7552]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7616
  · rw [show dj_1_59 = dj_0_118 ++ dj_0_119 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_118_len]; omega)]
    exact get_dj_0_118 i h1 hlt
  · rw [show dj_1_59 = dj_0_118 ++ dj_0_119 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_118_len]; omega),
        show i - 7552 - dj_0_118.length = i - 7616 by rw [dj_0_118_len]; omega]
    exact get_dj_0_119 i (by omega) h2
private abbrev dj_1_60 : List Nat := RiscvArtifact.data_join_1_60
private theorem dj_1_60_len : dj_1_60.length = 128 := by
  show (dj_0_120 ++ dj_0_121).length = 128; rw [List.length_append, dj_0_120_len, dj_0_121_len]
private theorem get_dj_1_60 (i : Nat) (h1 : 7680 ≤ i) (h2 : i < 7808) :
    dj_1_60[i - 7680]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7744
  · rw [show dj_1_60 = dj_0_120 ++ dj_0_121 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_120_len]; omega)]
    exact get_dj_0_120 i h1 hlt
  · rw [show dj_1_60 = dj_0_120 ++ dj_0_121 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_120_len]; omega),
        show i - 7680 - dj_0_120.length = i - 7744 by rw [dj_0_120_len]; omega]
    exact get_dj_0_121 i (by omega) h2
private abbrev dj_1_61 : List Nat := RiscvArtifact.data_join_1_61
private theorem dj_1_61_len : dj_1_61.length = 128 := by
  show (dj_0_122 ++ dj_0_123).length = 128; rw [List.length_append, dj_0_122_len, dj_0_123_len]
private theorem get_dj_1_61 (i : Nat) (h1 : 7808 ≤ i) (h2 : i < 7936) :
    dj_1_61[i - 7808]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7872
  · rw [show dj_1_61 = dj_0_122 ++ dj_0_123 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_122_len]; omega)]
    exact get_dj_0_122 i h1 hlt
  · rw [show dj_1_61 = dj_0_122 ++ dj_0_123 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_122_len]; omega),
        show i - 7808 - dj_0_122.length = i - 7872 by rw [dj_0_122_len]; omega]
    exact get_dj_0_123 i (by omega) h2
private abbrev dj_1_62 : List Nat := RiscvArtifact.data_join_1_62
private theorem dj_1_62_len : dj_1_62.length = 128 := by
  show (dj_0_124 ++ dj_0_125).length = 128; rw [List.length_append, dj_0_124_len, dj_0_125_len]
private theorem get_dj_1_62 (i : Nat) (h1 : 7936 ≤ i) (h2 : i < 8064) :
    dj_1_62[i - 7936]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 8000
  · rw [show dj_1_62 = dj_0_124 ++ dj_0_125 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_124_len]; omega)]
    exact get_dj_0_124 i h1 hlt
  · rw [show dj_1_62 = dj_0_124 ++ dj_0_125 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_124_len]; omega),
        show i - 7936 - dj_0_124.length = i - 8000 by rw [dj_0_124_len]; omega]
    exact get_dj_0_125 i (by omega) h2
private abbrev dj_1_63 : List Nat := RiscvArtifact.data_join_1_63
private theorem dj_1_63_len : dj_1_63.length = 128 := by
  show (dj_0_126 ++ dj_0_127).length = 128; rw [List.length_append, dj_0_126_len, dj_0_127_len]
private theorem get_dj_1_63 (i : Nat) (h1 : 8064 ≤ i) (h2 : i < 8192) :
    dj_1_63[i - 8064]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 8128
  · rw [show dj_1_63 = dj_0_126 ++ dj_0_127 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_0_126_len]; omega)]
    exact get_dj_0_126 i h1 hlt
  · rw [show dj_1_63 = dj_0_126 ++ dj_0_127 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_0_126_len]; omega),
        show i - 8064 - dj_0_126.length = i - 8128 by rw [dj_0_126_len]; omega]
    exact get_dj_0_127 i (by omega) h2
private abbrev dj_2_0 : List Nat := RiscvArtifact.data_join_2_0
private theorem dj_2_0_len : dj_2_0.length = 256 := by
  show (dj_1_0 ++ dj_1_1).length = 256; rw [List.length_append, dj_1_0_len, dj_1_1_len]
private theorem get_dj_2_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 256) :
    dj_2_0[i - 0]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 128
  · rw [show dj_2_0 = dj_1_0 ++ dj_1_1 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_0_len]; omega)]
    exact get_dj_1_0 i h1 hlt
  · rw [show dj_2_0 = dj_1_0 ++ dj_1_1 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_0_len]; omega),
        show i - 0 - dj_1_0.length = i - 128 by rw [dj_1_0_len]; omega]
    exact get_dj_1_1 i (by omega) h2
private abbrev dj_2_1 : List Nat := RiscvArtifact.data_join_2_1
private theorem dj_2_1_len : dj_2_1.length = 256 := by
  show (dj_1_2 ++ dj_1_3).length = 256; rw [List.length_append, dj_1_2_len, dj_1_3_len]
private theorem get_dj_2_1 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 512) :
    dj_2_1[i - 256]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 384
  · rw [show dj_2_1 = dj_1_2 ++ dj_1_3 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_2_len]; omega)]
    exact get_dj_1_2 i h1 hlt
  · rw [show dj_2_1 = dj_1_2 ++ dj_1_3 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_2_len]; omega),
        show i - 256 - dj_1_2.length = i - 384 by rw [dj_1_2_len]; omega]
    exact get_dj_1_3 i (by omega) h2
private abbrev dj_2_2 : List Nat := RiscvArtifact.data_join_2_2
private theorem dj_2_2_len : dj_2_2.length = 256 := by
  show (dj_1_4 ++ dj_1_5).length = 256; rw [List.length_append, dj_1_4_len, dj_1_5_len]
private theorem get_dj_2_2 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 768) :
    dj_2_2[i - 512]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 640
  · rw [show dj_2_2 = dj_1_4 ++ dj_1_5 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_4_len]; omega)]
    exact get_dj_1_4 i h1 hlt
  · rw [show dj_2_2 = dj_1_4 ++ dj_1_5 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_4_len]; omega),
        show i - 512 - dj_1_4.length = i - 640 by rw [dj_1_4_len]; omega]
    exact get_dj_1_5 i (by omega) h2
private abbrev dj_2_3 : List Nat := RiscvArtifact.data_join_2_3
private theorem dj_2_3_len : dj_2_3.length = 256 := by
  show (dj_1_6 ++ dj_1_7).length = 256; rw [List.length_append, dj_1_6_len, dj_1_7_len]
private theorem get_dj_2_3 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 1024) :
    dj_2_3[i - 768]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 896
  · rw [show dj_2_3 = dj_1_6 ++ dj_1_7 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_6_len]; omega)]
    exact get_dj_1_6 i h1 hlt
  · rw [show dj_2_3 = dj_1_6 ++ dj_1_7 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_6_len]; omega),
        show i - 768 - dj_1_6.length = i - 896 by rw [dj_1_6_len]; omega]
    exact get_dj_1_7 i (by omega) h2
private abbrev dj_2_4 : List Nat := RiscvArtifact.data_join_2_4
private theorem dj_2_4_len : dj_2_4.length = 256 := by
  show (dj_1_8 ++ dj_1_9).length = 256; rw [List.length_append, dj_1_8_len, dj_1_9_len]
private theorem get_dj_2_4 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1280) :
    dj_2_4[i - 1024]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1152
  · rw [show dj_2_4 = dj_1_8 ++ dj_1_9 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_8_len]; omega)]
    exact get_dj_1_8 i h1 hlt
  · rw [show dj_2_4 = dj_1_8 ++ dj_1_9 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_8_len]; omega),
        show i - 1024 - dj_1_8.length = i - 1152 by rw [dj_1_8_len]; omega]
    exact get_dj_1_9 i (by omega) h2
private abbrev dj_2_5 : List Nat := RiscvArtifact.data_join_2_5
private theorem dj_2_5_len : dj_2_5.length = 256 := by
  show (dj_1_10 ++ dj_1_11).length = 256; rw [List.length_append, dj_1_10_len, dj_1_11_len]
private theorem get_dj_2_5 (i : Nat) (h1 : 1280 ≤ i) (h2 : i < 1536) :
    dj_2_5[i - 1280]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1408
  · rw [show dj_2_5 = dj_1_10 ++ dj_1_11 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_10_len]; omega)]
    exact get_dj_1_10 i h1 hlt
  · rw [show dj_2_5 = dj_1_10 ++ dj_1_11 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_10_len]; omega),
        show i - 1280 - dj_1_10.length = i - 1408 by rw [dj_1_10_len]; omega]
    exact get_dj_1_11 i (by omega) h2
private abbrev dj_2_6 : List Nat := RiscvArtifact.data_join_2_6
private theorem dj_2_6_len : dj_2_6.length = 256 := by
  show (dj_1_12 ++ dj_1_13).length = 256; rw [List.length_append, dj_1_12_len, dj_1_13_len]
private theorem get_dj_2_6 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 1792) :
    dj_2_6[i - 1536]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1664
  · rw [show dj_2_6 = dj_1_12 ++ dj_1_13 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_12_len]; omega)]
    exact get_dj_1_12 i h1 hlt
  · rw [show dj_2_6 = dj_1_12 ++ dj_1_13 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_12_len]; omega),
        show i - 1536 - dj_1_12.length = i - 1664 by rw [dj_1_12_len]; omega]
    exact get_dj_1_13 i (by omega) h2
private abbrev dj_2_7 : List Nat := RiscvArtifact.data_join_2_7
private theorem dj_2_7_len : dj_2_7.length = 256 := by
  show (dj_1_14 ++ dj_1_15).length = 256; rw [List.length_append, dj_1_14_len, dj_1_15_len]
private theorem get_dj_2_7 (i : Nat) (h1 : 1792 ≤ i) (h2 : i < 2048) :
    dj_2_7[i - 1792]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1920
  · rw [show dj_2_7 = dj_1_14 ++ dj_1_15 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_14_len]; omega)]
    exact get_dj_1_14 i h1 hlt
  · rw [show dj_2_7 = dj_1_14 ++ dj_1_15 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_14_len]; omega),
        show i - 1792 - dj_1_14.length = i - 1920 by rw [dj_1_14_len]; omega]
    exact get_dj_1_15 i (by omega) h2
private abbrev dj_2_8 : List Nat := RiscvArtifact.data_join_2_8
private theorem dj_2_8_len : dj_2_8.length = 256 := by
  show (dj_1_16 ++ dj_1_17).length = 256; rw [List.length_append, dj_1_16_len, dj_1_17_len]
private theorem get_dj_2_8 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2304) :
    dj_2_8[i - 2048]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2176
  · rw [show dj_2_8 = dj_1_16 ++ dj_1_17 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_16_len]; omega)]
    exact get_dj_1_16 i h1 hlt
  · rw [show dj_2_8 = dj_1_16 ++ dj_1_17 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_16_len]; omega),
        show i - 2048 - dj_1_16.length = i - 2176 by rw [dj_1_16_len]; omega]
    exact get_dj_1_17 i (by omega) h2
private abbrev dj_2_9 : List Nat := RiscvArtifact.data_join_2_9
private theorem dj_2_9_len : dj_2_9.length = 256 := by
  show (dj_1_18 ++ dj_1_19).length = 256; rw [List.length_append, dj_1_18_len, dj_1_19_len]
private theorem get_dj_2_9 (i : Nat) (h1 : 2304 ≤ i) (h2 : i < 2560) :
    dj_2_9[i - 2304]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2432
  · rw [show dj_2_9 = dj_1_18 ++ dj_1_19 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_18_len]; omega)]
    exact get_dj_1_18 i h1 hlt
  · rw [show dj_2_9 = dj_1_18 ++ dj_1_19 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_18_len]; omega),
        show i - 2304 - dj_1_18.length = i - 2432 by rw [dj_1_18_len]; omega]
    exact get_dj_1_19 i (by omega) h2
private abbrev dj_2_10 : List Nat := RiscvArtifact.data_join_2_10
private theorem dj_2_10_len : dj_2_10.length = 256 := by
  show (dj_1_20 ++ dj_1_21).length = 256; rw [List.length_append, dj_1_20_len, dj_1_21_len]
private theorem get_dj_2_10 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 2816) :
    dj_2_10[i - 2560]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2688
  · rw [show dj_2_10 = dj_1_20 ++ dj_1_21 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_20_len]; omega)]
    exact get_dj_1_20 i h1 hlt
  · rw [show dj_2_10 = dj_1_20 ++ dj_1_21 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_20_len]; omega),
        show i - 2560 - dj_1_20.length = i - 2688 by rw [dj_1_20_len]; omega]
    exact get_dj_1_21 i (by omega) h2
private abbrev dj_2_11 : List Nat := RiscvArtifact.data_join_2_11
private theorem dj_2_11_len : dj_2_11.length = 256 := by
  show (dj_1_22 ++ dj_1_23).length = 256; rw [List.length_append, dj_1_22_len, dj_1_23_len]
private theorem get_dj_2_11 (i : Nat) (h1 : 2816 ≤ i) (h2 : i < 3072) :
    dj_2_11[i - 2816]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2944
  · rw [show dj_2_11 = dj_1_22 ++ dj_1_23 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_22_len]; omega)]
    exact get_dj_1_22 i h1 hlt
  · rw [show dj_2_11 = dj_1_22 ++ dj_1_23 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_22_len]; omega),
        show i - 2816 - dj_1_22.length = i - 2944 by rw [dj_1_22_len]; omega]
    exact get_dj_1_23 i (by omega) h2
private abbrev dj_2_12 : List Nat := RiscvArtifact.data_join_2_12
private theorem dj_2_12_len : dj_2_12.length = 256 := by
  show (dj_1_24 ++ dj_1_25).length = 256; rw [List.length_append, dj_1_24_len, dj_1_25_len]
private theorem get_dj_2_12 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3328) :
    dj_2_12[i - 3072]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3200
  · rw [show dj_2_12 = dj_1_24 ++ dj_1_25 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_24_len]; omega)]
    exact get_dj_1_24 i h1 hlt
  · rw [show dj_2_12 = dj_1_24 ++ dj_1_25 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_24_len]; omega),
        show i - 3072 - dj_1_24.length = i - 3200 by rw [dj_1_24_len]; omega]
    exact get_dj_1_25 i (by omega) h2
private abbrev dj_2_13 : List Nat := RiscvArtifact.data_join_2_13
private theorem dj_2_13_len : dj_2_13.length = 256 := by
  show (dj_1_26 ++ dj_1_27).length = 256; rw [List.length_append, dj_1_26_len, dj_1_27_len]
private theorem get_dj_2_13 (i : Nat) (h1 : 3328 ≤ i) (h2 : i < 3584) :
    dj_2_13[i - 3328]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3456
  · rw [show dj_2_13 = dj_1_26 ++ dj_1_27 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_26_len]; omega)]
    exact get_dj_1_26 i h1 hlt
  · rw [show dj_2_13 = dj_1_26 ++ dj_1_27 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_26_len]; omega),
        show i - 3328 - dj_1_26.length = i - 3456 by rw [dj_1_26_len]; omega]
    exact get_dj_1_27 i (by omega) h2
private abbrev dj_2_14 : List Nat := RiscvArtifact.data_join_2_14
private theorem dj_2_14_len : dj_2_14.length = 256 := by
  show (dj_1_28 ++ dj_1_29).length = 256; rw [List.length_append, dj_1_28_len, dj_1_29_len]
private theorem get_dj_2_14 (i : Nat) (h1 : 3584 ≤ i) (h2 : i < 3840) :
    dj_2_14[i - 3584]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3712
  · rw [show dj_2_14 = dj_1_28 ++ dj_1_29 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_28_len]; omega)]
    exact get_dj_1_28 i h1 hlt
  · rw [show dj_2_14 = dj_1_28 ++ dj_1_29 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_28_len]; omega),
        show i - 3584 - dj_1_28.length = i - 3712 by rw [dj_1_28_len]; omega]
    exact get_dj_1_29 i (by omega) h2
private abbrev dj_2_15 : List Nat := RiscvArtifact.data_join_2_15
private theorem dj_2_15_len : dj_2_15.length = 256 := by
  show (dj_1_30 ++ dj_1_31).length = 256; rw [List.length_append, dj_1_30_len, dj_1_31_len]
private theorem get_dj_2_15 (i : Nat) (h1 : 3840 ≤ i) (h2 : i < 4096) :
    dj_2_15[i - 3840]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3968
  · rw [show dj_2_15 = dj_1_30 ++ dj_1_31 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_30_len]; omega)]
    exact get_dj_1_30 i h1 hlt
  · rw [show dj_2_15 = dj_1_30 ++ dj_1_31 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_30_len]; omega),
        show i - 3840 - dj_1_30.length = i - 3968 by rw [dj_1_30_len]; omega]
    exact get_dj_1_31 i (by omega) h2
private abbrev dj_2_16 : List Nat := RiscvArtifact.data_join_2_16
private theorem dj_2_16_len : dj_2_16.length = 256 := by
  show (dj_1_32 ++ dj_1_33).length = 256; rw [List.length_append, dj_1_32_len, dj_1_33_len]
private theorem get_dj_2_16 (i : Nat) (h1 : 4096 ≤ i) (h2 : i < 4352) :
    dj_2_16[i - 4096]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4224
  · rw [show dj_2_16 = dj_1_32 ++ dj_1_33 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_32_len]; omega)]
    exact get_dj_1_32 i h1 hlt
  · rw [show dj_2_16 = dj_1_32 ++ dj_1_33 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_32_len]; omega),
        show i - 4096 - dj_1_32.length = i - 4224 by rw [dj_1_32_len]; omega]
    exact get_dj_1_33 i (by omega) h2
private abbrev dj_2_17 : List Nat := RiscvArtifact.data_join_2_17
private theorem dj_2_17_len : dj_2_17.length = 256 := by
  show (dj_1_34 ++ dj_1_35).length = 256; rw [List.length_append, dj_1_34_len, dj_1_35_len]
private theorem get_dj_2_17 (i : Nat) (h1 : 4352 ≤ i) (h2 : i < 4608) :
    dj_2_17[i - 4352]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4480
  · rw [show dj_2_17 = dj_1_34 ++ dj_1_35 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_34_len]; omega)]
    exact get_dj_1_34 i h1 hlt
  · rw [show dj_2_17 = dj_1_34 ++ dj_1_35 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_34_len]; omega),
        show i - 4352 - dj_1_34.length = i - 4480 by rw [dj_1_34_len]; omega]
    exact get_dj_1_35 i (by omega) h2
private abbrev dj_2_18 : List Nat := RiscvArtifact.data_join_2_18
private theorem dj_2_18_len : dj_2_18.length = 256 := by
  show (dj_1_36 ++ dj_1_37).length = 256; rw [List.length_append, dj_1_36_len, dj_1_37_len]
private theorem get_dj_2_18 (i : Nat) (h1 : 4608 ≤ i) (h2 : i < 4864) :
    dj_2_18[i - 4608]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4736
  · rw [show dj_2_18 = dj_1_36 ++ dj_1_37 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_36_len]; omega)]
    exact get_dj_1_36 i h1 hlt
  · rw [show dj_2_18 = dj_1_36 ++ dj_1_37 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_36_len]; omega),
        show i - 4608 - dj_1_36.length = i - 4736 by rw [dj_1_36_len]; omega]
    exact get_dj_1_37 i (by omega) h2
private abbrev dj_2_19 : List Nat := RiscvArtifact.data_join_2_19
private theorem dj_2_19_len : dj_2_19.length = 256 := by
  show (dj_1_38 ++ dj_1_39).length = 256; rw [List.length_append, dj_1_38_len, dj_1_39_len]
private theorem get_dj_2_19 (i : Nat) (h1 : 4864 ≤ i) (h2 : i < 5120) :
    dj_2_19[i - 4864]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4992
  · rw [show dj_2_19 = dj_1_38 ++ dj_1_39 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_38_len]; omega)]
    exact get_dj_1_38 i h1 hlt
  · rw [show dj_2_19 = dj_1_38 ++ dj_1_39 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_38_len]; omega),
        show i - 4864 - dj_1_38.length = i - 4992 by rw [dj_1_38_len]; omega]
    exact get_dj_1_39 i (by omega) h2
private abbrev dj_2_20 : List Nat := RiscvArtifact.data_join_2_20
private theorem dj_2_20_len : dj_2_20.length = 256 := by
  show (dj_1_40 ++ dj_1_41).length = 256; rw [List.length_append, dj_1_40_len, dj_1_41_len]
private theorem get_dj_2_20 (i : Nat) (h1 : 5120 ≤ i) (h2 : i < 5376) :
    dj_2_20[i - 5120]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5248
  · rw [show dj_2_20 = dj_1_40 ++ dj_1_41 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_40_len]; omega)]
    exact get_dj_1_40 i h1 hlt
  · rw [show dj_2_20 = dj_1_40 ++ dj_1_41 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_40_len]; omega),
        show i - 5120 - dj_1_40.length = i - 5248 by rw [dj_1_40_len]; omega]
    exact get_dj_1_41 i (by omega) h2
private abbrev dj_2_21 : List Nat := RiscvArtifact.data_join_2_21
private theorem dj_2_21_len : dj_2_21.length = 256 := by
  show (dj_1_42 ++ dj_1_43).length = 256; rw [List.length_append, dj_1_42_len, dj_1_43_len]
private theorem get_dj_2_21 (i : Nat) (h1 : 5376 ≤ i) (h2 : i < 5632) :
    dj_2_21[i - 5376]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5504
  · rw [show dj_2_21 = dj_1_42 ++ dj_1_43 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_42_len]; omega)]
    exact get_dj_1_42 i h1 hlt
  · rw [show dj_2_21 = dj_1_42 ++ dj_1_43 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_42_len]; omega),
        show i - 5376 - dj_1_42.length = i - 5504 by rw [dj_1_42_len]; omega]
    exact get_dj_1_43 i (by omega) h2
private abbrev dj_2_22 : List Nat := RiscvArtifact.data_join_2_22
private theorem dj_2_22_len : dj_2_22.length = 256 := by
  show (dj_1_44 ++ dj_1_45).length = 256; rw [List.length_append, dj_1_44_len, dj_1_45_len]
private theorem get_dj_2_22 (i : Nat) (h1 : 5632 ≤ i) (h2 : i < 5888) :
    dj_2_22[i - 5632]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5760
  · rw [show dj_2_22 = dj_1_44 ++ dj_1_45 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_44_len]; omega)]
    exact get_dj_1_44 i h1 hlt
  · rw [show dj_2_22 = dj_1_44 ++ dj_1_45 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_44_len]; omega),
        show i - 5632 - dj_1_44.length = i - 5760 by rw [dj_1_44_len]; omega]
    exact get_dj_1_45 i (by omega) h2
private abbrev dj_2_23 : List Nat := RiscvArtifact.data_join_2_23
private theorem dj_2_23_len : dj_2_23.length = 256 := by
  show (dj_1_46 ++ dj_1_47).length = 256; rw [List.length_append, dj_1_46_len, dj_1_47_len]
private theorem get_dj_2_23 (i : Nat) (h1 : 5888 ≤ i) (h2 : i < 6144) :
    dj_2_23[i - 5888]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6016
  · rw [show dj_2_23 = dj_1_46 ++ dj_1_47 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_46_len]; omega)]
    exact get_dj_1_46 i h1 hlt
  · rw [show dj_2_23 = dj_1_46 ++ dj_1_47 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_46_len]; omega),
        show i - 5888 - dj_1_46.length = i - 6016 by rw [dj_1_46_len]; omega]
    exact get_dj_1_47 i (by omega) h2
private abbrev dj_2_24 : List Nat := RiscvArtifact.data_join_2_24
private theorem dj_2_24_len : dj_2_24.length = 256 := by
  show (dj_1_48 ++ dj_1_49).length = 256; rw [List.length_append, dj_1_48_len, dj_1_49_len]
private theorem get_dj_2_24 (i : Nat) (h1 : 6144 ≤ i) (h2 : i < 6400) :
    dj_2_24[i - 6144]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6272
  · rw [show dj_2_24 = dj_1_48 ++ dj_1_49 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_48_len]; omega)]
    exact get_dj_1_48 i h1 hlt
  · rw [show dj_2_24 = dj_1_48 ++ dj_1_49 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_48_len]; omega),
        show i - 6144 - dj_1_48.length = i - 6272 by rw [dj_1_48_len]; omega]
    exact get_dj_1_49 i (by omega) h2
private abbrev dj_2_25 : List Nat := RiscvArtifact.data_join_2_25
private theorem dj_2_25_len : dj_2_25.length = 256 := by
  show (dj_1_50 ++ dj_1_51).length = 256; rw [List.length_append, dj_1_50_len, dj_1_51_len]
private theorem get_dj_2_25 (i : Nat) (h1 : 6400 ≤ i) (h2 : i < 6656) :
    dj_2_25[i - 6400]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6528
  · rw [show dj_2_25 = dj_1_50 ++ dj_1_51 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_50_len]; omega)]
    exact get_dj_1_50 i h1 hlt
  · rw [show dj_2_25 = dj_1_50 ++ dj_1_51 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_50_len]; omega),
        show i - 6400 - dj_1_50.length = i - 6528 by rw [dj_1_50_len]; omega]
    exact get_dj_1_51 i (by omega) h2
private abbrev dj_2_26 : List Nat := RiscvArtifact.data_join_2_26
private theorem dj_2_26_len : dj_2_26.length = 256 := by
  show (dj_1_52 ++ dj_1_53).length = 256; rw [List.length_append, dj_1_52_len, dj_1_53_len]
private theorem get_dj_2_26 (i : Nat) (h1 : 6656 ≤ i) (h2 : i < 6912) :
    dj_2_26[i - 6656]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6784
  · rw [show dj_2_26 = dj_1_52 ++ dj_1_53 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_52_len]; omega)]
    exact get_dj_1_52 i h1 hlt
  · rw [show dj_2_26 = dj_1_52 ++ dj_1_53 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_52_len]; omega),
        show i - 6656 - dj_1_52.length = i - 6784 by rw [dj_1_52_len]; omega]
    exact get_dj_1_53 i (by omega) h2
private abbrev dj_2_27 : List Nat := RiscvArtifact.data_join_2_27
private theorem dj_2_27_len : dj_2_27.length = 256 := by
  show (dj_1_54 ++ dj_1_55).length = 256; rw [List.length_append, dj_1_54_len, dj_1_55_len]
private theorem get_dj_2_27 (i : Nat) (h1 : 6912 ≤ i) (h2 : i < 7168) :
    dj_2_27[i - 6912]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7040
  · rw [show dj_2_27 = dj_1_54 ++ dj_1_55 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_54_len]; omega)]
    exact get_dj_1_54 i h1 hlt
  · rw [show dj_2_27 = dj_1_54 ++ dj_1_55 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_54_len]; omega),
        show i - 6912 - dj_1_54.length = i - 7040 by rw [dj_1_54_len]; omega]
    exact get_dj_1_55 i (by omega) h2
private abbrev dj_2_28 : List Nat := RiscvArtifact.data_join_2_28
private theorem dj_2_28_len : dj_2_28.length = 256 := by
  show (dj_1_56 ++ dj_1_57).length = 256; rw [List.length_append, dj_1_56_len, dj_1_57_len]
private theorem get_dj_2_28 (i : Nat) (h1 : 7168 ≤ i) (h2 : i < 7424) :
    dj_2_28[i - 7168]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7296
  · rw [show dj_2_28 = dj_1_56 ++ dj_1_57 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_56_len]; omega)]
    exact get_dj_1_56 i h1 hlt
  · rw [show dj_2_28 = dj_1_56 ++ dj_1_57 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_56_len]; omega),
        show i - 7168 - dj_1_56.length = i - 7296 by rw [dj_1_56_len]; omega]
    exact get_dj_1_57 i (by omega) h2
private abbrev dj_2_29 : List Nat := RiscvArtifact.data_join_2_29
private theorem dj_2_29_len : dj_2_29.length = 256 := by
  show (dj_1_58 ++ dj_1_59).length = 256; rw [List.length_append, dj_1_58_len, dj_1_59_len]
private theorem get_dj_2_29 (i : Nat) (h1 : 7424 ≤ i) (h2 : i < 7680) :
    dj_2_29[i - 7424]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7552
  · rw [show dj_2_29 = dj_1_58 ++ dj_1_59 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_58_len]; omega)]
    exact get_dj_1_58 i h1 hlt
  · rw [show dj_2_29 = dj_1_58 ++ dj_1_59 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_58_len]; omega),
        show i - 7424 - dj_1_58.length = i - 7552 by rw [dj_1_58_len]; omega]
    exact get_dj_1_59 i (by omega) h2
private abbrev dj_2_30 : List Nat := RiscvArtifact.data_join_2_30
private theorem dj_2_30_len : dj_2_30.length = 256 := by
  show (dj_1_60 ++ dj_1_61).length = 256; rw [List.length_append, dj_1_60_len, dj_1_61_len]
private theorem get_dj_2_30 (i : Nat) (h1 : 7680 ≤ i) (h2 : i < 7936) :
    dj_2_30[i - 7680]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7808
  · rw [show dj_2_30 = dj_1_60 ++ dj_1_61 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_60_len]; omega)]
    exact get_dj_1_60 i h1 hlt
  · rw [show dj_2_30 = dj_1_60 ++ dj_1_61 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_60_len]; omega),
        show i - 7680 - dj_1_60.length = i - 7808 by rw [dj_1_60_len]; omega]
    exact get_dj_1_61 i (by omega) h2
private abbrev dj_2_31 : List Nat := RiscvArtifact.data_join_2_31
private theorem dj_2_31_len : dj_2_31.length = 256 := by
  show (dj_1_62 ++ dj_1_63).length = 256; rw [List.length_append, dj_1_62_len, dj_1_63_len]
private theorem get_dj_2_31 (i : Nat) (h1 : 7936 ≤ i) (h2 : i < 8192) :
    dj_2_31[i - 7936]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 8064
  · rw [show dj_2_31 = dj_1_62 ++ dj_1_63 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_1_62_len]; omega)]
    exact get_dj_1_62 i h1 hlt
  · rw [show dj_2_31 = dj_1_62 ++ dj_1_63 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_1_62_len]; omega),
        show i - 7936 - dj_1_62.length = i - 8064 by rw [dj_1_62_len]; omega]
    exact get_dj_1_63 i (by omega) h2
private abbrev dj_3_0 : List Nat := RiscvArtifact.data_join_3_0
private theorem dj_3_0_len : dj_3_0.length = 512 := by
  show (dj_2_0 ++ dj_2_1).length = 512; rw [List.length_append, dj_2_0_len, dj_2_1_len]
private theorem get_dj_3_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 512) :
    dj_3_0[i - 0]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 256
  · rw [show dj_3_0 = dj_2_0 ++ dj_2_1 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_0_len]; omega)]
    exact get_dj_2_0 i h1 hlt
  · rw [show dj_3_0 = dj_2_0 ++ dj_2_1 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_0_len]; omega),
        show i - 0 - dj_2_0.length = i - 256 by rw [dj_2_0_len]; omega]
    exact get_dj_2_1 i (by omega) h2
private abbrev dj_3_1 : List Nat := RiscvArtifact.data_join_3_1
private theorem dj_3_1_len : dj_3_1.length = 512 := by
  show (dj_2_2 ++ dj_2_3).length = 512; rw [List.length_append, dj_2_2_len, dj_2_3_len]
private theorem get_dj_3_1 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 1024) :
    dj_3_1[i - 512]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 768
  · rw [show dj_3_1 = dj_2_2 ++ dj_2_3 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_2_len]; omega)]
    exact get_dj_2_2 i h1 hlt
  · rw [show dj_3_1 = dj_2_2 ++ dj_2_3 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_2_len]; omega),
        show i - 512 - dj_2_2.length = i - 768 by rw [dj_2_2_len]; omega]
    exact get_dj_2_3 i (by omega) h2
private abbrev dj_3_2 : List Nat := RiscvArtifact.data_join_3_2
private theorem dj_3_2_len : dj_3_2.length = 512 := by
  show (dj_2_4 ++ dj_2_5).length = 512; rw [List.length_append, dj_2_4_len, dj_2_5_len]
private theorem get_dj_3_2 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 1536) :
    dj_3_2[i - 1024]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1280
  · rw [show dj_3_2 = dj_2_4 ++ dj_2_5 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_4_len]; omega)]
    exact get_dj_2_4 i h1 hlt
  · rw [show dj_3_2 = dj_2_4 ++ dj_2_5 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_4_len]; omega),
        show i - 1024 - dj_2_4.length = i - 1280 by rw [dj_2_4_len]; omega]
    exact get_dj_2_5 i (by omega) h2
private abbrev dj_3_3 : List Nat := RiscvArtifact.data_join_3_3
private theorem dj_3_3_len : dj_3_3.length = 512 := by
  show (dj_2_6 ++ dj_2_7).length = 512; rw [List.length_append, dj_2_6_len, dj_2_7_len]
private theorem get_dj_3_3 (i : Nat) (h1 : 1536 ≤ i) (h2 : i < 2048) :
    dj_3_3[i - 1536]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1792
  · rw [show dj_3_3 = dj_2_6 ++ dj_2_7 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_6_len]; omega)]
    exact get_dj_2_6 i h1 hlt
  · rw [show dj_3_3 = dj_2_6 ++ dj_2_7 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_6_len]; omega),
        show i - 1536 - dj_2_6.length = i - 1792 by rw [dj_2_6_len]; omega]
    exact get_dj_2_7 i (by omega) h2
private abbrev dj_3_4 : List Nat := RiscvArtifact.data_join_3_4
private theorem dj_3_4_len : dj_3_4.length = 512 := by
  show (dj_2_8 ++ dj_2_9).length = 512; rw [List.length_append, dj_2_8_len, dj_2_9_len]
private theorem get_dj_3_4 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 2560) :
    dj_3_4[i - 2048]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2304
  · rw [show dj_3_4 = dj_2_8 ++ dj_2_9 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_8_len]; omega)]
    exact get_dj_2_8 i h1 hlt
  · rw [show dj_3_4 = dj_2_8 ++ dj_2_9 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_8_len]; omega),
        show i - 2048 - dj_2_8.length = i - 2304 by rw [dj_2_8_len]; omega]
    exact get_dj_2_9 i (by omega) h2
private abbrev dj_3_5 : List Nat := RiscvArtifact.data_join_3_5
private theorem dj_3_5_len : dj_3_5.length = 512 := by
  show (dj_2_10 ++ dj_2_11).length = 512; rw [List.length_append, dj_2_10_len, dj_2_11_len]
private theorem get_dj_3_5 (i : Nat) (h1 : 2560 ≤ i) (h2 : i < 3072) :
    dj_3_5[i - 2560]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2816
  · rw [show dj_3_5 = dj_2_10 ++ dj_2_11 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_10_len]; omega)]
    exact get_dj_2_10 i h1 hlt
  · rw [show dj_3_5 = dj_2_10 ++ dj_2_11 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_10_len]; omega),
        show i - 2560 - dj_2_10.length = i - 2816 by rw [dj_2_10_len]; omega]
    exact get_dj_2_11 i (by omega) h2
private abbrev dj_3_6 : List Nat := RiscvArtifact.data_join_3_6
private theorem dj_3_6_len : dj_3_6.length = 512 := by
  show (dj_2_12 ++ dj_2_13).length = 512; rw [List.length_append, dj_2_12_len, dj_2_13_len]
private theorem get_dj_3_6 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 3584) :
    dj_3_6[i - 3072]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3328
  · rw [show dj_3_6 = dj_2_12 ++ dj_2_13 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_12_len]; omega)]
    exact get_dj_2_12 i h1 hlt
  · rw [show dj_3_6 = dj_2_12 ++ dj_2_13 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_12_len]; omega),
        show i - 3072 - dj_2_12.length = i - 3328 by rw [dj_2_12_len]; omega]
    exact get_dj_2_13 i (by omega) h2
private abbrev dj_3_7 : List Nat := RiscvArtifact.data_join_3_7
private theorem dj_3_7_len : dj_3_7.length = 512 := by
  show (dj_2_14 ++ dj_2_15).length = 512; rw [List.length_append, dj_2_14_len, dj_2_15_len]
private theorem get_dj_3_7 (i : Nat) (h1 : 3584 ≤ i) (h2 : i < 4096) :
    dj_3_7[i - 3584]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3840
  · rw [show dj_3_7 = dj_2_14 ++ dj_2_15 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_14_len]; omega)]
    exact get_dj_2_14 i h1 hlt
  · rw [show dj_3_7 = dj_2_14 ++ dj_2_15 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_14_len]; omega),
        show i - 3584 - dj_2_14.length = i - 3840 by rw [dj_2_14_len]; omega]
    exact get_dj_2_15 i (by omega) h2
private abbrev dj_3_8 : List Nat := RiscvArtifact.data_join_3_8
private theorem dj_3_8_len : dj_3_8.length = 512 := by
  show (dj_2_16 ++ dj_2_17).length = 512; rw [List.length_append, dj_2_16_len, dj_2_17_len]
private theorem get_dj_3_8 (i : Nat) (h1 : 4096 ≤ i) (h2 : i < 4608) :
    dj_3_8[i - 4096]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4352
  · rw [show dj_3_8 = dj_2_16 ++ dj_2_17 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_16_len]; omega)]
    exact get_dj_2_16 i h1 hlt
  · rw [show dj_3_8 = dj_2_16 ++ dj_2_17 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_16_len]; omega),
        show i - 4096 - dj_2_16.length = i - 4352 by rw [dj_2_16_len]; omega]
    exact get_dj_2_17 i (by omega) h2
private abbrev dj_3_9 : List Nat := RiscvArtifact.data_join_3_9
private theorem dj_3_9_len : dj_3_9.length = 512 := by
  show (dj_2_18 ++ dj_2_19).length = 512; rw [List.length_append, dj_2_18_len, dj_2_19_len]
private theorem get_dj_3_9 (i : Nat) (h1 : 4608 ≤ i) (h2 : i < 5120) :
    dj_3_9[i - 4608]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4864
  · rw [show dj_3_9 = dj_2_18 ++ dj_2_19 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_18_len]; omega)]
    exact get_dj_2_18 i h1 hlt
  · rw [show dj_3_9 = dj_2_18 ++ dj_2_19 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_18_len]; omega),
        show i - 4608 - dj_2_18.length = i - 4864 by rw [dj_2_18_len]; omega]
    exact get_dj_2_19 i (by omega) h2
private abbrev dj_3_10 : List Nat := RiscvArtifact.data_join_3_10
private theorem dj_3_10_len : dj_3_10.length = 512 := by
  show (dj_2_20 ++ dj_2_21).length = 512; rw [List.length_append, dj_2_20_len, dj_2_21_len]
private theorem get_dj_3_10 (i : Nat) (h1 : 5120 ≤ i) (h2 : i < 5632) :
    dj_3_10[i - 5120]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5376
  · rw [show dj_3_10 = dj_2_20 ++ dj_2_21 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_20_len]; omega)]
    exact get_dj_2_20 i h1 hlt
  · rw [show dj_3_10 = dj_2_20 ++ dj_2_21 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_20_len]; omega),
        show i - 5120 - dj_2_20.length = i - 5376 by rw [dj_2_20_len]; omega]
    exact get_dj_2_21 i (by omega) h2
private abbrev dj_3_11 : List Nat := RiscvArtifact.data_join_3_11
private theorem dj_3_11_len : dj_3_11.length = 512 := by
  show (dj_2_22 ++ dj_2_23).length = 512; rw [List.length_append, dj_2_22_len, dj_2_23_len]
private theorem get_dj_3_11 (i : Nat) (h1 : 5632 ≤ i) (h2 : i < 6144) :
    dj_3_11[i - 5632]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5888
  · rw [show dj_3_11 = dj_2_22 ++ dj_2_23 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_22_len]; omega)]
    exact get_dj_2_22 i h1 hlt
  · rw [show dj_3_11 = dj_2_22 ++ dj_2_23 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_22_len]; omega),
        show i - 5632 - dj_2_22.length = i - 5888 by rw [dj_2_22_len]; omega]
    exact get_dj_2_23 i (by omega) h2
private abbrev dj_3_12 : List Nat := RiscvArtifact.data_join_3_12
private theorem dj_3_12_len : dj_3_12.length = 512 := by
  show (dj_2_24 ++ dj_2_25).length = 512; rw [List.length_append, dj_2_24_len, dj_2_25_len]
private theorem get_dj_3_12 (i : Nat) (h1 : 6144 ≤ i) (h2 : i < 6656) :
    dj_3_12[i - 6144]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6400
  · rw [show dj_3_12 = dj_2_24 ++ dj_2_25 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_24_len]; omega)]
    exact get_dj_2_24 i h1 hlt
  · rw [show dj_3_12 = dj_2_24 ++ dj_2_25 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_24_len]; omega),
        show i - 6144 - dj_2_24.length = i - 6400 by rw [dj_2_24_len]; omega]
    exact get_dj_2_25 i (by omega) h2
private abbrev dj_3_13 : List Nat := RiscvArtifact.data_join_3_13
private theorem dj_3_13_len : dj_3_13.length = 512 := by
  show (dj_2_26 ++ dj_2_27).length = 512; rw [List.length_append, dj_2_26_len, dj_2_27_len]
private theorem get_dj_3_13 (i : Nat) (h1 : 6656 ≤ i) (h2 : i < 7168) :
    dj_3_13[i - 6656]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6912
  · rw [show dj_3_13 = dj_2_26 ++ dj_2_27 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_26_len]; omega)]
    exact get_dj_2_26 i h1 hlt
  · rw [show dj_3_13 = dj_2_26 ++ dj_2_27 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_26_len]; omega),
        show i - 6656 - dj_2_26.length = i - 6912 by rw [dj_2_26_len]; omega]
    exact get_dj_2_27 i (by omega) h2
private abbrev dj_3_14 : List Nat := RiscvArtifact.data_join_3_14
private theorem dj_3_14_len : dj_3_14.length = 512 := by
  show (dj_2_28 ++ dj_2_29).length = 512; rw [List.length_append, dj_2_28_len, dj_2_29_len]
private theorem get_dj_3_14 (i : Nat) (h1 : 7168 ≤ i) (h2 : i < 7680) :
    dj_3_14[i - 7168]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7424
  · rw [show dj_3_14 = dj_2_28 ++ dj_2_29 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_28_len]; omega)]
    exact get_dj_2_28 i h1 hlt
  · rw [show dj_3_14 = dj_2_28 ++ dj_2_29 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_28_len]; omega),
        show i - 7168 - dj_2_28.length = i - 7424 by rw [dj_2_28_len]; omega]
    exact get_dj_2_29 i (by omega) h2
private abbrev dj_3_15 : List Nat := RiscvArtifact.data_join_3_15
private theorem dj_3_15_len : dj_3_15.length = 512 := by
  show (dj_2_30 ++ dj_2_31).length = 512; rw [List.length_append, dj_2_30_len, dj_2_31_len]
private theorem get_dj_3_15 (i : Nat) (h1 : 7680 ≤ i) (h2 : i < 8192) :
    dj_3_15[i - 7680]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7936
  · rw [show dj_3_15 = dj_2_30 ++ dj_2_31 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_2_30_len]; omega)]
    exact get_dj_2_30 i h1 hlt
  · rw [show dj_3_15 = dj_2_30 ++ dj_2_31 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_2_30_len]; omega),
        show i - 7680 - dj_2_30.length = i - 7936 by rw [dj_2_30_len]; omega]
    exact get_dj_2_31 i (by omega) h2
private abbrev dj_4_0 : List Nat := RiscvArtifact.data_join_4_0
private theorem dj_4_0_len : dj_4_0.length = 1024 := by
  show (dj_3_0 ++ dj_3_1).length = 1024; rw [List.length_append, dj_3_0_len, dj_3_1_len]
private theorem get_dj_4_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 1024) :
    dj_4_0[i - 0]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 512
  · rw [show dj_4_0 = dj_3_0 ++ dj_3_1 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_3_0_len]; omega)]
    exact get_dj_3_0 i h1 hlt
  · rw [show dj_4_0 = dj_3_0 ++ dj_3_1 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_3_0_len]; omega),
        show i - 0 - dj_3_0.length = i - 512 by rw [dj_3_0_len]; omega]
    exact get_dj_3_1 i (by omega) h2
private abbrev dj_4_1 : List Nat := RiscvArtifact.data_join_4_1
private theorem dj_4_1_len : dj_4_1.length = 1024 := by
  show (dj_3_2 ++ dj_3_3).length = 1024; rw [List.length_append, dj_3_2_len, dj_3_3_len]
private theorem get_dj_4_1 (i : Nat) (h1 : 1024 ≤ i) (h2 : i < 2048) :
    dj_4_1[i - 1024]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1536
  · rw [show dj_4_1 = dj_3_2 ++ dj_3_3 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_3_2_len]; omega)]
    exact get_dj_3_2 i h1 hlt
  · rw [show dj_4_1 = dj_3_2 ++ dj_3_3 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_3_2_len]; omega),
        show i - 1024 - dj_3_2.length = i - 1536 by rw [dj_3_2_len]; omega]
    exact get_dj_3_3 i (by omega) h2
private abbrev dj_4_2 : List Nat := RiscvArtifact.data_join_4_2
private theorem dj_4_2_len : dj_4_2.length = 1024 := by
  show (dj_3_4 ++ dj_3_5).length = 1024; rw [List.length_append, dj_3_4_len, dj_3_5_len]
private theorem get_dj_4_2 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 3072) :
    dj_4_2[i - 2048]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2560
  · rw [show dj_4_2 = dj_3_4 ++ dj_3_5 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_3_4_len]; omega)]
    exact get_dj_3_4 i h1 hlt
  · rw [show dj_4_2 = dj_3_4 ++ dj_3_5 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_3_4_len]; omega),
        show i - 2048 - dj_3_4.length = i - 2560 by rw [dj_3_4_len]; omega]
    exact get_dj_3_5 i (by omega) h2
private abbrev dj_4_3 : List Nat := RiscvArtifact.data_join_4_3
private theorem dj_4_3_len : dj_4_3.length = 1024 := by
  show (dj_3_6 ++ dj_3_7).length = 1024; rw [List.length_append, dj_3_6_len, dj_3_7_len]
private theorem get_dj_4_3 (i : Nat) (h1 : 3072 ≤ i) (h2 : i < 4096) :
    dj_4_3[i - 3072]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3584
  · rw [show dj_4_3 = dj_3_6 ++ dj_3_7 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_3_6_len]; omega)]
    exact get_dj_3_6 i h1 hlt
  · rw [show dj_4_3 = dj_3_6 ++ dj_3_7 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_3_6_len]; omega),
        show i - 3072 - dj_3_6.length = i - 3584 by rw [dj_3_6_len]; omega]
    exact get_dj_3_7 i (by omega) h2
private abbrev dj_4_4 : List Nat := RiscvArtifact.data_join_4_4
private theorem dj_4_4_len : dj_4_4.length = 1024 := by
  show (dj_3_8 ++ dj_3_9).length = 1024; rw [List.length_append, dj_3_8_len, dj_3_9_len]
private theorem get_dj_4_4 (i : Nat) (h1 : 4096 ≤ i) (h2 : i < 5120) :
    dj_4_4[i - 4096]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4608
  · rw [show dj_4_4 = dj_3_8 ++ dj_3_9 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_3_8_len]; omega)]
    exact get_dj_3_8 i h1 hlt
  · rw [show dj_4_4 = dj_3_8 ++ dj_3_9 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_3_8_len]; omega),
        show i - 4096 - dj_3_8.length = i - 4608 by rw [dj_3_8_len]; omega]
    exact get_dj_3_9 i (by omega) h2
private abbrev dj_4_5 : List Nat := RiscvArtifact.data_join_4_5
private theorem dj_4_5_len : dj_4_5.length = 1024 := by
  show (dj_3_10 ++ dj_3_11).length = 1024; rw [List.length_append, dj_3_10_len, dj_3_11_len]
private theorem get_dj_4_5 (i : Nat) (h1 : 5120 ≤ i) (h2 : i < 6144) :
    dj_4_5[i - 5120]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5632
  · rw [show dj_4_5 = dj_3_10 ++ dj_3_11 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_3_10_len]; omega)]
    exact get_dj_3_10 i h1 hlt
  · rw [show dj_4_5 = dj_3_10 ++ dj_3_11 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_3_10_len]; omega),
        show i - 5120 - dj_3_10.length = i - 5632 by rw [dj_3_10_len]; omega]
    exact get_dj_3_11 i (by omega) h2
private abbrev dj_4_6 : List Nat := RiscvArtifact.data_join_4_6
private theorem dj_4_6_len : dj_4_6.length = 1024 := by
  show (dj_3_12 ++ dj_3_13).length = 1024; rw [List.length_append, dj_3_12_len, dj_3_13_len]
private theorem get_dj_4_6 (i : Nat) (h1 : 6144 ≤ i) (h2 : i < 7168) :
    dj_4_6[i - 6144]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6656
  · rw [show dj_4_6 = dj_3_12 ++ dj_3_13 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_3_12_len]; omega)]
    exact get_dj_3_12 i h1 hlt
  · rw [show dj_4_6 = dj_3_12 ++ dj_3_13 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_3_12_len]; omega),
        show i - 6144 - dj_3_12.length = i - 6656 by rw [dj_3_12_len]; omega]
    exact get_dj_3_13 i (by omega) h2
private abbrev dj_4_7 : List Nat := RiscvArtifact.data_join_4_7
private theorem dj_4_7_len : dj_4_7.length = 1024 := by
  show (dj_3_14 ++ dj_3_15).length = 1024; rw [List.length_append, dj_3_14_len, dj_3_15_len]
private theorem get_dj_4_7 (i : Nat) (h1 : 7168 ≤ i) (h2 : i < 8192) :
    dj_4_7[i - 7168]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7680
  · rw [show dj_4_7 = dj_3_14 ++ dj_3_15 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_3_14_len]; omega)]
    exact get_dj_3_14 i h1 hlt
  · rw [show dj_4_7 = dj_3_14 ++ dj_3_15 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_3_14_len]; omega),
        show i - 7168 - dj_3_14.length = i - 7680 by rw [dj_3_14_len]; omega]
    exact get_dj_3_15 i (by omega) h2
private abbrev dj_5_0 : List Nat := RiscvArtifact.data_join_5_0
private theorem dj_5_0_len : dj_5_0.length = 2048 := by
  show (dj_4_0 ++ dj_4_1).length = 2048; rw [List.length_append, dj_4_0_len, dj_4_1_len]
private theorem get_dj_5_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 2048) :
    dj_5_0[i - 0]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 1024
  · rw [show dj_5_0 = dj_4_0 ++ dj_4_1 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_4_0_len]; omega)]
    exact get_dj_4_0 i h1 hlt
  · rw [show dj_5_0 = dj_4_0 ++ dj_4_1 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_4_0_len]; omega),
        show i - 0 - dj_4_0.length = i - 1024 by rw [dj_4_0_len]; omega]
    exact get_dj_4_1 i (by omega) h2
private abbrev dj_5_1 : List Nat := RiscvArtifact.data_join_5_1
private theorem dj_5_1_len : dj_5_1.length = 2048 := by
  show (dj_4_2 ++ dj_4_3).length = 2048; rw [List.length_append, dj_4_2_len, dj_4_3_len]
private theorem get_dj_5_1 (i : Nat) (h1 : 2048 ≤ i) (h2 : i < 4096) :
    dj_5_1[i - 2048]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 3072
  · rw [show dj_5_1 = dj_4_2 ++ dj_4_3 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_4_2_len]; omega)]
    exact get_dj_4_2 i h1 hlt
  · rw [show dj_5_1 = dj_4_2 ++ dj_4_3 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_4_2_len]; omega),
        show i - 2048 - dj_4_2.length = i - 3072 by rw [dj_4_2_len]; omega]
    exact get_dj_4_3 i (by omega) h2
private abbrev dj_5_2 : List Nat := RiscvArtifact.data_join_5_2
private theorem dj_5_2_len : dj_5_2.length = 2048 := by
  show (dj_4_4 ++ dj_4_5).length = 2048; rw [List.length_append, dj_4_4_len, dj_4_5_len]
private theorem get_dj_5_2 (i : Nat) (h1 : 4096 ≤ i) (h2 : i < 6144) :
    dj_5_2[i - 4096]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 5120
  · rw [show dj_5_2 = dj_4_4 ++ dj_4_5 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_4_4_len]; omega)]
    exact get_dj_4_4 i h1 hlt
  · rw [show dj_5_2 = dj_4_4 ++ dj_4_5 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_4_4_len]; omega),
        show i - 4096 - dj_4_4.length = i - 5120 by rw [dj_4_4_len]; omega]
    exact get_dj_4_5 i (by omega) h2
private abbrev dj_5_3 : List Nat := RiscvArtifact.data_join_5_3
private theorem dj_5_3_len : dj_5_3.length = 2048 := by
  show (dj_4_6 ++ dj_4_7).length = 2048; rw [List.length_append, dj_4_6_len, dj_4_7_len]
private theorem get_dj_5_3 (i : Nat) (h1 : 6144 ≤ i) (h2 : i < 8192) :
    dj_5_3[i - 6144]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 7168
  · rw [show dj_5_3 = dj_4_6 ++ dj_4_7 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_4_6_len]; omega)]
    exact get_dj_4_6 i h1 hlt
  · rw [show dj_5_3 = dj_4_6 ++ dj_4_7 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_4_6_len]; omega),
        show i - 6144 - dj_4_6.length = i - 7168 by rw [dj_4_6_len]; omega]
    exact get_dj_4_7 i (by omega) h2
private abbrev dj_6_0 : List Nat := RiscvArtifact.data_join_6_0
private theorem dj_6_0_len : dj_6_0.length = 4096 := by
  show (dj_5_0 ++ dj_5_1).length = 4096; rw [List.length_append, dj_5_0_len, dj_5_1_len]
private theorem get_dj_6_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 4096) :
    dj_6_0[i - 0]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 2048
  · rw [show dj_6_0 = dj_5_0 ++ dj_5_1 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_5_0_len]; omega)]
    exact get_dj_5_0 i h1 hlt
  · rw [show dj_6_0 = dj_5_0 ++ dj_5_1 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_5_0_len]; omega),
        show i - 0 - dj_5_0.length = i - 2048 by rw [dj_5_0_len]; omega]
    exact get_dj_5_1 i (by omega) h2
private abbrev dj_6_1 : List Nat := RiscvArtifact.data_join_6_1
private theorem dj_6_1_len : dj_6_1.length = 4096 := by
  show (dj_5_2 ++ dj_5_3).length = 4096; rw [List.length_append, dj_5_2_len, dj_5_3_len]
private theorem get_dj_6_1 (i : Nat) (h1 : 4096 ≤ i) (h2 : i < 8192) :
    dj_6_1[i - 4096]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 6144
  · rw [show dj_6_1 = dj_5_2 ++ dj_5_3 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_5_2_len]; omega)]
    exact get_dj_5_2 i h1 hlt
  · rw [show dj_6_1 = dj_5_2 ++ dj_5_3 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_5_2_len]; omega),
        show i - 4096 - dj_5_2.length = i - 6144 by rw [dj_5_2_len]; omega]
    exact get_dj_5_3 i (by omega) h2
private abbrev dj_7_0 : List Nat := RiscvArtifact.data_join_7_0
private theorem dj_7_0_len : dj_7_0.length = 8192 := by
  show (dj_6_0 ++ dj_6_1).length = 8192; rw [List.length_append, dj_6_0_len, dj_6_1_len]
private theorem get_dj_7_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 8192) :
    dj_7_0[i - 0]? = (getDataChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 4096
  · rw [show dj_7_0 = dj_6_0 ++ dj_6_1 from rfl, list_getElem?_append_left _ _ _ (by rw [dj_6_0_len]; omega)]
    exact get_dj_6_0 i h1 hlt
  · rw [show dj_7_0 = dj_6_0 ++ dj_6_1 from rfl, list_getElem?_append_right _ _ _ (by rw [dj_6_0_len]; omega),
        show i - 0 - dj_6_0.length = i - 4096 by rw [dj_6_0_len]; omega]
    exact get_dj_6_1 i (by omega) h2

theorem image_data_eq : image.data = dj_7_0.map (BitVec.ofNat 8) := by
  dsimp only [image, RiscvArtifact.image, dj_7_0]
theorem image_data_len : image.data.length = dataLen := by
  rw [image_data_eq, List.length_map, dj_7_0_len]; rfl

theorem data_getElem?_eq (i : Nat) (hi : i < dataLen) :
    image.data[i]? = ((getDataChunk (i / 32))[i % 32]?).map (BitVec.ofNat 8) := by
  have h0 := get_dj_7_0 i (Nat.zero_le _) hi
  rw [Nat.sub_zero] at h0
  rw [image_data_eq, List.getElem?_map, h0]

theorem dataBase_eq : dataBase image = 2 ^ 64 - 8192 := by
  unfold dataBase MEMORY_BYTES
  rw [image_data_len]; decide

end HermiteSVP.Gen
