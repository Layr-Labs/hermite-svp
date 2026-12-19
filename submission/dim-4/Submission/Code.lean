import RiscvMachine
import RiscvArtifact

/-! Exact RV64IM image, label indices, and balanced-tree fetch lemmas for `dim-4`. -/
namespace HermiteSVP.Dim4

open Riscv RiscvZkvm.Rv64

def image : Riscv.Image := RiscvArtifact.image

def codeLen : Nat := 852
def scratchBytes : Nat := 640

theorem image_data_empty : image.data = [] := rfl

/-! Balanced 32-word chunks matching `RiscvArtifact`. -/
private def c_0 : List Nat := [8719379, 363667, 396563, 494995, 4004755, 659, 94557795, 1213203, 61038179, 57836467, 3350035, 29590451, 8127411, 57871923, 3317395, 31329843, 30150195, 245379, 933635, 31698979, 31338531, 1245971, 4238340207, 1213075, 4221562991, 1049235, 6101091, 799491, 7122979, 1430257775, 1051027, 1068094563]
private theorem c_0_len : c_0.length = 32 := rfl
private def c_1 : List Nat := [658355235, 1958740207, 646822275, 4294543891, 537543267, 4294541971, 39420595, 1233555, 21136051, 5411475, 6128307, 302167299, 310556035, 318944771, 327333507, 1704723, 5444371, 7177011, 134428419, 142817155, 151205891, 159594627, 658355235, 659404835, 940572911, 646822275, 655211011, 436535395, 330387, 58294963, 6030003, 58327859]
private theorem c_1_len : c_1.length = 32 := rfl
private def c_2 : List Nat := [7078707, 915, 61068387, 179715, 212611, 64655027, 1105071667, 29536291, 8553107, 8586003, 1278867, 4259311727, 2835, 189488227, 689427, 1140512147, 362003, 362131, 4294574739, 39453363, 1233555, 23233203, 5411475, 6128307, 302167811, 310556547, 318945283, 327334019, 219152623, 4294545171, 65638195, 2055955]
private theorem c_2_len : c_2.length = 32 := rfl
private def c_3 : List Nat := [24055603, 6233875, 32345907, 302985859, 311374595, 319763331, 328154627, 10665651, 1084392115, 11747251, 1085473587, 30618675, 1104347955, 9432755, 12828595, 1086555059, 30651443, 1104380851, 9432755, 1088294451, 1105071667, 308228131, 309277731, 310327331, 332348451, 1772307, 4108316783, 689427, 1140512147, 362003, 362131, 1704595]
private theorem c_3_len : c_3.length = 32 := rfl
private def c_4 : List Nat := [5411475, 6128307, 134395651, 142784387, 151173123, 159561859, 42991855, 4294545171, 65638195, 2055955, 21958451, 6233875, 32345907, 302985859, 311374595, 319763331, 328154627, 10665651, 1084392115, 11747251, 1085473587, 30618675, 1104347955, 9432755, 12828595, 1086555059, 30651443, 1104380851, 9432755, 1088294451, 1105071667, 308228131]
private theorem c_4_len : c_4.length = 32 := rfl
private def c_5 : List Nat := [309277731, 310327331, 332348451, 4294576659, 3760189551, 1671827, 5411475, 6128307, 134395139, 142783875, 151172611, 159561347, 4294541971, 5411475, 6128307, 134395651, 142784387, 151173123, 159561859, 2000683247, 581808163, 582857763, 583907363, 584956963, 4294541971, 39420595, 1233555, 20087475, 4294083219, 5411475, 6128307, 302167299]
private theorem c_5_len : c_5.length = 32 := rfl
private def c_6 : List Nat := [310556035, 318944771, 327333507, 329491, 362387, 395283, 428179, 1916797167, 571323011, 579711747, 588100483, 596491779, 10650291, 10665651, 11734835, 12530483, 31395635, 31407795, 30633651, 983827, 12816179, 13579187, 31395635, 31407795, 30666419, 983955, 14552627, 31329843, 165139, 198035, 230931, 919187]
private theorem c_6_len : c_6.length = 32 := rfl
private def c_7 : List Nat := [4196115, 1939, 2067, 2195, 1795162351, 581808163, 582857763, 583907363, 584956963, 5870227, 6128307, 134395139, 142783875, 151172611, 159561347, 329491, 362387, 395283, 428179, 1732247791, 3147539, 1939, 2067, 2195, 1711276271, 571323011, 579711747, 588100483, 596491779, 48119907, 115216995, 12840035]
private theorem c_7_len : c_7.length = 32 := rfl
private def c_8 : List Nat := [79928931, 11757667, 78846563, 10675299, 79691887, 58294963, 6030003, 1098023731, 915, 61067875, 179715, 212611, 30584867, 29569059, 8553107, 8586003, 1278867, 4263506031, 4294543763, 1049235, 3260667619, 1051027, 3261067375, 1673619, 3252678767, 918552815, 1049235, 543010851, 537768995, 537770019, 537771043, 899331]
private theorem c_8_len : c_8.length = 32 := rfl
private def c_9 : List Nat := [504213539, 504214563, 504215587, 504216611, 4194963, 106761315, 3146387, 39650915, 2451, 524137507, 1299, 310378735, 514699299, 650117359, 1673619, 2097811, 4267295459, 180355183, 2451, 524138531, 1049875, 268435695, 4294249107, 1379091, 526234659, 1299, 247464175, 514699299, 587202799, 1739411, 4284175587, 1673619]
private theorem c_9_len : c_9.length = 32 := rfl
private def c_10 : List Nat := [3146387, 4233741539, 109052015, 2451, 524139555, 2098451, 197132527, 4293200403, 2425491, 643675171, 525187107, 1049875, 171966703, 4294249107, 1379091, 526234659, 1299, 150995183, 514699299, 490733807, 1739411, 4284175587, 1706515, 646820483, 4249015523, 1673619, 3146387, 4200186595, 659, 94558819, 787, 915]
private theorem c_10_len : c_10.length = 32 := rfl
private def c_11 : List Nat := [61069923, 3382803, 30248499, 537804419, 57904691, 30150195, 3317523, 32378419, 933635, 65965747, 30606131, 1278867, 4246728815, 3317267, 30182963, 7221283, 1213075, 4213174383, 1049235, 1299, 115, 639479843, 658356259, 659405859, 623751203, 330131, 571322403, 571323427, 571324451, 571325475, 1673747, 195713123]
private theorem c_11_len : c_11.length = 32 := rfl
private def c_12 : List Nat := [4294574739, 39453363, 1233555, 20087475, 5411475, 6128307, 302167299, 310556035, 318944771, 327333507, 3805843, 6128307, 503494403, 1140283283, 493587, 493715, 1073742063, 571323011, 579711747, 588100483, 596491779, 10650291, 10665651, 11734835, 12530483, 31395635, 31407795, 30633651, 983827, 12816179, 13579187, 31395635]
private theorem c_12_len : c_12.length = 32 := rfl
private def c_13 : List Nat := [31407795, 30666419, 983955, 14552627, 31329843, 576565283, 577614883, 578664483, 600685603, 1706515, 4116705391, 571323651, 579712387, 588101123, 596489859, 4293919379, 5588275, 5621171, 5654067, 5686963, 1377555, 1389331, 6653363, 6665011, 6686259, 6697779, 6719155, 1671827, 5411475, 6128307, 134395651, 142784387]
private theorem c_13_len : c_13.length = 32 := rfl
private def c_14 : List Nat := [151173123, 159561859, 1434452207, 604879107, 655210883, 663599619, 638431363, 32871, 659, 787, 27450979, 3314579, 8225715, 503561731, 29582131, 1213075, 4271894639, 134415459, 3987, 659, 94558819, 3314579, 8225715, 503559427, 787, 61037667, 3347347, 8225715, 503559939, 48564019, 2266003, 6521779]
private theorem c_14_len : c_14.length = 32 := rfl
private def c_15 : List Nat := [3380115, 8225715, 243587, 49743667, 15699891, 1245971, 4242534511, 1213075, 4213174383, 53466211, 1018131, 504214147, 543010851, 512602755, 543011875, 520991363, 543012899, 529379971, 543013923, 32871, 639479843, 2451, 128570979, 2579, 95051363, 58294963, 6030003, 58327859, 7078707, 915, 3603, 61756003]
private theorem c_15_len : c_15.length = 32 := rfl
private def c_16 : List Nat := [179843, 212739, 65965747, 30639027, 8553107, 8586003, 1969683, 4263506031, 2724499, 21136051, 3314323, 6128307, 7516195, 1706515, 4204785775, 1673619, 4188008559, 1049235, 140357667, 135115811, 135116835, 135117859, 2451, 497671779, 2579, 491374179, 2724499, 21136051, 3314323, 6128307, 176899, 1140020115]
private theorem c_16_len : c_16.length = 32 := rfl
private def c_17 : List Nat := [577613859, 578663459, 578664483, 578665507, 2707, 323673187, 1737363, 5411475, 6128307, 134395139, 142783875, 151172611, 159561347, 571324163, 579712899, 588101635, 596490371, 398459119, 615362595, 616412195, 617461795, 618511395, 4294541971, 39420595, 1233555, 22184627, 5411475, 6128307, 302167299, 310556035, 318944771, 327333507]
private theorem c_17_len : c_17.length = 32 := rfl
private def c_18 : List Nat := [4294574739, 39453363, 1233555, 22184627, 5411475, 6128307, 302167811, 310556547, 318945283, 327334019, 293601519, 604877443, 613266179, 621654915, 630046211, 10665651, 1084392115, 11747123, 1085473587, 30621619, 1104347955, 33517235, 12828467, 1086555059, 30654387, 1104380851, 33517235, 1088294451, 1105071667, 67797091, 165139, 198035]
private theorem c_18_len : c_18.length = 32 := rfl
private def c_19 : List Nat := [230931, 919187, 5938835, 31297203, 135182083, 143570819, 151959555, 160348291, 603980015, 328339, 361235, 394131, 429587, 576565283, 577614883, 578664483, 600685603, 1739411, 3974099055, 571323011, 579711747, 588100483, 596491779, 54134883, 4294545043, 64589491, 2023059, 21925555, 6200979, 31297203, 308195363, 309244963]
private theorem c_19_len : c_19.length = 32 := rfl
private def c_20 : List Nat := [310294563, 332315683, 33554543, 1674899, 6200979, 31297203, 140423203, 141472803, 142522403, 164543523, 1706515, 3818909807, 1673619, 3802132591, 638431363, 32871, 48562867, 48575283, 915, 3603, 49614515, 49626931, 30606131, 30621619, 33492787, 31687603, 31702963, 33426995, 48598707, 48611123, 30606131, 30621619]
private theorem c_20_len : c_20.length = 32 := rfl
private def c_21 : List Nat := [33492787, 31687603, 31702963, 33426995, 50663091, 50675507, 30639027, 30654387, 33492787, 32378419, 49647283, 49659699, 30639027, 30654387, 33492787, 32378419, 48631475, 48643891, 30639027, 30654387, 33492787, 32378419, 51711667, 31329843, 50695859, 31329843, 49680051, 31329843, 48664243, 31329843, 165139, 198035]
private theorem c_21_len : c_21.length = 32 := rfl
private def c_22 : List Nat := [230931, 919187, 32871, 659, 787, 915, 3603, 268436499, 66510483, 66477843, 1480339, 31909555, 66445075, 1447443, 31876659, 66412307, 1414547, 31843763, 1381651, 66314003, 1973779, 32402995, 66281235, 1282963, 31712179, 66248467, 1250067, 31679283, 1217171, 30597811, 85880419, 18751075]
private theorem c_22_len : c_22.length = 32 := rfl
private def c_23 : List Nat := [84142691, 17013347, 83060323, 15930979, 81977955, 4194415, 14859955, 1088586419, 15941427, 1089667891, 30621619, 1104347955, 33517235, 17022771, 1090749363, 30654387, 1104380851, 33517235, 1092488755, 1105071667, 1402131, 4294181907, 4093908195, 32871, 35091, 13459, 66507923, 33852003, 4293919379, 5588275, 5621171, 5654067]
private theorem c_23_len : c_23.length = 32 := rfl
private def c_24 : List Nat := [5686963, 1377555, 1389331, 6653363, 6665011, 6686259, 6697779, 6719155, 4007653615, 33852003, 4293919379, 5588275, 5621171, 5654067, 5686963, 1377555, 1389331, 6653363, 6665011, 6686259, 6697779, 6719155, 589971, 32871, 35091, 66507923, 33852003, 4293919379, 5588275, 5621171, 5654067, 5686963]
private theorem c_24_len : c_24.length = 32 := rfl
private def c_25 : List Nat := [1377555, 1389331, 6653363, 6665011, 6686259, 6697779, 6719155, 3877630191, 5717683, 1079445299, 6799155, 1080526771, 30916531, 1104644019, 33517235, 7880499, 1081608243, 30949299, 1104676915, 33517235, 1103661235, 1104709811, 52325987, 18751075, 50588259, 17013347, 49505891, 15930979, 48423523, 4194415, 1377555, 1389203]
private theorem c_25_len : c_25.length = 32 := rfl
private def c_26 : List Nat := [5604787, 5616307, 5637683, 5649075, 5670579, 33852003, 4293919379, 5588275, 5621171, 5654067, 5686963, 1377555, 1389331, 6653363, 6665011, 6686259, 6697779, 6719155, 589971, 32871]
private theorem c_26_len : c_26.length = 20 := rfl
private def cj_0_0 : List Nat := c_0 ++ c_1
private theorem cj_0_0_len : cj_0_0.length = 64 := by simp [cj_0_0, c_0_len, c_1_len]
private def cj_0_1 : List Nat := c_2 ++ c_3
private theorem cj_0_1_len : cj_0_1.length = 64 := by simp [cj_0_1, c_2_len, c_3_len]
private def cj_0_2 : List Nat := c_4 ++ c_5
private theorem cj_0_2_len : cj_0_2.length = 64 := by simp [cj_0_2, c_4_len, c_5_len]
private def cj_0_3 : List Nat := c_6 ++ c_7
private theorem cj_0_3_len : cj_0_3.length = 64 := by simp [cj_0_3, c_6_len, c_7_len]
private def cj_0_4 : List Nat := c_8 ++ c_9
private theorem cj_0_4_len : cj_0_4.length = 64 := by simp [cj_0_4, c_8_len, c_9_len]
private def cj_0_5 : List Nat := c_10 ++ c_11
private theorem cj_0_5_len : cj_0_5.length = 64 := by simp [cj_0_5, c_10_len, c_11_len]
private def cj_0_6 : List Nat := c_12 ++ c_13
private theorem cj_0_6_len : cj_0_6.length = 64 := by simp [cj_0_6, c_12_len, c_13_len]
private def cj_0_7 : List Nat := c_14 ++ c_15
private theorem cj_0_7_len : cj_0_7.length = 64 := by simp [cj_0_7, c_14_len, c_15_len]
private def cj_0_8 : List Nat := c_16 ++ c_17
private theorem cj_0_8_len : cj_0_8.length = 64 := by simp [cj_0_8, c_16_len, c_17_len]
private def cj_0_9 : List Nat := c_18 ++ c_19
private theorem cj_0_9_len : cj_0_9.length = 64 := by simp [cj_0_9, c_18_len, c_19_len]
private def cj_0_10 : List Nat := c_20 ++ c_21
private theorem cj_0_10_len : cj_0_10.length = 64 := by simp [cj_0_10, c_20_len, c_21_len]
private def cj_0_11 : List Nat := c_22 ++ c_23
private theorem cj_0_11_len : cj_0_11.length = 64 := by simp [cj_0_11, c_22_len, c_23_len]
private def cj_0_12 : List Nat := c_24 ++ c_25
private theorem cj_0_12_len : cj_0_12.length = 64 := by simp [cj_0_12, c_24_len, c_25_len]
private def cj_1_0 : List Nat := cj_0_0 ++ cj_0_1
private theorem cj_1_0_len : cj_1_0.length = 128 := by simp [cj_1_0, cj_0_0_len, cj_0_1_len]
private def cj_1_1 : List Nat := cj_0_2 ++ cj_0_3
private theorem cj_1_1_len : cj_1_1.length = 128 := by simp [cj_1_1, cj_0_2_len, cj_0_3_len]
private def cj_1_2 : List Nat := cj_0_4 ++ cj_0_5
private theorem cj_1_2_len : cj_1_2.length = 128 := by simp [cj_1_2, cj_0_4_len, cj_0_5_len]
private def cj_1_3 : List Nat := cj_0_6 ++ cj_0_7
private theorem cj_1_3_len : cj_1_3.length = 128 := by simp [cj_1_3, cj_0_6_len, cj_0_7_len]
private def cj_1_4 : List Nat := cj_0_8 ++ cj_0_9
private theorem cj_1_4_len : cj_1_4.length = 128 := by simp [cj_1_4, cj_0_8_len, cj_0_9_len]
private def cj_1_5 : List Nat := cj_0_10 ++ cj_0_11
private theorem cj_1_5_len : cj_1_5.length = 128 := by simp [cj_1_5, cj_0_10_len, cj_0_11_len]
private def cj_1_6 : List Nat := cj_0_12 ++ c_26
private theorem cj_1_6_len : cj_1_6.length = 84 := by simp [cj_1_6, cj_0_12_len, c_26_len]
private def cj_2_0 : List Nat := cj_1_0 ++ cj_1_1
private theorem cj_2_0_len : cj_2_0.length = 256 := by simp [cj_2_0, cj_1_0_len, cj_1_1_len]
private def cj_2_1 : List Nat := cj_1_2 ++ cj_1_3
private theorem cj_2_1_len : cj_2_1.length = 256 := by simp [cj_2_1, cj_1_2_len, cj_1_3_len]
private def cj_2_2 : List Nat := cj_1_4 ++ cj_1_5
private theorem cj_2_2_len : cj_2_2.length = 256 := by simp [cj_2_2, cj_1_4_len, cj_1_5_len]
private def cj_3_0 : List Nat := cj_2_0 ++ cj_2_1
private theorem cj_3_0_len : cj_3_0.length = 512 := by simp [cj_3_0, cj_2_0_len, cj_2_1_len]
private def cj_3_1 : List Nat := cj_2_2 ++ cj_1_6
private theorem cj_3_1_len : cj_3_1.length = 340 := by simp [cj_3_1, cj_2_2_len, cj_1_6_len]
private def cj_4_0 : List Nat := cj_3_0 ++ cj_3_1
private theorem cj_4_0_len : cj_4_0.length = 852 := by simp [cj_4_0, cj_3_0_len, cj_3_1_len]
private theorem root_eq_artifact : cj_4_0 = RiscvArtifact.code_join_4_0 := rfl
theorem image_code_eq : image.code = cj_4_0.map (BitVec.ofNat 32) := by
  change RiscvArtifact.code_join_4_0.map (BitVec.ofNat 32) = _
  rw [root_eq_artifact]
theorem image_code_len : image.code.length = codeLen := by
  rw [image_code_eq, List.length_map, cj_4_0_len]; rfl

/-- Labels (instruction indices = (pc - 0x1000) / 4). -/
def L_tr_i : Nat := 6
def L_tr_j : Nat := 8
def L_tr_i_next : Nat := 23
def L_tr_done : Nat := 25
def L_main_k_ge_2 : Nat := 30
def L_lll_outer : Nat := 31
def L_sr_loop : Nat := 36
def L_sr_b_loop : Nat := 66
def L_sr_b_done : Nat := 76
def L_sr_lam_loop : Nat := 77
def L_sr_lam_done : Nat := 123
def L_sr_next_j : Nat := 163
def L_sr_done : Nat := 165
def L_lovasz_swap : Nat := 261
def L_swap_loop : Nat := 265
def L_swap_done : Nat := 274
def L_lovasz_ok : Nat := 279
def L_lll_done : Nat := 281
def L_e2_x1 : Nat := 297
def L_enum_k3 : Nat := 306
def L_e3_x2 : Nat := 307
def L_e3_x1 : Nat := 312
def L_enum_k4 : Nat := 323
def L_e4_x3 : Nat := 324
def L_e4_x2 : Nat := 330
def L_e4_x1 : Nat := 335
def L_write_output : Nat := 348
def L_wo_r : Nat := 349
def L_wo_j : Nat := 352
def L_wo_j_done : Nat := 365
def L_halt_ok : Nat := 370
def L_enum_center : Nat := 373
def L_ec_loop : Nat := 383
def L_ec_done : Nat := 427
def L_try_x : Nat := 456
def L_tx_nz : Nat := 458
def L_tx_zero_chk : Nat := 465
def L_tx_a : Nat := 468
def L_tx_b : Nat := 473
def L_tx_a_next : Nat := 487
def L_tx_cmp : Nat := 489
def L_tx_ret : Nat := 499
def L_bareiss_gs : Nat := 500
def L_bg_gi : Nat := 502
def L_bg_gj : Nat := 504
def L_bg_gr : Nat := 511
def L_bg_gr_done : Nat := 520
def L_bg_gi_next : Nat := 527
def L_bg_g_done : Nat := 529
def L_bg_i : Nat := 535
def L_bg_j : Nat := 537
def L_bg_m : Nat := 549
def L_bg_m_store : Nat := 621
def L_bg_m_done : Nat := 627
def L_bg_store_d : Nat := 643
def L_bg_j_next : Nat := 650
def L_bg_i_next : Nat := 652
def L_bg_done : Nat := 654
def L_mul256 : Nat := 656
def L_div_u256 : Nat := 707
def L_div_loop : Nat := 712
def L_div_sub : Nat := 742
def L_div_nosub : Nat := 757
def L_div_exact_s256 : Nat := 760
def L_de_pos : Nat := 776
def L_de_done : Nat := 790
def L_round_div_s256 : Nat := 792
def L_rd_pos : Nat := 807
def L_rd_inc : Nat := 830
def L_rd_sign : Nat := 837
def L_rd_done : Nat := 850

theorem list_getElem?_append_left {α} (l₁ l₂ : List α) (i : Nat) (h : i < l₁.length) :
    (l₁ ++ l₂)[i]? = l₁[i]? := List.getElem?_append_left h
theorem list_getElem?_append_right {α} (l₁ l₂ : List α) (i : Nat) (h : l₁.length ≤ i) :
    (l₁ ++ l₂)[i]? = l₂[i - l₁.length]? := List.getElem?_append_right h

/-- Decode instruction word `w` at index `i` in `image.code`. -/
theorem code_get_eq (i : Nat) (w : Nat) (h : cj_4_0[i]? = some w) :
    (image.code[i]?).bind decodeInstruction = decodeInstruction (BitVec.ofNat 32 w) := by
  rw [image_code_eq, List.getElem?_map, h]; rfl

def codeWordNat (i : Nat) : Option Nat := cj_4_0[i]?

/-- Exact fast lookup via the balanced chunk tree (no linear traversal!). -/
private def getChunk (k : Nat) : List Nat :=
  match k with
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
  | _ => []
private theorem get_c_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 32) :
    c_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 0 by omega, show i % 32 = i - 0 by omega]; rfl
private theorem get_c_1 (i : Nat) (h1 : 32 ≤ i) (h2 : i < 64) :
    c_1[i - 32]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 1 by omega, show i % 32 = i - 32 by omega]; rfl
private theorem get_c_2 (i : Nat) (h1 : 64 ≤ i) (h2 : i < 96) :
    c_2[i - 64]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 2 by omega, show i % 32 = i - 64 by omega]; rfl
private theorem get_c_3 (i : Nat) (h1 : 96 ≤ i) (h2 : i < 128) :
    c_3[i - 96]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 3 by omega, show i % 32 = i - 96 by omega]; rfl
private theorem get_c_4 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 160) :
    c_4[i - 128]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 4 by omega, show i % 32 = i - 128 by omega]; rfl
private theorem get_c_5 (i : Nat) (h1 : 160 ≤ i) (h2 : i < 192) :
    c_5[i - 160]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 5 by omega, show i % 32 = i - 160 by omega]; rfl
private theorem get_c_6 (i : Nat) (h1 : 192 ≤ i) (h2 : i < 224) :
    c_6[i - 192]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 6 by omega, show i % 32 = i - 192 by omega]; rfl
private theorem get_c_7 (i : Nat) (h1 : 224 ≤ i) (h2 : i < 256) :
    c_7[i - 224]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 7 by omega, show i % 32 = i - 224 by omega]; rfl
private theorem get_c_8 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 288) :
    c_8[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 8 by omega, show i % 32 = i - 256 by omega]; rfl
private theorem get_c_9 (i : Nat) (h1 : 288 ≤ i) (h2 : i < 320) :
    c_9[i - 288]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 9 by omega, show i % 32 = i - 288 by omega]; rfl
private theorem get_c_10 (i : Nat) (h1 : 320 ≤ i) (h2 : i < 352) :
    c_10[i - 320]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 10 by omega, show i % 32 = i - 320 by omega]; rfl
private theorem get_c_11 (i : Nat) (h1 : 352 ≤ i) (h2 : i < 384) :
    c_11[i - 352]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 11 by omega, show i % 32 = i - 352 by omega]; rfl
private theorem get_c_12 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 416) :
    c_12[i - 384]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 12 by omega, show i % 32 = i - 384 by omega]; rfl
private theorem get_c_13 (i : Nat) (h1 : 416 ≤ i) (h2 : i < 448) :
    c_13[i - 416]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 13 by omega, show i % 32 = i - 416 by omega]; rfl
private theorem get_c_14 (i : Nat) (h1 : 448 ≤ i) (h2 : i < 480) :
    c_14[i - 448]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 14 by omega, show i % 32 = i - 448 by omega]; rfl
private theorem get_c_15 (i : Nat) (h1 : 480 ≤ i) (h2 : i < 512) :
    c_15[i - 480]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 15 by omega, show i % 32 = i - 480 by omega]; rfl
private theorem get_c_16 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 544) :
    c_16[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 16 by omega, show i % 32 = i - 512 by omega]; rfl
private theorem get_c_17 (i : Nat) (h1 : 544 ≤ i) (h2 : i < 576) :
    c_17[i - 544]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 17 by omega, show i % 32 = i - 544 by omega]; rfl
private theorem get_c_18 (i : Nat) (h1 : 576 ≤ i) (h2 : i < 608) :
    c_18[i - 576]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 18 by omega, show i % 32 = i - 576 by omega]; rfl
private theorem get_c_19 (i : Nat) (h1 : 608 ≤ i) (h2 : i < 640) :
    c_19[i - 608]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 19 by omega, show i % 32 = i - 608 by omega]; rfl
private theorem get_c_20 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 672) :
    c_20[i - 640]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 20 by omega, show i % 32 = i - 640 by omega]; rfl
private theorem get_c_21 (i : Nat) (h1 : 672 ≤ i) (h2 : i < 704) :
    c_21[i - 672]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 21 by omega, show i % 32 = i - 672 by omega]; rfl
private theorem get_c_22 (i : Nat) (h1 : 704 ≤ i) (h2 : i < 736) :
    c_22[i - 704]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 22 by omega, show i % 32 = i - 704 by omega]; rfl
private theorem get_c_23 (i : Nat) (h1 : 736 ≤ i) (h2 : i < 768) :
    c_23[i - 736]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 23 by omega, show i % 32 = i - 736 by omega]; rfl
private theorem get_c_24 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 800) :
    c_24[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 24 by omega, show i % 32 = i - 768 by omega]; rfl
private theorem get_c_25 (i : Nat) (h1 : 800 ≤ i) (h2 : i < 832) :
    c_25[i - 800]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 25 by omega, show i % 32 = i - 800 by omega]; rfl
private theorem get_c_26 (i : Nat) (h1 : 832 ≤ i) (h2 : i < 852) :
    c_26[i - 832]? = (getChunk (i / 32))[i % 32]? := by
  rw [show i / 32 = 26 by omega, show i % 32 = i - 832 by omega]; rfl
private theorem get_cj_0_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 64) :
    cj_0_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 32
  · rw [show cj_0_0 = c_0 ++ c_1 from rfl, list_getElem?_append_left _ _ _ (by rw [c_0_len]; omega)]
    exact get_c_0 i h1 hlt
  · rw [show cj_0_0 = c_0 ++ c_1 from rfl, list_getElem?_append_right _ _ _ (by rw [c_0_len]; omega),
        show i - 0 - c_0.length = i - 32 by rw [c_0_len]; omega]
    exact get_c_1 i (by omega) h2
private theorem get_cj_0_1 (i : Nat) (h1 : 64 ≤ i) (h2 : i < 128) :
    cj_0_1[i - 64]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 96
  · rw [show cj_0_1 = c_2 ++ c_3 from rfl, list_getElem?_append_left _ _ _ (by rw [c_2_len]; omega)]
    exact get_c_2 i h1 hlt
  · rw [show cj_0_1 = c_2 ++ c_3 from rfl, list_getElem?_append_right _ _ _ (by rw [c_2_len]; omega),
        show i - 64 - c_2.length = i - 96 by rw [c_2_len]; omega]
    exact get_c_3 i (by omega) h2
private theorem get_cj_0_2 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 192) :
    cj_0_2[i - 128]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 160
  · rw [show cj_0_2 = c_4 ++ c_5 from rfl, list_getElem?_append_left _ _ _ (by rw [c_4_len]; omega)]
    exact get_c_4 i h1 hlt
  · rw [show cj_0_2 = c_4 ++ c_5 from rfl, list_getElem?_append_right _ _ _ (by rw [c_4_len]; omega),
        show i - 128 - c_4.length = i - 160 by rw [c_4_len]; omega]
    exact get_c_5 i (by omega) h2
private theorem get_cj_0_3 (i : Nat) (h1 : 192 ≤ i) (h2 : i < 256) :
    cj_0_3[i - 192]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 224
  · rw [show cj_0_3 = c_6 ++ c_7 from rfl, list_getElem?_append_left _ _ _ (by rw [c_6_len]; omega)]
    exact get_c_6 i h1 hlt
  · rw [show cj_0_3 = c_6 ++ c_7 from rfl, list_getElem?_append_right _ _ _ (by rw [c_6_len]; omega),
        show i - 192 - c_6.length = i - 224 by rw [c_6_len]; omega]
    exact get_c_7 i (by omega) h2
private theorem get_cj_0_4 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 320) :
    cj_0_4[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 288
  · rw [show cj_0_4 = c_8 ++ c_9 from rfl, list_getElem?_append_left _ _ _ (by rw [c_8_len]; omega)]
    exact get_c_8 i h1 hlt
  · rw [show cj_0_4 = c_8 ++ c_9 from rfl, list_getElem?_append_right _ _ _ (by rw [c_8_len]; omega),
        show i - 256 - c_8.length = i - 288 by rw [c_8_len]; omega]
    exact get_c_9 i (by omega) h2
private theorem get_cj_0_5 (i : Nat) (h1 : 320 ≤ i) (h2 : i < 384) :
    cj_0_5[i - 320]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 352
  · rw [show cj_0_5 = c_10 ++ c_11 from rfl, list_getElem?_append_left _ _ _ (by rw [c_10_len]; omega)]
    exact get_c_10 i h1 hlt
  · rw [show cj_0_5 = c_10 ++ c_11 from rfl, list_getElem?_append_right _ _ _ (by rw [c_10_len]; omega),
        show i - 320 - c_10.length = i - 352 by rw [c_10_len]; omega]
    exact get_c_11 i (by omega) h2
private theorem get_cj_0_6 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 448) :
    cj_0_6[i - 384]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 416
  · rw [show cj_0_6 = c_12 ++ c_13 from rfl, list_getElem?_append_left _ _ _ (by rw [c_12_len]; omega)]
    exact get_c_12 i h1 hlt
  · rw [show cj_0_6 = c_12 ++ c_13 from rfl, list_getElem?_append_right _ _ _ (by rw [c_12_len]; omega),
        show i - 384 - c_12.length = i - 416 by rw [c_12_len]; omega]
    exact get_c_13 i (by omega) h2
private theorem get_cj_0_7 (i : Nat) (h1 : 448 ≤ i) (h2 : i < 512) :
    cj_0_7[i - 448]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 480
  · rw [show cj_0_7 = c_14 ++ c_15 from rfl, list_getElem?_append_left _ _ _ (by rw [c_14_len]; omega)]
    exact get_c_14 i h1 hlt
  · rw [show cj_0_7 = c_14 ++ c_15 from rfl, list_getElem?_append_right _ _ _ (by rw [c_14_len]; omega),
        show i - 448 - c_14.length = i - 480 by rw [c_14_len]; omega]
    exact get_c_15 i (by omega) h2
private theorem get_cj_0_8 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 576) :
    cj_0_8[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 544
  · rw [show cj_0_8 = c_16 ++ c_17 from rfl, list_getElem?_append_left _ _ _ (by rw [c_16_len]; omega)]
    exact get_c_16 i h1 hlt
  · rw [show cj_0_8 = c_16 ++ c_17 from rfl, list_getElem?_append_right _ _ _ (by rw [c_16_len]; omega),
        show i - 512 - c_16.length = i - 544 by rw [c_16_len]; omega]
    exact get_c_17 i (by omega) h2
private theorem get_cj_0_9 (i : Nat) (h1 : 576 ≤ i) (h2 : i < 640) :
    cj_0_9[i - 576]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 608
  · rw [show cj_0_9 = c_18 ++ c_19 from rfl, list_getElem?_append_left _ _ _ (by rw [c_18_len]; omega)]
    exact get_c_18 i h1 hlt
  · rw [show cj_0_9 = c_18 ++ c_19 from rfl, list_getElem?_append_right _ _ _ (by rw [c_18_len]; omega),
        show i - 576 - c_18.length = i - 608 by rw [c_18_len]; omega]
    exact get_c_19 i (by omega) h2
private theorem get_cj_0_10 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 704) :
    cj_0_10[i - 640]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 672
  · rw [show cj_0_10 = c_20 ++ c_21 from rfl, list_getElem?_append_left _ _ _ (by rw [c_20_len]; omega)]
    exact get_c_20 i h1 hlt
  · rw [show cj_0_10 = c_20 ++ c_21 from rfl, list_getElem?_append_right _ _ _ (by rw [c_20_len]; omega),
        show i - 640 - c_20.length = i - 672 by rw [c_20_len]; omega]
    exact get_c_21 i (by omega) h2
private theorem get_cj_0_11 (i : Nat) (h1 : 704 ≤ i) (h2 : i < 768) :
    cj_0_11[i - 704]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 736
  · rw [show cj_0_11 = c_22 ++ c_23 from rfl, list_getElem?_append_left _ _ _ (by rw [c_22_len]; omega)]
    exact get_c_22 i h1 hlt
  · rw [show cj_0_11 = c_22 ++ c_23 from rfl, list_getElem?_append_right _ _ _ (by rw [c_22_len]; omega),
        show i - 704 - c_22.length = i - 736 by rw [c_22_len]; omega]
    exact get_c_23 i (by omega) h2
private theorem get_cj_0_12 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 832) :
    cj_0_12[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 800
  · rw [show cj_0_12 = c_24 ++ c_25 from rfl, list_getElem?_append_left _ _ _ (by rw [c_24_len]; omega)]
    exact get_c_24 i h1 hlt
  · rw [show cj_0_12 = c_24 ++ c_25 from rfl, list_getElem?_append_right _ _ _ (by rw [c_24_len]; omega),
        show i - 768 - c_24.length = i - 800 by rw [c_24_len]; omega]
    exact get_c_25 i (by omega) h2
private theorem get_cj_1_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 128) :
    cj_1_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 64
  · rw [show cj_1_0 = cj_0_0 ++ cj_0_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_0_len]; omega)]
    exact get_cj_0_0 i h1 hlt
  · rw [show cj_1_0 = cj_0_0 ++ cj_0_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_0_len]; omega),
        show i - 0 - cj_0_0.length = i - 64 by rw [cj_0_0_len]; omega]
    exact get_cj_0_1 i (by omega) h2
private theorem get_cj_1_1 (i : Nat) (h1 : 128 ≤ i) (h2 : i < 256) :
    cj_1_1[i - 128]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 192
  · rw [show cj_1_1 = cj_0_2 ++ cj_0_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_2_len]; omega)]
    exact get_cj_0_2 i h1 hlt
  · rw [show cj_1_1 = cj_0_2 ++ cj_0_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_2_len]; omega),
        show i - 128 - cj_0_2.length = i - 192 by rw [cj_0_2_len]; omega]
    exact get_cj_0_3 i (by omega) h2
private theorem get_cj_1_2 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 384) :
    cj_1_2[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 320
  · rw [show cj_1_2 = cj_0_4 ++ cj_0_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_4_len]; omega)]
    exact get_cj_0_4 i h1 hlt
  · rw [show cj_1_2 = cj_0_4 ++ cj_0_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_4_len]; omega),
        show i - 256 - cj_0_4.length = i - 320 by rw [cj_0_4_len]; omega]
    exact get_cj_0_5 i (by omega) h2
private theorem get_cj_1_3 (i : Nat) (h1 : 384 ≤ i) (h2 : i < 512) :
    cj_1_3[i - 384]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 448
  · rw [show cj_1_3 = cj_0_6 ++ cj_0_7 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_6_len]; omega)]
    exact get_cj_0_6 i h1 hlt
  · rw [show cj_1_3 = cj_0_6 ++ cj_0_7 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_6_len]; omega),
        show i - 384 - cj_0_6.length = i - 448 by rw [cj_0_6_len]; omega]
    exact get_cj_0_7 i (by omega) h2
private theorem get_cj_1_4 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 640) :
    cj_1_4[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 576
  · rw [show cj_1_4 = cj_0_8 ++ cj_0_9 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_8_len]; omega)]
    exact get_cj_0_8 i h1 hlt
  · rw [show cj_1_4 = cj_0_8 ++ cj_0_9 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_8_len]; omega),
        show i - 512 - cj_0_8.length = i - 576 by rw [cj_0_8_len]; omega]
    exact get_cj_0_9 i (by omega) h2
private theorem get_cj_1_5 (i : Nat) (h1 : 640 ≤ i) (h2 : i < 768) :
    cj_1_5[i - 640]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 704
  · rw [show cj_1_5 = cj_0_10 ++ cj_0_11 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_10_len]; omega)]
    exact get_cj_0_10 i h1 hlt
  · rw [show cj_1_5 = cj_0_10 ++ cj_0_11 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_10_len]; omega),
        show i - 640 - cj_0_10.length = i - 704 by rw [cj_0_10_len]; omega]
    exact get_cj_0_11 i (by omega) h2
private theorem get_cj_1_6 (i : Nat) (h1 : 768 ≤ i) (h2 : i < 852) :
    cj_1_6[i - 768]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 832
  · rw [show cj_1_6 = cj_0_12 ++ c_26 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_0_12_len]; omega)]
    exact get_cj_0_12 i h1 hlt
  · rw [show cj_1_6 = cj_0_12 ++ c_26 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_0_12_len]; omega),
        show i - 768 - cj_0_12.length = i - 832 by rw [cj_0_12_len]; omega]
    exact get_c_26 i (by omega) h2
private theorem get_cj_2_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 256) :
    cj_2_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 128
  · rw [show cj_2_0 = cj_1_0 ++ cj_1_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_0_len]; omega)]
    exact get_cj_1_0 i h1 hlt
  · rw [show cj_2_0 = cj_1_0 ++ cj_1_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_0_len]; omega),
        show i - 0 - cj_1_0.length = i - 128 by rw [cj_1_0_len]; omega]
    exact get_cj_1_1 i (by omega) h2
private theorem get_cj_2_1 (i : Nat) (h1 : 256 ≤ i) (h2 : i < 512) :
    cj_2_1[i - 256]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 384
  · rw [show cj_2_1 = cj_1_2 ++ cj_1_3 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_2_len]; omega)]
    exact get_cj_1_2 i h1 hlt
  · rw [show cj_2_1 = cj_1_2 ++ cj_1_3 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_2_len]; omega),
        show i - 256 - cj_1_2.length = i - 384 by rw [cj_1_2_len]; omega]
    exact get_cj_1_3 i (by omega) h2
private theorem get_cj_2_2 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 768) :
    cj_2_2[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 640
  · rw [show cj_2_2 = cj_1_4 ++ cj_1_5 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_1_4_len]; omega)]
    exact get_cj_1_4 i h1 hlt
  · rw [show cj_2_2 = cj_1_4 ++ cj_1_5 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_1_4_len]; omega),
        show i - 512 - cj_1_4.length = i - 640 by rw [cj_1_4_len]; omega]
    exact get_cj_1_5 i (by omega) h2
private theorem get_cj_3_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 512) :
    cj_3_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 256
  · rw [show cj_3_0 = cj_2_0 ++ cj_2_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_0_len]; omega)]
    exact get_cj_2_0 i h1 hlt
  · rw [show cj_3_0 = cj_2_0 ++ cj_2_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_0_len]; omega),
        show i - 0 - cj_2_0.length = i - 256 by rw [cj_2_0_len]; omega]
    exact get_cj_2_1 i (by omega) h2
private theorem get_cj_3_1 (i : Nat) (h1 : 512 ≤ i) (h2 : i < 852) :
    cj_3_1[i - 512]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 768
  · rw [show cj_3_1 = cj_2_2 ++ cj_1_6 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_2_2_len]; omega)]
    exact get_cj_2_2 i h1 hlt
  · rw [show cj_3_1 = cj_2_2 ++ cj_1_6 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_2_2_len]; omega),
        show i - 512 - cj_2_2.length = i - 768 by rw [cj_2_2_len]; omega]
    exact get_cj_1_6 i (by omega) h2
private theorem get_cj_4_0 (i : Nat) (h1 : 0 ≤ i) (h2 : i < 852) :
    cj_4_0[i - 0]? = (getChunk (i / 32))[i % 32]? := by
  by_cases hlt : i < 512
  · rw [show cj_4_0 = cj_3_0 ++ cj_3_1 from rfl, list_getElem?_append_left _ _ _ (by rw [cj_3_0_len]; omega)]
    exact get_cj_3_0 i h1 hlt
  · rw [show cj_4_0 = cj_3_0 ++ cj_3_1 from rfl, list_getElem?_append_right _ _ _ (by rw [cj_3_0_len]; omega),
        show i - 0 - cj_3_0.length = i - 512 by rw [cj_3_0_len]; omega]
    exact get_cj_3_1 i (by omega) h2

theorem root_getElem?_eq (i : Nat) (hi : i < codeLen) :
    (image.code[i]?).bind decodeInstruction = ((getChunk (i / 32))[i % 32]?).bind (fun w => decodeInstruction (BitVec.ofNat 32 w)) := by
  rw [image_code_eq, List.getElem?_map, show i = i - 0 from rfl, get_cj_4_0 i (Nat.zero_le _) hi]
  cases (getChunk (i / 32))[i % 32]? <;> rfl

end HermiteSVP.Dim4
