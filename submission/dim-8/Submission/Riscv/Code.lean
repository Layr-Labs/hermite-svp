import RiscvArtifact

set_option maxRecDepth 2000

namespace HermiteSVP.LLL.Code

open Riscv RiscvZkvm.Rv64

abbrev image : Image := RiscvArtifact.image
def LIMBS : Nat := 9
def SLOT : Nat := 72
def M_BASE_OFF : Nat := 504
def SCRATCH_BYTES : Nat := 3096
def DELTA_NUM : Nat := 5
def DELTA_DEN : Nat := 6
def GAMMA_NUM : Nat := 28289
def GAMMA_DEN : Nat := 20000
def CODE_LEN : Nat := 768

/-! ## Named label PC indices -/
def PC_entry : Nat := 0
def PC_lll_outer : Nat := 11
def PC_sr_loop : Nat := 13
def PC_sr_b_loop : Nat := 26
def PC_sr_b_done : Nat := 41
def PC_sr_l_loop : Nat := 42
def PC_sr_l_done : Nat := 60
def PC_lovasz_check : Nat := 62
def PC_lov_dprev_one : Nat := 70
def PC_lov_dprev_ready : Nat := 71
def PC_swap_loop : Nat := 115
def PC_swap_b_done : Nat := 129
def PC_swap_mj_loop : Nat := 130
def PC_swap_mj_done : Nat := 154
def PC_swap_mi_loop : Nat := 168
def PC_sw_dprev_one : Nat := 177
def PC_sw_dprev_ready : Nat := 178
def PC_swap_mi_done : Nat := 239
def PC_lovasz_ok : Nat := 243
def PC_output_col0 : Nat := 245
def PC_out_loop : Nat := 246
def PC_out_done : Nat := 256
def PC_compute_bareiss : Nat := 257
def PC_cb_gi_loop : Nat := 258
def PC_cb_gj_loop : Nat := 260
def PC_cb_gr_loop : Nat := 263
def PC_cb_gr_done : Nat := 277
def PC_cb_gj_done : Nat := 284
def PC_cb_gram_done : Nat := 286
def PC_cb_p_loop : Nat := 287
def PC_cb_i_loop : Nat := 290
def PC_cb_j_loop : Nat := 292
def PC_cb_dprev_one : Nat := 325
def PC_cb_dprev_ready : Nat := 326
def PC_cb_j_done : Nat := 334
def PC_cb_i_done : Nat := 336
def PC_cb_done : Nat := 338
def PC_bi_sdiv_exact : Nat := 339
def PC_sdiv_neg : Nat := 350
def PC_bi_round_div : Nat := 362
def PC_rdiv_neg : Nat := 385
def PC_bi_udiv : Nat := 405
def PC_udiv_bl_loop : Nat := 416
def PC_udiv_bl_done : Nat := 423
def PC_udiv_al_loop : Nat := 426
def PC_udiv_limb_loop : Nat := 433
def PC_udiv_bit_loop : Nat := 438
def PC_udiv_do_sub : Nat := 450
def PC_udiv_skip_sub : Nat := 456
def PC_udiv_bit_done : Nat := 458
def PC_udiv_done : Nat := 463
def PC_m_addr : Nat := 464
def PC_bi_copy : Nat := 473
def PC_bcp_loop : Nat := 474
def PC_bi_from_s64 : Nat := 480
def PC_bf64_loop : Nat := 484
def PC_bi_add : Nat := 488
def PC_badd_loop : Nat := 490
def PC_bi_sub_n : Nat := 503
def PC_bsub_loop : Nat := 505
def PC_bi_neg : Nat := 518
def PC_bneg_loop : Nat := 520
def PC_bi_shl1_n : Nat := 531
def PC_bshl_loop : Nat := 532
def PC_bi_ult_n : Nat := 541
def PC_bult_loop : Nat := 542
def PC_bult_false : Nat := 550
def PC_bult_true : Nat := 552
def PC_bi_slt : Nat := 554
def PC_bi_mul : Nat := 560
def PC_bmul_zloop : Nat := 562
def PC_bmul_iloop : Nat := 567
def PC_bmul_jloop : Nat := 573
def PC_bmul_jdone : Nat := 590
def PC_bmul_done : Nat := 592
def PC_exact_svp : Nat := 593
def PC_mu_i_loop : Nat := 596
def PC_mu_j_loop : Nat := 598
def PC_mu_sh_loop : Nat := 606
def PC_mu_sh_done : Nat := 614
def PC_mu_j_done : Nat := 629
def PC_mu_done : Nat := 631
def PC_init_ns_loop : Nat := 633
def PC_init_ns_done : Nat := 641
def PC_top_loop : Nat := 664
def PC_svp_halt : Nat := 678
def PC_svp_dfs : Nat := 681
def PC_dfs_s_loop : Nat := 683
def PC_dfs_s_done : Nat := 696
def PC_dfs_leaf_loop : Nat := 705
def PC_dfs_rec_loop : Nat := 710
def PC_dfs_ret : Nat := 731
def PC_eval_leaf : Nat := 732
def PC_leaf_r_loop : Nat := 735
def PC_leaf_j_loop : Nat := 739
def PC_leaf_j_done : Nat := 748
def PC_leaf_r_done : Nat := 755
def PC_leaf_cp_loop : Nat := 759
def PC_leaf_ret : Nat := 767

/-! ## Decoded instruction table -/
theorem decode_0 : (image.code[0]?).bind decodeInstruction = some (.base (.ADDI .x8 .x15 (0))) := rfl
theorem decode_1 : (image.code[1]?).bind decodeInstruction = some (.base (.ADDI .x9 .x12 (0))) := rfl
theorem decode_2 : (image.code[2]?).bind decodeInstruction = some (.base (.ADDI .x18 .x10 (8))) := rfl
theorem decode_3 : (image.code[3]?).bind decodeInstruction = some (.base (.ADDI .x19 .x11 (0))) := rfl
theorem decode_4 : (image.code[4]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1))) := rfl
theorem decode_5 : (image.code[5]?).bind decodeInstruction = some (.base (.BEQ .x9 .x5 (960))) := rfl
theorem decode_6 : (image.code[6]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (288))) := rfl
theorem decode_7 : (image.code[7]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (1))) := rfl
theorem decode_8 : (image.code[8]?).bind decodeInstruction = some (.base (.JAL .x1 (1888))) := rfl
theorem decode_9 : (image.code[9]?).bind decodeInstruction = some (.base (.JAL .x27 (992))) := rfl
theorem decode_10 : (image.code[10]?).bind decodeInstruction = some (.base (.ADDI .x20 .x0 (1))) := rfl
theorem decode_11 : (image.code[11]?).bind decodeInstruction = some (.base (.BGE .x20 .x9 (936))) := rfl
theorem decode_12 : (image.code[12]?).bind decodeInstruction = some (.base (.ADDI .x21 .x20 (-1))) := rfl
theorem decode_13 : (image.code[13]?).bind decodeInstruction = some (.base (.BLT .x21 .x0 (196))) := rfl
theorem decode_14 : (image.code[14]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (0))) := rfl
theorem decode_15 : (image.code[15]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_16 : (image.code[16]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_17 : (image.code[17]?).bind decodeInstruction = some (.base (.JAL .x7 (1788))) := rfl
theorem decode_18 : (image.code[18]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_19 : (image.code[19]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (0))) := rfl
theorem decode_20 : (image.code[20]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_21 : (image.code[21]?).bind decodeInstruction = some (.base (.JAL .x7 (1772))) := rfl
theorem decode_22 : (image.code[22]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_23 : (image.code[23]?).bind decodeInstruction = some (.base (.JAL .x4 (1356))) := rfl
theorem decode_24 : (image.code[24]?).bind decodeInstruction = some (.base (.LD .x24 .x8 (0))) := rfl
theorem decode_25 : (image.code[25]?).bind decodeInstruction = some (.base (.ADDI .x22 .x0 (0))) := rfl
theorem decode_26 : (image.code[26]?).bind decodeInstruction = some (.base (.BGE .x22 .x9 (60))) := rfl
theorem decode_27 : (image.code[27]?).bind decodeInstruction = some (.base (.MUL .x5 .x22 .x9)) := rfl
theorem decode_28 : (image.code[28]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 3)) := rfl
theorem decode_29 : (image.code[29]?).bind decodeInstruction = some (.base (.ADD .x5 .x18 .x5)) := rfl
theorem decode_30 : (image.code[30]?).bind decodeInstruction = some (.base (.SLLI .x6 .x21 3)) := rfl
theorem decode_31 : (image.code[31]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)) := rfl
theorem decode_32 : (image.code[32]?).bind decodeInstruction = some (.base (.SLLI .x7 .x20 3)) := rfl
theorem decode_33 : (image.code[33]?).bind decodeInstruction = some (.base (.ADD .x7 .x5 .x7)) := rfl
theorem decode_34 : (image.code[34]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (0))) := rfl
theorem decode_35 : (image.code[35]?).bind decodeInstruction = some (.base (.LD .x10 .x7 (0))) := rfl
theorem decode_36 : (image.code[36]?).bind decodeInstruction = some (.base (.MUL .x28 .x24 .x28)) := rfl
theorem decode_37 : (image.code[37]?).bind decodeInstruction = some (.base (.SUB .x10 .x10 .x28)) := rfl
theorem decode_38 : (image.code[38]?).bind decodeInstruction = some (.base (.SD .x7 .x10 (0))) := rfl
theorem decode_39 : (image.code[39]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (1))) := rfl
theorem decode_40 : (image.code[40]?).bind decodeInstruction = some (.base (.JAL .x0 (-56))) := rfl
theorem decode_41 : (image.code[41]?).bind decodeInstruction = some (.base (.ADDI .x22 .x0 (0))) := rfl
theorem decode_42 : (image.code[42]?).bind decodeInstruction = some (.base (.BLT .x21 .x22 (72))) := rfl
theorem decode_43 : (image.code[43]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (72))) := rfl
theorem decode_44 : (image.code[44]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (0))) := rfl
theorem decode_45 : (image.code[45]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (0))) := rfl
theorem decode_46 : (image.code[46]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0))) := rfl
theorem decode_47 : (image.code[47]?).bind decodeInstruction = some (.base (.JAL .x7 (1668))) := rfl
theorem decode_48 : (image.code[48]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_49 : (image.code[49]?).bind decodeInstruction = some (.base (.JAL .x1 (2044))) := rfl
theorem decode_50 : (image.code[50]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_51 : (image.code[51]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0))) := rfl
theorem decode_52 : (image.code[52]?).bind decodeInstruction = some (.base (.JAL .x7 (1648))) := rfl
theorem decode_53 : (image.code[53]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0))) := rfl
theorem decode_54 : (image.code[54]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0))) := rfl
theorem decode_55 : (image.code[55]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (72))) := rfl
theorem decode_56 : (image.code[56]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (72))) := rfl
theorem decode_57 : (image.code[57]?).bind decodeInstruction = some (.base (.JAL .x1 (1784))) := rfl
theorem decode_58 : (image.code[58]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (1))) := rfl
theorem decode_59 : (image.code[59]?).bind decodeInstruction = some (.base (.JAL .x0 (-68))) := rfl
theorem decode_60 : (image.code[60]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (-1))) := rfl
theorem decode_61 : (image.code[61]?).bind decodeInstruction = some (.base (.JAL .x0 (-192))) := rfl
theorem decode_62 : (image.code[62]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1))) := rfl
theorem decode_63 : (image.code[63]?).bind decodeInstruction = some (.base (.BEQ .x20 .x5 (28))) := rfl
theorem decode_64 : (image.code[64]?).bind decodeInstruction = some (.base (.ADDI .x22 .x20 (-2))) := rfl
theorem decode_65 : (image.code[65]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0))) := rfl
theorem decode_66 : (image.code[66]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0))) := rfl
theorem decode_67 : (image.code[67]?).bind decodeInstruction = some (.base (.JAL .x7 (1588))) := rfl
theorem decode_68 : (image.code[68]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_69 : (image.code[69]?).bind decodeInstruction = some (.base (.JAL .x0 (8))) := rfl
theorem decode_70 : (image.code[70]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (288))) := rfl
theorem decode_71 : (image.code[71]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (0))) := rfl
theorem decode_72 : (image.code[72]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_73 : (image.code[73]?).bind decodeInstruction = some (.base (.ADDI .x6 .x20 (0))) := rfl
theorem decode_74 : (image.code[74]?).bind decodeInstruction = some (.base (.JAL .x7 (1560))) := rfl
theorem decode_75 : (image.code[75]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_76 : (image.code[76]?).bind decodeInstruction = some (.base (.JAL .x1 (1936))) := rfl
theorem decode_77 : (image.code[77]?).bind decodeInstruction = some (.base (.ADDI .x21 .x20 (-1))) := rfl
theorem decode_78 : (image.code[78]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (72))) := rfl
theorem decode_79 : (image.code[79]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_80 : (image.code[80]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_81 : (image.code[81]?).bind decodeInstruction = some (.base (.JAL .x7 (1532))) := rfl
theorem decode_82 : (image.code[82]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_83 : (image.code[83]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0))) := rfl
theorem decode_84 : (image.code[84]?).bind decodeInstruction = some (.base (.JAL .x1 (1904))) := rfl
theorem decode_85 : (image.code[85]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (0))) := rfl
theorem decode_86 : (image.code[86]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0))) := rfl
theorem decode_87 : (image.code[87]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (72))) := rfl
theorem decode_88 : (image.code[88]?).bind decodeInstruction = some (.base (.JAL .x1 (1600))) := rfl
theorem decode_89 : (image.code[89]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (72))) := rfl
theorem decode_90 : (image.code[90]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (6))) := rfl
theorem decode_91 : (image.code[91]?).bind decodeInstruction = some (.base (.JAL .x1 (1556))) := rfl
theorem decode_92 : (image.code[92]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (144))) := rfl
theorem decode_93 : (image.code[93]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (0))) := rfl
theorem decode_94 : (image.code[94]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (72))) := rfl
theorem decode_95 : (image.code[95]?).bind decodeInstruction = some (.base (.JAL .x1 (1860))) := rfl
theorem decode_96 : (image.code[96]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (72))) := rfl
theorem decode_97 : (image.code[97]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (0))) := rfl
theorem decode_98 : (image.code[98]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_99 : (image.code[99]?).bind decodeInstruction = some (.base (.JAL .x7 (1460))) := rfl
theorem decode_100 : (image.code[100]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_101 : (image.code[101]?).bind decodeInstruction = some (.base (.ADDI .x12 .x11 (0))) := rfl
theorem decode_102 : (image.code[102]?).bind decodeInstruction = some (.base (.JAL .x1 (1832))) := rfl
theorem decode_103 : (image.code[103]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (216))) := rfl
theorem decode_104 : (image.code[104]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (5))) := rfl
theorem decode_105 : (image.code[105]?).bind decodeInstruction = some (.base (.JAL .x1 (1500))) := rfl
theorem decode_106 : (image.code[106]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (360))) := rfl
theorem decode_107 : (image.code[107]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (72))) := rfl
theorem decode_108 : (image.code[108]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (216))) := rfl
theorem decode_109 : (image.code[109]?).bind decodeInstruction = some (.base (.JAL .x1 (1804))) := rfl
theorem decode_110 : (image.code[110]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (144))) := rfl
theorem decode_111 : (image.code[111]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (360))) := rfl
theorem decode_112 : (image.code[112]?).bind decodeInstruction = some (.base (.JAL .x1 (1768))) := rfl
theorem decode_113 : (image.code[113]?).bind decodeInstruction = some (.base (.BEQ .x10 .x0 (520))) := rfl
theorem decode_114 : (image.code[114]?).bind decodeInstruction = some (.base (.ADDI .x22 .x0 (0))) := rfl
theorem decode_115 : (image.code[115]?).bind decodeInstruction = some (.base (.BGE .x22 .x9 (56))) := rfl
theorem decode_116 : (image.code[116]?).bind decodeInstruction = some (.base (.MUL .x5 .x22 .x9)) := rfl
theorem decode_117 : (image.code[117]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 3)) := rfl
theorem decode_118 : (image.code[118]?).bind decodeInstruction = some (.base (.ADD .x5 .x18 .x5)) := rfl
theorem decode_119 : (image.code[119]?).bind decodeInstruction = some (.base (.SLLI .x6 .x21 3)) := rfl
theorem decode_120 : (image.code[120]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)) := rfl
theorem decode_121 : (image.code[121]?).bind decodeInstruction = some (.base (.SLLI .x7 .x20 3)) := rfl
theorem decode_122 : (image.code[122]?).bind decodeInstruction = some (.base (.ADD .x7 .x5 .x7)) := rfl
theorem decode_123 : (image.code[123]?).bind decodeInstruction = some (.base (.LD .x28 .x6 (0))) := rfl
theorem decode_124 : (image.code[124]?).bind decodeInstruction = some (.base (.LD .x10 .x7 (0))) := rfl
theorem decode_125 : (image.code[125]?).bind decodeInstruction = some (.base (.SD .x6 .x10 (0))) := rfl
theorem decode_126 : (image.code[126]?).bind decodeInstruction = some (.base (.SD .x7 .x28 (0))) := rfl
theorem decode_127 : (image.code[127]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (1))) := rfl
theorem decode_128 : (image.code[128]?).bind decodeInstruction = some (.base (.JAL .x0 (-52))) := rfl
theorem decode_129 : (image.code[129]?).bind decodeInstruction = some (.base (.ADDI .x22 .x0 (0))) := rfl
theorem decode_130 : (image.code[130]?).bind decodeInstruction = some (.base (.BGE .x22 .x21 (96))) := rfl
theorem decode_131 : (image.code[131]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (72))) := rfl
theorem decode_132 : (image.code[132]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (0))) := rfl
theorem decode_133 : (image.code[133]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0))) := rfl
theorem decode_134 : (image.code[134]?).bind decodeInstruction = some (.base (.JAL .x7 (1320))) := rfl
theorem decode_135 : (image.code[135]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_136 : (image.code[136]?).bind decodeInstruction = some (.base (.JAL .x1 (1348))) := rfl
theorem decode_137 : (image.code[137]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (0))) := rfl
theorem decode_138 : (image.code[138]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0))) := rfl
theorem decode_139 : (image.code[139]?).bind decodeInstruction = some (.base (.JAL .x7 (1300))) := rfl
theorem decode_140 : (image.code[140]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0))) := rfl
theorem decode_141 : (image.code[141]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_142 : (image.code[142]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0))) := rfl
theorem decode_143 : (image.code[143]?).bind decodeInstruction = some (.base (.JAL .x7 (1284))) := rfl
theorem decode_144 : (image.code[144]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_145 : (image.code[145]?).bind decodeInstruction = some (.base (.JAL .x1 (1312))) := rfl
theorem decode_146 : (image.code[146]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_147 : (image.code[147]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0))) := rfl
theorem decode_148 : (image.code[148]?).bind decodeInstruction = some (.base (.JAL .x7 (1264))) := rfl
theorem decode_149 : (image.code[149]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0))) := rfl
theorem decode_150 : (image.code[150]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (72))) := rfl
theorem decode_151 : (image.code[151]?).bind decodeInstruction = some (.base (.JAL .x1 (1288))) := rfl
theorem decode_152 : (image.code[152]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (1))) := rfl
theorem decode_153 : (image.code[153]?).bind decodeInstruction = some (.base (.JAL .x0 (-92))) := rfl
theorem decode_154 : (image.code[154]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (144))) := rfl
theorem decode_155 : (image.code[155]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (0))) := rfl
theorem decode_156 : (image.code[156]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_157 : (image.code[157]?).bind decodeInstruction = some (.base (.JAL .x7 (1228))) := rfl
theorem decode_158 : (image.code[158]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_159 : (image.code[159]?).bind decodeInstruction = some (.base (.JAL .x1 (1256))) := rfl
theorem decode_160 : (image.code[160]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (0))) := rfl
theorem decode_161 : (image.code[161]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_162 : (image.code[162]?).bind decodeInstruction = some (.base (.JAL .x7 (1208))) := rfl
theorem decode_163 : (image.code[163]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0))) := rfl
theorem decode_164 : (image.code[164]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (0))) := rfl
theorem decode_165 : (image.code[165]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (144))) := rfl
theorem decode_166 : (image.code[166]?).bind decodeInstruction = some (.base (.JAL .x4 (692))) := rfl
theorem decode_167 : (image.code[167]?).bind decodeInstruction = some (.base (.ADDI .x22 .x20 (1))) := rfl
theorem decode_168 : (image.code[168]?).bind decodeInstruction = some (.base (.BGE .x22 .x9 (284))) := rfl
theorem decode_169 : (image.code[169]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1))) := rfl
theorem decode_170 : (image.code[170]?).bind decodeInstruction = some (.base (.BEQ .x20 .x5 (28))) := rfl
theorem decode_171 : (image.code[171]?).bind decodeInstruction = some (.base (.ADDI .x23 .x20 (-2))) := rfl
theorem decode_172 : (image.code[172]?).bind decodeInstruction = some (.base (.ADDI .x5 .x23 (0))) := rfl
theorem decode_173 : (image.code[173]?).bind decodeInstruction = some (.base (.ADDI .x6 .x23 (0))) := rfl
theorem decode_174 : (image.code[174]?).bind decodeInstruction = some (.base (.JAL .x7 (1160))) := rfl
theorem decode_175 : (image.code[175]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_176 : (image.code[176]?).bind decodeInstruction = some (.base (.JAL .x0 (8))) := rfl
theorem decode_177 : (image.code[177]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (288))) := rfl
theorem decode_178 : (image.code[178]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (0))) := rfl
theorem decode_179 : (image.code[179]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0))) := rfl
theorem decode_180 : (image.code[180]?).bind decodeInstruction = some (.base (.ADDI .x6 .x20 (0))) := rfl
theorem decode_181 : (image.code[181]?).bind decodeInstruction = some (.base (.JAL .x7 (1132))) := rfl
theorem decode_182 : (image.code[182]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_183 : (image.code[183]?).bind decodeInstruction = some (.base (.JAL .x1 (1508))) := rfl
theorem decode_184 : (image.code[184]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (72))) := rfl
theorem decode_185 : (image.code[185]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_186 : (image.code[186]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_187 : (image.code[187]?).bind decodeInstruction = some (.base (.JAL .x7 (1108))) := rfl
theorem decode_188 : (image.code[188]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_189 : (image.code[189]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0))) := rfl
theorem decode_190 : (image.code[190]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_191 : (image.code[191]?).bind decodeInstruction = some (.base (.JAL .x7 (1092))) := rfl
theorem decode_192 : (image.code[192]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_193 : (image.code[193]?).bind decodeInstruction = some (.base (.JAL .x1 (1468))) := rfl
theorem decode_194 : (image.code[194]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (0))) := rfl
theorem decode_195 : (image.code[195]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0))) := rfl
theorem decode_196 : (image.code[196]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (72))) := rfl
theorem decode_197 : (image.code[197]?).bind decodeInstruction = some (.base (.JAL .x1 (1164))) := rfl
theorem decode_198 : (image.code[198]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (216))) := rfl
theorem decode_199 : (image.code[199]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_200 : (image.code[200]?).bind decodeInstruction = some (.base (.ADDI .x6 .x20 (0))) := rfl
theorem decode_201 : (image.code[201]?).bind decodeInstruction = some (.base (.JAL .x7 (1052))) := rfl
theorem decode_202 : (image.code[202]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_203 : (image.code[203]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0))) := rfl
theorem decode_204 : (image.code[204]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_205 : (image.code[205]?).bind decodeInstruction = some (.base (.JAL .x7 (1036))) := rfl
theorem decode_206 : (image.code[206]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_207 : (image.code[207]?).bind decodeInstruction = some (.base (.JAL .x1 (1412))) := rfl
theorem decode_208 : (image.code[208]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (72))) := rfl
theorem decode_209 : (image.code[209]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_210 : (image.code[210]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_211 : (image.code[211]?).bind decodeInstruction = some (.base (.JAL .x7 (1012))) := rfl
theorem decode_212 : (image.code[212]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_213 : (image.code[213]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0))) := rfl
theorem decode_214 : (image.code[214]?).bind decodeInstruction = some (.base (.ADDI .x6 .x20 (0))) := rfl
theorem decode_215 : (image.code[215]?).bind decodeInstruction = some (.base (.JAL .x7 (996))) := rfl
theorem decode_216 : (image.code[216]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_217 : (image.code[217]?).bind decodeInstruction = some (.base (.JAL .x1 (1372))) := rfl
theorem decode_218 : (image.code[218]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (216))) := rfl
theorem decode_219 : (image.code[219]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0))) := rfl
theorem decode_220 : (image.code[220]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (72))) := rfl
theorem decode_221 : (image.code[221]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (72))) := rfl
theorem decode_222 : (image.code[222]?).bind decodeInstruction = some (.base (.JAL .x1 (1124))) := rfl
theorem decode_223 : (image.code[223]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0))) := rfl
theorem decode_224 : (image.code[224]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_225 : (image.code[225]?).bind decodeInstruction = some (.base (.JAL .x7 (956))) := rfl
theorem decode_226 : (image.code[226]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0))) := rfl
theorem decode_227 : (image.code[227]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (0))) := rfl
theorem decode_228 : (image.code[228]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (144))) := rfl
theorem decode_229 : (image.code[229]?).bind decodeInstruction = some (.base (.JAL .x4 (440))) := rfl
theorem decode_230 : (image.code[230]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0))) := rfl
theorem decode_231 : (image.code[231]?).bind decodeInstruction = some (.base (.ADDI .x6 .x20 (0))) := rfl
theorem decode_232 : (image.code[232]?).bind decodeInstruction = some (.base (.JAL .x7 (928))) := rfl
theorem decode_233 : (image.code[233]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0))) := rfl
theorem decode_234 : (image.code[234]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (216))) := rfl
theorem decode_235 : (image.code[235]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (144))) := rfl
theorem decode_236 : (image.code[236]?).bind decodeInstruction = some (.base (.JAL .x4 (412))) := rfl
theorem decode_237 : (image.code[237]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (1))) := rfl
theorem decode_238 : (image.code[238]?).bind decodeInstruction = some (.base (.JAL .x0 (-280))) := rfl
theorem decode_239 : (image.code[239]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1))) := rfl
theorem decode_240 : (image.code[240]?).bind decodeInstruction = some (.base (.BEQ .x20 .x5 (-916))) := rfl
theorem decode_241 : (image.code[241]?).bind decodeInstruction = some (.base (.ADDI .x20 .x20 (-1))) := rfl
theorem decode_242 : (image.code[242]?).bind decodeInstruction = some (.base (.JAL .x0 (-924))) := rfl
theorem decode_243 : (image.code[243]?).bind decodeInstruction = some (.base (.ADDI .x20 .x20 (1))) := rfl
theorem decode_244 : (image.code[244]?).bind decodeInstruction = some (.base (.JAL .x0 (-932))) := rfl
theorem decode_245 : (image.code[245]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0))) := rfl
theorem decode_246 : (image.code[246]?).bind decodeInstruction = some (.base (.BGE .x21 .x9 (40))) := rfl
theorem decode_247 : (image.code[247]?).bind decodeInstruction = some (.base (.MUL .x5 .x21 .x9)) := rfl
theorem decode_248 : (image.code[248]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 3)) := rfl
theorem decode_249 : (image.code[249]?).bind decodeInstruction = some (.base (.ADD .x5 .x18 .x5)) := rfl
theorem decode_250 : (image.code[250]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (0))) := rfl
theorem decode_251 : (image.code[251]?).bind decodeInstruction = some (.base (.SLLI .x7 .x21 3)) := rfl
theorem decode_252 : (image.code[252]?).bind decodeInstruction = some (.base (.ADD .x7 .x19 .x7)) := rfl
theorem decode_253 : (image.code[253]?).bind decodeInstruction = some (.base (.SD .x7 .x6 (0))) := rfl
theorem decode_254 : (image.code[254]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1))) := rfl
theorem decode_255 : (image.code[255]?).bind decodeInstruction = some (.base (.JAL .x0 (-36))) := rfl
theorem decode_256 : (image.code[256]?).bind decodeInstruction = some (.base (.JAL .x0 (1348))) := rfl
theorem decode_257 : (image.code[257]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0))) := rfl
theorem decode_258 : (image.code[258]?).bind decodeInstruction = some (.base (.BGE .x21 .x9 (112))) := rfl
theorem decode_259 : (image.code[259]?).bind decodeInstruction = some (.base (.ADDI .x22 .x0 (0))) := rfl
theorem decode_260 : (image.code[260]?).bind decodeInstruction = some (.base (.BLT .x21 .x22 (96))) := rfl
theorem decode_261 : (image.code[261]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0))) := rfl
theorem decode_262 : (image.code[262]?).bind decodeInstruction = some (.base (.ADDI .x23 .x0 (0))) := rfl
theorem decode_263 : (image.code[263]?).bind decodeInstruction = some (.base (.BGE .x23 .x9 (56))) := rfl
theorem decode_264 : (image.code[264]?).bind decodeInstruction = some (.base (.MUL .x5 .x23 .x9)) := rfl
theorem decode_265 : (image.code[265]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 3)) := rfl
theorem decode_266 : (image.code[266]?).bind decodeInstruction = some (.base (.ADD .x5 .x18 .x5)) := rfl
theorem decode_267 : (image.code[267]?).bind decodeInstruction = some (.base (.SLLI .x6 .x21 3)) := rfl
theorem decode_268 : (image.code[268]?).bind decodeInstruction = some (.base (.ADD .x6 .x5 .x6)) := rfl
theorem decode_269 : (image.code[269]?).bind decodeInstruction = some (.base (.SLLI .x7 .x22 3)) := rfl
theorem decode_270 : (image.code[270]?).bind decodeInstruction = some (.base (.ADD .x7 .x5 .x7)) := rfl
theorem decode_271 : (image.code[271]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0))) := rfl
theorem decode_272 : (image.code[272]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0))) := rfl
theorem decode_273 : (image.code[273]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x7)) := rfl
theorem decode_274 : (image.code[274]?).bind decodeInstruction = some (.base (.ADD .x11 .x11 .x6)) := rfl
theorem decode_275 : (image.code[275]?).bind decodeInstruction = some (.base (.ADDI .x23 .x23 (1))) := rfl
theorem decode_276 : (image.code[276]?).bind decodeInstruction = some (.base (.JAL .x0 (-52))) := rfl
theorem decode_277 : (image.code[277]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (0))) := rfl
theorem decode_278 : (image.code[278]?).bind decodeInstruction = some (.base (.ADDI .x6 .x22 (0))) := rfl
theorem decode_279 : (image.code[279]?).bind decodeInstruction = some (.base (.JAL .x7 (740))) := rfl
theorem decode_280 : (image.code[280]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0))) := rfl
theorem decode_281 : (image.code[281]?).bind decodeInstruction = some (.base (.JAL .x1 (796))) := rfl
theorem decode_282 : (image.code[282]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (1))) := rfl
theorem decode_283 : (image.code[283]?).bind decodeInstruction = some (.base (.JAL .x0 (-92))) := rfl
theorem decode_284 : (image.code[284]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1))) := rfl
theorem decode_285 : (image.code[285]?).bind decodeInstruction = some (.base (.JAL .x0 (-108))) := rfl
theorem decode_286 : (image.code[286]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0))) := rfl
theorem decode_287 : (image.code[287]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (1))) := rfl
theorem decode_288 : (image.code[288]?).bind decodeInstruction = some (.base (.BGE .x5 .x9 (200))) := rfl
theorem decode_289 : (image.code[289]?).bind decodeInstruction = some (.base (.ADDI .x22 .x21 (1))) := rfl
theorem decode_290 : (image.code[290]?).bind decodeInstruction = some (.base (.BGE .x22 .x9 (184))) := rfl
theorem decode_291 : (image.code[291]?).bind decodeInstruction = some (.base (.ADDI .x23 .x21 (1))) := rfl
theorem decode_292 : (image.code[292]?).bind decodeInstruction = some (.base (.BLT .x22 .x23 (168))) := rfl
theorem decode_293 : (image.code[293]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (0))) := rfl
theorem decode_294 : (image.code[294]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (0))) := rfl
theorem decode_295 : (image.code[295]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_296 : (image.code[296]?).bind decodeInstruction = some (.base (.JAL .x7 (672))) := rfl
theorem decode_297 : (image.code[297]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_298 : (image.code[298]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0))) := rfl
theorem decode_299 : (image.code[299]?).bind decodeInstruction = some (.base (.ADDI .x6 .x23 (0))) := rfl
theorem decode_300 : (image.code[300]?).bind decodeInstruction = some (.base (.JAL .x7 (656))) := rfl
theorem decode_301 : (image.code[301]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_302 : (image.code[302]?).bind decodeInstruction = some (.base (.JAL .x1 (1032))) := rfl
theorem decode_303 : (image.code[303]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (72))) := rfl
theorem decode_304 : (image.code[304]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0))) := rfl
theorem decode_305 : (image.code[305]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_306 : (image.code[306]?).bind decodeInstruction = some (.base (.JAL .x7 (632))) := rfl
theorem decode_307 : (image.code[307]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_308 : (image.code[308]?).bind decodeInstruction = some (.base (.ADDI .x5 .x23 (0))) := rfl
theorem decode_309 : (image.code[309]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_310 : (image.code[310]?).bind decodeInstruction = some (.base (.JAL .x7 (616))) := rfl
theorem decode_311 : (image.code[311]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_312 : (image.code[312]?).bind decodeInstruction = some (.base (.JAL .x1 (992))) := rfl
theorem decode_313 : (image.code[313]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (0))) := rfl
theorem decode_314 : (image.code[314]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0))) := rfl
theorem decode_315 : (image.code[315]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (72))) := rfl
theorem decode_316 : (image.code[316]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (72))) := rfl
theorem decode_317 : (image.code[317]?).bind decodeInstruction = some (.base (.JAL .x1 (744))) := rfl
theorem decode_318 : (image.code[318]?).bind decodeInstruction = some (.base (.BEQ .x21 .x0 (28))) := rfl
theorem decode_319 : (image.code[319]?).bind decodeInstruction = some (.base (.ADDI .x24 .x21 (-1))) := rfl
theorem decode_320 : (image.code[320]?).bind decodeInstruction = some (.base (.ADDI .x5 .x24 (0))) := rfl
theorem decode_321 : (image.code[321]?).bind decodeInstruction = some (.base (.ADDI .x6 .x24 (0))) := rfl
theorem decode_322 : (image.code[322]?).bind decodeInstruction = some (.base (.JAL .x7 (568))) := rfl
theorem decode_323 : (image.code[323]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_324 : (image.code[324]?).bind decodeInstruction = some (.base (.JAL .x0 (8))) := rfl
theorem decode_325 : (image.code[325]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (288))) := rfl
theorem decode_326 : (image.code[326]?).bind decodeInstruction = some (.base (.ADDI .x5 .x22 (0))) := rfl
theorem decode_327 : (image.code[327]?).bind decodeInstruction = some (.base (.ADDI .x6 .x23 (0))) := rfl
theorem decode_328 : (image.code[328]?).bind decodeInstruction = some (.base (.JAL .x7 (544))) := rfl
theorem decode_329 : (image.code[329]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0))) := rfl
theorem decode_330 : (image.code[330]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (0))) := rfl
theorem decode_331 : (image.code[331]?).bind decodeInstruction = some (.base (.JAL .x4 (32))) := rfl
theorem decode_332 : (image.code[332]?).bind decodeInstruction = some (.base (.ADDI .x23 .x23 (1))) := rfl
theorem decode_333 : (image.code[333]?).bind decodeInstruction = some (.base (.JAL .x0 (-164))) := rfl
theorem decode_334 : (image.code[334]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (1))) := rfl
theorem decode_335 : (image.code[335]?).bind decodeInstruction = some (.base (.JAL .x0 (-180))) := rfl
theorem decode_336 : (image.code[336]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1))) := rfl
theorem decode_337 : (image.code[337]?).bind decodeInstruction = some (.base (.JAL .x0 (-200))) := rfl
theorem decode_338 : (image.code[338]?).bind decodeInstruction = some (.base (.JALR .x0 .x27 (0))) := rfl
theorem decode_339 : (image.code[339]?).bind decodeInstruction = some (.base (.ADDI .x24 .x10 (0))) := rfl
theorem decode_340 : (image.code[340]?).bind decodeInstruction = some (.base (.ADDI .x25 .x11 (0))) := rfl
theorem decode_341 : (image.code[341]?).bind decodeInstruction = some (.base (.ADDI .x26 .x12 (0))) := rfl
theorem decode_342 : (image.code[342]?).bind decodeInstruction = some (.base (.LD .x5 .x25 (64))) := rfl
theorem decode_343 : (image.code[343]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (28))) := rfl
theorem decode_344 : (image.code[344]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0))) := rfl
theorem decode_345 : (image.code[345]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (432))) := rfl
theorem decode_346 : (image.code[346]?).bind decodeInstruction = some (.base (.ADDI .x12 .x25 (0))) := rfl
theorem decode_347 : (image.code[347]?).bind decodeInstruction = some (.base (.ADDI .x13 .x26 (0))) := rfl
theorem decode_348 : (image.code[348]?).bind decodeInstruction = some (.base (.JAL .x3 (228))) := rfl
theorem decode_349 : (image.code[349]?).bind decodeInstruction = some (.base (.JALR .x0 .x4 (0))) := rfl
theorem decode_350 : (image.code[350]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (360))) := rfl
theorem decode_351 : (image.code[351]?).bind decodeInstruction = some (.base (.ADDI .x11 .x25 (0))) := rfl
theorem decode_352 : (image.code[352]?).bind decodeInstruction = some (.base (.JAL .x1 (664))) := rfl
theorem decode_353 : (image.code[353]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0))) := rfl
theorem decode_354 : (image.code[354]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (432))) := rfl
theorem decode_355 : (image.code[355]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (360))) := rfl
theorem decode_356 : (image.code[356]?).bind decodeInstruction = some (.base (.ADDI .x13 .x26 (0))) := rfl
theorem decode_357 : (image.code[357]?).bind decodeInstruction = some (.base (.JAL .x3 (192))) := rfl
theorem decode_358 : (image.code[358]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0))) := rfl
theorem decode_359 : (image.code[359]?).bind decodeInstruction = some (.base (.ADDI .x11 .x24 (0))) := rfl
theorem decode_360 : (image.code[360]?).bind decodeInstruction = some (.base (.JAL .x1 (632))) := rfl
theorem decode_361 : (image.code[361]?).bind decodeInstruction = some (.base (.JALR .x0 .x4 (0))) := rfl
theorem decode_362 : (image.code[362]?).bind decodeInstruction = some (.base (.ADDI .x24 .x10 (0))) := rfl
theorem decode_363 : (image.code[363]?).bind decodeInstruction = some (.base (.ADDI .x25 .x11 (0))) := rfl
theorem decode_364 : (image.code[364]?).bind decodeInstruction = some (.base (.ADDI .x26 .x12 (0))) := rfl
theorem decode_365 : (image.code[365]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (216))) := rfl
theorem decode_366 : (image.code[366]?).bind decodeInstruction = some (.base (.ADDI .x11 .x26 (0))) := rfl
theorem decode_367 : (image.code[367]?).bind decodeInstruction = some (.base (.ADDI .x12 .x26 (0))) := rfl
theorem decode_368 : (image.code[368]?).bind decodeInstruction = some (.base (.JAL .x1 (480))) := rfl
theorem decode_369 : (image.code[369]?).bind decodeInstruction = some (.base (.LD .x5 .x25 (64))) := rfl
theorem decode_370 : (image.code[370]?).bind decodeInstruction = some (.base (.BLT .x5 .x0 (60))) := rfl
theorem decode_371 : (image.code[371]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (144))) := rfl
theorem decode_372 : (image.code[372]?).bind decodeInstruction = some (.base (.ADDI .x11 .x25 (0))) := rfl
theorem decode_373 : (image.code[373]?).bind decodeInstruction = some (.base (.ADDI .x12 .x25 (0))) := rfl
theorem decode_374 : (image.code[374]?).bind decodeInstruction = some (.base (.JAL .x1 (456))) := rfl
theorem decode_375 : (image.code[375]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (144))) := rfl
theorem decode_376 : (image.code[376]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0))) := rfl
theorem decode_377 : (image.code[377]?).bind decodeInstruction = some (.base (.ADDI .x12 .x26 (0))) := rfl
theorem decode_378 : (image.code[378]?).bind decodeInstruction = some (.base (.JAL .x1 (440))) := rfl
theorem decode_379 : (image.code[379]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0))) := rfl
theorem decode_380 : (image.code[380]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (360))) := rfl
theorem decode_381 : (image.code[381]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (144))) := rfl
theorem decode_382 : (image.code[382]?).bind decodeInstruction = some (.base (.ADDI .x13 .x8 (216))) := rfl
theorem decode_383 : (image.code[383]?).bind decodeInstruction = some (.base (.JAL .x3 (88))) := rfl
theorem decode_384 : (image.code[384]?).bind decodeInstruction = some (.base (.JALR .x0 .x4 (0))) := rfl
theorem decode_385 : (image.code[385]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (144))) := rfl
theorem decode_386 : (image.code[386]?).bind decodeInstruction = some (.base (.ADDI .x11 .x25 (0))) := rfl
theorem decode_387 : (image.code[387]?).bind decodeInstruction = some (.base (.JAL .x1 (524))) := rfl
theorem decode_388 : (image.code[388]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (144))) := rfl
theorem decode_389 : (image.code[389]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0))) := rfl
theorem decode_390 : (image.code[390]?).bind decodeInstruction = some (.base (.ADDI .x12 .x10 (0))) := rfl
theorem decode_391 : (image.code[391]?).bind decodeInstruction = some (.base (.JAL .x1 (388))) := rfl
theorem decode_392 : (image.code[392]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (144))) := rfl
theorem decode_393 : (image.code[393]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0))) := rfl
theorem decode_394 : (image.code[394]?).bind decodeInstruction = some (.base (.ADDI .x12 .x26 (0))) := rfl
theorem decode_395 : (image.code[395]?).bind decodeInstruction = some (.base (.JAL .x1 (372))) := rfl
theorem decode_396 : (image.code[396]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0))) := rfl
theorem decode_397 : (image.code[397]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (360))) := rfl
theorem decode_398 : (image.code[398]?).bind decodeInstruction = some (.base (.ADDI .x12 .x8 (144))) := rfl
theorem decode_399 : (image.code[399]?).bind decodeInstruction = some (.base (.ADDI .x13 .x8 (216))) := rfl
theorem decode_400 : (image.code[400]?).bind decodeInstruction = some (.base (.JAL .x3 (20))) := rfl
theorem decode_401 : (image.code[401]?).bind decodeInstruction = some (.base (.ADDI .x10 .x24 (0))) := rfl
theorem decode_402 : (image.code[402]?).bind decodeInstruction = some (.base (.ADDI .x11 .x24 (0))) := rfl
theorem decode_403 : (image.code[403]?).bind decodeInstruction = some (.base (.JAL .x1 (460))) := rfl
theorem decode_404 : (image.code[404]?).bind decodeInstruction = some (.base (.JALR .x0 .x4 (0))) := rfl
theorem decode_405 : (image.code[405]?).bind decodeInstruction = some (.base (.ADDI .x14 .x10 (0))) := rfl
theorem decode_406 : (image.code[406]?).bind decodeInstruction = some (.base (.ADDI .x15 .x11 (0))) := rfl
theorem decode_407 : (image.code[407]?).bind decodeInstruction = some (.base (.ADDI .x16 .x12 (0))) := rfl
theorem decode_408 : (image.code[408]?).bind decodeInstruction = some (.base (.ADDI .x17 .x13 (0))) := rfl
theorem decode_409 : (image.code[409]?).bind decodeInstruction = some (.base (.ADDI .x10 .x14 (0))) := rfl
theorem decode_410 : (image.code[410]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0))) := rfl
theorem decode_411 : (image.code[411]?).bind decodeInstruction = some (.base (.JAL .x1 (276))) := rfl
theorem decode_412 : (image.code[412]?).bind decodeInstruction = some (.base (.ADDI .x10 .x15 (0))) := rfl
theorem decode_413 : (image.code[413]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0))) := rfl
theorem decode_414 : (image.code[414]?).bind decodeInstruction = some (.base (.JAL .x1 (264))) := rfl
theorem decode_415 : (image.code[415]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (8))) := rfl
theorem decode_416 : (image.code[416]?).bind decodeInstruction = some (.base (.BEQ .x5 .x0 (28))) := rfl
theorem decode_417 : (image.code[417]?).bind decodeInstruction = some (.base (.SLLI .x6 .x5 3)) := rfl
theorem decode_418 : (image.code[418]?).bind decodeInstruction = some (.base (.ADD .x6 .x17 .x6)) := rfl
theorem decode_419 : (image.code[419]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0))) := rfl
theorem decode_420 : (image.code[420]?).bind decodeInstruction = some (.base (.BNE .x6 .x0 (12))) := rfl
theorem decode_421 : (image.code[421]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (-1))) := rfl
theorem decode_422 : (image.code[422]?).bind decodeInstruction = some (.base (.JAL .x0 (-24))) := rfl
theorem decode_423 : (image.code[423]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (1))) := rfl
theorem decode_424 : (image.code[424]?).bind decodeInstruction = some (.base (.SLLI .x2 .x5 3)) := rfl
theorem decode_425 : (image.code[425]?).bind decodeInstruction = some (.base (.ADDI .x29 .x0 (8))) := rfl
theorem decode_426 : (image.code[426]?).bind decodeInstruction = some (.base (.BEQ .x29 .x0 (28))) := rfl
theorem decode_427 : (image.code[427]?).bind decodeInstruction = some (.base (.SLLI .x6 .x29 3)) := rfl
theorem decode_428 : (image.code[428]?).bind decodeInstruction = some (.base (.ADD .x6 .x16 .x6)) := rfl
theorem decode_429 : (image.code[429]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0))) := rfl
theorem decode_430 : (image.code[430]?).bind decodeInstruction = some (.base (.BNE .x6 .x0 (12))) := rfl
theorem decode_431 : (image.code[431]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (-1))) := rfl
theorem decode_432 : (image.code[432]?).bind decodeInstruction = some (.base (.JAL .x0 (-24))) := rfl
theorem decode_433 : (image.code[433]?).bind decodeInstruction = some (.base (.BLT .x29 .x0 (120))) := rfl
theorem decode_434 : (image.code[434]?).bind decodeInstruction = some (.base (.SLLI .x5 .x29 3)) := rfl
theorem decode_435 : (image.code[435]?).bind decodeInstruction = some (.base (.ADD .x5 .x16 .x5)) := rfl
theorem decode_436 : (image.code[436]?).bind decodeInstruction = some (.base (.LD .x30 .x5 (0))) := rfl
theorem decode_437 : (image.code[437]?).bind decodeInstruction = some (.base (.ADDI .x31 .x0 (64))) := rfl
theorem decode_438 : (image.code[438]?).bind decodeInstruction = some (.base (.BEQ .x31 .x0 (80))) := rfl
theorem decode_439 : (image.code[439]?).bind decodeInstruction = some (.base (.SRLI .x11 .x30 63)) := rfl
theorem decode_440 : (image.code[440]?).bind decodeInstruction = some (.base (.SLLI .x30 .x30 1)) := rfl
theorem decode_441 : (image.code[441]?).bind decodeInstruction = some (.base (.ADDI .x10 .x15 (0))) := rfl
theorem decode_442 : (image.code[442]?).bind decodeInstruction = some (.base (.ADDI .x12 .x2 (0))) := rfl
theorem decode_443 : (image.code[443]?).bind decodeInstruction = some (.base (.JAL .x1 (352))) := rfl
theorem decode_444 : (image.code[444]?).bind decodeInstruction = some (.base (.BNE .x11 .x0 (24))) := rfl
theorem decode_445 : (image.code[445]?).bind decodeInstruction = some (.base (.ADDI .x10 .x15 (0))) := rfl
theorem decode_446 : (image.code[446]?).bind decodeInstruction = some (.base (.ADDI .x11 .x17 (0))) := rfl
theorem decode_447 : (image.code[447]?).bind decodeInstruction = some (.base (.ADDI .x12 .x2 (0))) := rfl
theorem decode_448 : (image.code[448]?).bind decodeInstruction = some (.base (.JAL .x1 (372))) := rfl
theorem decode_449 : (image.code[449]?).bind decodeInstruction = some (.base (.BNE .x10 .x0 (28))) := rfl
theorem decode_450 : (image.code[450]?).bind decodeInstruction = some (.base (.ADDI .x10 .x15 (0))) := rfl
theorem decode_451 : (image.code[451]?).bind decodeInstruction = some (.base (.ADDI .x11 .x15 (0))) := rfl
theorem decode_452 : (image.code[452]?).bind decodeInstruction = some (.base (.ADDI .x12 .x17 (0))) := rfl
theorem decode_453 : (image.code[453]?).bind decodeInstruction = some (.base (.ADDI .x13 .x2 (0))) := rfl
theorem decode_454 : (image.code[454]?).bind decodeInstruction = some (.base (.JAL .x1 (196))) := rfl
theorem decode_455 : (image.code[455]?).bind decodeInstruction = some (.base (.ORI .x30 .x30 (1))) := rfl
theorem decode_456 : (image.code[456]?).bind decodeInstruction = some (.base (.ADDI .x31 .x31 (-1))) := rfl
theorem decode_457 : (image.code[457]?).bind decodeInstruction = some (.base (.JAL .x0 (-76))) := rfl
theorem decode_458 : (image.code[458]?).bind decodeInstruction = some (.base (.SLLI .x5 .x29 3)) := rfl
theorem decode_459 : (image.code[459]?).bind decodeInstruction = some (.base (.ADD .x5 .x14 .x5)) := rfl
theorem decode_460 : (image.code[460]?).bind decodeInstruction = some (.base (.SD .x5 .x30 (0))) := rfl
theorem decode_461 : (image.code[461]?).bind decodeInstruction = some (.base (.ADDI .x29 .x29 (-1))) := rfl
theorem decode_462 : (image.code[462]?).bind decodeInstruction = some (.base (.JAL .x0 (-116))) := rfl
theorem decode_463 : (image.code[463]?).bind decodeInstruction = some (.base (.JALR .x0 .x3 (0))) := rfl
theorem decode_464 : (image.code[464]?).bind decodeInstruction = some (.base (.ADDI .x28 .x5 (1))) := rfl
theorem decode_465 : (image.code[465]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x28)) := rfl
theorem decode_466 : (image.code[466]?).bind decodeInstruction = some (.base (.SRLI .x5 .x5 1)) := rfl
theorem decode_467 : (image.code[467]?).bind decodeInstruction = some (.base (.ADD .x5 .x5 .x6)) := rfl
theorem decode_468 : (image.code[468]?).bind decodeInstruction = some (.base (.ADDI .x28 .x0 (72))) := rfl
theorem decode_469 : (image.code[469]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x28)) := rfl
theorem decode_470 : (image.code[470]?).bind decodeInstruction = some (.base (.ADD .x5 .x8 .x5)) := rfl
theorem decode_471 : (image.code[471]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (504))) := rfl
theorem decode_472 : (image.code[472]?).bind decodeInstruction = some (.base (.JALR .x0 .x7 (0))) := rfl
theorem decode_473 : (image.code[473]?).bind decodeInstruction = some (.base (.ADDI .x13 .x10 (72))) := rfl
theorem decode_474 : (image.code[474]?).bind decodeInstruction = some (.base (.LD .x5 .x11 (0))) := rfl
theorem decode_475 : (image.code[475]?).bind decodeInstruction = some (.base (.SD .x10 .x5 (0))) := rfl
theorem decode_476 : (image.code[476]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (8))) := rfl
theorem decode_477 : (image.code[477]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (8))) := rfl
theorem decode_478 : (image.code[478]?).bind decodeInstruction = some (.base (.BNE .x10 .x13 (-16))) := rfl
theorem decode_479 : (image.code[479]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0))) := rfl
theorem decode_480 : (image.code[480]?).bind decodeInstruction = some (.base (.SD .x10 .x11 (0))) := rfl
theorem decode_481 : (image.code[481]?).bind decodeInstruction = some (.base (.SRAI .x5 .x11 63)) := rfl
theorem decode_482 : (image.code[482]?).bind decodeInstruction = some (.base (.ADDI .x6 .x10 (8))) := rfl
theorem decode_483 : (image.code[483]?).bind decodeInstruction = some (.base (.ADDI .x7 .x10 (72))) := rfl
theorem decode_484 : (image.code[484]?).bind decodeInstruction = some (.base (.SD .x6 .x5 (0))) := rfl
theorem decode_485 : (image.code[485]?).bind decodeInstruction = some (.base (.ADDI .x6 .x6 (8))) := rfl
theorem decode_486 : (image.code[486]?).bind decodeInstruction = some (.base (.BNE .x6 .x7 (-8))) := rfl
theorem decode_487 : (image.code[487]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0))) := rfl
theorem decode_488 : (image.code[488]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0))) := rfl
theorem decode_489 : (image.code[489]?).bind decodeInstruction = some (.base (.ADDI .x13 .x10 (72))) := rfl
theorem decode_490 : (image.code[490]?).bind decodeInstruction = some (.base (.LD .x6 .x11 (0))) := rfl
theorem decode_491 : (image.code[491]?).bind decodeInstruction = some (.base (.LD .x7 .x12 (0))) := rfl
theorem decode_492 : (image.code[492]?).bind decodeInstruction = some (.base (.ADD .x28 .x6 .x7)) := rfl
theorem decode_493 : (image.code[493]?).bind decodeInstruction = some (.base (.SLTU .x6 .x28 .x6)) := rfl
theorem decode_494 : (image.code[494]?).bind decodeInstruction = some (.base (.ADD .x7 .x28 .x5)) := rfl
theorem decode_495 : (image.code[495]?).bind decodeInstruction = some (.base (.SLTU .x5 .x7 .x28)) := rfl
theorem decode_496 : (image.code[496]?).bind decodeInstruction = some (.base (.OR .x5 .x5 .x6)) := rfl
theorem decode_497 : (image.code[497]?).bind decodeInstruction = some (.base (.SD .x10 .x7 (0))) := rfl
theorem decode_498 : (image.code[498]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (8))) := rfl
theorem decode_499 : (image.code[499]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (8))) := rfl
theorem decode_500 : (image.code[500]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (8))) := rfl
theorem decode_501 : (image.code[501]?).bind decodeInstruction = some (.base (.BNE .x10 .x13 (-44))) := rfl
theorem decode_502 : (image.code[502]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0))) := rfl
theorem decode_503 : (image.code[503]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0))) := rfl
theorem decode_504 : (image.code[504]?).bind decodeInstruction = some (.base (.ADD .x13 .x10 .x13)) := rfl
theorem decode_505 : (image.code[505]?).bind decodeInstruction = some (.base (.LD .x6 .x11 (0))) := rfl
theorem decode_506 : (image.code[506]?).bind decodeInstruction = some (.base (.LD .x7 .x12 (0))) := rfl
theorem decode_507 : (image.code[507]?).bind decodeInstruction = some (.base (.SUB .x28 .x6 .x7)) := rfl
theorem decode_508 : (image.code[508]?).bind decodeInstruction = some (.base (.SLTU .x6 .x6 .x7)) := rfl
theorem decode_509 : (image.code[509]?).bind decodeInstruction = some (.base (.SUB .x7 .x28 .x5)) := rfl
theorem decode_510 : (image.code[510]?).bind decodeInstruction = some (.base (.SLTU .x5 .x28 .x7)) := rfl
theorem decode_511 : (image.code[511]?).bind decodeInstruction = some (.base (.OR .x5 .x5 .x6)) := rfl
theorem decode_512 : (image.code[512]?).bind decodeInstruction = some (.base (.SD .x10 .x7 (0))) := rfl
theorem decode_513 : (image.code[513]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (8))) := rfl
theorem decode_514 : (image.code[514]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (8))) := rfl
theorem decode_515 : (image.code[515]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (8))) := rfl
theorem decode_516 : (image.code[516]?).bind decodeInstruction = some (.base (.BNE .x10 .x13 (-44))) := rfl
theorem decode_517 : (image.code[517]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0))) := rfl
theorem decode_518 : (image.code[518]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (0))) := rfl
theorem decode_519 : (image.code[519]?).bind decodeInstruction = some (.base (.ADDI .x13 .x10 (72))) := rfl
theorem decode_520 : (image.code[520]?).bind decodeInstruction = some (.base (.LD .x7 .x11 (0))) := rfl
theorem decode_521 : (image.code[521]?).bind decodeInstruction = some (.base (.SUB .x28 .x0 .x7)) := rfl
theorem decode_522 : (image.code[522]?).bind decodeInstruction = some (.base (.SLTU .x6 .x0 .x7)) := rfl
theorem decode_523 : (image.code[523]?).bind decodeInstruction = some (.base (.SUB .x7 .x28 .x5)) := rfl
theorem decode_524 : (image.code[524]?).bind decodeInstruction = some (.base (.SLTU .x5 .x28 .x7)) := rfl
theorem decode_525 : (image.code[525]?).bind decodeInstruction = some (.base (.OR .x5 .x5 .x6)) := rfl
theorem decode_526 : (image.code[526]?).bind decodeInstruction = some (.base (.SD .x10 .x7 (0))) := rfl
theorem decode_527 : (image.code[527]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (8))) := rfl
theorem decode_528 : (image.code[528]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (8))) := rfl
theorem decode_529 : (image.code[529]?).bind decodeInstruction = some (.base (.BNE .x10 .x13 (-36))) := rfl
theorem decode_530 : (image.code[530]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0))) := rfl
theorem decode_531 : (image.code[531]?).bind decodeInstruction = some (.base (.ADD .x13 .x10 .x12)) := rfl
theorem decode_532 : (image.code[532]?).bind decodeInstruction = some (.base (.LD .x5 .x10 (0))) := rfl
theorem decode_533 : (image.code[533]?).bind decodeInstruction = some (.base (.SRLI .x6 .x5 63)) := rfl
theorem decode_534 : (image.code[534]?).bind decodeInstruction = some (.base (.SLLI .x5 .x5 1)) := rfl
theorem decode_535 : (image.code[535]?).bind decodeInstruction = some (.base (.OR .x5 .x5 .x11)) := rfl
theorem decode_536 : (image.code[536]?).bind decodeInstruction = some (.base (.SD .x10 .x5 (0))) := rfl
theorem decode_537 : (image.code[537]?).bind decodeInstruction = some (.base (.ADDI .x11 .x6 (0))) := rfl
theorem decode_538 : (image.code[538]?).bind decodeInstruction = some (.base (.ADDI .x10 .x10 (8))) := rfl
theorem decode_539 : (image.code[539]?).bind decodeInstruction = some (.base (.BNE .x10 .x13 (-28))) := rfl
theorem decode_540 : (image.code[540]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0))) := rfl
theorem decode_541 : (image.code[541]?).bind decodeInstruction = some (.base (.ADDI .x5 .x12 (-8))) := rfl
theorem decode_542 : (image.code[542]?).bind decodeInstruction = some (.base (.ADD .x6 .x10 .x5)) := rfl
theorem decode_543 : (image.code[543]?).bind decodeInstruction = some (.base (.ADD .x7 .x11 .x5)) := rfl
theorem decode_544 : (image.code[544]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0))) := rfl
theorem decode_545 : (image.code[545]?).bind decodeInstruction = some (.base (.LD .x7 .x7 (0))) := rfl
theorem decode_546 : (image.code[546]?).bind decodeInstruction = some (.base (.BLTU .x6 .x7 (24))) := rfl
theorem decode_547 : (image.code[547]?).bind decodeInstruction = some (.base (.BLTU .x7 .x6 (12))) := rfl
theorem decode_548 : (image.code[548]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (-8))) := rfl
theorem decode_549 : (image.code[549]?).bind decodeInstruction = some (.base (.BGE .x5 .x0 (-28))) := rfl
theorem decode_550 : (image.code[550]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0))) := rfl
theorem decode_551 : (image.code[551]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0))) := rfl
theorem decode_552 : (image.code[552]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (1))) := rfl
theorem decode_553 : (image.code[553]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0))) := rfl
theorem decode_554 : (image.code[554]?).bind decodeInstruction = some (.base (.LD .x6 .x10 (64))) := rfl
theorem decode_555 : (image.code[555]?).bind decodeInstruction = some (.base (.LD .x7 .x11 (64))) := rfl
theorem decode_556 : (image.code[556]?).bind decodeInstruction = some (.base (.BLT .x6 .x7 (-16))) := rfl
theorem decode_557 : (image.code[557]?).bind decodeInstruction = some (.base (.BLT .x7 .x6 (-28))) := rfl
theorem decode_558 : (image.code[558]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (56))) := rfl
theorem decode_559 : (image.code[559]?).bind decodeInstruction = some (.base (.JAL .x0 (-68))) := rfl
theorem decode_560 : (image.code[560]?).bind decodeInstruction = some (.base (.ADDI .x5 .x10 (0))) := rfl
theorem decode_561 : (image.code[561]?).bind decodeInstruction = some (.base (.ADDI .x6 .x10 (72))) := rfl
theorem decode_562 : (image.code[562]?).bind decodeInstruction = some (.base (.SD .x5 .x0 (0))) := rfl
theorem decode_563 : (image.code[563]?).bind decodeInstruction = some (.base (.ADDI .x5 .x5 (8))) := rfl
theorem decode_564 : (image.code[564]?).bind decodeInstruction = some (.base (.BNE .x5 .x6 (-8))) := rfl
theorem decode_565 : (image.code[565]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (0))) := rfl
theorem decode_566 : (image.code[566]?).bind decodeInstruction = some (.base (.ADDI .x17 .x0 (72))) := rfl
theorem decode_567 : (image.code[567]?).bind decodeInstruction = some (.base (.BGE .x13 .x17 (100))) := rfl
theorem decode_568 : (image.code[568]?).bind decodeInstruction = some (.base (.ADD .x5 .x11 .x13)) := rfl
theorem decode_569 : (image.code[569]?).bind decodeInstruction = some (.base (.LD .x14 .x5 (0))) := rfl
theorem decode_570 : (image.code[570]?).bind decodeInstruction = some (.base (.ADDI .x15 .x0 (0))) := rfl
theorem decode_571 : (image.code[571]?).bind decodeInstruction = some (.base (.ADDI .x16 .x0 (0))) := rfl
theorem decode_572 : (image.code[572]?).bind decodeInstruction = some (.base (.SUB .x31 .x17 .x13)) := rfl
theorem decode_573 : (image.code[573]?).bind decodeInstruction = some (.base (.BGE .x16 .x31 (68))) := rfl
theorem decode_574 : (image.code[574]?).bind decodeInstruction = some (.base (.ADD .x5 .x12 .x16)) := rfl
theorem decode_575 : (image.code[575]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (0))) := rfl
theorem decode_576 : (image.code[576]?).bind decodeInstruction = some (.base (.MUL .x6 .x14 .x5)) := rfl
theorem decode_577 : (image.code[577]?).bind decodeInstruction = some (.base (.MULHU .x7 .x14 .x5)) := rfl
theorem decode_578 : (image.code[578]?).bind decodeInstruction = some (.base (.ADD .x29 .x13 .x16)) := rfl
theorem decode_579 : (image.code[579]?).bind decodeInstruction = some (.base (.ADD .x29 .x10 .x29)) := rfl
theorem decode_580 : (image.code[580]?).bind decodeInstruction = some (.base (.LD .x28 .x29 (0))) := rfl
theorem decode_581 : (image.code[581]?).bind decodeInstruction = some (.base (.ADD .x30 .x28 .x6)) := rfl
theorem decode_582 : (image.code[582]?).bind decodeInstruction = some (.base (.SLTU .x6 .x30 .x28)) := rfl
theorem decode_583 : (image.code[583]?).bind decodeInstruction = some (.base (.ADD .x28 .x30 .x15)) := rfl
theorem decode_584 : (image.code[584]?).bind decodeInstruction = some (.base (.SLTU .x30 .x28 .x30)) := rfl
theorem decode_585 : (image.code[585]?).bind decodeInstruction = some (.base (.SD .x29 .x28 (0))) := rfl
theorem decode_586 : (image.code[586]?).bind decodeInstruction = some (.base (.ADD .x15 .x7 .x6)) := rfl
theorem decode_587 : (image.code[587]?).bind decodeInstruction = some (.base (.ADD .x15 .x15 .x30)) := rfl
theorem decode_588 : (image.code[588]?).bind decodeInstruction = some (.base (.ADDI .x16 .x16 (8))) := rfl
theorem decode_589 : (image.code[589]?).bind decodeInstruction = some (.base (.JAL .x0 (-64))) := rfl
theorem decode_590 : (image.code[590]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (8))) := rfl
theorem decode_591 : (image.code[591]?).bind decodeInstruction = some (.base (.JAL .x0 (-96))) := rfl
theorem decode_592 : (image.code[592]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0))) := rfl
theorem decode_593 : (image.code[593]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1))) := rfl
theorem decode_594 : (image.code[594]?).bind decodeInstruction = some (.base (.BGE .x5 .x9 (336))) := rfl
theorem decode_595 : (image.code[595]?).bind decodeInstruction = some (.base (.ADDI .x20 .x0 (1))) := rfl
theorem decode_596 : (image.code[596]?).bind decodeInstruction = some (.base (.BGE .x20 .x9 (140))) := rfl
theorem decode_597 : (image.code[597]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0))) := rfl
theorem decode_598 : (image.code[598]?).bind decodeInstruction = some (.base (.BGE .x21 .x20 (124))) := rfl
theorem decode_599 : (image.code[599]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (0))) := rfl
theorem decode_600 : (image.code[600]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_601 : (image.code[601]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_602 : (image.code[602]?).bind decodeInstruction = some (.base (.JAL .x7 (-552))) := rfl
theorem decode_603 : (image.code[603]?).bind decodeInstruction = some (.base (.ADDI .x11 .x5 (0))) := rfl
theorem decode_604 : (image.code[604]?).bind decodeInstruction = some (.base (.JAL .x1 (-524))) := rfl
theorem decode_605 : (image.code[605]?).bind decodeInstruction = some (.base (.ADDI .x22 .x0 (0))) := rfl
theorem decode_606 : (image.code[606]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (24))) := rfl
theorem decode_607 : (image.code[607]?).bind decodeInstruction = some (.base (.BGE .x22 .x5 (28))) := rfl
theorem decode_608 : (image.code[608]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (0))) := rfl
theorem decode_609 : (image.code[609]?).bind decodeInstruction = some (.base (.ADDI .x11 .x10 (0))) := rfl
theorem decode_610 : (image.code[610]?).bind decodeInstruction = some (.base (.ADDI .x12 .x10 (0))) := rfl
theorem decode_611 : (image.code[611]?).bind decodeInstruction = some (.base (.JAL .x1 (-492))) := rfl
theorem decode_612 : (image.code[612]?).bind decodeInstruction = some (.base (.ADDI .x22 .x22 (1))) := rfl
theorem decode_613 : (image.code[613]?).bind decodeInstruction = some (.base (.JAL .x0 (-28))) := rfl
theorem decode_614 : (image.code[614]?).bind decodeInstruction = some (.base (.ADDI .x10 .x8 (72))) := rfl
theorem decode_615 : (image.code[615]?).bind decodeInstruction = some (.base (.ADDI .x11 .x8 (0))) := rfl
theorem decode_616 : (image.code[616]?).bind decodeInstruction = some (.base (.ADDI .x5 .x21 (0))) := rfl
theorem decode_617 : (image.code[617]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_618 : (image.code[618]?).bind decodeInstruction = some (.base (.JAL .x7 (-616))) := rfl
theorem decode_619 : (image.code[619]?).bind decodeInstruction = some (.base (.ADDI .x12 .x5 (0))) := rfl
theorem decode_620 : (image.code[620]?).bind decodeInstruction = some (.base (.JAL .x4 (-1032))) := rfl
theorem decode_621 : (image.code[621]?).bind decodeInstruction = some (.base (.LD .x11 .x8 (72))) := rfl
theorem decode_622 : (image.code[622]?).bind decodeInstruction = some (.base (.ADDI .x5 .x20 (0))) := rfl
theorem decode_623 : (image.code[623]?).bind decodeInstruction = some (.base (.ADDI .x6 .x21 (0))) := rfl
theorem decode_624 : (image.code[624]?).bind decodeInstruction = some (.base (.JAL .x7 (-640))) := rfl
theorem decode_625 : (image.code[625]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0))) := rfl
theorem decode_626 : (image.code[626]?).bind decodeInstruction = some (.base (.SD .x10 .x11 (0))) := rfl
theorem decode_627 : (image.code[627]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1))) := rfl
theorem decode_628 : (image.code[628]?).bind decodeInstruction = some (.base (.JAL .x0 (-120))) := rfl
theorem decode_629 : (image.code[629]?).bind decodeInstruction = some (.base (.ADDI .x20 .x20 (1))) := rfl
theorem decode_630 : (image.code[630]?).bind decodeInstruction = some (.base (.JAL .x0 (-136))) := rfl
theorem decode_631 : (image.code[631]?).bind decodeInstruction = some (.base (.ADDI .x25 .x0 (0))) := rfl
theorem decode_632 : (image.code[632]?).bind decodeInstruction = some (.base (.ADDI .x20 .x0 (0))) := rfl
theorem decode_633 : (image.code[633]?).bind decodeInstruction = some (.base (.BGE .x20 .x9 (32))) := rfl
theorem decode_634 : (image.code[634]?).bind decodeInstruction = some (.base (.SLLI .x5 .x20 3)) := rfl
theorem decode_635 : (image.code[635]?).bind decodeInstruction = some (.base (.ADD .x5 .x19 .x5)) := rfl
theorem decode_636 : (image.code[636]?).bind decodeInstruction = some (.base (.LD .x6 .x5 (0))) := rfl
theorem decode_637 : (image.code[637]?).bind decodeInstruction = some (.base (.MUL .x6 .x6 .x6)) := rfl
theorem decode_638 : (image.code[638]?).bind decodeInstruction = some (.base (.ADD .x25 .x25 .x6)) := rfl
theorem decode_639 : (image.code[639]?).bind decodeInstruction = some (.base (.ADDI .x20 .x20 (1))) := rfl
theorem decode_640 : (image.code[640]?).bind decodeInstruction = some (.base (.JAL .x0 (-28))) := rfl
theorem decode_641 : (image.code[641]?).bind decodeInstruction = some (.base (.ADDI .x26 .x0 (1))) := rfl
theorem decode_642 : (image.code[642]?).bind decodeInstruction = some (.base (.SLLI .x26 .x26 23)) := rfl
theorem decode_643 : (image.code[643]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1))) := rfl
theorem decode_644 : (image.code[644]?).bind decodeInstruction = some (.base (.SD .x8 .x5 (128))) := rfl
theorem decode_645 : (image.code[645]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1))) := rfl
theorem decode_646 : (image.code[646]?).bind decodeInstruction = some (.base (.SD .x8 .x5 (136))) := rfl
theorem decode_647 : (image.code[647]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (2))) := rfl
theorem decode_648 : (image.code[648]?).bind decodeInstruction = some (.base (.SD .x8 .x5 (144))) := rfl
theorem decode_649 : (image.code[649]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (2))) := rfl
theorem decode_650 : (image.code[650]?).bind decodeInstruction = some (.base (.SD .x8 .x5 (152))) := rfl
theorem decode_651 : (image.code[651]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (3))) := rfl
theorem decode_652 : (image.code[652]?).bind decodeInstruction = some (.base (.SD .x8 .x5 (160))) := rfl
theorem decode_653 : (image.code[653]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (4))) := rfl
theorem decode_654 : (image.code[654]?).bind decodeInstruction = some (.base (.SD .x8 .x5 (168))) := rfl
theorem decode_655 : (image.code[655]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (5))) := rfl
theorem decode_656 : (image.code[656]?).bind decodeInstruction = some (.base (.SD .x8 .x5 (176))) := rfl
theorem decode_657 : (image.code[657]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (6))) := rfl
theorem decode_658 : (image.code[658]?).bind decodeInstruction = some (.base (.SD .x8 .x5 (184))) := rfl
theorem decode_659 : (image.code[659]?).bind decodeInstruction = some (.base (.ADDI .x20 .x9 (-1))) := rfl
theorem decode_660 : (image.code[660]?).bind decodeInstruction = some (.base (.SLLI .x5 .x20 3)) := rfl
theorem decode_661 : (image.code[661]?).bind decodeInstruction = some (.base (.ADD .x5 .x8 .x5)) := rfl
theorem decode_662 : (image.code[662]?).bind decodeInstruction = some (.base (.LD .x22 .x5 (128))) := rfl
theorem decode_663 : (image.code[663]?).bind decodeInstruction = some (.base (.ADDI .x21 .x0 (0))) := rfl
theorem decode_664 : (image.code[664]?).bind decodeInstruction = some (.base (.BLT .x22 .x21 (56))) := rfl
theorem decode_665 : (image.code[665]?).bind decodeInstruction = some (.base (.SLLI .x5 .x20 3)) := rfl
theorem decode_666 : (image.code[666]?).bind decodeInstruction = some (.base (.ADD .x5 .x8 .x5)) := rfl
theorem decode_667 : (image.code[667]?).bind decodeInstruction = some (.base (.SD .x5 .x21 (0))) := rfl
theorem decode_668 : (image.code[668]?).bind decodeInstruction = some (.base (.SD .x8 .x20 (448))) := rfl
theorem decode_669 : (image.code[669]?).bind decodeInstruction = some (.base (.SD .x8 .x21 (456))) := rfl
theorem decode_670 : (image.code[670]?).bind decodeInstruction = some (.base (.SD .x8 .x22 (464))) := rfl
theorem decode_671 : (image.code[671]?).bind decodeInstruction = some (.base (.ADDI .x20 .x20 (-1))) := rfl
theorem decode_672 : (image.code[672]?).bind decodeInstruction = some (.base (.JAL .x1 (36))) := rfl
theorem decode_673 : (image.code[673]?).bind decodeInstruction = some (.base (.LD .x20 .x8 (448))) := rfl
theorem decode_674 : (image.code[674]?).bind decodeInstruction = some (.base (.LD .x21 .x8 (456))) := rfl
theorem decode_675 : (image.code[675]?).bind decodeInstruction = some (.base (.LD .x22 .x8 (464))) := rfl
theorem decode_676 : (image.code[676]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1))) := rfl
theorem decode_677 : (image.code[677]?).bind decodeInstruction = some (.base (.JAL .x0 (-52))) := rfl
theorem decode_678 : (image.code[678]?).bind decodeInstruction = some (.base (.ADDI .x5 .x0 (1))) := rfl
theorem decode_679 : (image.code[679]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0))) := rfl
theorem decode_680 : (image.code[680]?).bind decodeInstruction = some (.base .ECALL) := rfl
theorem decode_681 : (image.code[681]?).bind decodeInstruction = some (.base (.ADDI .x12 .x0 (0))) := rfl
theorem decode_682 : (image.code[682]?).bind decodeInstruction = some (.base (.ADDI .x13 .x20 (1))) := rfl
theorem decode_683 : (image.code[683]?).bind decodeInstruction = some (.base (.BGE .x13 .x9 (52))) := rfl
theorem decode_684 : (image.code[684]?).bind decodeInstruction = some (.base (.ADDI .x5 .x13 (0))) := rfl
theorem decode_685 : (image.code[685]?).bind decodeInstruction = some (.base (.ADDI .x6 .x20 (0))) := rfl
theorem decode_686 : (image.code[686]?).bind decodeInstruction = some (.base (.JAL .x7 (-888))) := rfl
theorem decode_687 : (image.code[687]?).bind decodeInstruction = some (.base (.ADDI .x10 .x5 (0))) := rfl
theorem decode_688 : (image.code[688]?).bind decodeInstruction = some (.base (.LD .x5 .x10 (0))) := rfl
theorem decode_689 : (image.code[689]?).bind decodeInstruction = some (.base (.SLLI .x6 .x13 3)) := rfl
theorem decode_690 : (image.code[690]?).bind decodeInstruction = some (.base (.ADD .x6 .x8 .x6)) := rfl
theorem decode_691 : (image.code[691]?).bind decodeInstruction = some (.base (.LD .x6 .x6 (0))) := rfl
theorem decode_692 : (image.code[692]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x6)) := rfl
theorem decode_693 : (image.code[693]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x5)) := rfl
theorem decode_694 : (image.code[694]?).bind decodeInstruction = some (.base (.ADDI .x13 .x13 (1))) := rfl
theorem decode_695 : (image.code[695]?).bind decodeInstruction = some (.base (.JAL .x0 (-48))) := rfl
theorem decode_696 : (image.code[696]?).bind decodeInstruction = some (.base (.ADD .x12 .x12 .x26)) := rfl
theorem decode_697 : (image.code[697]?).bind decodeInstruction = some (.base (.SRAI .x12 .x12 24)) := rfl
theorem decode_698 : (image.code[698]?).bind decodeInstruction = some (.base (.SUB .x12 .x0 .x12)) := rfl
theorem decode_699 : (image.code[699]?).bind decodeInstruction = some (.base (.SLLI .x5 .x20 3)) := rfl
theorem decode_700 : (image.code[700]?).bind decodeInstruction = some (.base (.ADD .x5 .x8 .x5)) := rfl
theorem decode_701 : (image.code[701]?).bind decodeInstruction = some (.base (.LD .x5 .x5 (128))) := rfl
theorem decode_702 : (image.code[702]?).bind decodeInstruction = some (.base (.SUB .x21 .x12 .x5)) := rfl
theorem decode_703 : (image.code[703]?).bind decodeInstruction = some (.base (.ADD .x22 .x12 .x5)) := rfl
theorem decode_704 : (image.code[704]?).bind decodeInstruction = some (.base (.BNE .x20 .x0 (24))) := rfl
theorem decode_705 : (image.code[705]?).bind decodeInstruction = some (.base (.BLT .x22 .x21 (104))) := rfl
theorem decode_706 : (image.code[706]?).bind decodeInstruction = some (.base (.SD .x8 .x21 (0))) := rfl
theorem decode_707 : (image.code[707]?).bind decodeInstruction = some (.base (.JAL .x27 (100))) := rfl
theorem decode_708 : (image.code[708]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1))) := rfl
theorem decode_709 : (image.code[709]?).bind decodeInstruction = some (.base (.JAL .x0 (-16))) := rfl
theorem decode_710 : (image.code[710]?).bind decodeInstruction = some (.base (.BLT .x22 .x21 (84))) := rfl
theorem decode_711 : (image.code[711]?).bind decodeInstruction = some (.base (.SLLI .x5 .x20 3)) := rfl
theorem decode_712 : (image.code[712]?).bind decodeInstruction = some (.base (.ADD .x5 .x8 .x5)) := rfl
theorem decode_713 : (image.code[713]?).bind decodeInstruction = some (.base (.SD .x5 .x21 (0))) := rfl
theorem decode_714 : (image.code[714]?).bind decodeInstruction = some (.base (.SLLI .x5 .x20 5)) := rfl
theorem decode_715 : (image.code[715]?).bind decodeInstruction = some (.base (.ADD .x5 .x8 .x5)) := rfl
theorem decode_716 : (image.code[716]?).bind decodeInstruction = some (.base (.SD .x5 .x1 (192))) := rfl
theorem decode_717 : (image.code[717]?).bind decodeInstruction = some (.base (.SD .x5 .x20 (200))) := rfl
theorem decode_718 : (image.code[718]?).bind decodeInstruction = some (.base (.SD .x5 .x21 (208))) := rfl
theorem decode_719 : (image.code[719]?).bind decodeInstruction = some (.base (.SD .x5 .x22 (216))) := rfl
theorem decode_720 : (image.code[720]?).bind decodeInstruction = some (.base (.ADDI .x20 .x20 (-1))) := rfl
theorem decode_721 : (image.code[721]?).bind decodeInstruction = some (.base (.JAL .x1 (-160))) := rfl
theorem decode_722 : (image.code[722]?).bind decodeInstruction = some (.base (.ADDI .x20 .x20 (1))) := rfl
theorem decode_723 : (image.code[723]?).bind decodeInstruction = some (.base (.SLLI .x5 .x20 5)) := rfl
theorem decode_724 : (image.code[724]?).bind decodeInstruction = some (.base (.ADD .x5 .x8 .x5)) := rfl
theorem decode_725 : (image.code[725]?).bind decodeInstruction = some (.base (.LD .x1 .x5 (192))) := rfl
theorem decode_726 : (image.code[726]?).bind decodeInstruction = some (.base (.LD .x20 .x5 (200))) := rfl
theorem decode_727 : (image.code[727]?).bind decodeInstruction = some (.base (.LD .x21 .x5 (208))) := rfl
theorem decode_728 : (image.code[728]?).bind decodeInstruction = some (.base (.LD .x22 .x5 (216))) := rfl
theorem decode_729 : (image.code[729]?).bind decodeInstruction = some (.base (.ADDI .x21 .x21 (1))) := rfl
theorem decode_730 : (image.code[730]?).bind decodeInstruction = some (.base (.JAL .x0 (-80))) := rfl
theorem decode_731 : (image.code[731]?).bind decodeInstruction = some (.base (.JALR .x0 .x1 (0))) := rfl
theorem decode_732 : (image.code[732]?).bind decodeInstruction = some (.base (.ADDI .x10 .x0 (0))) := rfl
theorem decode_733 : (image.code[733]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0))) := rfl
theorem decode_734 : (image.code[734]?).bind decodeInstruction = some (.base (.ADDI .x12 .x18 (0))) := rfl
theorem decode_735 : (image.code[735]?).bind decodeInstruction = some (.base (.BGE .x11 .x9 (80))) := rfl
theorem decode_736 : (image.code[736]?).bind decodeInstruction = some (.base (.ADDI .x13 .x0 (0))) := rfl
theorem decode_737 : (image.code[737]?).bind decodeInstruction = some (.base (.ADDI .x14 .x0 (0))) := rfl
theorem decode_738 : (image.code[738]?).bind decodeInstruction = some (.base (.ADDI .x15 .x8 (0))) := rfl
theorem decode_739 : (image.code[739]?).bind decodeInstruction = some (.base (.BGE .x14 .x9 (36))) := rfl
theorem decode_740 : (image.code[740]?).bind decodeInstruction = some (.base (.LD .x5 .x12 (0))) := rfl
theorem decode_741 : (image.code[741]?).bind decodeInstruction = some (.base (.LD .x6 .x15 (0))) := rfl
theorem decode_742 : (image.code[742]?).bind decodeInstruction = some (.base (.MUL .x5 .x5 .x6)) := rfl
theorem decode_743 : (image.code[743]?).bind decodeInstruction = some (.base (.ADD .x13 .x13 .x5)) := rfl
theorem decode_744 : (image.code[744]?).bind decodeInstruction = some (.base (.ADDI .x12 .x12 (8))) := rfl
theorem decode_745 : (image.code[745]?).bind decodeInstruction = some (.base (.ADDI .x15 .x15 (8))) := rfl
theorem decode_746 : (image.code[746]?).bind decodeInstruction = some (.base (.ADDI .x14 .x14 (1))) := rfl
theorem decode_747 : (image.code[747]?).bind decodeInstruction = some (.base (.JAL .x0 (-32))) := rfl
theorem decode_748 : (image.code[748]?).bind decodeInstruction = some (.base (.SLLI .x5 .x11 3)) := rfl
theorem decode_749 : (image.code[749]?).bind decodeInstruction = some (.base (.ADD .x5 .x8 .x5)) := rfl
theorem decode_750 : (image.code[750]?).bind decodeInstruction = some (.base (.SD .x5 .x13 (64))) := rfl
theorem decode_751 : (image.code[751]?).bind decodeInstruction = some (.base (.MUL .x6 .x13 .x13)) := rfl
theorem decode_752 : (image.code[752]?).bind decodeInstruction = some (.base (.ADD .x10 .x10 .x6)) := rfl
theorem decode_753 : (image.code[753]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (1))) := rfl
theorem decode_754 : (image.code[754]?).bind decodeInstruction = some (.base (.JAL .x0 (-76))) := rfl
theorem decode_755 : (image.code[755]?).bind decodeInstruction = some (.base (.BGE .x0 .x10 (48))) := rfl
theorem decode_756 : (image.code[756]?).bind decodeInstruction = some (.base (.BGE .x10 .x25 (44))) := rfl
theorem decode_757 : (image.code[757]?).bind decodeInstruction = some (.base (.ADDI .x25 .x10 (0))) := rfl
theorem decode_758 : (image.code[758]?).bind decodeInstruction = some (.base (.ADDI .x11 .x0 (0))) := rfl
theorem decode_759 : (image.code[759]?).bind decodeInstruction = some (.base (.BGE .x11 .x9 (32))) := rfl
theorem decode_760 : (image.code[760]?).bind decodeInstruction = some (.base (.SLLI .x5 .x11 3)) := rfl
theorem decode_761 : (image.code[761]?).bind decodeInstruction = some (.base (.ADD .x6 .x8 .x5)) := rfl
theorem decode_762 : (image.code[762]?).bind decodeInstruction = some (.base (.LD .x7 .x6 (64))) := rfl
theorem decode_763 : (image.code[763]?).bind decodeInstruction = some (.base (.ADD .x6 .x19 .x5)) := rfl
theorem decode_764 : (image.code[764]?).bind decodeInstruction = some (.base (.SD .x6 .x7 (0))) := rfl
theorem decode_765 : (image.code[765]?).bind decodeInstruction = some (.base (.ADDI .x11 .x11 (1))) := rfl
theorem decode_766 : (image.code[766]?).bind decodeInstruction = some (.base (.JAL .x0 (-28))) := rfl
theorem decode_767 : (image.code[767]?).bind decodeInstruction = some (.base (.JALR .x0 .x27 (0))) := rfl

end HermiteSVP.LLL.Code
