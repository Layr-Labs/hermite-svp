import Submission.DataTable

/-! Data word evaluation shard 0 (chunks 0..31). -/
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen
open Riscv

private theorem dataWord_0 : image.dataWord 0 = BitVec.ofNat 64 2686978 := by rw [dataWord_of_bytes 0 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1 : image.dataWord 8 = BitVec.ofNat 64 2752516 := by rw [dataWord_of_bytes 8 (by unfold dataLen; omega)]; rfl
private theorem dataWord_2 : image.dataWord 16 = BitVec.ofNat 64 2818054 := by rw [dataWord_of_bytes 16 (by unfold dataLen; omega)]; rfl
private theorem dataWord_3 : image.dataWord 24 = BitVec.ofNat 64 2949128 := by rw [dataWord_of_bytes 24 (by unfold dataLen; omega)]; rfl
private theorem dataWord_4 : image.dataWord 32 = BitVec.ofNat 64 3080202 := by rw [dataWord_of_bytes 32 (by unfold dataLen; omega)]; rfl
private theorem dataWord_5 : image.dataWord 40 = BitVec.ofNat 64 3276812 := by rw [dataWord_of_bytes 40 (by unfold dataLen; omega)]; rfl
private theorem dataWord_6 : image.dataWord 48 = BitVec.ofNat 64 3473423 := by rw [dataWord_of_bytes 48 (by unfold dataLen; omega)]; rfl
private theorem dataWord_7 : image.dataWord 56 = BitVec.ofNat 64 3735569 := by rw [dataWord_of_bytes 56 (by unfold dataLen; omega)]; rfl
private theorem dataWord_8 : image.dataWord 64 = BitVec.ofNat 64 4063252 := by rw [dataWord_of_bytes 64 (by unfold dataLen; omega)]; rfl
private theorem dataWord_9 : image.dataWord 72 = BitVec.ofNat 64 4390935 := by rw [dataWord_of_bytes 72 (by unfold dataLen; omega)]; rfl
private theorem dataWord_10 : image.dataWord 80 = BitVec.ofNat 64 4784156 := by rw [dataWord_of_bytes 80 (by unfold dataLen; omega)]; rfl
private theorem dataWord_11 : image.dataWord 88 = BitVec.ofNat 64 5242913 := by rw [dataWord_of_bytes 88 (by unfold dataLen; omega)]; rfl
private theorem dataWord_12 : image.dataWord 96 = BitVec.ofNat 64 5832744 := by rw [dataWord_of_bytes 96 (by unfold dataLen; omega)]; rfl
private theorem dataWord_13 : image.dataWord 104 = BitVec.ofNat 64 6488111 := by rw [dataWord_of_bytes 104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_14 : image.dataWord 112 = BitVec.ofNat 64 7274552 := by rw [dataWord_of_bytes 112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_15 : image.dataWord 120 = BitVec.ofNat 64 8192064 := by rw [dataWord_of_bytes 120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_16 : image.dataWord 128 = BitVec.ofNat 64 9240650 := by rw [dataWord_of_bytes 128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_17 : image.dataWord 136 = BitVec.ofNat 64 10485845 := by rw [dataWord_of_bytes 136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_18 : image.dataWord 144 = BitVec.ofNat 64 11927650 := by rw [dataWord_of_bytes 144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_19 : image.dataWord 152 = BitVec.ofNat 64 13566064 := by rw [dataWord_of_bytes 152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_20 : image.dataWord 160 = BitVec.ofNat 64 15401089 := by rw [dataWord_of_bytes 160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_21 : image.dataWord 168 = BitVec.ofNat 64 17563795 := by rw [dataWord_of_bytes 168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_22 : image.dataWord 176 = BitVec.ofNat 64 19988649 := by rw [dataWord_of_bytes 176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_23 : image.dataWord 184 = BitVec.ofNat 64 22806721 := by rw [dataWord_of_bytes 184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_24 : image.dataWord 192 = BitVec.ofNat 64 26018011 := by rw [dataWord_of_bytes 192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_25 : image.dataWord 200 = BitVec.ofNat 64 29622521 := by rw [dataWord_of_bytes 200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_26 : image.dataWord 208 = BitVec.ofNat 64 33751325 := by rw [dataWord_of_bytes 208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_27 : image.dataWord 216 = BitVec.ofNat 64 38469956 := by rw [dataWord_of_bytes 216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_28 : image.dataWord 224 = BitVec.ofNat 64 43778419 := by rw [dataWord_of_bytes 224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_29 : image.dataWord 232 = BitVec.ofNat 64 49873319 := by rw [dataWord_of_bytes 232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_30 : image.dataWord 240 = BitVec.ofNat 64 56820195 := by rw [dataWord_of_bytes 240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_31 : image.dataWord 248 = BitVec.ofNat 64 64750119 := by rw [dataWord_of_bytes 248 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_0 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (0 + r)) = BitVec.ofNat 64 (dataTableWords.getD (0 + r) 0) := by
  match r with
  | 0 => exact dataWord_0
  | 1 => exact dataWord_1
  | 2 => exact dataWord_2
  | 3 => exact dataWord_3
  | 4 => exact dataWord_4
  | 5 => exact dataWord_5
  | 6 => exact dataWord_6
  | 7 => exact dataWord_7
  | 8 => exact dataWord_8
  | 9 => exact dataWord_9
  | 10 => exact dataWord_10
  | 11 => exact dataWord_11
  | 12 => exact dataWord_12
  | 13 => exact dataWord_13
  | 14 => exact dataWord_14
  | 15 => exact dataWord_15
  | 16 => exact dataWord_16
  | 17 => exact dataWord_17
  | 18 => exact dataWord_18
  | 19 => exact dataWord_19
  | 20 => exact dataWord_20
  | 21 => exact dataWord_21
  | 22 => exact dataWord_22
  | 23 => exact dataWord_23
  | 24 => exact dataWord_24
  | 25 => exact dataWord_25
  | 26 => exact dataWord_26
  | 27 => exact dataWord_27
  | 28 => exact dataWord_28
  | 29 => exact dataWord_29
  | 30 => exact dataWord_30
  | 31 => exact dataWord_31
  | _ + 32 => omega

private theorem dataWord_32 : image.dataWord 256 = BitVec.ofNat 64 73794167 := by rw [dataWord_of_bytes 256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_33 : image.dataWord 264 = BitVec.ofNat 64 84148957 := by rw [dataWord_of_bytes 264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_34 : image.dataWord 272 = BitVec.ofNat 64 96207689 := by rw [dataWord_of_bytes 272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_35 : image.dataWord 280 = BitVec.ofNat 64 110035912 := by rw [dataWord_of_bytes 280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_36 : image.dataWord 288 = BitVec.ofNat 64 125895778 := by rw [dataWord_of_bytes 288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_37 : image.dataWord 296 = BitVec.ofNat 64 144311583 := by rw [dataWord_of_bytes 296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_38 : image.dataWord 304 = BitVec.ofNat 64 165807623 := by rw [dataWord_of_bytes 304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_39 : image.dataWord 312 = BitVec.ofNat 64 191104812 := by rw [dataWord_of_bytes 312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_40 : image.dataWord 320 = BitVec.ofNat 64 221186244 := by rw [dataWord_of_bytes 320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_41 : image.dataWord 328 = BitVec.ofNat 64 1327253 := by rw [dataWord_of_bytes 328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_42 : image.dataWord 336 = BitVec.ofNat 64 5640112551889061 := by rw [dataWord_of_bytes 336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_43 : image.dataWord 344 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_44 : image.dataWord 352 = BitVec.ofNat 64 1313191 := by rw [dataWord_of_bytes 352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_45 : image.dataWord 360 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_46 : image.dataWord 368 = BitVec.ofNat 64 5640112551889061 := by rw [dataWord_of_bytes 368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_47 : image.dataWord 376 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_48 : image.dataWord 384 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_49 : image.dataWord 392 = BitVec.ofNat 64 1313191 := by rw [dataWord_of_bytes 392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_50 : image.dataWord 400 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_51 : image.dataWord 408 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_52 : image.dataWord 416 = BitVec.ofNat 64 5640112551889061 := by rw [dataWord_of_bytes 416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_53 : image.dataWord 424 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_54 : image.dataWord 432 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_55 : image.dataWord 440 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_56 : image.dataWord 448 = BitVec.ofNat 64 86061287718 := by rw [dataWord_of_bytes 448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_57 : image.dataWord 456 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_58 : image.dataWord 464 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_59 : image.dataWord 472 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_60 : image.dataWord 480 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_61 : image.dataWord 488 = BitVec.ofNat 64 20 := by rw [dataWord_of_bytes 488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_62 : image.dataWord 496 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_63 : image.dataWord 504 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 504 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_1 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (32 + r)) = BitVec.ofNat 64 (dataTableWords.getD (32 + r) 0) := by
  match r with
  | 0 => exact dataWord_32
  | 1 => exact dataWord_33
  | 2 => exact dataWord_34
  | 3 => exact dataWord_35
  | 4 => exact dataWord_36
  | 5 => exact dataWord_37
  | 6 => exact dataWord_38
  | 7 => exact dataWord_39
  | 8 => exact dataWord_40
  | 9 => exact dataWord_41
  | 10 => exact dataWord_42
  | 11 => exact dataWord_43
  | 12 => exact dataWord_44
  | 13 => exact dataWord_45
  | 14 => exact dataWord_46
  | 15 => exact dataWord_47
  | 16 => exact dataWord_48
  | 17 => exact dataWord_49
  | 18 => exact dataWord_50
  | 19 => exact dataWord_51
  | 20 => exact dataWord_52
  | 21 => exact dataWord_53
  | 22 => exact dataWord_54
  | 23 => exact dataWord_55
  | 24 => exact dataWord_56
  | 25 => exact dataWord_57
  | 26 => exact dataWord_58
  | 27 => exact dataWord_59
  | 28 => exact dataWord_60
  | 29 => exact dataWord_61
  | 30 => exact dataWord_62
  | 31 => exact dataWord_63
  | _ + 32 => omega

private theorem dataWord_64 : image.dataWord 512 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_65 : image.dataWord 520 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_66 : image.dataWord 528 = BitVec.ofNat 64 5640112551889061 := by rw [dataWord_of_bytes 528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_67 : image.dataWord 536 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_68 : image.dataWord 544 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_69 : image.dataWord 552 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_70 : image.dataWord 560 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_71 : image.dataWord 568 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_72 : image.dataWord 576 = BitVec.ofNat 64 86982855208 := by rw [dataWord_of_bytes 576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_73 : image.dataWord 584 = BitVec.ofNat 64 78250683477022530 := by rw [dataWord_of_bytes 584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_74 : image.dataWord 592 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_75 : image.dataWord 600 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_76 : image.dataWord 608 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_77 : image.dataWord 616 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_78 : image.dataWord 624 = BitVec.ofNat 64 804467204575201703 := by rw [dataWord_of_bytes 624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_79 : image.dataWord 632 = BitVec.ofNat 64 5700509320495511 := by rw [dataWord_of_bytes 632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_80 : image.dataWord 640 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_81 : image.dataWord 648 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_82 : image.dataWord 656 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_83 : image.dataWord 664 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_84 : image.dataWord 672 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_85 : image.dataWord 680 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_86 : image.dataWord 688 = BitVec.ofNat 64 4798940657100852268 := by rw [dataWord_of_bytes 688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_87 : image.dataWord 696 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_88 : image.dataWord 704 = BitVec.ofNat 64 20 := by rw [dataWord_of_bytes 704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_89 : image.dataWord 712 = BitVec.ofNat 64 78250683477022788 := by rw [dataWord_of_bytes 712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_90 : image.dataWord 720 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_91 : image.dataWord 728 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_92 : image.dataWord 736 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_93 : image.dataWord 744 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_94 : image.dataWord 752 = BitVec.ofNat 64 804467204575201703 := by rw [dataWord_of_bytes 752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_95 : image.dataWord 760 = BitVec.ofNat 64 949710508794842027 := by rw [dataWord_of_bytes 760 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_2 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (64 + r)) = BitVec.ofNat 64 (dataTableWords.getD (64 + r) 0) := by
  match r with
  | 0 => exact dataWord_64
  | 1 => exact dataWord_65
  | 2 => exact dataWord_66
  | 3 => exact dataWord_67
  | 4 => exact dataWord_68
  | 5 => exact dataWord_69
  | 6 => exact dataWord_70
  | 7 => exact dataWord_71
  | 8 => exact dataWord_72
  | 9 => exact dataWord_73
  | 10 => exact dataWord_74
  | 11 => exact dataWord_75
  | 12 => exact dataWord_76
  | 13 => exact dataWord_77
  | 14 => exact dataWord_78
  | 15 => exact dataWord_79
  | 16 => exact dataWord_80
  | 17 => exact dataWord_81
  | 18 => exact dataWord_82
  | 19 => exact dataWord_83
  | 20 => exact dataWord_84
  | 21 => exact dataWord_85
  | 22 => exact dataWord_86
  | 23 => exact dataWord_87
  | 24 => exact dataWord_88
  | 25 => exact dataWord_89
  | 26 => exact dataWord_90
  | 27 => exact dataWord_91
  | 28 => exact dataWord_92
  | 29 => exact dataWord_93
  | 30 => exact dataWord_94
  | 31 => exact dataWord_95
  | _ + 32 => omega

private theorem dataWord_96 : image.dataWord 768 = BitVec.ofNat 64 4907873135265582511 := by rw [dataWord_of_bytes 768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_97 : image.dataWord 776 = BitVec.ofNat 64 4762629831967523739 := by rw [dataWord_of_bytes 776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_98 : image.dataWord 784 = BitVec.ofNat 64 5700509320495511 := by rw [dataWord_of_bytes 784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_99 : image.dataWord 792 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_100 : image.dataWord 800 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_101 : image.dataWord 808 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_102 : image.dataWord 816 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_103 : image.dataWord 824 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_104 : image.dataWord 832 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_105 : image.dataWord 840 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_106 : image.dataWord 848 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_107 : image.dataWord 856 = BitVec.ofNat 64 5016805614351880244 := by rw [dataWord_of_bytes 856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_108 : image.dataWord 864 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_109 : image.dataWord 872 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_110 : image.dataWord 880 = BitVec.ofNat 64 86982869270 := by rw [dataWord_of_bytes 880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_111 : image.dataWord 888 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_112 : image.dataWord 896 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_113 : image.dataWord 904 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_114 : image.dataWord 912 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_115 : image.dataWord 920 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_116 : image.dataWord 928 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_117 : image.dataWord 936 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_118 : image.dataWord 944 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_119 : image.dataWord 952 = BitVec.ofNat 64 5161988521802928180 := by rw [dataWord_of_bytes 952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_120 : image.dataWord 960 = BitVec.ofNat 64 41939858614208290 := by rw [dataWord_of_bytes 960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_121 : image.dataWord 968 = BitVec.ofNat 64 5053041084038840598 := by rw [dataWord_of_bytes 968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_122 : image.dataWord 976 = BitVec.ofNat 64 4907873136187164063 := by rw [dataWord_of_bytes 976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_123 : image.dataWord 984 = BitVec.ofNat 64 4762629831967523739 := by rw [dataWord_of_bytes 984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_124 : image.dataWord 992 = BitVec.ofNat 64 5700509320495511 := by rw [dataWord_of_bytes 992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_125 : image.dataWord 1000 = BitVec.ofNat 64 6360306178383567303 := by rw [dataWord_of_bytes 1000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_126 : image.dataWord 1008 = BitVec.ofNat 64 6215062874163926979 := by rw [dataWord_of_bytes 1008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_127 : image.dataWord 1016 = BitVec.ofNat 64 6069819569944286655 := by rw [dataWord_of_bytes 1016 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_3 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (96 + r)) = BitVec.ofNat 64 (dataTableWords.getD (96 + r) 0) := by
  match r with
  | 0 => exact dataWord_96
  | 1 => exact dataWord_97
  | 2 => exact dataWord_98
  | 3 => exact dataWord_99
  | 4 => exact dataWord_100
  | 5 => exact dataWord_101
  | 6 => exact dataWord_102
  | 7 => exact dataWord_103
  | 8 => exact dataWord_104
  | 9 => exact dataWord_105
  | 10 => exact dataWord_106
  | 11 => exact dataWord_107
  | 12 => exact dataWord_108
  | 13 => exact dataWord_109
  | 14 => exact dataWord_110
  | 15 => exact dataWord_111
  | 16 => exact dataWord_112
  | 17 => exact dataWord_113
  | 18 => exact dataWord_114
  | 19 => exact dataWord_115
  | 20 => exact dataWord_116
  | 21 => exact dataWord_117
  | 22 => exact dataWord_118
  | 23 => exact dataWord_119
  | 24 => exact dataWord_120
  | 25 => exact dataWord_121
  | 26 => exact dataWord_122
  | 27 => exact dataWord_123
  | 28 => exact dataWord_124
  | 29 => exact dataWord_125
  | 30 => exact dataWord_126
  | 31 => exact dataWord_127
  | _ + 32 => omega

private theorem dataWord_128 : image.dataWord 1024 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 1024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_129 : image.dataWord 1032 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 1032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_130 : image.dataWord 1040 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 1040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_131 : image.dataWord 1048 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 1048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_132 : image.dataWord 1056 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 1056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_133 : image.dataWord 1064 = BitVec.ofNat 64 5270981395814697383 := by rw [dataWord_of_bytes 1064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_134 : image.dataWord 1072 = BitVec.ofNat 64 5125738092516624549 := by rw [dataWord_of_bytes 1072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_135 : image.dataWord 1080 = BitVec.ofNat 64 4980494788296984225 := by rw [dataWord_of_bytes 1080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_136 : image.dataWord 1088 = BitVec.ofNat 64 4835251484077343901 := by rw [dataWord_of_bytes 1088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_137 : image.dataWord 1096 = BitVec.ofNat 64 4690008179857703577 := by rw [dataWord_of_bytes 1096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_138 : image.dataWord 1104 = BitVec.ofNat 64 4617326131900858517 := by rw [dataWord_of_bytes 1104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_139 : image.dataWord 1112 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_140 : image.dataWord 1120 = BitVec.ofNat 64 5640113473456551 := by rw [dataWord_of_bytes 1120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_141 : image.dataWord 1128 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 1128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_142 : image.dataWord 1136 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 1136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_143 : image.dataWord 1144 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 1144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_144 : image.dataWord 1152 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 1152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_145 : image.dataWord 1160 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 1160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_146 : image.dataWord 1168 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 1168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_147 : image.dataWord 1176 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 1176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_148 : image.dataWord 1184 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 1184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_149 : image.dataWord 1192 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 1192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_150 : image.dataWord 1200 = BitVec.ofNat 64 1349129595398866980 := by rw [dataWord_of_bytes 1200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_151 : image.dataWord 1208 = BitVec.ofNat 64 78250683477005114 := by rw [dataWord_of_bytes 1208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_152 : image.dataWord 1216 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 1216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_153 : image.dataWord 1224 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 1224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_154 : image.dataWord 1232 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 1232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_155 : image.dataWord 1240 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 1240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_156 : image.dataWord 1248 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_157 : image.dataWord 1256 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_158 : image.dataWord 1264 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_159 : image.dataWord 1272 = BitVec.ofNat 64 1313191 := by rw [dataWord_of_bytes 1272 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_4 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (128 + r)) = BitVec.ofNat 64 (dataTableWords.getD (128 + r) 0) := by
  match r with
  | 0 => exact dataWord_128
  | 1 => exact dataWord_129
  | 2 => exact dataWord_130
  | 3 => exact dataWord_131
  | 4 => exact dataWord_132
  | 5 => exact dataWord_133
  | 6 => exact dataWord_134
  | 7 => exact dataWord_135
  | 8 => exact dataWord_136
  | 9 => exact dataWord_137
  | 10 => exact dataWord_138
  | 11 => exact dataWord_139
  | 12 => exact dataWord_140
  | 13 => exact dataWord_141
  | 14 => exact dataWord_142
  | 15 => exact dataWord_143
  | 16 => exact dataWord_144
  | 17 => exact dataWord_145
  | 18 => exact dataWord_146
  | 19 => exact dataWord_147
  | 20 => exact dataWord_148
  | 21 => exact dataWord_149
  | 22 => exact dataWord_150
  | 23 => exact dataWord_151
  | 24 => exact dataWord_152
  | 25 => exact dataWord_153
  | 26 => exact dataWord_154
  | 27 => exact dataWord_155
  | 28 => exact dataWord_156
  | 29 => exact dataWord_157
  | 30 => exact dataWord_158
  | 31 => exact dataWord_159
  | _ + 32 => omega

private theorem dataWord_160 : image.dataWord 1280 = BitVec.ofNat 64 6541761127743029268 := by rw [dataWord_of_bytes 1280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_161 : image.dataWord 1288 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 1288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_162 : image.dataWord 1296 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 1296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_163 : image.dataWord 1304 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 1304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_164 : image.dataWord 1312 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 1312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_165 : image.dataWord 1320 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 1320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_166 : image.dataWord 1328 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 1328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_167 : image.dataWord 1336 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 1336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_168 : image.dataWord 1344 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 1344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_169 : image.dataWord 1352 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 1352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_170 : image.dataWord 1360 = BitVec.ofNat 64 1203946687947819044 := by rw [dataWord_of_bytes 1360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_171 : image.dataWord 1368 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 1368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_172 : image.dataWord 1376 = BitVec.ofNat 64 5234670570681340730 := by rw [dataWord_of_bytes 1376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_173 : image.dataWord 1384 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 1384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_174 : image.dataWord 1392 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 1392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_175 : image.dataWord 1400 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 1400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_176 : image.dataWord 1408 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 1408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_177 : image.dataWord 1416 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 1416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_178 : image.dataWord 1424 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 1424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_179 : image.dataWord 1432 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 1432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_180 : image.dataWord 1440 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 1440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_181 : image.dataWord 1448 = BitVec.ofNat 64 20 := by rw [dataWord_of_bytes 1448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_182 : image.dataWord 1456 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 1456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_183 : image.dataWord 1464 = BitVec.ofNat 64 187280680379089432 := by rw [dataWord_of_bytes 1464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_184 : image.dataWord 1472 = BitVec.ofNat 64 259900116251968282 := by rw [dataWord_of_bytes 1472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_185 : image.dataWord 1480 = BitVec.ofNat 64 332519552124847132 := by rw [dataWord_of_bytes 1480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_186 : image.dataWord 1488 = BitVec.ofNat 64 405138987997725982 := by rw [dataWord_of_bytes 1488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_187 : image.dataWord 1496 = BitVec.ofNat 64 477758423870604832 := by rw [dataWord_of_bytes 1496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_188 : image.dataWord 1504 = BitVec.ofNat 64 550377859743483682 := by rw [dataWord_of_bytes 1504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_189 : image.dataWord 1512 = BitVec.ofNat 64 622997295616362532 := by rw [dataWord_of_bytes 1512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_190 : image.dataWord 1520 = BitVec.ofNat 64 695616731489241382 := by rw [dataWord_of_bytes 1520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_191 : image.dataWord 1528 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 1528 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_5 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (160 + r)) = BitVec.ofNat 64 (dataTableWords.getD (160 + r) 0) := by
  match r with
  | 0 => exact dataWord_160
  | 1 => exact dataWord_161
  | 2 => exact dataWord_162
  | 3 => exact dataWord_163
  | 4 => exact dataWord_164
  | 5 => exact dataWord_165
  | 6 => exact dataWord_166
  | 7 => exact dataWord_167
  | 8 => exact dataWord_168
  | 9 => exact dataWord_169
  | 10 => exact dataWord_170
  | 11 => exact dataWord_171
  | 12 => exact dataWord_172
  | 13 => exact dataWord_173
  | 14 => exact dataWord_174
  | 15 => exact dataWord_175
  | 16 => exact dataWord_176
  | 17 => exact dataWord_177
  | 18 => exact dataWord_178
  | 19 => exact dataWord_179
  | 20 => exact dataWord_180
  | 21 => exact dataWord_181
  | 22 => exact dataWord_182
  | 23 => exact dataWord_183
  | 24 => exact dataWord_184
  | 25 => exact dataWord_185
  | 26 => exact dataWord_186
  | 27 => exact dataWord_187
  | 28 => exact dataWord_188
  | 29 => exact dataWord_189
  | 30 => exact dataWord_190
  | 31 => exact dataWord_191
  | _ + 32 => omega

private theorem dataWord_192 : image.dataWord 1536 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 1536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_193 : image.dataWord 1544 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 1544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_194 : image.dataWord 1552 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 1552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_195 : image.dataWord 1560 = BitVec.ofNat 64 5307231826022568504 := by rw [dataWord_of_bytes 1560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_196 : image.dataWord 1568 = BitVec.ofNat 64 5650640598930234 := by rw [dataWord_of_bytes 1568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_197 : image.dataWord 1576 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 1576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_198 : image.dataWord 1584 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 1584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_199 : image.dataWord 1592 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 1592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_200 : image.dataWord 1600 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 1600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_201 : image.dataWord 1608 = BitVec.ofNat 64 4617326130979276965 := by rw [dataWord_of_bytes 1608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_202 : image.dataWord 1616 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_203 : image.dataWord 1624 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_204 : image.dataWord 1632 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_205 : image.dataWord 1640 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_206 : image.dataWord 1648 = BitVec.ofNat 64 1313191 := by rw [dataWord_of_bytes 1648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_207 : image.dataWord 1656 = BitVec.ofNat 64 41939858960833483 := by rw [dataWord_of_bytes 1656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_208 : image.dataWord 1664 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 1664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_209 : image.dataWord 1672 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 1672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_210 : image.dataWord 1680 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 1680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_211 : image.dataWord 1688 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 1688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_212 : image.dataWord 1696 = BitVec.ofNat 64 768156378520291622 := by rw [dataWord_of_bytes 1696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_213 : image.dataWord 1704 = BitVec.ofNat 64 4653697353802779434 := by rw [dataWord_of_bytes 1704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_214 : image.dataWord 1712 = BitVec.ofNat 64 6469238656548290580 := by rw [dataWord_of_bytes 1712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_215 : image.dataWord 1720 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 1720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_216 : image.dataWord 1728 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 1728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_217 : image.dataWord 1736 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 1736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_218 : image.dataWord 1744 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 1744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_219 : image.dataWord 1752 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 1752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_220 : image.dataWord 1760 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 1760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_221 : image.dataWord 1768 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 1768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_222 : image.dataWord 1776 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 1776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_223 : image.dataWord 1784 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 1784 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_6 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (192 + r)) = BitVec.ofNat 64 (dataTableWords.getD (192 + r) 0) := by
  match r with
  | 0 => exact dataWord_192
  | 1 => exact dataWord_193
  | 2 => exact dataWord_194
  | 3 => exact dataWord_195
  | 4 => exact dataWord_196
  | 5 => exact dataWord_197
  | 6 => exact dataWord_198
  | 7 => exact dataWord_199
  | 8 => exact dataWord_200
  | 9 => exact dataWord_201
  | 10 => exact dataWord_202
  | 11 => exact dataWord_203
  | 12 => exact dataWord_204
  | 13 => exact dataWord_205
  | 14 => exact dataWord_206
  | 15 => exact dataWord_207
  | 16 => exact dataWord_208
  | 17 => exact dataWord_209
  | 18 => exact dataWord_210
  | 19 => exact dataWord_211
  | 20 => exact dataWord_212
  | 21 => exact dataWord_213
  | 22 => exact dataWord_214
  | 23 => exact dataWord_215
  | 24 => exact dataWord_216
  | 25 => exact dataWord_217
  | 26 => exact dataWord_218
  | 27 => exact dataWord_219
  | 28 => exact dataWord_220
  | 29 => exact dataWord_221
  | 30 => exact dataWord_222
  | 31 => exact dataWord_223
  | _ + 32 => omega

private theorem dataWord_224 : image.dataWord 1792 = BitVec.ofNat 64 5650640598930234 := by rw [dataWord_of_bytes 1792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_225 : image.dataWord 1800 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 1800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_226 : image.dataWord 1808 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 1808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_227 : image.dataWord 1816 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 1816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_228 : image.dataWord 1824 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 1824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_229 : image.dataWord 1832 = BitVec.ofNat 64 4617326130979276965 := by rw [dataWord_of_bytes 1832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_230 : image.dataWord 1840 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_231 : image.dataWord 1848 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_232 : image.dataWord 1856 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_233 : image.dataWord 1864 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 1864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_234 : image.dataWord 1872 = BitVec.ofNat 64 5640113473456551 := by rw [dataWord_of_bytes 1872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_235 : image.dataWord 1880 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 1880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_236 : image.dataWord 1888 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 1888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_237 : image.dataWord 1896 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 1896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_238 : image.dataWord 1904 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 1904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_239 : image.dataWord 1912 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 1912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_240 : image.dataWord 1920 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 1920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_241 : image.dataWord 1928 = BitVec.ofNat 64 4871501913363647532 := by rw [dataWord_of_bytes 1928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_242 : image.dataWord 1936 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 1936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_243 : image.dataWord 1944 = BitVec.ofNat 64 6650761205446426902 := by rw [dataWord_of_bytes 1944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_244 : image.dataWord 1952 = BitVec.ofNat 64 6505549482603207627 := by rw [dataWord_of_bytes 1952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_245 : image.dataWord 1960 = BitVec.ofNat 64 6360306178383567303 := by rw [dataWord_of_bytes 1960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_246 : image.dataWord 1968 = BitVec.ofNat 64 6215062874163926979 := by rw [dataWord_of_bytes 1968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_247 : image.dataWord 1976 = BitVec.ofNat 64 6069819569944286655 := by rw [dataWord_of_bytes 1976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_248 : image.dataWord 1984 = BitVec.ofNat 64 2039095687210750907 := by rw [dataWord_of_bytes 1984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_249 : image.dataWord 1992 = BitVec.ofNat 64 5924576265724632268 := by rw [dataWord_of_bytes 1992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_250 : image.dataWord 2000 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 2000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_251 : image.dataWord 2008 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 2008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_252 : image.dataWord 2016 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 2016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_253 : image.dataWord 2024 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 2024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_254 : image.dataWord 2032 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 2032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_255 : image.dataWord 2040 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 2040 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_7 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (224 + r)) = BitVec.ofNat 64 (dataTableWords.getD (224 + r) 0) := by
  match r with
  | 0 => exact dataWord_224
  | 1 => exact dataWord_225
  | 2 => exact dataWord_226
  | 3 => exact dataWord_227
  | 4 => exact dataWord_228
  | 5 => exact dataWord_229
  | 6 => exact dataWord_230
  | 7 => exact dataWord_231
  | 8 => exact dataWord_232
  | 9 => exact dataWord_233
  | 10 => exact dataWord_234
  | 11 => exact dataWord_235
  | 12 => exact dataWord_236
  | 13 => exact dataWord_237
  | 14 => exact dataWord_238
  | 15 => exact dataWord_239
  | 16 => exact dataWord_240
  | 17 => exact dataWord_241
  | 18 => exact dataWord_242
  | 19 => exact dataWord_243
  | 20 => exact dataWord_244
  | 21 => exact dataWord_245
  | 22 => exact dataWord_246
  | 23 => exact dataWord_247
  | 24 => exact dataWord_248
  | 25 => exact dataWord_249
  | 26 => exact dataWord_250
  | 27 => exact dataWord_251
  | 28 => exact dataWord_252
  | 29 => exact dataWord_253
  | 30 => exact dataWord_254
  | 31 => exact dataWord_255
  | _ + 32 => omega

private theorem dataWord_256 : image.dataWord 2048 = BitVec.ofNat 64 41939857751820711 := by rw [dataWord_of_bytes 2048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_257 : image.dataWord 2056 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 2056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_258 : image.dataWord 2064 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 2064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_259 : image.dataWord 2072 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 2072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_260 : image.dataWord 2080 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 2080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_261 : image.dataWord 2088 = BitVec.ofNat 64 695595122257496358 := by rw [dataWord_of_bytes 2088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_262 : image.dataWord 2096 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_263 : image.dataWord 2104 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_264 : image.dataWord 2112 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_265 : image.dataWord 2120 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_266 : image.dataWord 2128 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_267 : image.dataWord 2136 = BitVec.ofNat 64 20 := by rw [dataWord_of_bytes 2136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_268 : image.dataWord 2144 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 2144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_269 : image.dataWord 2152 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 2152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_270 : image.dataWord 2160 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 2160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_271 : image.dataWord 2168 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 2168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_272 : image.dataWord 2176 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 2176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_273 : image.dataWord 2184 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 2184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_274 : image.dataWord 2192 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 2192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_275 : image.dataWord 2200 = BitVec.ofNat 64 4944183961320492592 := by rw [dataWord_of_bytes 2200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_276 : image.dataWord 2208 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 2208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_277 : image.dataWord 2216 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 2216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_278 : image.dataWord 2224 = BitVec.ofNat 64 6614481960767930388 := by rw [dataWord_of_bytes 2224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_279 : image.dataWord 2232 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 2232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_280 : image.dataWord 2240 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 2240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_281 : image.dataWord 2248 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 2248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_282 : image.dataWord 2256 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 2256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_283 : image.dataWord 2264 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 2264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_284 : image.dataWord 2272 = BitVec.ofNat 64 2075346116497054538 := by rw [dataWord_of_bytes 2272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_285 : image.dataWord 2280 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 2280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_286 : image.dataWord 2288 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 2288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_287 : image.dataWord 2296 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 2296 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_8 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (256 + r)) = BitVec.ofNat 64 (dataTableWords.getD (256 + r) 0) := by
  match r with
  | 0 => exact dataWord_256
  | 1 => exact dataWord_257
  | 2 => exact dataWord_258
  | 3 => exact dataWord_259
  | 4 => exact dataWord_260
  | 5 => exact dataWord_261
  | 6 => exact dataWord_262
  | 7 => exact dataWord_263
  | 8 => exact dataWord_264
  | 9 => exact dataWord_265
  | 10 => exact dataWord_266
  | 11 => exact dataWord_267
  | 12 => exact dataWord_268
  | 13 => exact dataWord_269
  | 14 => exact dataWord_270
  | 15 => exact dataWord_271
  | 16 => exact dataWord_272
  | 17 => exact dataWord_273
  | 18 => exact dataWord_274
  | 19 => exact dataWord_275
  | 20 => exact dataWord_276
  | 21 => exact dataWord_277
  | 22 => exact dataWord_278
  | 23 => exact dataWord_279
  | 24 => exact dataWord_280
  | 25 => exact dataWord_281
  | 26 => exact dataWord_282
  | 27 => exact dataWord_283
  | 28 => exact dataWord_284
  | 29 => exact dataWord_285
  | 30 => exact dataWord_286
  | 31 => exact dataWord_287
  | _ + 32 => omega

private theorem dataWord_288 : image.dataWord 2304 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 2304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_289 : image.dataWord 2312 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 2312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_290 : image.dataWord 2320 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 2320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_291 : image.dataWord 2328 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 2328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_292 : image.dataWord 2336 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 2336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_293 : image.dataWord 2344 = BitVec.ofNat 64 5234670570681340730 := by rw [dataWord_of_bytes 2344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_294 : image.dataWord 2352 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 2352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_295 : image.dataWord 2360 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 2360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_296 : image.dataWord 2368 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 2368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_297 : image.dataWord 2376 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 2376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_298 : image.dataWord 2384 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_299 : image.dataWord 2392 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_300 : image.dataWord 2400 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_301 : image.dataWord 2408 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_302 : image.dataWord 2416 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_303 : image.dataWord 2424 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_304 : image.dataWord 2432 = BitVec.ofNat 64 86061301780 := by rw [dataWord_of_bytes 2432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_305 : image.dataWord 2440 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 2440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_306 : image.dataWord 2448 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 2448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_307 : image.dataWord 2456 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 2456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_308 : image.dataWord 2464 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 2464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_309 : image.dataWord 2472 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 2472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_310 : image.dataWord 2480 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 2480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_311 : image.dataWord 2488 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 2488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_312 : image.dataWord 2496 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 2496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_313 : image.dataWord 2504 = BitVec.ofNat 64 1639616204759715118 := by rw [dataWord_of_bytes 2504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_314 : image.dataWord 2512 = BitVec.ofNat 64 6650792786822829890 := by rw [dataWord_of_bytes 2512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_315 : image.dataWord 2520 = BitVec.ofNat 64 1821170334112683971 := by rw [dataWord_of_bytes 2520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_316 : image.dataWord 2528 = BitVec.ofNat 64 1966413638332324295 := by rw [dataWord_of_bytes 2528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_317 : image.dataWord 2536 = BitVec.ofNat 64 2111656942551964619 := by rw [dataWord_of_bytes 2536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_318 : image.dataWord 2544 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 2544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_319 : image.dataWord 2552 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 2552 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_9 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (288 + r)) = BitVec.ofNat 64 (dataTableWords.getD (288 + r) 0) := by
  match r with
  | 0 => exact dataWord_288
  | 1 => exact dataWord_289
  | 2 => exact dataWord_290
  | 3 => exact dataWord_291
  | 4 => exact dataWord_292
  | 5 => exact dataWord_293
  | 6 => exact dataWord_294
  | 7 => exact dataWord_295
  | 8 => exact dataWord_296
  | 9 => exact dataWord_297
  | 10 => exact dataWord_298
  | 11 => exact dataWord_299
  | 12 => exact dataWord_300
  | 13 => exact dataWord_301
  | 14 => exact dataWord_302
  | 15 => exact dataWord_303
  | 16 => exact dataWord_304
  | 17 => exact dataWord_305
  | 18 => exact dataWord_306
  | 19 => exact dataWord_307
  | 20 => exact dataWord_308
  | 21 => exact dataWord_309
  | 22 => exact dataWord_310
  | 23 => exact dataWord_311
  | 24 => exact dataWord_312
  | 25 => exact dataWord_313
  | 26 => exact dataWord_314
  | 27 => exact dataWord_315
  | 28 => exact dataWord_316
  | 29 => exact dataWord_317
  | 30 => exact dataWord_318
  | 31 => exact dataWord_319
  | _ + 32 => omega

private theorem dataWord_320 : image.dataWord 2560 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 2560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_321 : image.dataWord 2568 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 2568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_322 : image.dataWord 2576 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 2576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_323 : image.dataWord 2584 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 2584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_324 : image.dataWord 2592 = BitVec.ofNat 64 4871501913363647532 := by rw [dataWord_of_bytes 2592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_325 : image.dataWord 2600 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 2600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_326 : image.dataWord 2608 = BitVec.ofNat 64 5997197917504749846 := by rw [dataWord_of_bytes 2608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_327 : image.dataWord 2616 = BitVec.ofNat 64 5851954613614826169 := by rw [dataWord_of_bytes 2616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_328 : image.dataWord 2624 = BitVec.ofNat 64 5706711309395185845 := by rw [dataWord_of_bytes 2624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_329 : image.dataWord 2632 = BitVec.ofNat 64 5561468005175545521 := by rw [dataWord_of_bytes 2632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_330 : image.dataWord 2640 = BitVec.ofNat 64 5416224700955905197 := by rw [dataWord_of_bytes 2640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_331 : image.dataWord 2648 = BitVec.ofNat 64 5343542652999060137 := by rw [dataWord_of_bytes 2648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_332 : image.dataWord 2656 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 2656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_333 : image.dataWord 2664 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 2664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_334 : image.dataWord 2672 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 2672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_335 : image.dataWord 2680 = BitVec.ofNat 64 41939858673374139 := by rw [dataWord_of_bytes 2680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_336 : image.dataWord 2688 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 2688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_337 : image.dataWord 2696 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 2696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_338 : image.dataWord 2704 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 2704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_339 : image.dataWord 2712 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 2712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_340 : image.dataWord 2720 = BitVec.ofNat 64 695595122257496358 := by rw [dataWord_of_bytes 2720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_341 : image.dataWord 2728 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_342 : image.dataWord 2736 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_343 : image.dataWord 2744 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_344 : image.dataWord 2752 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_345 : image.dataWord 2760 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_346 : image.dataWord 2768 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 2768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_347 : image.dataWord 2776 = BitVec.ofNat 64 20 := by rw [dataWord_of_bytes 2776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_348 : image.dataWord 2784 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 2784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_349 : image.dataWord 2792 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 2792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_350 : image.dataWord 2800 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 2800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_351 : image.dataWord 2808 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 2808 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_10 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (320 + r)) = BitVec.ofNat 64 (dataTableWords.getD (320 + r) 0) := by
  match r with
  | 0 => exact dataWord_320
  | 1 => exact dataWord_321
  | 2 => exact dataWord_322
  | 3 => exact dataWord_323
  | 4 => exact dataWord_324
  | 5 => exact dataWord_325
  | 6 => exact dataWord_326
  | 7 => exact dataWord_327
  | 8 => exact dataWord_328
  | 9 => exact dataWord_329
  | 10 => exact dataWord_330
  | 11 => exact dataWord_331
  | 12 => exact dataWord_332
  | 13 => exact dataWord_333
  | 14 => exact dataWord_334
  | 15 => exact dataWord_335
  | 16 => exact dataWord_336
  | 17 => exact dataWord_337
  | 18 => exact dataWord_338
  | 19 => exact dataWord_339
  | 20 => exact dataWord_340
  | 21 => exact dataWord_341
  | 22 => exact dataWord_342
  | 23 => exact dataWord_343
  | 24 => exact dataWord_344
  | 25 => exact dataWord_345
  | 26 => exact dataWord_346
  | 27 => exact dataWord_347
  | 28 => exact dataWord_348
  | 29 => exact dataWord_349
  | 30 => exact dataWord_350
  | 31 => exact dataWord_351
  | _ + 32 => omega

private theorem dataWord_352 : image.dataWord 2816 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 2816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_353 : image.dataWord 2824 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 2824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_354 : image.dataWord 2832 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 2832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_355 : image.dataWord 2840 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 2840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_356 : image.dataWord 2848 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 2848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_357 : image.dataWord 2856 = BitVec.ofNat 64 1421751247508673080 := by rw [dataWord_of_bytes 2856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_358 : image.dataWord 2864 = BitVec.ofNat 64 6759703102618145852 := by rw [dataWord_of_bytes 2864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_359 : image.dataWord 2872 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 2872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_360 : image.dataWord 2880 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 2880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_361 : image.dataWord 2888 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 2888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_362 : image.dataWord 2896 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 2896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_363 : image.dataWord 2904 = BitVec.ofNat 64 6033508743889376574 := by rw [dataWord_of_bytes 2904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_364 : image.dataWord 2912 = BitVec.ofNat 64 6033448348042337614 := by rw [dataWord_of_bytes 2912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_365 : image.dataWord 2920 = BitVec.ofNat 64 6033448348042337614 := by rw [dataWord_of_bytes 2920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_366 : image.dataWord 2928 = BitVec.ofNat 64 41939858834005326 := by rw [dataWord_of_bytes 2928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_367 : image.dataWord 2936 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 2936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_368 : image.dataWord 2944 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 2944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_369 : image.dataWord 2952 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 2952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_370 : image.dataWord 2960 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 2960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_371 : image.dataWord 2968 = BitVec.ofNat 64 768156378520291622 := by rw [dataWord_of_bytes 2968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_372 : image.dataWord 2976 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 2976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_373 : image.dataWord 2984 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 2984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_374 : image.dataWord 2992 = BitVec.ofNat 64 5997176309524283670 := by rw [dataWord_of_bytes 2992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_375 : image.dataWord 3000 = BitVec.ofNat 64 5851954613614826169 := by rw [dataWord_of_bytes 3000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_376 : image.dataWord 3008 = BitVec.ofNat 64 5706711309395185845 := by rw [dataWord_of_bytes 3008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_377 : image.dataWord 3016 = BitVec.ofNat 64 5561468005175545521 := by rw [dataWord_of_bytes 3016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_378 : image.dataWord 3024 = BitVec.ofNat 64 5416224700955905197 := by rw [dataWord_of_bytes 3024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_379 : image.dataWord 3032 = BitVec.ofNat 64 1385500818222369449 := by rw [dataWord_of_bytes 3032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_380 : image.dataWord 3040 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 3040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_381 : image.dataWord 3048 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 3048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_382 : image.dataWord 3056 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 3056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_383 : image.dataWord 3064 = BitVec.ofNat 64 1385500817300801959 := by rw [dataWord_of_bytes 3064 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_11 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (352 + r)) = BitVec.ofNat 64 (dataTableWords.getD (352 + r) 0) := by
  match r with
  | 0 => exact dataWord_352
  | 1 => exact dataWord_353
  | 2 => exact dataWord_354
  | 3 => exact dataWord_355
  | 4 => exact dataWord_356
  | 5 => exact dataWord_357
  | 6 => exact dataWord_358
  | 7 => exact dataWord_359
  | 8 => exact dataWord_360
  | 9 => exact dataWord_361
  | 10 => exact dataWord_362
  | 11 => exact dataWord_363
  | 12 => exact dataWord_364
  | 13 => exact dataWord_365
  | 14 => exact dataWord_366
  | 15 => exact dataWord_367
  | 16 => exact dataWord_368
  | 17 => exact dataWord_369
  | 18 => exact dataWord_370
  | 19 => exact dataWord_371
  | 20 => exact dataWord_372
  | 21 => exact dataWord_373
  | 22 => exact dataWord_374
  | 23 => exact dataWord_375
  | 24 => exact dataWord_376
  | 25 => exact dataWord_377
  | 26 => exact dataWord_378
  | 27 => exact dataWord_379
  | 28 => exact dataWord_380
  | 29 => exact dataWord_381
  | 30 => exact dataWord_382
  | 31 => exact dataWord_383
  | _ + 32 => omega

private theorem dataWord_384 : image.dataWord 3072 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 3072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_385 : image.dataWord 3080 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 3080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_386 : image.dataWord 3088 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 3088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_387 : image.dataWord 3096 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 3096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_388 : image.dataWord 3104 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 3104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_389 : image.dataWord 3112 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_390 : image.dataWord 3120 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_391 : image.dataWord 3128 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_392 : image.dataWord 3136 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_393 : image.dataWord 3144 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_394 : image.dataWord 3152 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_395 : image.dataWord 3160 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_396 : image.dataWord 3168 = BitVec.ofNat 64 20 := by rw [dataWord_of_bytes 3168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_397 : image.dataWord 3176 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 3176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_398 : image.dataWord 3184 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 3184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_399 : image.dataWord 3192 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 3192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_400 : image.dataWord 3200 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 3200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_401 : image.dataWord 3208 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 3208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_402 : image.dataWord 3216 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 3216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_403 : image.dataWord 3224 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 3224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_404 : image.dataWord 3232 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 3232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_405 : image.dataWord 3240 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 3240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_406 : image.dataWord 3248 = BitVec.ofNat 64 1421751247508673080 := by rw [dataWord_of_bytes 3248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_407 : image.dataWord 3256 = BitVec.ofNat 64 1566994551728313404 := by rw [dataWord_of_bytes 3256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_408 : image.dataWord 3264 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 3264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_409 : image.dataWord 3272 = BitVec.ofNat 64 6687103612877758032 := by rw [dataWord_of_bytes 3272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_410 : image.dataWord 3280 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 3280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_411 : image.dataWord 3288 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 3288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_412 : image.dataWord 3296 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 3296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_413 : image.dataWord 3304 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 3304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_414 : image.dataWord 3312 = BitVec.ofNat 64 2148028164453913660 := by rw [dataWord_of_bytes 3312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_415 : image.dataWord 3320 = BitVec.ofNat 64 2148028164453913660 := by rw [dataWord_of_bytes 3320 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_12 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (384 + r)) = BitVec.ofNat 64 (dataTableWords.getD (384 + r) 0) := by
  match r with
  | 0 => exact dataWord_384
  | 1 => exact dataWord_385
  | 2 => exact dataWord_386
  | 3 => exact dataWord_387
  | 4 => exact dataWord_388
  | 5 => exact dataWord_389
  | 6 => exact dataWord_390
  | 7 => exact dataWord_391
  | 8 => exact dataWord_392
  | 9 => exact dataWord_393
  | 10 => exact dataWord_394
  | 11 => exact dataWord_395
  | 12 => exact dataWord_396
  | 13 => exact dataWord_397
  | 14 => exact dataWord_398
  | 15 => exact dataWord_399
  | 16 => exact dataWord_400
  | 17 => exact dataWord_401
  | 18 => exact dataWord_402
  | 19 => exact dataWord_403
  | 20 => exact dataWord_404
  | 21 => exact dataWord_405
  | 22 => exact dataWord_406
  | 23 => exact dataWord_407
  | 24 => exact dataWord_408
  | 25 => exact dataWord_409
  | 26 => exact dataWord_410
  | 27 => exact dataWord_411
  | 28 => exact dataWord_412
  | 29 => exact dataWord_413
  | 30 => exact dataWord_414
  | 31 => exact dataWord_415
  | _ + 32 => omega

private theorem dataWord_416 : image.dataWord 3328 = BitVec.ofNat 64 2148028164453913660 := by rw [dataWord_of_bytes 3328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_417 : image.dataWord 3336 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 3336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_418 : image.dataWord 3344 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 3344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_419 : image.dataWord 3352 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 3352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_420 : image.dataWord 3360 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 3360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_421 : image.dataWord 3368 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 3368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_422 : image.dataWord 3376 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 3376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_423 : image.dataWord 3384 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 3384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_424 : image.dataWord 3392 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 3392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_425 : image.dataWord 3400 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 3400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_426 : image.dataWord 3408 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 3408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_427 : image.dataWord 3416 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_428 : image.dataWord 3424 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_429 : image.dataWord 3432 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 3432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_430 : image.dataWord 3440 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 3440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_431 : image.dataWord 3448 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 3448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_432 : image.dataWord 3456 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 3456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_433 : image.dataWord 3464 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 3464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_434 : image.dataWord 3472 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 3472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_435 : image.dataWord 3480 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 3480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_436 : image.dataWord 3488 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 3488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_437 : image.dataWord 3496 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 3496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_438 : image.dataWord 3504 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 3504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_439 : image.dataWord 3512 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 3512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_440 : image.dataWord 3520 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 3520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_441 : image.dataWord 3528 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 3528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_442 : image.dataWord 3536 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 3536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_443 : image.dataWord 3544 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 3544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_444 : image.dataWord 3552 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_445 : image.dataWord 3560 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_446 : image.dataWord 3568 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_447 : image.dataWord 3576 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3576 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_13 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (416 + r)) = BitVec.ofNat 64 (dataTableWords.getD (416 + r) 0) := by
  match r with
  | 0 => exact dataWord_416
  | 1 => exact dataWord_417
  | 2 => exact dataWord_418
  | 3 => exact dataWord_419
  | 4 => exact dataWord_420
  | 5 => exact dataWord_421
  | 6 => exact dataWord_422
  | 7 => exact dataWord_423
  | 8 => exact dataWord_424
  | 9 => exact dataWord_425
  | 10 => exact dataWord_426
  | 11 => exact dataWord_427
  | 12 => exact dataWord_428
  | 13 => exact dataWord_429
  | 14 => exact dataWord_430
  | 15 => exact dataWord_431
  | 16 => exact dataWord_432
  | 17 => exact dataWord_433
  | 18 => exact dataWord_434
  | 19 => exact dataWord_435
  | 20 => exact dataWord_436
  | 21 => exact dataWord_437
  | 22 => exact dataWord_438
  | 23 => exact dataWord_439
  | 24 => exact dataWord_440
  | 25 => exact dataWord_441
  | 26 => exact dataWord_442
  | 27 => exact dataWord_443
  | 28 => exact dataWord_444
  | 29 => exact dataWord_445
  | 30 => exact dataWord_446
  | 31 => exact dataWord_447
  | _ + 32 => omega

private theorem dataWord_448 : image.dataWord 3584 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_449 : image.dataWord 3592 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_450 : image.dataWord 3600 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 3600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_451 : image.dataWord 3608 = BitVec.ofNat 64 86061301780 := by rw [dataWord_of_bytes 3608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_452 : image.dataWord 3616 = BitVec.ofNat 64 6796036089453019156 := by rw [dataWord_of_bytes 3616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_453 : image.dataWord 3624 = BitVec.ofNat 64 6723414437377016086 := by rw [dataWord_of_bytes 3624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_454 : image.dataWord 3632 = BitVec.ofNat 64 6650792785301013016 := by rw [dataWord_of_bytes 3632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_455 : image.dataWord 3640 = BitVec.ofNat 64 6578171133225009946 := by rw [dataWord_of_bytes 3640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_456 : image.dataWord 3648 = BitVec.ofNat 64 6505549481149006876 := by rw [dataWord_of_bytes 3648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_457 : image.dataWord 3656 = BitVec.ofNat 64 6432927829073003806 := by rw [dataWord_of_bytes 3656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_458 : image.dataWord 3664 = BitVec.ofNat 64 6360306176997000736 := by rw [dataWord_of_bytes 3664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_459 : image.dataWord 3672 = BitVec.ofNat 64 6287684524920997666 := by rw [dataWord_of_bytes 3672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_460 : image.dataWord 3680 = BitVec.ofNat 64 6215062872844994596 := by rw [dataWord_of_bytes 3680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_461 : image.dataWord 3688 = BitVec.ofNat 64 6142441220768991526 := by rw [dataWord_of_bytes 3688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_462 : image.dataWord 3696 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 3696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_463 : image.dataWord 3704 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 3704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_464 : image.dataWord 3712 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 3712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_465 : image.dataWord 3720 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 3720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_466 : image.dataWord 3728 = BitVec.ofNat 64 1421751247508673080 := by rw [dataWord_of_bytes 3728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_467 : image.dataWord 3736 = BitVec.ofNat 64 1494433295465518140 := by rw [dataWord_of_bytes 3736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_468 : image.dataWord 3744 = BitVec.ofNat 64 6759725264987573034 := by rw [dataWord_of_bytes 3744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_469 : image.dataWord 3752 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 3752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_470 : image.dataWord 3760 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 3760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_471 : image.dataWord 3768 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 3768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_472 : image.dataWord 3776 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 3776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_473 : image.dataWord 3784 = BitVec.ofNat 64 6106070000152171838 := by rw [dataWord_of_bytes 3784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_474 : image.dataWord 3792 = BitVec.ofNat 64 6106070000152157776 := by rw [dataWord_of_bytes 3792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_475 : image.dataWord 3800 = BitVec.ofNat 64 6106070000152157776 := by rw [dataWord_of_bytes 3800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_476 : image.dataWord 3808 = BitVec.ofNat 64 6106070000152157776 := by rw [dataWord_of_bytes 3808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_477 : image.dataWord 3816 = BitVec.ofNat 64 5960887091779556540 := by rw [dataWord_of_bytes 3816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_478 : image.dataWord 3824 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 3824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_479 : image.dataWord 3832 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 3832 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_14 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (448 + r)) = BitVec.ofNat 64 (dataTableWords.getD (448 + r) 0) := by
  match r with
  | 0 => exact dataWord_448
  | 1 => exact dataWord_449
  | 2 => exact dataWord_450
  | 3 => exact dataWord_451
  | 4 => exact dataWord_452
  | 5 => exact dataWord_453
  | 6 => exact dataWord_454
  | 7 => exact dataWord_455
  | 8 => exact dataWord_456
  | 9 => exact dataWord_457
  | 10 => exact dataWord_458
  | 11 => exact dataWord_459
  | 12 => exact dataWord_460
  | 13 => exact dataWord_461
  | 14 => exact dataWord_462
  | 15 => exact dataWord_463
  | 16 => exact dataWord_464
  | 17 => exact dataWord_465
  | 18 => exact dataWord_466
  | 19 => exact dataWord_467
  | 20 => exact dataWord_468
  | 21 => exact dataWord_469
  | 22 => exact dataWord_470
  | 23 => exact dataWord_471
  | 24 => exact dataWord_472
  | 25 => exact dataWord_473
  | 26 => exact dataWord_474
  | 27 => exact dataWord_475
  | 28 => exact dataWord_476
  | 29 => exact dataWord_477
  | 30 => exact dataWord_478
  | 31 => exact dataWord_479
  | _ + 32 => omega

private theorem dataWord_480 : image.dataWord 3840 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 3840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_481 : image.dataWord 3848 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 3848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_482 : image.dataWord 3856 = BitVec.ofNat 64 5650640598944296 := by rw [dataWord_of_bytes 3856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_483 : image.dataWord 3864 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 3864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_484 : image.dataWord 3872 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 3872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_485 : image.dataWord 3880 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 3880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_486 : image.dataWord 3888 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 3888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_487 : image.dataWord 3896 = BitVec.ofNat 64 4617326130979276965 := by rw [dataWord_of_bytes 3896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_488 : image.dataWord 3904 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 3904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_489 : image.dataWord 3912 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 3912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_490 : image.dataWord 3920 = BitVec.ofNat 64 5960887091779537319 := by rw [dataWord_of_bytes 3920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_491 : image.dataWord 3928 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 3928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_492 : image.dataWord 3936 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 3936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_493 : image.dataWord 3944 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 3944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_494 : image.dataWord 3952 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 3952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_495 : image.dataWord 3960 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 3960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_496 : image.dataWord 3968 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 3968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_497 : image.dataWord 3976 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 3976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_498 : image.dataWord 3984 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 3984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_499 : image.dataWord 3992 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 3992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_500 : image.dataWord 4000 = BitVec.ofNat 64 5307292221869607464 := by rw [dataWord_of_bytes 4000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_501 : image.dataWord 4008 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 4008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_502 : image.dataWord 4016 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 4016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_503 : image.dataWord 4024 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 4024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_504 : image.dataWord 4032 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 4032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_505 : image.dataWord 4040 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 4040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_506 : image.dataWord 4048 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_507 : image.dataWord 4056 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_508 : image.dataWord 4064 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_509 : image.dataWord 4072 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_510 : image.dataWord 4080 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_511 : image.dataWord 4088 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4088 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_15 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (480 + r)) = BitVec.ofNat 64 (dataTableWords.getD (480 + r) 0) := by
  match r with
  | 0 => exact dataWord_480
  | 1 => exact dataWord_481
  | 2 => exact dataWord_482
  | 3 => exact dataWord_483
  | 4 => exact dataWord_484
  | 5 => exact dataWord_485
  | 6 => exact dataWord_486
  | 7 => exact dataWord_487
  | 8 => exact dataWord_488
  | 9 => exact dataWord_489
  | 10 => exact dataWord_490
  | 11 => exact dataWord_491
  | 12 => exact dataWord_492
  | 13 => exact dataWord_493
  | 14 => exact dataWord_494
  | 15 => exact dataWord_495
  | 16 => exact dataWord_496
  | 17 => exact dataWord_497
  | 18 => exact dataWord_498
  | 19 => exact dataWord_499
  | 20 => exact dataWord_500
  | 21 => exact dataWord_501
  | 22 => exact dataWord_502
  | 23 => exact dataWord_503
  | 24 => exact dataWord_504
  | 25 => exact dataWord_505
  | 26 => exact dataWord_506
  | 27 => exact dataWord_507
  | 28 => exact dataWord_508
  | 29 => exact dataWord_509
  | 30 => exact dataWord_510
  | 31 => exact dataWord_511
  | _ + 32 => omega

private theorem dataWord_512 : image.dataWord 4096 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_513 : image.dataWord 4104 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_514 : image.dataWord 4112 = BitVec.ofNat 64 20 := by rw [dataWord_of_bytes 4112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_515 : image.dataWord 4120 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 4120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_516 : image.dataWord 4128 = BitVec.ofNat 64 6759725264987578194 := by rw [dataWord_of_bytes 4128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_517 : image.dataWord 4136 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 4136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_518 : image.dataWord 4144 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 4144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_519 : image.dataWord 4152 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 4152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_520 : image.dataWord 4160 = BitVec.ofNat 64 6178752048109016898 := by rw [dataWord_of_bytes 4160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_521 : image.dataWord 4168 = BitVec.ofNat 64 2148028165375481150 := by rw [dataWord_of_bytes 4168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_522 : image.dataWord 4176 = BitVec.ofNat 64 150905025081712208 := by rw [dataWord_of_bytes 4176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_523 : image.dataWord 4184 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 4184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_524 : image.dataWord 4192 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 4192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_525 : image.dataWord 4200 = BitVec.ofNat 64 586602248245741217 := by rw [dataWord_of_bytes 4200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_526 : image.dataWord 4208 = BitVec.ofNat 64 6178667826793285797 := by rw [dataWord_of_bytes 4208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_527 : image.dataWord 4216 = BitVec.ofNat 64 804467204575221054 := by rw [dataWord_of_bytes 4216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_528 : image.dataWord 4224 = BitVec.ofNat 64 949710508794842027 := by rw [dataWord_of_bytes 4224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_529 : image.dataWord 4232 = BitVec.ofNat 64 1094953813014482351 := by rw [dataWord_of_bytes 4232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_530 : image.dataWord 4240 = BitVec.ofNat 64 1240197117234122675 := by rw [dataWord_of_bytes 4240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_531 : image.dataWord 4248 = BitVec.ofNat 64 1385440421453762999 := by rw [dataWord_of_bytes 4248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_532 : image.dataWord 4256 = BitVec.ofNat 64 5416164304187298747 := by rw [dataWord_of_bytes 4256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_533 : image.dataWord 4264 = BitVec.ofNat 64 5416164305108866237 := by rw [dataWord_of_bytes 4264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_534 : image.dataWord 4272 = BitVec.ofNat 64 6832346916750759101 := by rw [dataWord_of_bytes 4272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_535 : image.dataWord 4280 = BitVec.ofNat 64 6687103612877758032 := by rw [dataWord_of_bytes 4280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_536 : image.dataWord 4288 = BitVec.ofNat 64 6541860308658117708 := by rw [dataWord_of_bytes 4288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_537 : image.dataWord 4296 = BitVec.ofNat 64 6396617004438477384 := by rw [dataWord_of_bytes 4296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_538 : image.dataWord 4304 = BitVec.ofNat 64 6251373700218837060 := by rw [dataWord_of_bytes 4304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_539 : image.dataWord 4312 = BitVec.ofNat 64 6106130395999196736 := by rw [dataWord_of_bytes 4312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_540 : image.dataWord 4320 = BitVec.ofNat 64 6106070000152157776 := by rw [dataWord_of_bytes 4320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_541 : image.dataWord 4328 = BitVec.ofNat 64 6106070000152157776 := by rw [dataWord_of_bytes 4328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_542 : image.dataWord 4336 = BitVec.ofNat 64 6106070000152157776 := by rw [dataWord_of_bytes 4336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_543 : image.dataWord 4344 = BitVec.ofNat 64 6106070000152157776 := by rw [dataWord_of_bytes 4344 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_16 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (512 + r)) = BitVec.ofNat 64 (dataTableWords.getD (512 + r) 0) := by
  match r with
  | 0 => exact dataWord_512
  | 1 => exact dataWord_513
  | 2 => exact dataWord_514
  | 3 => exact dataWord_515
  | 4 => exact dataWord_516
  | 5 => exact dataWord_517
  | 6 => exact dataWord_518
  | 7 => exact dataWord_519
  | 8 => exact dataWord_520
  | 9 => exact dataWord_521
  | 10 => exact dataWord_522
  | 11 => exact dataWord_523
  | 12 => exact dataWord_524
  | 13 => exact dataWord_525
  | 14 => exact dataWord_526
  | 15 => exact dataWord_527
  | 16 => exact dataWord_528
  | 17 => exact dataWord_529
  | 18 => exact dataWord_530
  | 19 => exact dataWord_531
  | 20 => exact dataWord_532
  | 21 => exact dataWord_533
  | 22 => exact dataWord_534
  | 23 => exact dataWord_535
  | 24 => exact dataWord_536
  | 25 => exact dataWord_537
  | 26 => exact dataWord_538
  | 27 => exact dataWord_539
  | 28 => exact dataWord_540
  | 29 => exact dataWord_541
  | 30 => exact dataWord_542
  | 31 => exact dataWord_543
  | _ + 32 => omega

private theorem dataWord_544 : image.dataWord 4352 = BitVec.ofNat 64 6033509293645176400 := by rw [dataWord_of_bytes 4352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_545 : image.dataWord 4360 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 4360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_546 : image.dataWord 4368 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 4368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_547 : image.dataWord 4376 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 4376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_548 : image.dataWord 4384 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 4384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_549 : image.dataWord 4392 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 4392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_550 : image.dataWord 4400 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 4400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_551 : image.dataWord 4408 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 4408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_552 : image.dataWord 4416 = BitVec.ofNat 64 5234670570681340730 := by rw [dataWord_of_bytes 4416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_553 : image.dataWord 4424 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 4424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_554 : image.dataWord 4432 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 4432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_555 : image.dataWord 4440 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 4440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_556 : image.dataWord 4448 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 4448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_557 : image.dataWord 4456 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_558 : image.dataWord 4464 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_559 : image.dataWord 4472 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_560 : image.dataWord 4480 = BitVec.ofNat 64 768156378520305684 := by rw [dataWord_of_bytes 4480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_561 : image.dataWord 4488 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 4488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_562 : image.dataWord 4496 = BitVec.ofNat 64 1058642986959572270 := by rw [dataWord_of_bytes 4496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_563 : image.dataWord 4504 = BitVec.ofNat 64 1203886291179212594 := by rw [dataWord_of_bytes 4504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_564 : image.dataWord 4512 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 4512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_565 : image.dataWord 4520 = BitVec.ofNat 64 1421811643355697978 := by rw [dataWord_of_bytes 4520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_566 : image.dataWord 4528 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 4528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_567 : image.dataWord 4536 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 4536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_568 : image.dataWord 4544 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 4544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_569 : image.dataWord 4552 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 4552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_570 : image.dataWord 4560 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 4560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_571 : image.dataWord 4568 = BitVec.ofNat 64 5307292221869607464 := by rw [dataWord_of_bytes 4568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_572 : image.dataWord 4576 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 4576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_573 : image.dataWord 4584 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 4584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_574 : image.dataWord 4592 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 4592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_575 : image.dataWord 4600 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 4600 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_17 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (544 + r)) = BitVec.ofNat 64 (dataTableWords.getD (544 + r) 0) := by
  match r with
  | 0 => exact dataWord_544
  | 1 => exact dataWord_545
  | 2 => exact dataWord_546
  | 3 => exact dataWord_547
  | 4 => exact dataWord_548
  | 5 => exact dataWord_549
  | 6 => exact dataWord_550
  | 7 => exact dataWord_551
  | 8 => exact dataWord_552
  | 9 => exact dataWord_553
  | 10 => exact dataWord_554
  | 11 => exact dataWord_555
  | 12 => exact dataWord_556
  | 13 => exact dataWord_557
  | 14 => exact dataWord_558
  | 15 => exact dataWord_559
  | 16 => exact dataWord_560
  | 17 => exact dataWord_561
  | 18 => exact dataWord_562
  | 19 => exact dataWord_563
  | 20 => exact dataWord_564
  | 21 => exact dataWord_565
  | 22 => exact dataWord_566
  | 23 => exact dataWord_567
  | 24 => exact dataWord_568
  | 25 => exact dataWord_569
  | 26 => exact dataWord_570
  | 27 => exact dataWord_571
  | 28 => exact dataWord_572
  | 29 => exact dataWord_573
  | 30 => exact dataWord_574
  | 31 => exact dataWord_575
  | _ + 32 => omega

private theorem dataWord_576 : image.dataWord 4608 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 4608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_577 : image.dataWord 4616 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_578 : image.dataWord 4624 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_579 : image.dataWord 4632 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_580 : image.dataWord 4640 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_581 : image.dataWord 4648 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_582 : image.dataWord 4656 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_583 : image.dataWord 4664 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_584 : image.dataWord 4672 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_585 : image.dataWord 4680 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 4680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_586 : image.dataWord 4688 = BitVec.ofNat 64 20 := by rw [dataWord_of_bytes 4688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_587 : image.dataWord 4696 = BitVec.ofNat 64 6796036091042488275 := by rw [dataWord_of_bytes 4696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_588 : image.dataWord 4704 = BitVec.ofNat 64 6650792786822847951 := by rw [dataWord_of_bytes 4704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_589 : image.dataWord 4712 = BitVec.ofNat 64 6505549482603207627 := by rw [dataWord_of_bytes 4712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_590 : image.dataWord 4720 = BitVec.ofNat 64 6360306178383567303 := by rw [dataWord_of_bytes 4720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_591 : image.dataWord 4728 = BitVec.ofNat 64 6215062874163926979 := by rw [dataWord_of_bytes 4728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_592 : image.dataWord 4736 = BitVec.ofNat 64 6069819569944286655 := by rw [dataWord_of_bytes 4736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_593 : image.dataWord 4744 = BitVec.ofNat 64 5924576265724646331 := by rw [dataWord_of_bytes 4744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_594 : image.dataWord 4752 = BitVec.ofNat 64 2111656942551964619 := by rw [dataWord_of_bytes 4752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_595 : image.dataWord 4760 = BitVec.ofNat 64 2256900246771604943 := by rw [dataWord_of_bytes 4760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_596 : image.dataWord 4768 = BitVec.ofNat 64 78250683477008339 := by rw [dataWord_of_bytes 4768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_597 : image.dataWord 4776 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 4776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_598 : image.dataWord 4784 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 4784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_599 : image.dataWord 4792 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 4792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_600 : image.dataWord 4800 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 4800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_601 : image.dataWord 4808 = BitVec.ofNat 64 804467204575201703 := by rw [dataWord_of_bytes 4808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_602 : image.dataWord 4816 = BitVec.ofNat 64 4835191087308737451 := by rw [dataWord_of_bytes 4816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_603 : image.dataWord 4824 = BitVec.ofNat 64 6215039603676037785 := by rw [dataWord_of_bytes 4824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_604 : image.dataWord 4832 = BitVec.ofNat 64 840778031881409983 := by rw [dataWord_of_bytes 4832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_605 : image.dataWord 4840 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 4840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_606 : image.dataWord 4848 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 4848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_607 : image.dataWord 4856 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 4856 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_18 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (576 + r)) = BitVec.ofNat 64 (dataTableWords.getD (576 + r) 0) := by
  match r with
  | 0 => exact dataWord_576
  | 1 => exact dataWord_577
  | 2 => exact dataWord_578
  | 3 => exact dataWord_579
  | 4 => exact dataWord_580
  | 5 => exact dataWord_581
  | 6 => exact dataWord_582
  | 7 => exact dataWord_583
  | 8 => exact dataWord_584
  | 9 => exact dataWord_585
  | 10 => exact dataWord_586
  | 11 => exact dataWord_587
  | 12 => exact dataWord_588
  | 13 => exact dataWord_589
  | 14 => exact dataWord_590
  | 15 => exact dataWord_591
  | 16 => exact dataWord_592
  | 17 => exact dataWord_593
  | 18 => exact dataWord_594
  | 19 => exact dataWord_595
  | 20 => exact dataWord_596
  | 21 => exact dataWord_597
  | 22 => exact dataWord_598
  | 23 => exact dataWord_599
  | 24 => exact dataWord_600
  | 25 => exact dataWord_601
  | 26 => exact dataWord_602
  | 27 => exact dataWord_603
  | 28 => exact dataWord_604
  | 29 => exact dataWord_605
  | 30 => exact dataWord_606
  | 31 => exact dataWord_607
  | _ + 32 => omega

private theorem dataWord_608 : image.dataWord 4864 = BitVec.ofNat 64 1421751247508673080 := by rw [dataWord_of_bytes 4864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_609 : image.dataWord 4872 = BitVec.ofNat 64 1494433295465518140 := by rw [dataWord_of_bytes 4872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_610 : image.dataWord 4880 = BitVec.ofNat 64 1494433295465532202 := by rw [dataWord_of_bytes 4880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_611 : image.dataWord 4888 = BitVec.ofNat 64 1494433295465532202 := by rw [dataWord_of_bytes 4888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_612 : image.dataWord 4896 = BitVec.ofNat 64 1530683726941604650 := by rw [dataWord_of_bytes 4896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_613 : image.dataWord 4904 = BitVec.ofNat 64 1675927029893043647 := by rw [dataWord_of_bytes 4904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_614 : image.dataWord 4912 = BitVec.ofNat 64 1821170334112683971 := by rw [dataWord_of_bytes 4912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_615 : image.dataWord 4920 = BitVec.ofNat 64 1966413638332324295 := by rw [dataWord_of_bytes 4920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_616 : image.dataWord 4928 = BitVec.ofNat 64 2111656942551964619 := by rw [dataWord_of_bytes 4928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_617 : image.dataWord 4936 = BitVec.ofNat 64 2256900246771604943 := by rw [dataWord_of_bytes 4936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_618 : image.dataWord 4944 = BitVec.ofNat 64 2256960642618643903 := by rw [dataWord_of_bytes 4944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_619 : image.dataWord 4952 = BitVec.ofNat 64 2256960642618643903 := by rw [dataWord_of_bytes 4952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_620 : image.dataWord 4960 = BitVec.ofNat 64 2256960642618643903 := by rw [dataWord_of_bytes 4960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_621 : image.dataWord 4968 = BitVec.ofNat 64 2256960642618643903 := by rw [dataWord_of_bytes 4968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_622 : image.dataWord 4976 = BitVec.ofNat 64 6142441221132539327 := by rw [dataWord_of_bytes 4976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_623 : image.dataWord 4984 = BitVec.ofNat 64 5997197917842855101 := by rw [dataWord_of_bytes 4984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_624 : image.dataWord 4992 = BitVec.ofNat 64 5851954613614826169 := by rw [dataWord_of_bytes 4992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_625 : image.dataWord 5000 = BitVec.ofNat 64 5706711309395185845 := by rw [dataWord_of_bytes 5000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_626 : image.dataWord 5008 = BitVec.ofNat 64 5561468005175545521 := by rw [dataWord_of_bytes 5008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_627 : image.dataWord 5016 = BitVec.ofNat 64 5416224700955905197 := by rw [dataWord_of_bytes 5016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_628 : image.dataWord 5024 = BitVec.ofNat 64 5270981396736264873 := by rw [dataWord_of_bytes 5024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_629 : image.dataWord 5032 = BitVec.ofNat 64 5125738092516624549 := by rw [dataWord_of_bytes 5032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_630 : image.dataWord 5040 = BitVec.ofNat 64 1167575466045884065 := by rw [dataWord_of_bytes 5040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_631 : image.dataWord 5048 = BitVec.ofNat 64 1312818769343942837 := by rw [dataWord_of_bytes 5048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_632 : image.dataWord 5056 = BitVec.ofNat 64 5270981395814683321 := by rw [dataWord_of_bytes 5056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_633 : image.dataWord 5064 = BitVec.ofNat 64 5125738092516624549 := by rw [dataWord_of_bytes 5064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_634 : image.dataWord 5072 = BitVec.ofNat 64 4980494788296984225 := by rw [dataWord_of_bytes 5072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_635 : image.dataWord 5080 = BitVec.ofNat 64 4835251484077343901 := by rw [dataWord_of_bytes 5080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_636 : image.dataWord 5088 = BitVec.ofNat 64 4690008179857703577 := by rw [dataWord_of_bytes 5088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_637 : image.dataWord 5096 = BitVec.ofNat 64 4617326131900858517 := by rw [dataWord_of_bytes 5096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_638 : image.dataWord 5104 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_639 : image.dataWord 5112 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5112 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_19 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (608 + r)) = BitVec.ofNat 64 (dataTableWords.getD (608 + r) 0) := by
  match r with
  | 0 => exact dataWord_608
  | 1 => exact dataWord_609
  | 2 => exact dataWord_610
  | 3 => exact dataWord_611
  | 4 => exact dataWord_612
  | 5 => exact dataWord_613
  | 6 => exact dataWord_614
  | 7 => exact dataWord_615
  | 8 => exact dataWord_616
  | 9 => exact dataWord_617
  | 10 => exact dataWord_618
  | 11 => exact dataWord_619
  | 12 => exact dataWord_620
  | 13 => exact dataWord_621
  | 14 => exact dataWord_622
  | 15 => exact dataWord_623
  | 16 => exact dataWord_624
  | 17 => exact dataWord_625
  | 18 => exact dataWord_626
  | 19 => exact dataWord_627
  | 20 => exact dataWord_628
  | 21 => exact dataWord_629
  | 22 => exact dataWord_630
  | 23 => exact dataWord_631
  | 24 => exact dataWord_632
  | 25 => exact dataWord_633
  | 26 => exact dataWord_634
  | 27 => exact dataWord_635
  | 28 => exact dataWord_636
  | 29 => exact dataWord_637
  | 30 => exact dataWord_638
  | 31 => exact dataWord_639
  | _ + 32 => omega

private theorem dataWord_640 : image.dataWord 5120 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_641 : image.dataWord 5128 = BitVec.ofNat 64 731845553386949031 := by rw [dataWord_of_bytes 5128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_642 : image.dataWord 5136 = BitVec.ofNat 64 877088856685021865 := by rw [dataWord_of_bytes 5136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_643 : image.dataWord 5144 = BitVec.ofNat 64 1022332160904662189 := by rw [dataWord_of_bytes 5144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_644 : image.dataWord 5152 = BitVec.ofNat 64 1167575465124302513 := by rw [dataWord_of_bytes 5152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_645 : image.dataWord 5160 = BitVec.ofNat 64 1312818769343942837 := by rw [dataWord_of_bytes 5160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_646 : image.dataWord 5168 = BitVec.ofNat 64 5343542652077478585 := by rw [dataWord_of_bytes 5168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_647 : image.dataWord 5176 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 5176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_648 : image.dataWord 5184 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 5184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_649 : image.dataWord 5192 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 5192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_650 : image.dataWord 5200 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 5200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_651 : image.dataWord 5208 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 5208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_652 : image.dataWord 5216 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 5216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_653 : image.dataWord 5224 = BitVec.ofNat 64 5270981396736250811 := by rw [dataWord_of_bytes 5224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_654 : image.dataWord 5232 = BitVec.ofNat 64 5125738092516624549 := by rw [dataWord_of_bytes 5232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_655 : image.dataWord 5240 = BitVec.ofNat 64 4980494788296984225 := by rw [dataWord_of_bytes 5240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_656 : image.dataWord 5248 = BitVec.ofNat 64 4835251484077343901 := by rw [dataWord_of_bytes 5248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_657 : image.dataWord 5256 = BitVec.ofNat 64 4690008179857703577 := by rw [dataWord_of_bytes 5256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_658 : image.dataWord 5264 = BitVec.ofNat 64 4617326131900858517 := by rw [dataWord_of_bytes 5264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_659 : image.dataWord 5272 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_660 : image.dataWord 5280 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_661 : image.dataWord 5288 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_662 : image.dataWord 5296 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_663 : image.dataWord 5304 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_664 : image.dataWord 5312 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_665 : image.dataWord 5320 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_666 : image.dataWord 5328 = BitVec.ofNat 64 4617326131900844455 := by rw [dataWord_of_bytes 5328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_667 : image.dataWord 5336 = BitVec.ofNat 64 5640113473456551 := by rw [dataWord_of_bytes 5336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_668 : image.dataWord 5344 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 5344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_669 : image.dataWord 5352 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 5352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_670 : image.dataWord 5360 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 5360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_671 : image.dataWord 5368 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 5368 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_20 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (640 + r)) = BitVec.ofNat 64 (dataTableWords.getD (640 + r) 0) := by
  match r with
  | 0 => exact dataWord_640
  | 1 => exact dataWord_641
  | 2 => exact dataWord_642
  | 3 => exact dataWord_643
  | 4 => exact dataWord_644
  | 5 => exact dataWord_645
  | 6 => exact dataWord_646
  | 7 => exact dataWord_647
  | 8 => exact dataWord_648
  | 9 => exact dataWord_649
  | 10 => exact dataWord_650
  | 11 => exact dataWord_651
  | 12 => exact dataWord_652
  | 13 => exact dataWord_653
  | 14 => exact dataWord_654
  | 15 => exact dataWord_655
  | 16 => exact dataWord_656
  | 17 => exact dataWord_657
  | 18 => exact dataWord_658
  | 19 => exact dataWord_659
  | 20 => exact dataWord_660
  | 21 => exact dataWord_661
  | 22 => exact dataWord_662
  | 23 => exact dataWord_663
  | 24 => exact dataWord_664
  | 25 => exact dataWord_665
  | 26 => exact dataWord_666
  | 27 => exact dataWord_667
  | 28 => exact dataWord_668
  | 29 => exact dataWord_669
  | 30 => exact dataWord_670
  | 31 => exact dataWord_671
  | _ + 32 => omega

private theorem dataWord_672 : image.dataWord 5376 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 5376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_673 : image.dataWord 5384 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 5384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_674 : image.dataWord 5392 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 5392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_675 : image.dataWord 5400 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 5400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_676 : image.dataWord 5408 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 5408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_677 : image.dataWord 5416 = BitVec.ofNat 64 5234670569759773240 := by rw [dataWord_of_bytes 5416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_678 : image.dataWord 5424 = BitVec.ofNat 64 78250683477018660 := by rw [dataWord_of_bytes 5424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_679 : image.dataWord 5432 = BitVec.ofNat 64 5161972454085099927 := by rw [dataWord_of_bytes 5432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_680 : image.dataWord 5440 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 5440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_681 : image.dataWord 5448 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 5448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_682 : image.dataWord 5456 = BitVec.ofNat 64 6941245597648765722 := by rw [dataWord_of_bytes 5456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_683 : image.dataWord 5464 = BitVec.ofNat 64 6796036091042488275 := by rw [dataWord_of_bytes 5464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_684 : image.dataWord 5472 = BitVec.ofNat 64 6650792786822847951 := by rw [dataWord_of_bytes 5472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_685 : image.dataWord 5480 = BitVec.ofNat 64 6505549482603207627 := by rw [dataWord_of_bytes 5480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_686 : image.dataWord 5488 = BitVec.ofNat 64 6360306178383567303 := by rw [dataWord_of_bytes 5488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_687 : image.dataWord 5496 = BitVec.ofNat 64 6215062874163926979 := by rw [dataWord_of_bytes 5496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_688 : image.dataWord 5504 = BitVec.ofNat 64 6069819569944286655 := by rw [dataWord_of_bytes 5504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_689 : image.dataWord 5512 = BitVec.ofNat 64 2111656943473546171 := by rw [dataWord_of_bytes 5512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_690 : image.dataWord 5520 = BitVec.ofNat 64 6142380825285500367 := by rw [dataWord_of_bytes 5520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_691 : image.dataWord 5528 = BitVec.ofNat 64 5997197917834466493 := by rw [dataWord_of_bytes 5528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_692 : image.dataWord 5536 = BitVec.ofNat 64 5851954613614826169 := by rw [dataWord_of_bytes 5536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_693 : image.dataWord 5544 = BitVec.ofNat 64 5706711309395185845 := by rw [dataWord_of_bytes 5544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_694 : image.dataWord 5552 = BitVec.ofNat 64 5561468005175545521 := by rw [dataWord_of_bytes 5552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_695 : image.dataWord 5560 = BitVec.ofNat 64 1530744122442009773 := by rw [dataWord_of_bytes 5560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_696 : image.dataWord 5568 = BitVec.ofNat 64 1530744121520442283 := by rw [dataWord_of_bytes 5568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_697 : image.dataWord 5576 = BitVec.ofNat 64 1530744121520442283 := by rw [dataWord_of_bytes 5576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_698 : image.dataWord 5584 = BitVec.ofNat 64 1530744121520442283 := by rw [dataWord_of_bytes 5584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_699 : image.dataWord 5592 = BitVec.ofNat 64 6904968567955920319 := by rw [dataWord_of_bytes 5592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_700 : image.dataWord 5600 = BitVec.ofNat 64 6759725264987578194 := by rw [dataWord_of_bytes 5600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_701 : image.dataWord 5608 = BitVec.ofNat 64 6614481960767937870 := by rw [dataWord_of_bytes 5608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_702 : image.dataWord 5616 = BitVec.ofNat 64 6469238656548297546 := by rw [dataWord_of_bytes 5616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_703 : image.dataWord 5624 = BitVec.ofNat 64 6323995352328657222 := by rw [dataWord_of_bytes 5624 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_21 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (672 + r)) = BitVec.ofNat 64 (dataTableWords.getD (672 + r) 0) := by
  match r with
  | 0 => exact dataWord_672
  | 1 => exact dataWord_673
  | 2 => exact dataWord_674
  | 3 => exact dataWord_675
  | 4 => exact dataWord_676
  | 5 => exact dataWord_677
  | 6 => exact dataWord_678
  | 7 => exact dataWord_679
  | 8 => exact dataWord_680
  | 9 => exact dataWord_681
  | 10 => exact dataWord_682
  | 11 => exact dataWord_683
  | 12 => exact dataWord_684
  | 13 => exact dataWord_685
  | 14 => exact dataWord_686
  | 15 => exact dataWord_687
  | 16 => exact dataWord_688
  | 17 => exact dataWord_689
  | 18 => exact dataWord_690
  | 19 => exact dataWord_691
  | 20 => exact dataWord_692
  | 21 => exact dataWord_693
  | 22 => exact dataWord_694
  | 23 => exact dataWord_695
  | 24 => exact dataWord_696
  | 25 => exact dataWord_697
  | 26 => exact dataWord_698
  | 27 => exact dataWord_699
  | 28 => exact dataWord_700
  | 29 => exact dataWord_701
  | 30 => exact dataWord_702
  | 31 => exact dataWord_703
  | _ + 32 => omega

private theorem dataWord_704 : image.dataWord 5632 = BitVec.ofNat 64 6251313304371812162 := by rw [dataWord_of_bytes 5632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_705 : image.dataWord 5640 = BitVec.ofNat 64 6251313304371798100 := by rw [dataWord_of_bytes 5640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_706 : image.dataWord 5648 = BitVec.ofNat 64 6251313304371798100 := by rw [dataWord_of_bytes 5648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_707 : image.dataWord 5656 = BitVec.ofNat 64 6251313304371798100 := by rw [dataWord_of_bytes 5656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_708 : image.dataWord 5664 = BitVec.ofNat 64 6251313304371798100 := by rw [dataWord_of_bytes 5664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_709 : image.dataWord 5672 = BitVec.ofNat 64 6178752048109002836 := by rw [dataWord_of_bytes 5672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_710 : image.dataWord 5680 = BitVec.ofNat 64 41939858867705278 := by rw [dataWord_of_bytes 5680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_711 : image.dataWord 5688 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 5688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_712 : image.dataWord 5696 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 5696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_713 : image.dataWord 5704 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 5704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_714 : image.dataWord 5712 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 5712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_715 : image.dataWord 5720 = BitVec.ofNat 64 4653636957034187046 := by rw [dataWord_of_bytes 5720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_716 : image.dataWord 5728 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 5728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_717 : image.dataWord 5736 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 5736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_718 : image.dataWord 5744 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 5744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_719 : image.dataWord 5752 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 5752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_720 : image.dataWord 5760 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 5760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_721 : image.dataWord 5768 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 5768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_722 : image.dataWord 5776 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 5776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_723 : image.dataWord 5784 = BitVec.ofNat 64 5234670570681354792 := by rw [dataWord_of_bytes 5784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_724 : image.dataWord 5792 = BitVec.ofNat 64 5089427266461714468 := by rw [dataWord_of_bytes 5792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_725 : image.dataWord 5800 = BitVec.ofNat 64 4944183962242074144 := by rw [dataWord_of_bytes 5800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_726 : image.dataWord 5808 = BitVec.ofNat 64 4798940658022433820 := by rw [dataWord_of_bytes 5808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_727 : image.dataWord 5816 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 5816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_728 : image.dataWord 5824 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 5824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_729 : image.dataWord 5832 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 5832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_730 : image.dataWord 5840 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 5840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_731 : image.dataWord 5848 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 5848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_732 : image.dataWord 5856 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 5856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_733 : image.dataWord 5864 = BitVec.ofNat 64 5997197917834447399 := by rw [dataWord_of_bytes 5864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_734 : image.dataWord 5872 = BitVec.ofNat 64 5851954613614826169 := by rw [dataWord_of_bytes 5872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_735 : image.dataWord 5880 = BitVec.ofNat 64 5706711309395185845 := by rw [dataWord_of_bytes 5880 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_22 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (704 + r)) = BitVec.ofNat 64 (dataTableWords.getD (704 + r) 0) := by
  match r with
  | 0 => exact dataWord_704
  | 1 => exact dataWord_705
  | 2 => exact dataWord_706
  | 3 => exact dataWord_707
  | 4 => exact dataWord_708
  | 5 => exact dataWord_709
  | 6 => exact dataWord_710
  | 7 => exact dataWord_711
  | 8 => exact dataWord_712
  | 9 => exact dataWord_713
  | 10 => exact dataWord_714
  | 11 => exact dataWord_715
  | 12 => exact dataWord_716
  | 13 => exact dataWord_717
  | 14 => exact dataWord_718
  | 15 => exact dataWord_719
  | 16 => exact dataWord_720
  | 17 => exact dataWord_721
  | 18 => exact dataWord_722
  | 19 => exact dataWord_723
  | 20 => exact dataWord_724
  | 21 => exact dataWord_725
  | 22 => exact dataWord_726
  | 23 => exact dataWord_727
  | 24 => exact dataWord_728
  | 25 => exact dataWord_729
  | 26 => exact dataWord_730
  | 27 => exact dataWord_731
  | 28 => exact dataWord_732
  | 29 => exact dataWord_733
  | 30 => exact dataWord_734
  | 31 => exact dataWord_735
  | _ + 32 => omega

private theorem dataWord_736 : image.dataWord 5888 = BitVec.ofNat 64 5561468005175545521 := by rw [dataWord_of_bytes 5888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_737 : image.dataWord 5896 = BitVec.ofNat 64 5416224700955905197 := by rw [dataWord_of_bytes 5896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_738 : image.dataWord 5904 = BitVec.ofNat 64 1458122469410622121 := by rw [dataWord_of_bytes 5904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_739 : image.dataWord 5912 = BitVec.ofNat 64 1458122469410622121 := by rw [dataWord_of_bytes 5912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_740 : image.dataWord 5920 = BitVec.ofNat 64 1458122469410622121 := by rw [dataWord_of_bytes 5920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_741 : image.dataWord 5928 = BitVec.ofNat 64 1458122469410622121 := by rw [dataWord_of_bytes 5928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_742 : image.dataWord 5936 = BitVec.ofNat 64 1458122469410622121 := by rw [dataWord_of_bytes 5936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_743 : image.dataWord 5944 = BitVec.ofNat 64 1458122469410622121 := by rw [dataWord_of_bytes 5944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_744 : image.dataWord 5952 = BitVec.ofNat 64 1458122469410622121 := by rw [dataWord_of_bytes 5952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_745 : image.dataWord 5960 = BitVec.ofNat 64 41939858681776809 := by rw [dataWord_of_bytes 5960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_746 : image.dataWord 5968 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 5968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_747 : image.dataWord 5976 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 5976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_748 : image.dataWord 5984 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 5984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_749 : image.dataWord 5992 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 5992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_750 : image.dataWord 6000 = BitVec.ofNat 64 695595122257496358 := by rw [dataWord_of_bytes 6000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_751 : image.dataWord 6008 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_752 : image.dataWord 6016 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_753 : image.dataWord 6024 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_754 : image.dataWord 6032 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_755 : image.dataWord 6040 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_756 : image.dataWord 6048 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_757 : image.dataWord 6056 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_758 : image.dataWord 6064 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_759 : image.dataWord 6072 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_760 : image.dataWord 6080 = BitVec.ofNat 64 86061301780 := by rw [dataWord_of_bytes 6080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_761 : image.dataWord 6088 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 6088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_762 : image.dataWord 6096 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 6096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_763 : image.dataWord 6104 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 6104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_764 : image.dataWord 6112 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 6112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_765 : image.dataWord 6120 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 6120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_766 : image.dataWord 6128 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 6128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_767 : image.dataWord 6136 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 6136 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_23 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (736 + r)) = BitVec.ofNat 64 (dataTableWords.getD (736 + r) 0) := by
  match r with
  | 0 => exact dataWord_736
  | 1 => exact dataWord_737
  | 2 => exact dataWord_738
  | 3 => exact dataWord_739
  | 4 => exact dataWord_740
  | 5 => exact dataWord_741
  | 6 => exact dataWord_742
  | 7 => exact dataWord_743
  | 8 => exact dataWord_744
  | 9 => exact dataWord_745
  | 10 => exact dataWord_746
  | 11 => exact dataWord_747
  | 12 => exact dataWord_748
  | 13 => exact dataWord_749
  | 14 => exact dataWord_750
  | 15 => exact dataWord_751
  | 16 => exact dataWord_752
  | 17 => exact dataWord_753
  | 18 => exact dataWord_754
  | 19 => exact dataWord_755
  | 20 => exact dataWord_756
  | 21 => exact dataWord_757
  | 22 => exact dataWord_758
  | 23 => exact dataWord_759
  | 24 => exact dataWord_760
  | 25 => exact dataWord_761
  | 26 => exact dataWord_762
  | 27 => exact dataWord_763
  | 28 => exact dataWord_764
  | 29 => exact dataWord_765
  | 30 => exact dataWord_766
  | 31 => exact dataWord_767
  | _ + 32 => omega

private theorem dataWord_768 : image.dataWord 6144 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 6144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_769 : image.dataWord 6152 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 6152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_770 : image.dataWord 6160 = BitVec.ofNat 64 1421751247508673080 := by rw [dataWord_of_bytes 6160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_771 : image.dataWord 6168 = BitVec.ofNat 64 5452475130242208828 := by rw [dataWord_of_bytes 6168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_772 : image.dataWord 6176 = BitVec.ofNat 64 6941279394881686314 := by rw [dataWord_of_bytes 6176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_773 : image.dataWord 6184 = BitVec.ofNat 64 6796036091042488275 := by rw [dataWord_of_bytes 6184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_774 : image.dataWord 6192 = BitVec.ofNat 64 6650792786822847951 := by rw [dataWord_of_bytes 6192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_775 : image.dataWord 6200 = BitVec.ofNat 64 6505549482603207627 := by rw [dataWord_of_bytes 6200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_776 : image.dataWord 6208 = BitVec.ofNat 64 6360306178383567303 := by rw [dataWord_of_bytes 6208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_777 : image.dataWord 6216 = BitVec.ofNat 64 6215062874163926979 := by rw [dataWord_of_bytes 6216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_778 : image.dataWord 6224 = BitVec.ofNat 64 6069819569944286655 := by rw [dataWord_of_bytes 6224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_779 : image.dataWord 6232 = BitVec.ofNat 64 6069759174097247695 := by rw [dataWord_of_bytes 6232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_780 : image.dataWord 6240 = BitVec.ofNat 64 6069759174097247695 := by rw [dataWord_of_bytes 6240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_781 : image.dataWord 6248 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 6248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_782 : image.dataWord 6256 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 6256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_783 : image.dataWord 6264 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 6264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_784 : image.dataWord 6272 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 6272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_785 : image.dataWord 6280 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 6280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_786 : image.dataWord 6288 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 6288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_787 : image.dataWord 6296 = BitVec.ofNat 64 4798940657100852268 := by rw [dataWord_of_bytes 6296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_788 : image.dataWord 6304 = BitVec.ofNat 64 4653697353802793496 := by rw [dataWord_of_bytes 6304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_789 : image.dataWord 6312 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 6312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_790 : image.dataWord 6320 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 6320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_791 : image.dataWord 6328 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 6328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_792 : image.dataWord 6336 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 6336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_793 : image.dataWord 6344 = BitVec.ofNat 64 1421751247508673080 := by rw [dataWord_of_bytes 6344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_794 : image.dataWord 6352 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_795 : image.dataWord 6360 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_796 : image.dataWord 6368 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_797 : image.dataWord 6376 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_798 : image.dataWord 6384 = BitVec.ofNat 64 6868657743152308437 := by rw [dataWord_of_bytes 6384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_799 : image.dataWord 6392 = BitVec.ofNat 64 1494372900869791441 := by rw [dataWord_of_bytes 6392 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_24 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (768 + r)) = BitVec.ofNat 64 (dataTableWords.getD (768 + r) 0) := by
  match r with
  | 0 => exact dataWord_768
  | 1 => exact dataWord_769
  | 2 => exact dataWord_770
  | 3 => exact dataWord_771
  | 4 => exact dataWord_772
  | 5 => exact dataWord_773
  | 6 => exact dataWord_774
  | 7 => exact dataWord_775
  | 8 => exact dataWord_776
  | 9 => exact dataWord_777
  | 10 => exact dataWord_778
  | 11 => exact dataWord_779
  | 12 => exact dataWord_780
  | 13 => exact dataWord_781
  | 14 => exact dataWord_782
  | 15 => exact dataWord_783
  | 16 => exact dataWord_784
  | 17 => exact dataWord_785
  | 18 => exact dataWord_786
  | 19 => exact dataWord_787
  | 20 => exact dataWord_788
  | 21 => exact dataWord_789
  | 22 => exact dataWord_790
  | 23 => exact dataWord_791
  | 24 => exact dataWord_792
  | 25 => exact dataWord_793
  | 26 => exact dataWord_794
  | 27 => exact dataWord_795
  | 28 => exact dataWord_796
  | 29 => exact dataWord_797
  | 30 => exact dataWord_798
  | 31 => exact dataWord_799
  | _ + 32 => omega

private theorem dataWord_800 : image.dataWord 6400 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 6400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_801 : image.dataWord 6408 = BitVec.ofNat 64 1784859508057773890 := by rw [dataWord_of_bytes 6408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_802 : image.dataWord 6416 = BitVec.ofNat 64 1930102812277414214 := by rw [dataWord_of_bytes 6416 (by unfold dataLen; omega)]; rfl
private theorem dataWord_803 : image.dataWord 6424 = BitVec.ofNat 64 2075346116497054538 := by rw [dataWord_of_bytes 6424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_804 : image.dataWord 6432 = BitVec.ofNat 64 2148028164453899598 := by rw [dataWord_of_bytes 6432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_805 : image.dataWord 6440 = BitVec.ofNat 64 2148028164453913660 := by rw [dataWord_of_bytes 6440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_806 : image.dataWord 6448 = BitVec.ofNat 64 2148028164453913660 := by rw [dataWord_of_bytes 6448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_807 : image.dataWord 6456 = BitVec.ofNat 64 2148028164453913660 := by rw [dataWord_of_bytes 6456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_808 : image.dataWord 6464 = BitVec.ofNat 64 6904968569207215164 := by rw [dataWord_of_bytes 6464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_809 : image.dataWord 6472 = BitVec.ofNat 64 2256900246771604943 := by rw [dataWord_of_bytes 6472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_810 : image.dataWord 6480 = BitVec.ofNat 64 1458076479103705043 := by rw [dataWord_of_bytes 6480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_811 : image.dataWord 6488 = BitVec.ofNat 64 6287611940201960637 := by rw [dataWord_of_bytes 6488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_812 : image.dataWord 6496 = BitVec.ofNat 64 6142441222054106817 := by rw [dataWord_of_bytes 6496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_813 : image.dataWord 6504 = BitVec.ofNat 64 41939858842473661 := by rw [dataWord_of_bytes 6504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_814 : image.dataWord 6512 = BitVec.ofNat 64 187183161641730326 := by rw [dataWord_of_bytes 6512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_815 : image.dataWord 6520 = BitVec.ofNat 64 332426465861370650 := by rw [dataWord_of_bytes 6520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_816 : image.dataWord 6528 = BitVec.ofNat 64 477669770081010974 := by rw [dataWord_of_bytes 6528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_817 : image.dataWord 6536 = BitVec.ofNat 64 622913074300651298 := by rw [dataWord_of_bytes 6536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_818 : image.dataWord 6544 = BitVec.ofNat 64 768156378520291622 := by rw [dataWord_of_bytes 6544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_819 : image.dataWord 6552 = BitVec.ofNat 64 5997197917504749846 := by rw [dataWord_of_bytes 6552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_820 : image.dataWord 6560 = BitVec.ofNat 64 5851954613614826169 := by rw [dataWord_of_bytes 6560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_821 : image.dataWord 6568 = BitVec.ofNat 64 5706711309395185845 := by rw [dataWord_of_bytes 6568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_822 : image.dataWord 6576 = BitVec.ofNat 64 5561468005175545521 := by rw [dataWord_of_bytes 6576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_823 : image.dataWord 6584 = BitVec.ofNat 64 5416224700955905197 := by rw [dataWord_of_bytes 6584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_824 : image.dataWord 6592 = BitVec.ofNat 64 5343542652999060137 := by rw [dataWord_of_bytes 6592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_825 : image.dataWord 6600 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 6600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_826 : image.dataWord 6608 = BitVec.ofNat 64 5343542652999046075 := by rw [dataWord_of_bytes 6608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_827 : image.dataWord 6616 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 6616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_828 : image.dataWord 6624 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 6624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_829 : image.dataWord 6632 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 6632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_830 : image.dataWord 6640 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 6640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_831 : image.dataWord 6648 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 6648 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_25 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (800 + r)) = BitVec.ofNat 64 (dataTableWords.getD (800 + r) 0) := by
  match r with
  | 0 => exact dataWord_800
  | 1 => exact dataWord_801
  | 2 => exact dataWord_802
  | 3 => exact dataWord_803
  | 4 => exact dataWord_804
  | 5 => exact dataWord_805
  | 6 => exact dataWord_806
  | 7 => exact dataWord_807
  | 8 => exact dataWord_808
  | 9 => exact dataWord_809
  | 10 => exact dataWord_810
  | 11 => exact dataWord_811
  | 12 => exact dataWord_812
  | 13 => exact dataWord_813
  | 14 => exact dataWord_814
  | 15 => exact dataWord_815
  | 16 => exact dataWord_816
  | 17 => exact dataWord_817
  | 18 => exact dataWord_818
  | 19 => exact dataWord_819
  | 20 => exact dataWord_820
  | 21 => exact dataWord_821
  | 22 => exact dataWord_822
  | 23 => exact dataWord_823
  | 24 => exact dataWord_824
  | 25 => exact dataWord_825
  | 26 => exact dataWord_826
  | 27 => exact dataWord_827
  | 28 => exact dataWord_828
  | 29 => exact dataWord_829
  | 30 => exact dataWord_830
  | 31 => exact dataWord_831
  | _ + 32 => omega

private theorem dataWord_832 : image.dataWord 6656 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_833 : image.dataWord 6664 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_834 : image.dataWord 6672 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6672 (by unfold dataLen; omega)]; rfl
private theorem dataWord_835 : image.dataWord 6680 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_836 : image.dataWord 6688 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_837 : image.dataWord 6696 = BitVec.ofNat 64 768156378520305684 := by rw [dataWord_of_bytes 6696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_838 : image.dataWord 6704 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 6704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_839 : image.dataWord 6712 = BitVec.ofNat 64 1058642986959572270 := by rw [dataWord_of_bytes 6712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_840 : image.dataWord 6720 = BitVec.ofNat 64 1203886291179212594 := by rw [dataWord_of_bytes 6720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_841 : image.dataWord 6728 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 6728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_842 : image.dataWord 6736 = BitVec.ofNat 64 1421811643355697978 := by rw [dataWord_of_bytes 6736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_843 : image.dataWord 6744 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_844 : image.dataWord 6752 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_845 : image.dataWord 6760 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_846 : image.dataWord 6768 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_847 : image.dataWord 6776 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_848 : image.dataWord 6784 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_849 : image.dataWord 6792 = BitVec.ofNat 64 1421811643355712040 := by rw [dataWord_of_bytes 6792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_850 : image.dataWord 6800 = BitVec.ofNat 64 5307292221869607464 := by rw [dataWord_of_bytes 6800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_851 : image.dataWord 6808 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 6808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_852 : image.dataWord 6816 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 6816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_853 : image.dataWord 6824 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 6824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_854 : image.dataWord 6832 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 6832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_855 : image.dataWord 6840 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 6840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_856 : image.dataWord 6848 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_857 : image.dataWord 6856 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_858 : image.dataWord 6864 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_859 : image.dataWord 6872 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_860 : image.dataWord 6880 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_861 : image.dataWord 6888 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_862 : image.dataWord 6896 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_863 : image.dataWord 6904 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6904 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_26 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (832 + r)) = BitVec.ofNat 64 (dataTableWords.getD (832 + r) 0) := by
  match r with
  | 0 => exact dataWord_832
  | 1 => exact dataWord_833
  | 2 => exact dataWord_834
  | 3 => exact dataWord_835
  | 4 => exact dataWord_836
  | 5 => exact dataWord_837
  | 6 => exact dataWord_838
  | 7 => exact dataWord_839
  | 8 => exact dataWord_840
  | 9 => exact dataWord_841
  | 10 => exact dataWord_842
  | 11 => exact dataWord_843
  | 12 => exact dataWord_844
  | 13 => exact dataWord_845
  | 14 => exact dataWord_846
  | 15 => exact dataWord_847
  | 16 => exact dataWord_848
  | 17 => exact dataWord_849
  | 18 => exact dataWord_850
  | 19 => exact dataWord_851
  | 20 => exact dataWord_852
  | 21 => exact dataWord_853
  | 22 => exact dataWord_854
  | 23 => exact dataWord_855
  | 24 => exact dataWord_856
  | 25 => exact dataWord_857
  | 26 => exact dataWord_858
  | 27 => exact dataWord_859
  | 28 => exact dataWord_860
  | 29 => exact dataWord_861
  | 30 => exact dataWord_862
  | 31 => exact dataWord_863
  | _ + 32 => omega

private theorem dataWord_864 : image.dataWord 6912 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_865 : image.dataWord 6920 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 6920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_866 : image.dataWord 6928 = BitVec.ofNat 64 86061301780 := by rw [dataWord_of_bytes 6928 (by unfold dataLen; omega)]; rfl
private theorem dataWord_867 : image.dataWord 6936 = BitVec.ofNat 64 114561509531910164 := by rw [dataWord_of_bytes 6936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_868 : image.dataWord 6944 = BitVec.ofNat 64 259804813751550488 := by rw [dataWord_of_bytes 6944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_869 : image.dataWord 6952 = BitVec.ofNat 64 405048117971190812 := by rw [dataWord_of_bytes 6952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_870 : image.dataWord 6960 = BitVec.ofNat 64 550291422190831136 := by rw [dataWord_of_bytes 6960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_871 : image.dataWord 6968 = BitVec.ofNat 64 695534726410471460 := by rw [dataWord_of_bytes 6968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_872 : image.dataWord 6976 = BitVec.ofNat 64 768156379441859112 := by rw [dataWord_of_bytes 6976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_873 : image.dataWord 6984 = BitVec.ofNat 64 913399682739931946 := by rw [dataWord_of_bytes 6984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_874 : image.dataWord 6992 = BitVec.ofNat 64 1058642986959572270 := by rw [dataWord_of_bytes 6992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_875 : image.dataWord 7000 = BitVec.ofNat 64 1203886291179212594 := by rw [dataWord_of_bytes 7000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_876 : image.dataWord 7008 = BitVec.ofNat 64 1349129595398852918 := by rw [dataWord_of_bytes 7008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_877 : image.dataWord 7016 = BitVec.ofNat 64 1494372899618493242 := by rw [dataWord_of_bytes 7016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_878 : image.dataWord 7024 = BitVec.ofNat 64 5525096782352028990 := by rw [dataWord_of_bytes 7024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_879 : image.dataWord 7032 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 7032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_880 : image.dataWord 7040 = BitVec.ofNat 64 6941279395262122536 := by rw [dataWord_of_bytes 7040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_881 : image.dataWord 7048 = BitVec.ofNat 64 6796036091042488275 := by rw [dataWord_of_bytes 7048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_882 : image.dataWord 7056 = BitVec.ofNat 64 1494372899618512335 := by rw [dataWord_of_bytes 7056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_883 : image.dataWord 7064 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 7064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_884 : image.dataWord 7072 = BitVec.ofNat 64 1784859508057773890 := by rw [dataWord_of_bytes 7072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_885 : image.dataWord 7080 = BitVec.ofNat 64 1930102812277414214 := by rw [dataWord_of_bytes 7080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_886 : image.dataWord 7088 = BitVec.ofNat 64 2075346116497054538 := by rw [dataWord_of_bytes 7088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_887 : image.dataWord 7096 = BitVec.ofNat 64 6033448348042337614 := by rw [dataWord_of_bytes 7096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_888 : image.dataWord 7104 = BitVec.ofNat 64 6033448348042337614 := by rw [dataWord_of_bytes 7104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_889 : image.dataWord 7112 = BitVec.ofNat 64 6033448348042337614 := by rw [dataWord_of_bytes 7112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_890 : image.dataWord 7120 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 7120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_891 : image.dataWord 7128 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 7128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_892 : image.dataWord 7136 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 7136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_893 : image.dataWord 7144 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 7144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_894 : image.dataWord 7152 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 7152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_895 : image.dataWord 7160 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 7160 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_27 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (864 + r)) = BitVec.ofNat 64 (dataTableWords.getD (864 + r) 0) := by
  match r with
  | 0 => exact dataWord_864
  | 1 => exact dataWord_865
  | 2 => exact dataWord_866
  | 3 => exact dataWord_867
  | 4 => exact dataWord_868
  | 5 => exact dataWord_869
  | 6 => exact dataWord_870
  | 7 => exact dataWord_871
  | 8 => exact dataWord_872
  | 9 => exact dataWord_873
  | 10 => exact dataWord_874
  | 11 => exact dataWord_875
  | 12 => exact dataWord_876
  | 13 => exact dataWord_877
  | 14 => exact dataWord_878
  | 15 => exact dataWord_879
  | 16 => exact dataWord_880
  | 17 => exact dataWord_881
  | 18 => exact dataWord_882
  | 19 => exact dataWord_883
  | 20 => exact dataWord_884
  | 21 => exact dataWord_885
  | 22 => exact dataWord_886
  | 23 => exact dataWord_887
  | 24 => exact dataWord_888
  | 25 => exact dataWord_889
  | 26 => exact dataWord_890
  | 27 => exact dataWord_891
  | 28 => exact dataWord_892
  | 29 => exact dataWord_893
  | 30 => exact dataWord_894
  | 31 => exact dataWord_895
  | _ + 32 => omega

private theorem dataWord_896 : image.dataWord 7168 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 7168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_897 : image.dataWord 7176 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 7176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_898 : image.dataWord 7184 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 7184 (by unfold dataLen; omega)]; rfl
private theorem dataWord_899 : image.dataWord 7192 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 7192 (by unfold dataLen; omega)]; rfl
private theorem dataWord_900 : image.dataWord 7200 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7200 (by unfold dataLen; omega)]; rfl
private theorem dataWord_901 : image.dataWord 7208 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7208 (by unfold dataLen; omega)]; rfl
private theorem dataWord_902 : image.dataWord 7216 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 7216 (by unfold dataLen; omega)]; rfl
private theorem dataWord_903 : image.dataWord 7224 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 7224 (by unfold dataLen; omega)]; rfl
private theorem dataWord_904 : image.dataWord 7232 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 7232 (by unfold dataLen; omega)]; rfl
private theorem dataWord_905 : image.dataWord 7240 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 7240 (by unfold dataLen; omega)]; rfl
private theorem dataWord_906 : image.dataWord 7248 = BitVec.ofNat 64 5307231826022568504 := by rw [dataWord_of_bytes 7248 (by unfold dataLen; omega)]; rfl
private theorem dataWord_907 : image.dataWord 7256 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7256 (by unfold dataLen; omega)]; rfl
private theorem dataWord_908 : image.dataWord 7264 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7264 (by unfold dataLen; omega)]; rfl
private theorem dataWord_909 : image.dataWord 7272 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7272 (by unfold dataLen; omega)]; rfl
private theorem dataWord_910 : image.dataWord 7280 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7280 (by unfold dataLen; omega)]; rfl
private theorem dataWord_911 : image.dataWord 7288 = BitVec.ofNat 64 1349190541923259194 := by rw [dataWord_of_bytes 7288 (by unfold dataLen; omega)]; rfl
private theorem dataWord_912 : image.dataWord 7296 = BitVec.ofNat 64 1494372899618493242 := by rw [dataWord_of_bytes 7296 (by unfold dataLen; omega)]; rfl
private theorem dataWord_913 : image.dataWord 7304 = BitVec.ofNat 64 1639616203838133566 := by rw [dataWord_of_bytes 7304 (by unfold dataLen; omega)]; rfl
private theorem dataWord_914 : image.dataWord 7312 = BitVec.ofNat 64 1784859508057773890 := by rw [dataWord_of_bytes 7312 (by unfold dataLen; omega)]; rfl
private theorem dataWord_915 : image.dataWord 7320 = BitVec.ofNat 64 1930102812277414214 := by rw [dataWord_of_bytes 7320 (by unfold dataLen; omega)]; rfl
private theorem dataWord_916 : image.dataWord 7328 = BitVec.ofNat 64 2075346116497054538 := by rw [dataWord_of_bytes 7328 (by unfold dataLen; omega)]; rfl
private theorem dataWord_917 : image.dataWord 7336 = BitVec.ofNat 64 2147967768606888762 := by rw [dataWord_of_bytes 7336 (by unfold dataLen; omega)]; rfl
private theorem dataWord_918 : image.dataWord 7344 = BitVec.ofNat 64 7013827907240926800 := by rw [dataWord_of_bytes 7344 (by unfold dataLen; omega)]; rfl
private theorem dataWord_919 : image.dataWord 7352 = BitVec.ofNat 64 6868657743152308437 := by rw [dataWord_of_bytes 7352 (by unfold dataLen; omega)]; rfl
private theorem dataWord_920 : image.dataWord 7360 = BitVec.ofNat 64 6723414438932668113 := by rw [dataWord_of_bytes 7360 (by unfold dataLen; omega)]; rfl
private theorem dataWord_921 : image.dataWord 7368 = BitVec.ofNat 64 6578171134713027789 := by rw [dataWord_of_bytes 7368 (by unfold dataLen; omega)]; rfl
private theorem dataWord_922 : image.dataWord 7376 = BitVec.ofNat 64 6432927830493387465 := by rw [dataWord_of_bytes 7376 (by unfold dataLen; omega)]; rfl
private theorem dataWord_923 : image.dataWord 7384 = BitVec.ofNat 64 6287684526273747141 := by rw [dataWord_of_bytes 7384 (by unfold dataLen; omega)]; rfl
private theorem dataWord_924 : image.dataWord 7392 = BitVec.ofNat 64 6142441222054106817 := by rw [dataWord_of_bytes 7392 (by unfold dataLen; omega)]; rfl
private theorem dataWord_925 : image.dataWord 7400 = BitVec.ofNat 64 5997197917834466493 := by rw [dataWord_of_bytes 7400 (by unfold dataLen; omega)]; rfl
private theorem dataWord_926 : image.dataWord 7408 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 7408 (by unfold dataLen; omega)]; rfl
private theorem dataWord_927 : image.dataWord 7416 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 7416 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_28 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (896 + r)) = BitVec.ofNat 64 (dataTableWords.getD (896 + r) 0) := by
  match r with
  | 0 => exact dataWord_896
  | 1 => exact dataWord_897
  | 2 => exact dataWord_898
  | 3 => exact dataWord_899
  | 4 => exact dataWord_900
  | 5 => exact dataWord_901
  | 6 => exact dataWord_902
  | 7 => exact dataWord_903
  | 8 => exact dataWord_904
  | 9 => exact dataWord_905
  | 10 => exact dataWord_906
  | 11 => exact dataWord_907
  | 12 => exact dataWord_908
  | 13 => exact dataWord_909
  | 14 => exact dataWord_910
  | 15 => exact dataWord_911
  | 16 => exact dataWord_912
  | 17 => exact dataWord_913
  | 18 => exact dataWord_914
  | 19 => exact dataWord_915
  | 20 => exact dataWord_916
  | 21 => exact dataWord_917
  | 22 => exact dataWord_918
  | 23 => exact dataWord_919
  | 24 => exact dataWord_920
  | 25 => exact dataWord_921
  | 26 => exact dataWord_922
  | 27 => exact dataWord_923
  | 28 => exact dataWord_924
  | 29 => exact dataWord_925
  | 30 => exact dataWord_926
  | 31 => exact dataWord_927
  | _ + 32 => omega

private theorem dataWord_928 : image.dataWord 7424 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 7424 (by unfold dataLen; omega)]; rfl
private theorem dataWord_929 : image.dataWord 7432 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 7432 (by unfold dataLen; omega)]; rfl
private theorem dataWord_930 : image.dataWord 7440 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 7440 (by unfold dataLen; omega)]; rfl
private theorem dataWord_931 : image.dataWord 7448 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 7448 (by unfold dataLen; omega)]; rfl
private theorem dataWord_932 : image.dataWord 7456 = BitVec.ofNat 64 2039095686289183417 := by rw [dataWord_of_bytes 7456 (by unfold dataLen; omega)]; rfl
private theorem dataWord_933 : image.dataWord 7464 = BitVec.ofNat 64 78250683477007564 := by rw [dataWord_of_bytes 7464 (by unfold dataLen; omega)]; rfl
private theorem dataWord_934 : image.dataWord 7472 = BitVec.ofNat 64 223493987696640407 := by rw [dataWord_of_bytes 7472 (by unfold dataLen; omega)]; rfl
private theorem dataWord_935 : image.dataWord 7480 = BitVec.ofNat 64 368737291916280731 := by rw [dataWord_of_bytes 7480 (by unfold dataLen; omega)]; rfl
private theorem dataWord_936 : image.dataWord 7488 = BitVec.ofNat 64 513980596135921055 := by rw [dataWord_of_bytes 7488 (by unfold dataLen; omega)]; rfl
private theorem dataWord_937 : image.dataWord 7496 = BitVec.ofNat 64 659223900355561379 := by rw [dataWord_of_bytes 7496 (by unfold dataLen; omega)]; rfl
private theorem dataWord_938 : image.dataWord 7504 = BitVec.ofNat 64 4617386526826301863 := by rw [dataWord_of_bytes 7504 (by unfold dataLen; omega)]; rfl
private theorem dataWord_939 : image.dataWord 7512 = BitVec.ofNat 64 5888265439669736250 := by rw [dataWord_of_bytes 7512 (by unfold dataLen; omega)]; rfl
private theorem dataWord_940 : image.dataWord 7520 = BitVec.ofNat 64 5743022135450095926 := by rw [dataWord_of_bytes 7520 (by unfold dataLen; omega)]; rfl
private theorem dataWord_941 : image.dataWord 7528 = BitVec.ofNat 64 5597778831230455602 := by rw [dataWord_of_bytes 7528 (by unfold dataLen; omega)]; rfl
private theorem dataWord_942 : image.dataWord 7536 = BitVec.ofNat 64 5452535527010815278 := by rw [dataWord_of_bytes 7536 (by unfold dataLen; omega)]; rfl
private theorem dataWord_943 : image.dataWord 7544 = BitVec.ofNat 64 5307292222791174954 := by rw [dataWord_of_bytes 7544 (by unfold dataLen; omega)]; rfl
private theorem dataWord_944 : image.dataWord 7552 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7552 (by unfold dataLen; omega)]; rfl
private theorem dataWord_945 : image.dataWord 7560 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7560 (by unfold dataLen; omega)]; rfl
private theorem dataWord_946 : image.dataWord 7568 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7568 (by unfold dataLen; omega)]; rfl
private theorem dataWord_947 : image.dataWord 7576 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 7576 (by unfold dataLen; omega)]; rfl
private theorem dataWord_948 : image.dataWord 7584 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 7584 (by unfold dataLen; omega)]; rfl
private theorem dataWord_949 : image.dataWord 7592 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 7592 (by unfold dataLen; omega)]; rfl
private theorem dataWord_950 : image.dataWord 7600 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 7600 (by unfold dataLen; omega)]; rfl
private theorem dataWord_951 : image.dataWord 7608 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 7608 (by unfold dataLen; omega)]; rfl
private theorem dataWord_952 : image.dataWord 7616 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7616 (by unfold dataLen; omega)]; rfl
private theorem dataWord_953 : image.dataWord 7624 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7624 (by unfold dataLen; omega)]; rfl
private theorem dataWord_954 : image.dataWord 7632 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7632 (by unfold dataLen; omega)]; rfl
private theorem dataWord_955 : image.dataWord 7640 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7640 (by unfold dataLen; omega)]; rfl
private theorem dataWord_956 : image.dataWord 7648 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7648 (by unfold dataLen; omega)]; rfl
private theorem dataWord_957 : image.dataWord 7656 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7656 (by unfold dataLen; omega)]; rfl
private theorem dataWord_958 : image.dataWord 7664 = BitVec.ofNat 64 840778030630111784 := by rw [dataWord_of_bytes 7664 (by unfold dataLen; omega)]; rfl
private theorem dataWord_959 : image.dataWord 7672 = BitVec.ofNat 64 986021334849752108 := by rw [dataWord_of_bytes 7672 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_29 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (928 + r)) = BitVec.ofNat 64 (dataTableWords.getD (928 + r) 0) := by
  match r with
  | 0 => exact dataWord_928
  | 1 => exact dataWord_929
  | 2 => exact dataWord_930
  | 3 => exact dataWord_931
  | 4 => exact dataWord_932
  | 5 => exact dataWord_933
  | 6 => exact dataWord_934
  | 7 => exact dataWord_935
  | 8 => exact dataWord_936
  | 9 => exact dataWord_937
  | 10 => exact dataWord_938
  | 11 => exact dataWord_939
  | 12 => exact dataWord_940
  | 13 => exact dataWord_941
  | 14 => exact dataWord_942
  | 15 => exact dataWord_943
  | 16 => exact dataWord_944
  | 17 => exact dataWord_945
  | 18 => exact dataWord_946
  | 19 => exact dataWord_947
  | 20 => exact dataWord_948
  | 21 => exact dataWord_949
  | 22 => exact dataWord_950
  | 23 => exact dataWord_951
  | 24 => exact dataWord_952
  | 25 => exact dataWord_953
  | 26 => exact dataWord_954
  | 27 => exact dataWord_955
  | 28 => exact dataWord_956
  | 29 => exact dataWord_957
  | 30 => exact dataWord_958
  | 31 => exact dataWord_959
  | _ + 32 => omega

private theorem dataWord_960 : image.dataWord 7680 = BitVec.ofNat 64 1131264639069392432 := by rw [dataWord_of_bytes 7680 (by unfold dataLen; omega)]; rfl
private theorem dataWord_961 : image.dataWord 7688 = BitVec.ofNat 64 1276507943289032756 := by rw [dataWord_of_bytes 7688 (by unfold dataLen; omega)]; rfl
private theorem dataWord_962 : image.dataWord 7696 = BitVec.ofNat 64 5307231826022568504 := by rw [dataWord_of_bytes 7696 (by unfold dataLen; omega)]; rfl
private theorem dataWord_963 : image.dataWord 7704 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7704 (by unfold dataLen; omega)]; rfl
private theorem dataWord_964 : image.dataWord 7712 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7712 (by unfold dataLen; omega)]; rfl
private theorem dataWord_965 : image.dataWord 7720 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7720 (by unfold dataLen; omega)]; rfl
private theorem dataWord_966 : image.dataWord 7728 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7728 (by unfold dataLen; omega)]; rfl
private theorem dataWord_967 : image.dataWord 7736 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7736 (by unfold dataLen; omega)]; rfl
private theorem dataWord_968 : image.dataWord 7744 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7744 (by unfold dataLen; omega)]; rfl
private theorem dataWord_969 : image.dataWord 7752 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7752 (by unfold dataLen; omega)]; rfl
private theorem dataWord_970 : image.dataWord 7760 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7760 (by unfold dataLen; omega)]; rfl
private theorem dataWord_971 : image.dataWord 7768 = BitVec.ofNat 64 5307231826944135994 := by rw [dataWord_of_bytes 7768 (by unfold dataLen; omega)]; rfl
private theorem dataWord_972 : image.dataWord 7776 = BitVec.ofNat 64 5162048918571534630 := by rw [dataWord_of_bytes 7776 (by unfold dataLen; omega)]; rfl
private theorem dataWord_973 : image.dataWord 7784 = BitVec.ofNat 64 5016805614351894306 := by rw [dataWord_of_bytes 7784 (by unfold dataLen; omega)]; rfl
private theorem dataWord_974 : image.dataWord 7792 = BitVec.ofNat 64 4871562310132253982 := by rw [dataWord_of_bytes 7792 (by unfold dataLen; omega)]; rfl
private theorem dataWord_975 : image.dataWord 7800 = BitVec.ofNat 64 4726319005912613658 := by rw [dataWord_of_bytes 7800 (by unfold dataLen; omega)]; rfl
private theorem dataWord_976 : image.dataWord 7808 = BitVec.ofNat 64 695595123179077910 := by rw [dataWord_of_bytes 7808 (by unfold dataLen; omega)]; rfl
private theorem dataWord_977 : image.dataWord 7816 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7816 (by unfold dataLen; omega)]; rfl
private theorem dataWord_978 : image.dataWord 7824 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7824 (by unfold dataLen; omega)]; rfl
private theorem dataWord_979 : image.dataWord 7832 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7832 (by unfold dataLen; omega)]; rfl
private theorem dataWord_980 : image.dataWord 7840 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7840 (by unfold dataLen; omega)]; rfl
private theorem dataWord_981 : image.dataWord 7848 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7848 (by unfold dataLen; omega)]; rfl
private theorem dataWord_982 : image.dataWord 7856 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7856 (by unfold dataLen; omega)]; rfl
private theorem dataWord_983 : image.dataWord 7864 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7864 (by unfold dataLen; omega)]; rfl
private theorem dataWord_984 : image.dataWord 7872 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7872 (by unfold dataLen; omega)]; rfl
private theorem dataWord_985 : image.dataWord 7880 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7880 (by unfold dataLen; omega)]; rfl
private theorem dataWord_986 : image.dataWord 7888 = BitVec.ofNat 64 695595122257510420 := by rw [dataWord_of_bytes 7888 (by unfold dataLen; omega)]; rfl
private theorem dataWord_987 : image.dataWord 7896 = BitVec.ofNat 64 86061301780 := by rw [dataWord_of_bytes 7896 (by unfold dataLen; omega)]; rfl
private theorem dataWord_988 : image.dataWord 7904 = BitVec.ofNat 64 6941279395262128599 := by rw [dataWord_of_bytes 7904 (by unfold dataLen; omega)]; rfl
private theorem dataWord_989 : image.dataWord 7912 = BitVec.ofNat 64 6796036091042488275 := by rw [dataWord_of_bytes 7912 (by unfold dataLen; omega)]; rfl
private theorem dataWord_990 : image.dataWord 7920 = BitVec.ofNat 64 6650792786822847951 := by rw [dataWord_of_bytes 7920 (by unfold dataLen; omega)]; rfl
private theorem dataWord_991 : image.dataWord 7928 = BitVec.ofNat 64 6505549482603207627 := by rw [dataWord_of_bytes 7928 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_30 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (960 + r)) = BitVec.ofNat 64 (dataTableWords.getD (960 + r) 0) := by
  match r with
  | 0 => exact dataWord_960
  | 1 => exact dataWord_961
  | 2 => exact dataWord_962
  | 3 => exact dataWord_963
  | 4 => exact dataWord_964
  | 5 => exact dataWord_965
  | 6 => exact dataWord_966
  | 7 => exact dataWord_967
  | 8 => exact dataWord_968
  | 9 => exact dataWord_969
  | 10 => exact dataWord_970
  | 11 => exact dataWord_971
  | 12 => exact dataWord_972
  | 13 => exact dataWord_973
  | 14 => exact dataWord_974
  | 15 => exact dataWord_975
  | 16 => exact dataWord_976
  | 17 => exact dataWord_977
  | 18 => exact dataWord_978
  | 19 => exact dataWord_979
  | 20 => exact dataWord_980
  | 21 => exact dataWord_981
  | 22 => exact dataWord_982
  | 23 => exact dataWord_983
  | 24 => exact dataWord_984
  | 25 => exact dataWord_985
  | 26 => exact dataWord_986
  | 27 => exact dataWord_987
  | 28 => exact dataWord_988
  | 29 => exact dataWord_989
  | 30 => exact dataWord_990
  | 31 => exact dataWord_991
  | _ + 32 => omega

private theorem dataWord_992 : image.dataWord 7936 = BitVec.ofNat 64 6360306178383567303 := by rw [dataWord_of_bytes 7936 (by unfold dataLen; omega)]; rfl
private theorem dataWord_993 : image.dataWord 7944 = BitVec.ofNat 64 5666707395205059 := by rw [dataWord_of_bytes 7944 (by unfold dataLen; omega)]; rfl
private theorem dataWord_994 : image.dataWord 7952 = BitVec.ofNat 64 150872335586820245 := by rw [dataWord_of_bytes 7952 (by unfold dataLen; omega)]; rfl
private theorem dataWord_995 : image.dataWord 7960 = BitVec.ofNat 64 296115639806460569 := by rw [dataWord_of_bytes 7960 (by unfold dataLen; omega)]; rfl
private theorem dataWord_996 : image.dataWord 7968 = BitVec.ofNat 64 441358944026100893 := by rw [dataWord_of_bytes 7968 (by unfold dataLen; omega)]; rfl
private theorem dataWord_997 : image.dataWord 7976 = BitVec.ofNat 64 513980597505579076 := by rw [dataWord_of_bytes 7976 (by unfold dataLen; omega)]; rfl
private theorem dataWord_998 : image.dataWord 7984 = BitVec.ofNat 64 586602249581582146 := by rw [dataWord_of_bytes 7984 (by unfold dataLen; omega)]; rfl
private theorem dataWord_999 : image.dataWord 7992 = BitVec.ofNat 64 659223901657585216 := by rw [dataWord_of_bytes 7992 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1000 : image.dataWord 8000 = BitVec.ofNat 64 731845553733588286 := by rw [dataWord_of_bytes 8000 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1001 : image.dataWord 8008 = BitVec.ofNat 64 5960887091779556412 := by rw [dataWord_of_bytes 8008 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1002 : image.dataWord 8016 = BitVec.ofNat 64 5815643787559916088 := by rw [dataWord_of_bytes 8016 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1003 : image.dataWord 8024 = BitVec.ofNat 64 5670400483340275764 := by rw [dataWord_of_bytes 8024 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1004 : image.dataWord 8032 = BitVec.ofNat 64 5525157179120635440 := by rw [dataWord_of_bytes 8032 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1005 : image.dataWord 8040 = BitVec.ofNat 64 5379913874900995116 := by rw [dataWord_of_bytes 8040 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1006 : image.dataWord 8048 = BitVec.ofNat 64 5379853479053956156 := by rw [dataWord_of_bytes 8048 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1007 : image.dataWord 8056 = BitVec.ofNat 64 7013901046974583868 := by rw [dataWord_of_bytes 8056 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1008 : image.dataWord 8064 = BitVec.ofNat 64 6868657743152308437 := by rw [dataWord_of_bytes 8064 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1009 : image.dataWord 8072 = BitVec.ofNat 64 6723414438932668113 := by rw [dataWord_of_bytes 8072 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1010 : image.dataWord 8080 = BitVec.ofNat 64 6578171134713027789 := by rw [dataWord_of_bytes 8080 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1011 : image.dataWord 8088 = BitVec.ofNat 64 6432927830493387465 := by rw [dataWord_of_bytes 8088 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1012 : image.dataWord 8096 = BitVec.ofNat 64 6287684526273747141 := by rw [dataWord_of_bytes 8096 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1013 : image.dataWord 8104 = BitVec.ofNat 64 6142441222054106817 := by rw [dataWord_of_bytes 8104 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1014 : image.dataWord 8112 = BitVec.ofNat 64 6069759174097261757 := by rw [dataWord_of_bytes 8112 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1015 : image.dataWord 8120 = BitVec.ofNat 64 6069759174097247695 := by rw [dataWord_of_bytes 8120 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1016 : image.dataWord 8128 = BitVec.ofNat 64 6069759174097247695 := by rw [dataWord_of_bytes 8128 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1017 : image.dataWord 8136 = BitVec.ofNat 64 6069759174097247695 := by rw [dataWord_of_bytes 8136 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1018 : image.dataWord 8144 = BitVec.ofNat 64 5924576265724646459 := by rw [dataWord_of_bytes 8144 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1019 : image.dataWord 8152 = BitVec.ofNat 64 5779332961505006007 := by rw [dataWord_of_bytes 8152 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1020 : image.dataWord 8160 = BitVec.ofNat 64 5634089657285365683 := by rw [dataWord_of_bytes 8160 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1021 : image.dataWord 8168 = BitVec.ofNat 64 5488846353065725359 := by rw [dataWord_of_bytes 8168 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1022 : image.dataWord 8176 = BitVec.ofNat 64 5343603048846085035 := by rw [dataWord_of_bytes 8176 (by unfold dataLen; omega)]; rfl
private theorem dataWord_1023 : image.dataWord 8184 = BitVec.ofNat 64 1312879166112549287 := by rw [dataWord_of_bytes 8184 (by unfold dataLen; omega)]; rfl
theorem dataWord_chunk_31 (r : Nat) (hr : r < 32) :
    image.dataWord (8 * (992 + r)) = BitVec.ofNat 64 (dataTableWords.getD (992 + r) 0) := by
  match r with
  | 0 => exact dataWord_992
  | 1 => exact dataWord_993
  | 2 => exact dataWord_994
  | 3 => exact dataWord_995
  | 4 => exact dataWord_996
  | 5 => exact dataWord_997
  | 6 => exact dataWord_998
  | 7 => exact dataWord_999
  | 8 => exact dataWord_1000
  | 9 => exact dataWord_1001
  | 10 => exact dataWord_1002
  | 11 => exact dataWord_1003
  | 12 => exact dataWord_1004
  | 13 => exact dataWord_1005
  | 14 => exact dataWord_1006
  | 15 => exact dataWord_1007
  | 16 => exact dataWord_1008
  | 17 => exact dataWord_1009
  | 18 => exact dataWord_1010
  | 19 => exact dataWord_1011
  | 20 => exact dataWord_1012
  | 21 => exact dataWord_1013
  | 22 => exact dataWord_1014
  | 23 => exact dataWord_1015
  | 24 => exact dataWord_1016
  | 25 => exact dataWord_1017
  | 26 => exact dataWord_1018
  | 27 => exact dataWord_1019
  | 28 => exact dataWord_1020
  | 29 => exact dataWord_1021
  | 30 => exact dataWord_1022
  | 31 => exact dataWord_1023
  | _ + 32 => omega

end HermiteSVP.Gen
