import Submission.Code

/-! Exact `image.dataWord (8 * idx)` evaluations for the packed `dim-33` schedule table (`k = 29..33`). -/
namespace HermiteSVP.Gen

open Riscv

private theorem dataWord_of_bytes (off : Nat) (h : off + 7 < dataLen) :
    image.dataWord off = BitVec.ofNat 64 (
      (((getDataChunk (off / 32))[off % 32]?).map (BitVec.ofNat 8) |>.getD 0).toNat * 2 ^ 0 +
      (((getDataChunk ((off + 1) / 32))[(off + 1) % 32]?).map (BitVec.ofNat 8) |>.getD 0).toNat * 2 ^ 8 +
      (((getDataChunk ((off + 2) / 32))[(off + 2) % 32]?).map (BitVec.ofNat 8) |>.getD 0).toNat * 2 ^ 16 +
      (((getDataChunk ((off + 3) / 32))[(off + 3) % 32]?).map (BitVec.ofNat 8) |>.getD 0).toNat * 2 ^ 24 +
      (((getDataChunk ((off + 4) / 32))[(off + 4) % 32]?).map (BitVec.ofNat 8) |>.getD 0).toNat * 2 ^ 32 +
      (((getDataChunk ((off + 5) / 32))[(off + 5) % 32]?).map (BitVec.ofNat 8) |>.getD 0).toNat * 2 ^ 40 +
      (((getDataChunk ((off + 6) / 32))[(off + 6) % 32]?).map (BitVec.ofNat 8) |>.getD 0).toNat * 2 ^ 48 +
      (((getDataChunk ((off + 7) / 32))[(off + 7) % 32]?).map (BitVec.ofNat 8) |>.getD 0).toNat * 2 ^ 56) := by
  unfold Image.dataWord
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add, Nat.add_zero, Nat.mul_zero]
  rw [data_getElem?_eq off (by omega), data_getElem?_eq (off + 1) (by omega),
      data_getElem?_eq (off + 2) (by omega), data_getElem?_eq (off + 3) (by omega),
      data_getElem?_eq (off + 4) (by omega), data_getElem?_eq (off + 5) (by omega),
      data_getElem?_eq (off + 6) (by omega), data_getElem?_eq (off + 7) (by omega)]

theorem dataWord_0 : image.dataWord 0 = BitVec.ofNat 64 327686 := by rw [dataWord_of_bytes 0 (by unfold dataLen; omega)]; rfl
theorem dataWord_1 : image.dataWord 8 = BitVec.ofNat 64 720906 := by rw [dataWord_of_bytes 8 (by unfold dataLen; omega)]; rfl
theorem dataWord_2 : image.dataWord 16 = BitVec.ofNat 64 1376273 := by rw [dataWord_of_bytes 16 (by unfold dataLen; omega)]; rfl
theorem dataWord_3 : image.dataWord 24 = BitVec.ofNat 64 2490396 := by rw [dataWord_of_bytes 24 (by unfold dataLen; omega)]; rfl
theorem dataWord_4 : image.dataWord 32 = BitVec.ofNat 64 4325432 := by rw [dataWord_of_bytes 32 (by unfold dataLen; omega)]; rfl
theorem dataWord_5 : image.dataWord 40 = BitVec.ofNat 64 29 := by rw [dataWord_of_bytes 40 (by unfold dataLen; omega)]; rfl
theorem dataWord_6 : image.dataWord 48 = BitVec.ofNat 64 69149 := by rw [dataWord_of_bytes 48 (by unfold dataLen; omega)]; rfl
theorem dataWord_7 : image.dataWord 56 = BitVec.ofNat 64 3869 := by rw [dataWord_of_bytes 56 (by unfold dataLen; omega)]; rfl
theorem dataWord_8 : image.dataWord 64 = BitVec.ofNat 64 69405 := by rw [dataWord_of_bytes 64 (by unfold dataLen; omega)]; rfl
theorem dataWord_9 : image.dataWord 72 = BitVec.ofNat 64 16 := by rw [dataWord_of_bytes 72 (by unfold dataLen; omega)]; rfl
theorem dataWord_10 : image.dataWord 80 = BitVec.ofNat 64 65552 := by rw [dataWord_of_bytes 80 (by unfold dataLen; omega)]; rfl
theorem dataWord_11 : image.dataWord 88 = BitVec.ofNat 64 30 := by rw [dataWord_of_bytes 88 (by unfold dataLen; omega)]; rfl
theorem dataWord_12 : image.dataWord 96 = BitVec.ofNat 64 68636 := by rw [dataWord_of_bytes 96 (by unfold dataLen; omega)]; rfl
theorem dataWord_13 : image.dataWord 104 = BitVec.ofNat 64 3356 := by rw [dataWord_of_bytes 104 (by unfold dataLen; omega)]; rfl
theorem dataWord_14 : image.dataWord 112 = BitVec.ofNat 64 68892 := by rw [dataWord_of_bytes 112 (by unfold dataLen; omega)]; rfl
theorem dataWord_15 : image.dataWord 120 = BitVec.ofNat 64 3612 := by rw [dataWord_of_bytes 120 (by unfold dataLen; omega)]; rfl
theorem dataWord_16 : image.dataWord 128 = BitVec.ofNat 64 69148 := by rw [dataWord_of_bytes 128 (by unfold dataLen; omega)]; rfl
theorem dataWord_17 : image.dataWord 136 = BitVec.ofNat 64 3868 := by rw [dataWord_of_bytes 136 (by unfold dataLen; omega)]; rfl
theorem dataWord_18 : image.dataWord 144 = BitVec.ofNat 64 69404 := by rw [dataWord_of_bytes 144 (by unfold dataLen; omega)]; rfl
theorem dataWord_19 : image.dataWord 152 = BitVec.ofNat 64 16 := by rw [dataWord_of_bytes 152 (by unfold dataLen; omega)]; rfl
theorem dataWord_20 : image.dataWord 160 = BitVec.ofNat 64 65552 := by rw [dataWord_of_bytes 160 (by unfold dataLen; omega)]; rfl
theorem dataWord_21 : image.dataWord 168 = BitVec.ofNat 64 31 := by rw [dataWord_of_bytes 168 (by unfold dataLen; omega)]; rfl
theorem dataWord_22 : image.dataWord 176 = BitVec.ofNat 64 67865 := by rw [dataWord_of_bytes 176 (by unfold dataLen; omega)]; rfl
theorem dataWord_23 : image.dataWord 184 = BitVec.ofNat 64 2585 := by rw [dataWord_of_bytes 184 (by unfold dataLen; omega)]; rfl
theorem dataWord_24 : image.dataWord 192 = BitVec.ofNat 64 68121 := by rw [dataWord_of_bytes 192 (by unfold dataLen; omega)]; rfl
theorem dataWord_25 : image.dataWord 200 = BitVec.ofNat 64 2841 := by rw [dataWord_of_bytes 200 (by unfold dataLen; omega)]; rfl
theorem dataWord_26 : image.dataWord 208 = BitVec.ofNat 64 68377 := by rw [dataWord_of_bytes 208 (by unfold dataLen; omega)]; rfl
theorem dataWord_27 : image.dataWord 216 = BitVec.ofNat 64 3097 := by rw [dataWord_of_bytes 216 (by unfold dataLen; omega)]; rfl
theorem dataWord_28 : image.dataWord 224 = BitVec.ofNat 64 68633 := by rw [dataWord_of_bytes 224 (by unfold dataLen; omega)]; rfl
theorem dataWord_29 : image.dataWord 232 = BitVec.ofNat 64 3353 := by rw [dataWord_of_bytes 232 (by unfold dataLen; omega)]; rfl
theorem dataWord_30 : image.dataWord 240 = BitVec.ofNat 64 3359 := by rw [dataWord_of_bytes 240 (by unfold dataLen; omega)]; rfl
theorem dataWord_31 : image.dataWord 248 = BitVec.ofNat 64 68893 := by rw [dataWord_of_bytes 248 (by unfold dataLen; omega)]; rfl
theorem dataWord_32 : image.dataWord 256 = BitVec.ofNat 64 3613 := by rw [dataWord_of_bytes 256 (by unfold dataLen; omega)]; rfl
theorem dataWord_33 : image.dataWord 264 = BitVec.ofNat 64 69149 := by rw [dataWord_of_bytes 264 (by unfold dataLen; omega)]; rfl
theorem dataWord_34 : image.dataWord 272 = BitVec.ofNat 64 3869 := by rw [dataWord_of_bytes 272 (by unfold dataLen; omega)]; rfl
theorem dataWord_35 : image.dataWord 280 = BitVec.ofNat 64 69405 := by rw [dataWord_of_bytes 280 (by unfold dataLen; omega)]; rfl
theorem dataWord_36 : image.dataWord 288 = BitVec.ofNat 64 16 := by rw [dataWord_of_bytes 288 (by unfold dataLen; omega)]; rfl
theorem dataWord_37 : image.dataWord 296 = BitVec.ofNat 64 65552 := by rw [dataWord_of_bytes 296 (by unfold dataLen; omega)]; rfl
theorem dataWord_38 : image.dataWord 304 = BitVec.ofNat 64 32 := by rw [dataWord_of_bytes 304 (by unfold dataLen; omega)]; rfl
theorem dataWord_39 : image.dataWord 312 = BitVec.ofNat 64 66580 := by rw [dataWord_of_bytes 312 (by unfold dataLen; omega)]; rfl
theorem dataWord_40 : image.dataWord 320 = BitVec.ofNat 64 1300 := by rw [dataWord_of_bytes 320 (by unfold dataLen; omega)]; rfl
theorem dataWord_41 : image.dataWord 328 = BitVec.ofNat 64 66836 := by rw [dataWord_of_bytes 328 (by unfold dataLen; omega)]; rfl
theorem dataWord_42 : image.dataWord 336 = BitVec.ofNat 64 1556 := by rw [dataWord_of_bytes 336 (by unfold dataLen; omega)]; rfl
theorem dataWord_43 : image.dataWord 344 = BitVec.ofNat 64 67092 := by rw [dataWord_of_bytes 344 (by unfold dataLen; omega)]; rfl
theorem dataWord_44 : image.dataWord 352 = BitVec.ofNat 64 1812 := by rw [dataWord_of_bytes 352 (by unfold dataLen; omega)]; rfl
theorem dataWord_45 : image.dataWord 360 = BitVec.ofNat 64 67348 := by rw [dataWord_of_bytes 360 (by unfold dataLen; omega)]; rfl
theorem dataWord_46 : image.dataWord 368 = BitVec.ofNat 64 2068 := by rw [dataWord_of_bytes 368 (by unfold dataLen; omega)]; rfl
theorem dataWord_47 : image.dataWord 376 = BitVec.ofNat 64 2072 := by rw [dataWord_of_bytes 376 (by unfold dataLen; omega)]; rfl
theorem dataWord_48 : image.dataWord 384 = BitVec.ofNat 64 67608 := by rw [dataWord_of_bytes 384 (by unfold dataLen; omega)]; rfl
theorem dataWord_49 : image.dataWord 392 = BitVec.ofNat 64 2328 := by rw [dataWord_of_bytes 392 (by unfold dataLen; omega)]; rfl
theorem dataWord_50 : image.dataWord 400 = BitVec.ofNat 64 67864 := by rw [dataWord_of_bytes 400 (by unfold dataLen; omega)]; rfl
theorem dataWord_51 : image.dataWord 408 = BitVec.ofNat 64 2584 := by rw [dataWord_of_bytes 408 (by unfold dataLen; omega)]; rfl
theorem dataWord_52 : image.dataWord 416 = BitVec.ofNat 64 68120 := by rw [dataWord_of_bytes 416 (by unfold dataLen; omega)]; rfl
theorem dataWord_53 : image.dataWord 424 = BitVec.ofNat 64 2840 := by rw [dataWord_of_bytes 424 (by unfold dataLen; omega)]; rfl
theorem dataWord_54 : image.dataWord 432 = BitVec.ofNat 64 68376 := by rw [dataWord_of_bytes 432 (by unfold dataLen; omega)]; rfl
theorem dataWord_55 : image.dataWord 440 = BitVec.ofNat 64 3096 := by rw [dataWord_of_bytes 440 (by unfold dataLen; omega)]; rfl
theorem dataWord_56 : image.dataWord 448 = BitVec.ofNat 64 3104 := by rw [dataWord_of_bytes 448 (by unfold dataLen; omega)]; rfl
theorem dataWord_57 : image.dataWord 456 = BitVec.ofNat 64 68636 := by rw [dataWord_of_bytes 456 (by unfold dataLen; omega)]; rfl
theorem dataWord_58 : image.dataWord 464 = BitVec.ofNat 64 3356 := by rw [dataWord_of_bytes 464 (by unfold dataLen; omega)]; rfl
theorem dataWord_59 : image.dataWord 472 = BitVec.ofNat 64 68892 := by rw [dataWord_of_bytes 472 (by unfold dataLen; omega)]; rfl
theorem dataWord_60 : image.dataWord 480 = BitVec.ofNat 64 3612 := by rw [dataWord_of_bytes 480 (by unfold dataLen; omega)]; rfl
theorem dataWord_61 : image.dataWord 488 = BitVec.ofNat 64 69148 := by rw [dataWord_of_bytes 488 (by unfold dataLen; omega)]; rfl
theorem dataWord_62 : image.dataWord 496 = BitVec.ofNat 64 3868 := by rw [dataWord_of_bytes 496 (by unfold dataLen; omega)]; rfl
theorem dataWord_63 : image.dataWord 504 = BitVec.ofNat 64 69404 := by rw [dataWord_of_bytes 504 (by unfold dataLen; omega)]; rfl
theorem dataWord_64 : image.dataWord 512 = BitVec.ofNat 64 16 := by rw [dataWord_of_bytes 512 (by unfold dataLen; omega)]; rfl
theorem dataWord_65 : image.dataWord 520 = BitVec.ofNat 64 65552 := by rw [dataWord_of_bytes 520 (by unfold dataLen; omega)]; rfl
theorem dataWord_66 : image.dataWord 528 = BitVec.ofNat 64 33 := by rw [dataWord_of_bytes 528 (by unfold dataLen; omega)]; rfl
theorem dataWord_67 : image.dataWord 536 = BitVec.ofNat 64 68893 := by rw [dataWord_of_bytes 536 (by unfold dataLen; omega)]; rfl
theorem dataWord_68 : image.dataWord 544 = BitVec.ofNat 64 3613 := by rw [dataWord_of_bytes 544 (by unfold dataLen; omega)]; rfl
theorem dataWord_69 : image.dataWord 552 = BitVec.ofNat 64 69149 := by rw [dataWord_of_bytes 552 (by unfold dataLen; omega)]; rfl
theorem dataWord_70 : image.dataWord 560 = BitVec.ofNat 64 3869 := by rw [dataWord_of_bytes 560 (by unfold dataLen; omega)]; rfl
theorem dataWord_71 : image.dataWord 568 = BitVec.ofNat 64 69405 := by rw [dataWord_of_bytes 568 (by unfold dataLen; omega)]; rfl
theorem dataWord_72 : image.dataWord 576 = BitVec.ofNat 64 4125 := by rw [dataWord_of_bytes 576 (by unfold dataLen; omega)]; rfl
theorem dataWord_73 : image.dataWord 584 = BitVec.ofNat 64 69661 := by rw [dataWord_of_bytes 584 (by unfold dataLen; omega)]; rfl
theorem dataWord_74 : image.dataWord 592 = BitVec.ofNat 64 4381 := by rw [dataWord_of_bytes 592 (by unfold dataLen; omega)]; rfl
theorem dataWord_75 : image.dataWord 600 = BitVec.ofNat 64 69917 := by rw [dataWord_of_bytes 600 (by unfold dataLen; omega)]; rfl
theorem dataWord_76 : image.dataWord 608 = BitVec.ofNat 64 4637 := by rw [dataWord_of_bytes 608 (by unfold dataLen; omega)]; rfl
theorem dataWord_77 : image.dataWord 616 = BitVec.ofNat 64 70173 := by rw [dataWord_of_bytes 616 (by unfold dataLen; omega)]; rfl
theorem dataWord_78 : image.dataWord 624 = BitVec.ofNat 64 4893 := by rw [dataWord_of_bytes 624 (by unfold dataLen; omega)]; rfl
theorem dataWord_79 : image.dataWord 632 = BitVec.ofNat 64 70429 := by rw [dataWord_of_bytes 632 (by unfold dataLen; omega)]; rfl
theorem dataWord_80 : image.dataWord 640 = BitVec.ofNat 64 5149 := by rw [dataWord_of_bytes 640 (by unfold dataLen; omega)]; rfl
theorem dataWord_81 : image.dataWord 648 = BitVec.ofNat 64 70685 := by rw [dataWord_of_bytes 648 (by unfold dataLen; omega)]; rfl
theorem dataWord_82 : image.dataWord 656 = BitVec.ofNat 64 5405 := by rw [dataWord_of_bytes 656 (by unfold dataLen; omega)]; rfl
theorem dataWord_83 : image.dataWord 664 = BitVec.ofNat 64 70941 := by rw [dataWord_of_bytes 664 (by unfold dataLen; omega)]; rfl
theorem dataWord_84 : image.dataWord 672 = BitVec.ofNat 64 5661 := by rw [dataWord_of_bytes 672 (by unfold dataLen; omega)]; rfl
theorem dataWord_85 : image.dataWord 680 = BitVec.ofNat 64 22 := by rw [dataWord_of_bytes 680 (by unfold dataLen; omega)]; rfl
theorem dataWord_86 : image.dataWord 688 = BitVec.ofNat 64 65552 := by rw [dataWord_of_bytes 688 (by unfold dataLen; omega)]; rfl
theorem dataWord_87 : image.dataWord 696 = BitVec.ofNat 64 272 := by rw [dataWord_of_bytes 696 (by unfold dataLen; omega)]; rfl
theorem dataWord_88 : image.dataWord 704 = BitVec.ofNat 64 65808 := by rw [dataWord_of_bytes 704 (by unfold dataLen; omega)]; rfl
theorem dataWord_89 : image.dataWord 712 = BitVec.ofNat 64 528 := by rw [dataWord_of_bytes 712 (by unfold dataLen; omega)]; rfl
theorem dataWord_90 : image.dataWord 720 = BitVec.ofNat 64 66064 := by rw [dataWord_of_bytes 720 (by unfold dataLen; omega)]; rfl
theorem dataWord_91 : image.dataWord 728 = BitVec.ofNat 64 784 := by rw [dataWord_of_bytes 728 (by unfold dataLen; omega)]; rfl
theorem dataWord_92 : image.dataWord 736 = BitVec.ofNat 64 787 := by rw [dataWord_of_bytes 736 (by unfold dataLen; omega)]; rfl
theorem dataWord_93 : image.dataWord 744 = BitVec.ofNat 64 66323 := by rw [dataWord_of_bytes 744 (by unfold dataLen; omega)]; rfl
theorem dataWord_94 : image.dataWord 752 = BitVec.ofNat 64 1043 := by rw [dataWord_of_bytes 752 (by unfold dataLen; omega)]; rfl
theorem dataWord_95 : image.dataWord 760 = BitVec.ofNat 64 66579 := by rw [dataWord_of_bytes 760 (by unfold dataLen; omega)]; rfl
theorem dataWord_96 : image.dataWord 768 = BitVec.ofNat 64 1299 := by rw [dataWord_of_bytes 768 (by unfold dataLen; omega)]; rfl
theorem dataWord_97 : image.dataWord 776 = BitVec.ofNat 64 66835 := by rw [dataWord_of_bytes 776 (by unfold dataLen; omega)]; rfl
theorem dataWord_98 : image.dataWord 784 = BitVec.ofNat 64 1555 := by rw [dataWord_of_bytes 784 (by unfold dataLen; omega)]; rfl
theorem dataWord_99 : image.dataWord 792 = BitVec.ofNat 64 1558 := by rw [dataWord_of_bytes 792 (by unfold dataLen; omega)]; rfl
theorem dataWord_100 : image.dataWord 800 = BitVec.ofNat 64 67094 := by rw [dataWord_of_bytes 800 (by unfold dataLen; omega)]; rfl
theorem dataWord_101 : image.dataWord 808 = BitVec.ofNat 64 1814 := by rw [dataWord_of_bytes 808 (by unfold dataLen; omega)]; rfl
theorem dataWord_102 : image.dataWord 816 = BitVec.ofNat 64 67350 := by rw [dataWord_of_bytes 816 (by unfold dataLen; omega)]; rfl
theorem dataWord_103 : image.dataWord 824 = BitVec.ofNat 64 2070 := by rw [dataWord_of_bytes 824 (by unfold dataLen; omega)]; rfl
theorem dataWord_104 : image.dataWord 832 = BitVec.ofNat 64 67606 := by rw [dataWord_of_bytes 832 (by unfold dataLen; omega)]; rfl
theorem dataWord_105 : image.dataWord 840 = BitVec.ofNat 64 2326 := by rw [dataWord_of_bytes 840 (by unfold dataLen; omega)]; rfl
theorem dataWord_106 : image.dataWord 848 = BitVec.ofNat 64 67862 := by rw [dataWord_of_bytes 848 (by unfold dataLen; omega)]; rfl
theorem dataWord_107 : image.dataWord 856 = BitVec.ofNat 64 2582 := by rw [dataWord_of_bytes 856 (by unfold dataLen; omega)]; rfl
theorem dataWord_108 : image.dataWord 864 = BitVec.ofNat 64 68118 := by rw [dataWord_of_bytes 864 (by unfold dataLen; omega)]; rfl
theorem dataWord_109 : image.dataWord 872 = BitVec.ofNat 64 2838 := by rw [dataWord_of_bytes 872 (by unfold dataLen; omega)]; rfl
theorem dataWord_110 : image.dataWord 880 = BitVec.ofNat 64 68374 := by rw [dataWord_of_bytes 880 (by unfold dataLen; omega)]; rfl
theorem dataWord_111 : image.dataWord 888 = BitVec.ofNat 64 3094 := by rw [dataWord_of_bytes 888 (by unfold dataLen; omega)]; rfl
theorem dataWord_112 : image.dataWord 896 = BitVec.ofNat 64 3101 := by rw [dataWord_of_bytes 896 (by unfold dataLen; omega)]; rfl
theorem dataWord_113 : image.dataWord 904 = BitVec.ofNat 64 68636 := by rw [dataWord_of_bytes 904 (by unfold dataLen; omega)]; rfl
theorem dataWord_114 : image.dataWord 912 = BitVec.ofNat 64 3356 := by rw [dataWord_of_bytes 912 (by unfold dataLen; omega)]; rfl
theorem dataWord_115 : image.dataWord 920 = BitVec.ofNat 64 68892 := by rw [dataWord_of_bytes 920 (by unfold dataLen; omega)]; rfl
theorem dataWord_116 : image.dataWord 928 = BitVec.ofNat 64 3612 := by rw [dataWord_of_bytes 928 (by unfold dataLen; omega)]; rfl
theorem dataWord_117 : image.dataWord 936 = BitVec.ofNat 64 69148 := by rw [dataWord_of_bytes 936 (by unfold dataLen; omega)]; rfl
theorem dataWord_118 : image.dataWord 944 = BitVec.ofNat 64 3868 := by rw [dataWord_of_bytes 944 (by unfold dataLen; omega)]; rfl
theorem dataWord_119 : image.dataWord 952 = BitVec.ofNat 64 69404 := by rw [dataWord_of_bytes 952 (by unfold dataLen; omega)]; rfl
theorem dataWord_120 : image.dataWord 960 = BitVec.ofNat 64 16 := by rw [dataWord_of_bytes 960 (by unfold dataLen; omega)]; rfl
theorem dataWord_121 : image.dataWord 968 = BitVec.ofNat 64 65552 := by rw [dataWord_of_bytes 968 (by unfold dataLen; omega)]; rfl

end HermiteSVP.Gen
