import Submission.Code

set_option maxRecDepth 65536
set_option maxHeartbeats 2000000

/-! Exact `image.dataWord (8 * idx)` evaluations for the packed `dim-48` `FP-AEPS25` table (328 words). -/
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

theorem dataWord_0 : image.dataWord 0 = BitVec.ofNat 64 1114114 := by rw [dataWord_of_bytes 0 (by unfold dataLen; omega)]; rfl
theorem dataWord_1 : image.dataWord 8 = BitVec.ofNat 64 1179652 := by rw [dataWord_of_bytes 8 (by unfold dataLen; omega)]; rfl
theorem dataWord_2 : image.dataWord 16 = BitVec.ofNat 64 1245191 := by rw [dataWord_of_bytes 16 (by unfold dataLen; omega)]; rfl
theorem dataWord_3 : image.dataWord 24 = BitVec.ofNat 64 1376265 := by rw [dataWord_of_bytes 24 (by unfold dataLen; omega)]; rfl
theorem dataWord_4 : image.dataWord 32 = BitVec.ofNat 64 1572876 := by rw [dataWord_of_bytes 32 (by unfold dataLen; omega)]; rfl
theorem dataWord_5 : image.dataWord 40 = BitVec.ofNat 64 1769487 := by rw [dataWord_of_bytes 40 (by unfold dataLen; omega)]; rfl
theorem dataWord_6 : image.dataWord 48 = BitVec.ofNat 64 2031635 := by rw [dataWord_of_bytes 48 (by unfold dataLen; omega)]; rfl
theorem dataWord_7 : image.dataWord 56 = BitVec.ofNat 64 2359321 := by rw [dataWord_of_bytes 56 (by unfold dataLen; omega)]; rfl
theorem dataWord_8 : image.dataWord 64 = BitVec.ofNat 64 2818080 := by rw [dataWord_of_bytes 64 (by unfold dataLen; omega)]; rfl
theorem dataWord_9 : image.dataWord 72 = BitVec.ofNat 64 3342379 := by rw [dataWord_of_bytes 72 (by unfold dataLen; omega)]; rfl
theorem dataWord_10 : image.dataWord 80 = BitVec.ofNat 64 4063287 := by rw [dataWord_of_bytes 80 (by unfold dataLen; omega)]; rfl
theorem dataWord_11 : image.dataWord 88 = BitVec.ofNat 64 4980806 := by rw [dataWord_of_bytes 88 (by unfold dataLen; omega)]; rfl
theorem dataWord_12 : image.dataWord 96 = BitVec.ofNat 64 6160476 := by rw [dataWord_of_bytes 96 (by unfold dataLen; omega)]; rfl
theorem dataWord_13 : image.dataWord 104 = BitVec.ofNat 64 7667831 := by rw [dataWord_of_bytes 104 (by unfold dataLen; omega)]; rfl
theorem dataWord_14 : image.dataWord 112 = BitVec.ofNat 64 9633949 := by rw [dataWord_of_bytes 112 (by unfold dataLen; omega)]; rfl
theorem dataWord_15 : image.dataWord 120 = BitVec.ofNat 64 12255450 := by rw [dataWord_of_bytes 120 (by unfold dataLen; omega)]; rfl
theorem dataWord_16 : image.dataWord 128 = BitVec.ofNat 64 15860046 := by rw [dataWord_of_bytes 128 (by unfold dataLen; omega)]; rfl
theorem dataWord_17 : image.dataWord 136 = BitVec.ofNat 64 1065105 := by rw [dataWord_of_bytes 136 (by unfold dataLen; omega)]; rfl
theorem dataWord_18 : image.dataWord 144 = BitVec.ofNat 64 4511979227973277 := by rw [dataWord_of_bytes 144 (by unfold dataLen; omega)]; rfl
theorem dataWord_19 : image.dataWord 152 = BitVec.ofNat 64 476543852994037018 := by rw [dataWord_of_bytes 152 (by unfold dataLen; omega)]; rfl
theorem dataWord_20 : image.dataWord 160 = BitVec.ofNat 64 68847339294 := by rw [dataWord_of_bytes 160 (by unfold dataLen; omega)]; rfl
theorem dataWord_21 : image.dataWord 168 = BitVec.ofNat 64 403922200884216856 := by rw [dataWord_of_bytes 168 (by unfold dataLen; omega)]; rfl
theorem dataWord_22 : image.dataWord 176 = BitVec.ofNat 64 549165505103857180 := by rw [dataWord_of_bytes 176 (by unfold dataLen; omega)]; rfl
theorem dataWord_23 : image.dataWord 184 = BitVec.ofNat 64 16 := by rw [dataWord_of_bytes 184 (by unfold dataLen; omega)]; rfl
theorem dataWord_24 : image.dataWord 192 = BitVec.ofNat 64 294989722719486613 := by rw [dataWord_of_bytes 192 (by unfold dataLen; omega)]; rfl
theorem dataWord_25 : image.dataWord 200 = BitVec.ofNat 64 440233026939126937 := by rw [dataWord_of_bytes 200 (by unfold dataLen; omega)]; rfl
theorem dataWord_26 : image.dataWord 208 = BitVec.ofNat 64 4511979227973277 := by rw [dataWord_of_bytes 208 (by unfold dataLen; omega)]; rfl
theorem dataWord_27 : image.dataWord 216 = BitVec.ofNat 64 186057244554756370 := by rw [dataWord_of_bytes 216 (by unfold dataLen; omega)]; rfl
theorem dataWord_28 : image.dataWord 224 = BitVec.ofNat 64 331300548774396694 := by rw [dataWord_of_bytes 224 (by unfold dataLen; omega)]; rfl
theorem dataWord_29 : image.dataWord 232 = BitVec.ofNat 64 476543852994037018 := by rw [dataWord_of_bytes 232 (by unfold dataLen; omega)]; rfl
theorem dataWord_30 : image.dataWord 240 = BitVec.ofNat 64 68847339294 := by rw [dataWord_of_bytes 240 (by unfold dataLen; omega)]; rfl
theorem dataWord_31 : image.dataWord 248 = BitVec.ofNat 64 113435592444936208 := by rw [dataWord_of_bytes 248 (by unfold dataLen; omega)]; rfl
theorem dataWord_32 : image.dataWord 256 = BitVec.ofNat 64 258678896664576532 := by rw [dataWord_of_bytes 256 (by unfold dataLen; omega)]; rfl
theorem dataWord_33 : image.dataWord 264 = BitVec.ofNat 64 403922200884216856 := by rw [dataWord_of_bytes 264 (by unfold dataLen; omega)]; rfl
theorem dataWord_34 : image.dataWord 272 = BitVec.ofNat 64 549165505103857180 := by rw [dataWord_of_bytes 272 (by unfold dataLen; omega)]; rfl
theorem dataWord_35 : image.dataWord 280 = BitVec.ofNat 64 69802723360 := by rw [dataWord_of_bytes 280 (by unfold dataLen; omega)]; rfl
theorem dataWord_36 : image.dataWord 288 = BitVec.ofNat 64 113435592444936208 := by rw [dataWord_of_bytes 288 (by unfold dataLen; omega)]; rfl
theorem dataWord_37 : image.dataWord 296 = BitVec.ofNat 64 258678896664576532 := by rw [dataWord_of_bytes 296 (by unfold dataLen; omega)]; rfl
theorem dataWord_38 : image.dataWord 304 = BitVec.ofNat 64 403922200884216856 := by rw [dataWord_of_bytes 304 (by unfold dataLen; omega)]; rfl
theorem dataWord_39 : image.dataWord 312 = BitVec.ofNat 64 549165505103857180 := by rw [dataWord_of_bytes 312 (by unfold dataLen; omega)]; rfl
theorem dataWord_40 : image.dataWord 320 = BitVec.ofNat 64 694408809323497504 := by rw [dataWord_of_bytes 320 (by unfold dataLen; omega)]; rfl
theorem dataWord_41 : image.dataWord 328 = BitVec.ofNat 64 4652571436715819540 := by rw [dataWord_of_bytes 328 (by unfold dataLen; omega)]; rfl
theorem dataWord_42 : image.dataWord 336 = BitVec.ofNat 64 16 := by rw [dataWord_of_bytes 336 (by unfold dataLen; omega)]; rfl
theorem dataWord_43 : image.dataWord 344 = BitVec.ofNat 64 5378787957814021160 := by rw [dataWord_of_bytes 344 (by unfold dataLen; omega)]; rfl
theorem dataWord_44 : image.dataWord 352 = BitVec.ofNat 64 5233544653594380836 := by rw [dataWord_of_bytes 352 (by unfold dataLen; omega)]; rfl
theorem dataWord_45 : image.dataWord 360 = BitVec.ofNat 64 5124612174220642336 := by rw [dataWord_of_bytes 360 (by unfold dataLen; omega)]; rfl
theorem dataWord_46 : image.dataWord 368 = BitVec.ofNat 64 4979368871210010269 := by rw [dataWord_of_bytes 368 (by unfold dataLen; omega)]; rfl
theorem dataWord_47 : image.dataWord 376 = BitVec.ofNat 64 4834125566990369945 := by rw [dataWord_of_bytes 376 (by unfold dataLen; omega)]; rfl
theorem dataWord_48 : image.dataWord 384 = BitVec.ofNat 64 4688882262770729621 := by rw [dataWord_of_bytes 384 (by unfold dataLen; omega)]; rfl
theorem dataWord_49 : image.dataWord 392 = BitVec.ofNat 64 4616197998610759825 := by rw [dataWord_of_bytes 392 (by unfold dataLen; omega)]; rfl
theorem dataWord_50 : image.dataWord 400 = BitVec.ofNat 64 4511980183357343 := by rw [dataWord_of_bytes 400 (by unfold dataLen; omega)]; rfl
theorem dataWord_51 : image.dataWord 408 = BitVec.ofNat 64 113435592444936208 := by rw [dataWord_of_bytes 408 (by unfold dataLen; omega)]; rfl
theorem dataWord_52 : image.dataWord 416 = BitVec.ofNat 64 5523949811014107668 := by rw [dataWord_of_bytes 416 (by unfold dataLen; omega)]; rfl
theorem dataWord_53 : image.dataWord 424 = BitVec.ofNat 64 5451330376358691735 := by rw [dataWord_of_bytes 424 (by unfold dataLen; omega)]; rfl
theorem dataWord_54 : image.dataWord 432 = BitVec.ofNat 64 5306166305704200998 := by rw [dataWord_of_bytes 432 (by unfold dataLen; omega)]; rfl
theorem dataWord_55 : image.dataWord 440 = BitVec.ofNat 64 5160923001484560674 := by rw [dataWord_of_bytes 440 (by unfold dataLen; omega)]; rfl
theorem dataWord_56 : image.dataWord 448 = BitVec.ofNat 64 5015679697264920350 := by rw [dataWord_of_bytes 448 (by unfold dataLen; omega)]; rfl
theorem dataWord_57 : image.dataWord 456 = BitVec.ofNat 64 839714726548686106 := by rw [dataWord_of_bytes 456 (by unfold dataLen; omega)]; rfl
theorem dataWord_58 : image.dataWord 464 = BitVec.ofNat 64 40813940538033176 := by rw [dataWord_of_bytes 464 (by unfold dataLen; omega)]; rfl
theorem dataWord_59 : image.dataWord 472 = BitVec.ofNat 64 4870436391920795922 := by rw [dataWord_of_bytes 472 (by unfold dataLen; omega)]; rfl
theorem dataWord_60 : image.dataWord 480 = BitVec.ofNat 64 4725193088825639702 := by rw [dataWord_of_bytes 480 (by unfold dataLen; omega)]; rfl
theorem dataWord_61 : image.dataWord 488 = BitVec.ofNat 64 69802737938 := by rw [dataWord_of_bytes 488 (by unfold dataLen; omega)]; rfl
theorem dataWord_62 : image.dataWord 496 = BitVec.ofNat 64 113435592444936208 := by rw [dataWord_of_bytes 496 (by unfold dataLen; omega)]; rfl
theorem dataWord_63 : image.dataWord 504 = BitVec.ofNat 64 258678896664576532 := by rw [dataWord_of_bytes 504 (by unfold dataLen; omega)]; rfl
theorem dataWord_64 : image.dataWord 512 = BitVec.ofNat 64 403922200884216856 := by rw [dataWord_of_bytes 512 (by unfold dataLen; omega)]; rfl
theorem dataWord_65 : image.dataWord 520 = BitVec.ofNat 64 5451409609923841322 := by rw [dataWord_of_bytes 520 (by unfold dataLen; omega)]; rfl
theorem dataWord_66 : image.dataWord 528 = BitVec.ofNat 64 5306166305704200998 := by rw [dataWord_of_bytes 528 (by unfold dataLen; omega)]; rfl
theorem dataWord_67 : image.dataWord 536 = BitVec.ofNat 64 5160923001484560674 := by rw [dataWord_of_bytes 536 (by unfold dataLen; omega)]; rfl
theorem dataWord_68 : image.dataWord 544 = BitVec.ofNat 64 5015679697264920350 := by rw [dataWord_of_bytes 544 (by unfold dataLen; omega)]; rfl
theorem dataWord_69 : image.dataWord 552 = BitVec.ofNat 64 5015617085214756138 := by rw [dataWord_of_bytes 552 (by unfold dataLen; omega)]; rfl
theorem dataWord_70 : image.dataWord 560 = BitVec.ofNat 64 4518074834947370 := by rw [dataWord_of_bytes 560 (by unfold dataLen; omega)]; rfl
theorem dataWord_71 : image.dataWord 568 = BitVec.ofNat 64 149746418499846289 := by rw [dataWord_of_bytes 568 (by unfold dataLen; omega)]; rfl
theorem dataWord_72 : image.dataWord 576 = BitVec.ofNat 64 5015606557133898389 := by rw [dataWord_of_bytes 576 (by unfold dataLen; omega)]; rfl
theorem dataWord_73 : image.dataWord 584 = BitVec.ofNat 64 4870436393045280026 := by rw [dataWord_of_bytes 584 (by unfold dataLen; omega)]; rfl
theorem dataWord_74 : image.dataWord 592 = BitVec.ofNat 64 4725193088825639702 := by rw [dataWord_of_bytes 592 (by unfold dataLen; omega)]; rfl
theorem dataWord_75 : image.dataWord 600 = BitVec.ofNat 64 69802737938 := by rw [dataWord_of_bytes 600 (by unfold dataLen; omega)]; rfl
theorem dataWord_76 : image.dataWord 608 = BitVec.ofNat 64 113435592444936208 := by rw [dataWord_of_bytes 608 (by unfold dataLen; omega)]; rfl
theorem dataWord_77 : image.dataWord 616 = BitVec.ofNat 64 258678896664576532 := by rw [dataWord_of_bytes 616 (by unfold dataLen; omega)]; rfl
theorem dataWord_78 : image.dataWord 624 = BitVec.ofNat 64 403922200884216856 := by rw [dataWord_of_bytes 624 (by unfold dataLen; omega)]; rfl
theorem dataWord_79 : image.dataWord 632 = BitVec.ofNat 64 549165505103857180 := by rw [dataWord_of_bytes 632 (by unfold dataLen; omega)]; rfl
theorem dataWord_80 : image.dataWord 640 = BitVec.ofNat 64 694408809323497504 := by rw [dataWord_of_bytes 640 (by unfold dataLen; omega)]; rfl
theorem dataWord_81 : image.dataWord 648 = BitVec.ofNat 64 5524031262033644068 := by rw [dataWord_of_bytes 648 (by unfold dataLen; omega)]; rfl
theorem dataWord_82 : image.dataWord 656 = BitVec.ofNat 64 5378787957814021160 := by rw [dataWord_of_bytes 656 (by unfold dataLen; omega)]; rfl
theorem dataWord_83 : image.dataWord 664 = BitVec.ofNat 64 5233544653594380836 := by rw [dataWord_of_bytes 664 (by unfold dataLen; omega)]; rfl
theorem dataWord_84 : image.dataWord 672 = BitVec.ofNat 64 5124612174220642336 := by rw [dataWord_of_bytes 672 (by unfold dataLen; omega)]; rfl
theorem dataWord_85 : image.dataWord 680 = BitVec.ofNat 64 4979368871210010269 := by rw [dataWord_of_bytes 680 (by unfold dataLen; omega)]; rfl
theorem dataWord_86 : image.dataWord 688 = BitVec.ofNat 64 4834125566990369945 := by rw [dataWord_of_bytes 688 (by unfold dataLen; omega)]; rfl
theorem dataWord_87 : image.dataWord 696 = BitVec.ofNat 64 4688882262770729621 := by rw [dataWord_of_bytes 696 (by unfold dataLen; omega)]; rfl
theorem dataWord_88 : image.dataWord 704 = BitVec.ofNat 64 4616197998610759825 := by rw [dataWord_of_bytes 704 (by unfold dataLen; omega)]; rfl
theorem dataWord_89 : image.dataWord 712 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 712 (by unfold dataLen; omega)]; rfl
theorem dataWord_90 : image.dataWord 720 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 720 (by unfold dataLen; omega)]; rfl
theorem dataWord_91 : image.dataWord 728 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 728 (by unfold dataLen; omega)]; rfl
theorem dataWord_92 : image.dataWord 736 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 736 (by unfold dataLen; omega)]; rfl
theorem dataWord_93 : image.dataWord 744 = BitVec.ofNat 64 1050527 := by rw [dataWord_of_bytes 744 (by unfold dataLen; omega)]; rfl
theorem dataWord_94 : image.dataWord 752 = BitVec.ofNat 64 113435592444936208 := by rw [dataWord_of_bytes 752 (by unfold dataLen; omega)]; rfl
theorem dataWord_95 : image.dataWord 760 = BitVec.ofNat 64 258678896664576532 := by rw [dataWord_of_bytes 760 (by unfold dataLen; omega)]; rfl
theorem dataWord_96 : image.dataWord 768 = BitVec.ofNat 64 403922200884216856 := by rw [dataWord_of_bytes 768 (by unfold dataLen; omega)]; rfl
theorem dataWord_97 : image.dataWord 776 = BitVec.ofNat 64 549165505103857180 := by rw [dataWord_of_bytes 776 (by unfold dataLen; omega)]; rfl
theorem dataWord_98 : image.dataWord 784 = BitVec.ofNat 64 694408809323497504 := by rw [dataWord_of_bytes 784 (by unfold dataLen; omega)]; rfl
theorem dataWord_99 : image.dataWord 792 = BitVec.ofNat 64 4797814739980061220 := by rw [dataWord_of_bytes 792 (by unfold dataLen; omega)]; rfl
theorem dataWord_100 : image.dataWord 800 = BitVec.ofNat 64 4652571436715819540 := by rw [dataWord_of_bytes 800 (by unfold dataLen; omega)]; rfl
theorem dataWord_101 : image.dataWord 808 = BitVec.ofNat 64 694408809323497504 := by rw [dataWord_of_bytes 808 (by unfold dataLen; omega)]; rfl
theorem dataWord_102 : image.dataWord 816 = BitVec.ofNat 64 839652113543137828 := by rw [dataWord_of_bytes 816 (by unfold dataLen; omega)]; rfl
theorem dataWord_103 : image.dataWord 824 = BitVec.ofNat 64 5524031262033661484 := by rw [dataWord_of_bytes 824 (by unfold dataLen; omega)]; rfl
theorem dataWord_104 : image.dataWord 832 = BitVec.ofNat 64 5378787957814021160 := by rw [dataWord_of_bytes 832 (by unfold dataLen; omega)]; rfl
theorem dataWord_105 : image.dataWord 840 = BitVec.ofNat 64 5233544653594380836 := by rw [dataWord_of_bytes 840 (by unfold dataLen; omega)]; rfl
theorem dataWord_106 : image.dataWord 848 = BitVec.ofNat 64 5124612174220642336 := by rw [dataWord_of_bytes 848 (by unfold dataLen; omega)]; rfl
theorem dataWord_107 : image.dataWord 856 = BitVec.ofNat 64 4979368871210010269 := by rw [dataWord_of_bytes 856 (by unfold dataLen; omega)]; rfl
theorem dataWord_108 : image.dataWord 864 = BitVec.ofNat 64 4834125566990369945 := by rw [dataWord_of_bytes 864 (by unfold dataLen; omega)]; rfl
theorem dataWord_109 : image.dataWord 872 = BitVec.ofNat 64 4688882262770729621 := by rw [dataWord_of_bytes 872 (by unfold dataLen; omega)]; rfl
theorem dataWord_110 : image.dataWord 880 = BitVec.ofNat 64 4616197998610759825 := by rw [dataWord_of_bytes 880 (by unfold dataLen; omega)]; rfl
theorem dataWord_111 : image.dataWord 888 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 888 (by unfold dataLen; omega)]; rfl
theorem dataWord_112 : image.dataWord 896 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 896 (by unfold dataLen; omega)]; rfl
theorem dataWord_113 : image.dataWord 904 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 904 (by unfold dataLen; omega)]; rfl
theorem dataWord_114 : image.dataWord 912 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 912 (by unfold dataLen; omega)]; rfl
theorem dataWord_115 : image.dataWord 920 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 920 (by unfold dataLen; omega)]; rfl
theorem dataWord_116 : image.dataWord 928 = BitVec.ofNat 64 4511980183357343 := by rw [dataWord_of_bytes 928 (by unfold dataLen; omega)]; rfl
theorem dataWord_117 : image.dataWord 936 = BitVec.ofNat 64 5560342088088571565 := by rw [dataWord_of_bytes 936 (by unfold dataLen; omega)]; rfl
theorem dataWord_118 : image.dataWord 944 = BitVec.ofNat 64 5415098783868931241 := by rw [dataWord_of_bytes 944 (by unfold dataLen; omega)]; rfl
theorem dataWord_119 : image.dataWord 952 = BitVec.ofNat 64 5269855479649290917 := by rw [dataWord_of_bytes 952 (by unfold dataLen; omega)]; rfl
theorem dataWord_120 : image.dataWord 960 = BitVec.ofNat 64 5124612175429650593 := by rw [dataWord_of_bytes 960 (by unfold dataLen; omega)]; rfl
theorem dataWord_121 : image.dataWord 968 = BitVec.ofNat 64 4979368871210010269 := by rw [dataWord_of_bytes 968 (by unfold dataLen; omega)]; rfl
theorem dataWord_122 : image.dataWord 976 = BitVec.ofNat 64 4834125566990369945 := by rw [dataWord_of_bytes 976 (by unfold dataLen; omega)]; rfl
theorem dataWord_123 : image.dataWord 984 = BitVec.ofNat 64 4688882262770729621 := by rw [dataWord_of_bytes 984 (by unfold dataLen; omega)]; rfl
theorem dataWord_124 : image.dataWord 992 = BitVec.ofNat 64 4616197998610759825 := by rw [dataWord_of_bytes 992 (by unfold dataLen; omega)]; rfl
theorem dataWord_125 : image.dataWord 1000 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1000 (by unfold dataLen; omega)]; rfl
theorem dataWord_126 : image.dataWord 1008 = BitVec.ofNat 64 5632963738989379599 := by rw [dataWord_of_bytes 1008 (by unfold dataLen; omega)]; rfl
theorem dataWord_127 : image.dataWord 1016 = BitVec.ofNat 64 5487720435978751403 := by rw [dataWord_of_bytes 1016 (by unfold dataLen; omega)]; rfl
theorem dataWord_128 : image.dataWord 1024 = BitVec.ofNat 64 5342477131759111079 := by rw [dataWord_of_bytes 1024 (by unfold dataLen; omega)]; rfl
theorem dataWord_129 : image.dataWord 1032 = BitVec.ofNat 64 5197233827539470755 := by rw [dataWord_of_bytes 1032 (by unfold dataLen; omega)]; rfl
theorem dataWord_130 : image.dataWord 1040 = BitVec.ofNat 64 5124549563379500959 := by rw [dataWord_of_bytes 1040 (by unfold dataLen; omega)]; rfl
theorem dataWord_131 : image.dataWord 1048 = BitVec.ofNat 64 5124549563379486381 := by rw [dataWord_of_bytes 1048 (by unfold dataLen; omega)]; rfl
theorem dataWord_132 : image.dataWord 1056 = BitVec.ofNat 64 5124549563379486381 := by rw [dataWord_of_bytes 1056 (by unfold dataLen; omega)]; rfl
theorem dataWord_133 : image.dataWord 1064 = BitVec.ofNat 64 5124549563379486381 := by rw [dataWord_of_bytes 1064 (by unfold dataLen; omega)]; rfl
theorem dataWord_134 : image.dataWord 1072 = BitVec.ofNat 64 1093546421906181805 := by rw [dataWord_of_bytes 1072 (by unfold dataLen; omega)]; rfl
theorem dataWord_135 : image.dataWord 1080 = BitVec.ofNat 64 5088301349374722064 := by rw [dataWord_of_bytes 1080 (by unfold dataLen; omega)]; rfl
theorem dataWord_136 : image.dataWord 1088 = BitVec.ofNat 64 4943058045155100188 := by rw [dataWord_of_bytes 1088 (by unfold dataLen; omega)]; rfl
theorem dataWord_137 : image.dataWord 1096 = BitVec.ofNat 64 4797814740935459864 := by rw [dataWord_of_bytes 1096 (by unfold dataLen; omega)]; rfl
theorem dataWord_138 : image.dataWord 1104 = BitVec.ofNat 64 4652571436715819540 := by rw [dataWord_of_bytes 1104 (by unfold dataLen; omega)]; rfl
theorem dataWord_139 : image.dataWord 1112 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1112 (by unfold dataLen; omega)]; rfl
theorem dataWord_140 : image.dataWord 1120 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1120 (by unfold dataLen; omega)]; rfl
theorem dataWord_141 : image.dataWord 1128 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1128 (by unfold dataLen; omega)]; rfl
theorem dataWord_142 : image.dataWord 1136 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1136 (by unfold dataLen; omega)]; rfl
theorem dataWord_143 : image.dataWord 1144 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1144 (by unfold dataLen; omega)]; rfl
theorem dataWord_144 : image.dataWord 1152 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1152 (by unfold dataLen; omega)]; rfl
theorem dataWord_145 : image.dataWord 1160 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1160 (by unfold dataLen; omega)]; rfl
theorem dataWord_146 : image.dataWord 1168 = BitVec.ofNat 64 68847353872 := by rw [dataWord_of_bytes 1168 (by unfold dataLen; omega)]; rfl
theorem dataWord_147 : image.dataWord 1176 = BitVec.ofNat 64 5596652914143481646 := by rw [dataWord_of_bytes 1176 (by unfold dataLen; omega)]; rfl
theorem dataWord_148 : image.dataWord 1184 = BitVec.ofNat 64 5451409609923841322 := by rw [dataWord_of_bytes 1184 (by unfold dataLen; omega)]; rfl
theorem dataWord_149 : image.dataWord 1192 = BitVec.ofNat 64 5306166305704200998 := by rw [dataWord_of_bytes 1192 (by unfold dataLen; omega)]; rfl
theorem dataWord_150 : image.dataWord 1200 = BitVec.ofNat 64 5160923001484560674 := by rw [dataWord_of_bytes 1200 (by unfold dataLen; omega)]; rfl
theorem dataWord_151 : image.dataWord 1208 = BitVec.ofNat 64 5015679697264920350 := by rw [dataWord_of_bytes 1208 (by unfold dataLen; omega)]; rfl
theorem dataWord_152 : image.dataWord 1216 = BitVec.ofNat 64 912273766608356634 := by rw [dataWord_of_bytes 1216 (by unfold dataLen; omega)]; rfl
theorem dataWord_153 : image.dataWord 1224 = BitVec.ofNat 64 1057517069872598314 := by rw [dataWord_of_bytes 1224 (by unfold dataLen; omega)]; rfl
theorem dataWord_154 : image.dataWord 1232 = BitVec.ofNat 64 5124612174220627758 := by rw [dataWord_of_bytes 1232 (by unfold dataLen; omega)]; rfl
theorem dataWord_155 : image.dataWord 1240 = BitVec.ofNat 64 4979368871210010269 := by rw [dataWord_of_bytes 1240 (by unfold dataLen; omega)]; rfl
theorem dataWord_156 : image.dataWord 1248 = BitVec.ofNat 64 4834125566990369945 := by rw [dataWord_of_bytes 1248 (by unfold dataLen; omega)]; rfl
theorem dataWord_157 : image.dataWord 1256 = BitVec.ofNat 64 4688882262770729621 := by rw [dataWord_of_bytes 1256 (by unfold dataLen; omega)]; rfl
theorem dataWord_158 : image.dataWord 1264 = BitVec.ofNat 64 4616197998610759825 := by rw [dataWord_of_bytes 1264 (by unfold dataLen; omega)]; rfl
theorem dataWord_159 : image.dataWord 1272 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1272 (by unfold dataLen; omega)]; rfl
theorem dataWord_160 : image.dataWord 1280 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1280 (by unfold dataLen; omega)]; rfl
theorem dataWord_161 : image.dataWord 1288 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1288 (by unfold dataLen; omega)]; rfl
theorem dataWord_162 : image.dataWord 1296 = BitVec.ofNat 64 5596652914143481646 := by rw [dataWord_of_bytes 1296 (by unfold dataLen; omega)]; rfl
theorem dataWord_163 : image.dataWord 1304 = BitVec.ofNat 64 5451409609923841322 := by rw [dataWord_of_bytes 1304 (by unfold dataLen; omega)]; rfl
theorem dataWord_164 : image.dataWord 1312 = BitVec.ofNat 64 5306166305704200998 := by rw [dataWord_of_bytes 1312 (by unfold dataLen; omega)]; rfl
theorem dataWord_165 : image.dataWord 1320 = BitVec.ofNat 64 5160923001484560674 := by rw [dataWord_of_bytes 1320 (by unfold dataLen; omega)]; rfl
theorem dataWord_166 : image.dataWord 1328 = BitVec.ofNat 64 5160860389434396462 := by rw [dataWord_of_bytes 1328 (by unfold dataLen; omega)]; rfl
theorem dataWord_167 : image.dataWord 1336 = BitVec.ofNat 64 5160860389434396462 := by rw [dataWord_of_bytes 1336 (by unfold dataLen; omega)]; rfl
theorem dataWord_168 : image.dataWord 1344 = BitVec.ofNat 64 5160860389434396462 := by rw [dataWord_of_bytes 1344 (by unfold dataLen; omega)]; rfl
theorem dataWord_169 : image.dataWord 1352 = BitVec.ofNat 64 5160860389434396462 := by rw [dataWord_of_bytes 1352 (by unfold dataLen; omega)]; rfl
theorem dataWord_170 : image.dataWord 1360 = BitVec.ofNat 64 5160860389434396462 := by rw [dataWord_of_bytes 1360 (by unfold dataLen; omega)]; rfl
theorem dataWord_171 : image.dataWord 1368 = BitVec.ofNat 64 5160860389434396462 := by rw [dataWord_of_bytes 1368 (by unfold dataLen; omega)]; rfl
theorem dataWord_172 : image.dataWord 1376 = BitVec.ofNat 64 5160860389434396462 := by rw [dataWord_of_bytes 1376 (by unfold dataLen; omega)]; rfl
theorem dataWord_173 : image.dataWord 1384 = BitVec.ofNat 64 5015679697264920350 := by rw [dataWord_of_bytes 1384 (by unfold dataLen; omega)]; rfl
theorem dataWord_174 : image.dataWord 1392 = BitVec.ofNat 64 4870436393045280026 := by rw [dataWord_of_bytes 1392 (by unfold dataLen; omega)]; rfl
theorem dataWord_175 : image.dataWord 1400 = BitVec.ofNat 64 4725193088825639702 := by rw [dataWord_of_bytes 1400 (by unfold dataLen; omega)]; rfl
theorem dataWord_176 : image.dataWord 1408 = BitVec.ofNat 64 549228118109405458 := by rw [dataWord_of_bytes 1408 (by unfold dataLen; omega)]; rfl
theorem dataWord_177 : image.dataWord 1416 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1416 (by unfold dataLen; omega)]; rfl
theorem dataWord_178 : image.dataWord 1424 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1424 (by unfold dataLen; omega)]; rfl
theorem dataWord_179 : image.dataWord 1432 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1432 (by unfold dataLen; omega)]; rfl
theorem dataWord_180 : image.dataWord 1440 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1440 (by unfold dataLen; omega)]; rfl
theorem dataWord_181 : image.dataWord 1448 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1448 (by unfold dataLen; omega)]; rfl
theorem dataWord_182 : image.dataWord 1456 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1456 (by unfold dataLen; omega)]; rfl
theorem dataWord_183 : image.dataWord 1464 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1464 (by unfold dataLen; omega)]; rfl
theorem dataWord_184 : image.dataWord 1472 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1472 (by unfold dataLen; omega)]; rfl
theorem dataWord_185 : image.dataWord 1480 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1480 (by unfold dataLen; omega)]; rfl
theorem dataWord_186 : image.dataWord 1488 = BitVec.ofNat 64 16 := by rw [dataWord_of_bytes 1488 (by unfold dataLen; omega)]; rfl
theorem dataWord_187 : image.dataWord 1496 = BitVec.ofNat 64 5632963740198391727 := by rw [dataWord_of_bytes 1496 (by unfold dataLen; omega)]; rfl
theorem dataWord_188 : image.dataWord 1504 = BitVec.ofNat 64 5487720435978751403 := by rw [dataWord_of_bytes 1504 (by unfold dataLen; omega)]; rfl
theorem dataWord_189 : image.dataWord 1512 = BitVec.ofNat 64 5342477131759111079 := by rw [dataWord_of_bytes 1512 (by unfold dataLen; omega)]; rfl
theorem dataWord_190 : image.dataWord 1520 = BitVec.ofNat 64 5197233827539470755 := by rw [dataWord_of_bytes 1520 (by unfold dataLen; omega)]; rfl
theorem dataWord_191 : image.dataWord 1528 = BitVec.ofNat 64 5088301349374722064 := by rw [dataWord_of_bytes 1528 (by unfold dataLen; omega)]; rfl
theorem dataWord_192 : image.dataWord 1536 = BitVec.ofNat 64 4943058045155100188 := by rw [dataWord_of_bytes 1536 (by unfold dataLen; omega)]; rfl
theorem dataWord_193 : image.dataWord 1544 = BitVec.ofNat 64 4797814740935459864 := by rw [dataWord_of_bytes 1544 (by unfold dataLen; omega)]; rfl
theorem dataWord_194 : image.dataWord 1552 = BitVec.ofNat 64 4652571436715819540 := by rw [dataWord_of_bytes 1552 (by unfold dataLen; omega)]; rfl
theorem dataWord_195 : image.dataWord 1560 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1560 (by unfold dataLen; omega)]; rfl
theorem dataWord_196 : image.dataWord 1568 = BitVec.ofNat 64 5632963740198391727 := by rw [dataWord_of_bytes 1568 (by unfold dataLen; omega)]; rfl
theorem dataWord_197 : image.dataWord 1576 = BitVec.ofNat 64 5487720435978751403 := by rw [dataWord_of_bytes 1576 (by unfold dataLen; omega)]; rfl
theorem dataWord_198 : image.dataWord 1584 = BitVec.ofNat 64 5342477131759111079 := by rw [dataWord_of_bytes 1584 (by unfold dataLen; omega)]; rfl
theorem dataWord_199 : image.dataWord 1592 = BitVec.ofNat 64 5197233827539470755 := by rw [dataWord_of_bytes 1592 (by unfold dataLen; omega)]; rfl
theorem dataWord_200 : image.dataWord 1600 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1600 (by unfold dataLen; omega)]; rfl
theorem dataWord_201 : image.dataWord 1608 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1608 (by unfold dataLen; omega)]; rfl
theorem dataWord_202 : image.dataWord 1616 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1616 (by unfold dataLen; omega)]; rfl
theorem dataWord_203 : image.dataWord 1624 = BitVec.ofNat 64 5160843767919415215 := by rw [dataWord_of_bytes 1624 (by unfold dataLen; omega)]; rfl
theorem dataWord_204 : image.dataWord 1632 = BitVec.ofNat 64 5015679697264920350 := by rw [dataWord_of_bytes 1632 (by unfold dataLen; omega)]; rfl
theorem dataWord_205 : image.dataWord 1640 = BitVec.ofNat 64 4870436393045280026 := by rw [dataWord_of_bytes 1640 (by unfold dataLen; omega)]; rfl
theorem dataWord_206 : image.dataWord 1648 = BitVec.ofNat 64 4725193088825639702 := by rw [dataWord_of_bytes 1648 (by unfold dataLen; omega)]; rfl
theorem dataWord_207 : image.dataWord 1656 = BitVec.ofNat 64 549228118109405458 := by rw [dataWord_of_bytes 1656 (by unfold dataLen; omega)]; rfl
theorem dataWord_208 : image.dataWord 1664 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1664 (by unfold dataLen; omega)]; rfl
theorem dataWord_209 : image.dataWord 1672 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1672 (by unfold dataLen; omega)]; rfl
theorem dataWord_210 : image.dataWord 1680 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1680 (by unfold dataLen; omega)]; rfl
theorem dataWord_211 : image.dataWord 1688 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1688 (by unfold dataLen; omega)]; rfl
theorem dataWord_212 : image.dataWord 1696 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 1696 (by unfold dataLen; omega)]; rfl
theorem dataWord_213 : image.dataWord 1704 = BitVec.ofNat 64 5705585391090745360 := by rw [dataWord_of_bytes 1704 (by unfold dataLen; omega)]; rfl
theorem dataWord_214 : image.dataWord 1712 = BitVec.ofNat 64 5560342088088571565 := by rw [dataWord_of_bytes 1712 (by unfold dataLen; omega)]; rfl
theorem dataWord_215 : image.dataWord 1720 = BitVec.ofNat 64 5415098783868931241 := by rw [dataWord_of_bytes 1720 (by unfold dataLen; omega)]; rfl
theorem dataWord_216 : image.dataWord 1728 = BitVec.ofNat 64 5269855479649290917 := by rw [dataWord_of_bytes 1728 (by unfold dataLen; omega)]; rfl
theorem dataWord_217 : image.dataWord 1736 = BitVec.ofNat 64 5197171215489321121 := by rw [dataWord_of_bytes 1736 (by unfold dataLen; omega)]; rfl
theorem dataWord_218 : image.dataWord 1744 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1744 (by unfold dataLen; omega)]; rfl
theorem dataWord_219 : image.dataWord 1752 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1752 (by unfold dataLen; omega)]; rfl
theorem dataWord_220 : image.dataWord 1760 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1760 (by unfold dataLen; omega)]; rfl
theorem dataWord_221 : image.dataWord 1768 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1768 (by unfold dataLen; omega)]; rfl
theorem dataWord_222 : image.dataWord 1776 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1776 (by unfold dataLen; omega)]; rfl
theorem dataWord_223 : image.dataWord 1784 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1784 (by unfold dataLen; omega)]; rfl
theorem dataWord_224 : image.dataWord 1792 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1792 (by unfold dataLen; omega)]; rfl
theorem dataWord_225 : image.dataWord 1800 = BitVec.ofNat 64 5197171215489306543 := by rw [dataWord_of_bytes 1800 (by unfold dataLen; omega)]; rfl
theorem dataWord_226 : image.dataWord 1808 = BitVec.ofNat 64 5051990523319830431 := by rw [dataWord_of_bytes 1808 (by unfold dataLen; omega)]; rfl
theorem dataWord_227 : image.dataWord 1816 = BitVec.ofNat 64 4906747219100190107 := by rw [dataWord_of_bytes 1816 (by unfold dataLen; omega)]; rfl
theorem dataWord_228 : image.dataWord 1824 = BitVec.ofNat 64 4761503914880549783 := by rw [dataWord_of_bytes 1824 (by unfold dataLen; omega)]; rfl
theorem dataWord_229 : image.dataWord 1832 = BitVec.ofNat 64 4616260610660909459 := by rw [dataWord_of_bytes 1832 (by unfold dataLen; omega)]; rfl
theorem dataWord_230 : image.dataWord 1840 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1840 (by unfold dataLen; omega)]; rfl
theorem dataWord_231 : image.dataWord 1848 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1848 (by unfold dataLen; omega)]; rfl
theorem dataWord_232 : image.dataWord 1856 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1856 (by unfold dataLen; omega)]; rfl
theorem dataWord_233 : image.dataWord 1864 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1864 (by unfold dataLen; omega)]; rfl
theorem dataWord_234 : image.dataWord 1872 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1872 (by unfold dataLen; omega)]; rfl
theorem dataWord_235 : image.dataWord 1880 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1880 (by unfold dataLen; omega)]; rfl
theorem dataWord_236 : image.dataWord 1888 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1888 (by unfold dataLen; omega)]; rfl
theorem dataWord_237 : image.dataWord 1896 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1896 (by unfold dataLen; omega)]; rfl
theorem dataWord_238 : image.dataWord 1904 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1904 (by unfold dataLen; omega)]; rfl
theorem dataWord_239 : image.dataWord 1912 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1912 (by unfold dataLen; omega)]; rfl
theorem dataWord_240 : image.dataWord 1920 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 1920 (by unfold dataLen; omega)]; rfl
theorem dataWord_241 : image.dataWord 1928 = BitVec.ofNat 64 1050527 := by rw [dataWord_of_bytes 1928 (by unfold dataLen; omega)]; rfl
theorem dataWord_242 : image.dataWord 1936 = BitVec.ofNat 64 113435592444936208 := by rw [dataWord_of_bytes 1936 (by unfold dataLen; omega)]; rfl
theorem dataWord_243 : image.dataWord 1944 = BitVec.ofNat 64 258678896664576532 := by rw [dataWord_of_bytes 1944 (by unfold dataLen; omega)]; rfl
theorem dataWord_244 : image.dataWord 1952 = BitVec.ofNat 64 403922200884216856 := by rw [dataWord_of_bytes 1952 (by unfold dataLen; omega)]; rfl
theorem dataWord_245 : image.dataWord 1960 = BitVec.ofNat 64 549165505103857180 := by rw [dataWord_of_bytes 1960 (by unfold dataLen; omega)]; rfl
theorem dataWord_246 : image.dataWord 1968 = BitVec.ofNat 64 694408809323497504 := by rw [dataWord_of_bytes 1968 (by unfold dataLen; omega)]; rfl
theorem dataWord_247 : image.dataWord 1976 = BitVec.ofNat 64 4725193088825625124 := by rw [dataWord_of_bytes 1976 (by unfold dataLen; omega)]; rfl
theorem dataWord_248 : image.dataWord 1984 = BitVec.ofNat 64 5741896218092585234 := by rw [dataWord_of_bytes 1984 (by unfold dataLen; omega)]; rfl
theorem dataWord_249 : image.dataWord 1992 = BitVec.ofNat 64 5596652914143481646 := by rw [dataWord_of_bytes 1992 (by unfold dataLen; omega)]; rfl
theorem dataWord_250 : image.dataWord 2000 = BitVec.ofNat 64 5451409609923841322 := by rw [dataWord_of_bytes 2000 (by unfold dataLen; omega)]; rfl
theorem dataWord_251 : image.dataWord 2008 = BitVec.ofNat 64 5306166305704200998 := by rw [dataWord_of_bytes 2008 (by unfold dataLen; omega)]; rfl
theorem dataWord_252 : image.dataWord 2016 = BitVec.ofNat 64 1130201334987966754 := by rw [dataWord_of_bytes 2016 (by unfold dataLen; omega)]; rfl
theorem dataWord_253 : image.dataWord 2024 = BitVec.ofNat 64 1130201334032582688 := by rw [dataWord_of_bytes 2024 (by unfold dataLen; omega)]; rfl
theorem dataWord_254 : image.dataWord 2032 = BitVec.ofNat 64 1130201334032582688 := by rw [dataWord_of_bytes 2032 (by unfold dataLen; omega)]; rfl
theorem dataWord_255 : image.dataWord 2040 = BitVec.ofNat 64 4582902166669344 := by rw [dataWord_of_bytes 2040 (by unfold dataLen; omega)]; rfl
theorem dataWord_256 : image.dataWord 2048 = BitVec.ofNat 64 5051990523319830431 := by rw [dataWord_of_bytes 2048 (by unfold dataLen; omega)]; rfl
theorem dataWord_257 : image.dataWord 2056 = BitVec.ofNat 64 4906747219100190107 := by rw [dataWord_of_bytes 2056 (by unfold dataLen; omega)]; rfl
theorem dataWord_258 : image.dataWord 2064 = BitVec.ofNat 64 4761503914880549783 := by rw [dataWord_of_bytes 2064 (by unfold dataLen; omega)]; rfl
theorem dataWord_259 : image.dataWord 2072 = BitVec.ofNat 64 4616260610660909459 := by rw [dataWord_of_bytes 2072 (by unfold dataLen; omega)]; rfl
theorem dataWord_260 : image.dataWord 2080 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2080 (by unfold dataLen; omega)]; rfl
theorem dataWord_261 : image.dataWord 2088 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2088 (by unfold dataLen; omega)]; rfl
theorem dataWord_262 : image.dataWord 2096 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2096 (by unfold dataLen; omega)]; rfl
theorem dataWord_263 : image.dataWord 2104 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2104 (by unfold dataLen; omega)]; rfl
theorem dataWord_264 : image.dataWord 2112 = BitVec.ofNat 64 585194857137440671 := by rw [dataWord_of_bytes 2112 (by unfold dataLen; omega)]; rfl
theorem dataWord_265 : image.dataWord 2120 = BitVec.ofNat 64 5705585392308193441 := by rw [dataWord_of_bytes 2120 (by unfold dataLen; omega)]; rfl
theorem dataWord_266 : image.dataWord 2128 = BitVec.ofNat 64 5560342088088571565 := by rw [dataWord_of_bytes 2128 (by unfold dataLen; omega)]; rfl
theorem dataWord_267 : image.dataWord 2136 = BitVec.ofNat 64 5415098783868931241 := by rw [dataWord_of_bytes 2136 (by unfold dataLen; omega)]; rfl
theorem dataWord_268 : image.dataWord 2144 = BitVec.ofNat 64 5269855479649290917 := by rw [dataWord_of_bytes 2144 (by unfold dataLen; omega)]; rfl
theorem dataWord_269 : image.dataWord 2152 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2152 (by unfold dataLen; omega)]; rfl
theorem dataWord_270 : image.dataWord 2160 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2160 (by unfold dataLen; omega)]; rfl
theorem dataWord_271 : image.dataWord 2168 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2168 (by unfold dataLen; omega)]; rfl
theorem dataWord_272 : image.dataWord 2176 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2176 (by unfold dataLen; omega)]; rfl
theorem dataWord_273 : image.dataWord 2184 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2184 (by unfold dataLen; omega)]; rfl
theorem dataWord_274 : image.dataWord 2192 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2192 (by unfold dataLen; omega)]; rfl
theorem dataWord_275 : image.dataWord 2200 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2200 (by unfold dataLen; omega)]; rfl
theorem dataWord_276 : image.dataWord 2208 = BitVec.ofNat 64 5160843767927818401 := by rw [dataWord_of_bytes 2208 (by unfold dataLen; omega)]; rfl
theorem dataWord_277 : image.dataWord 2216 = BitVec.ofNat 64 5015679697264920350 := by rw [dataWord_of_bytes 2216 (by unfold dataLen; omega)]; rfl
theorem dataWord_278 : image.dataWord 2224 = BitVec.ofNat 64 4870436393045280026 := by rw [dataWord_of_bytes 2224 (by unfold dataLen; omega)]; rfl
theorem dataWord_279 : image.dataWord 2232 = BitVec.ofNat 64 4725193088825639702 := by rw [dataWord_of_bytes 2232 (by unfold dataLen; omega)]; rfl
theorem dataWord_280 : image.dataWord 2240 = BitVec.ofNat 64 549228118109405458 := by rw [dataWord_of_bytes 2240 (by unfold dataLen; omega)]; rfl
theorem dataWord_281 : image.dataWord 2248 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 2248 (by unfold dataLen; omega)]; rfl
theorem dataWord_282 : image.dataWord 2256 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 2256 (by unfold dataLen; omega)]; rfl
theorem dataWord_283 : image.dataWord 2264 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 2264 (by unfold dataLen; omega)]; rfl
theorem dataWord_284 : image.dataWord 2272 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 2272 (by unfold dataLen; omega)]; rfl
theorem dataWord_285 : image.dataWord 2280 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 2280 (by unfold dataLen; omega)]; rfl
theorem dataWord_286 : image.dataWord 2288 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 2288 (by unfold dataLen; omega)]; rfl
theorem dataWord_287 : image.dataWord 2296 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 2296 (by unfold dataLen; omega)]; rfl
theorem dataWord_288 : image.dataWord 2304 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 2304 (by unfold dataLen; omega)]; rfl
theorem dataWord_289 : image.dataWord 2312 = BitVec.ofNat 64 549228117154021392 := by rw [dataWord_of_bytes 2312 (by unfold dataLen; omega)]; rfl
theorem dataWord_290 : image.dataWord 2320 = BitVec.ofNat 64 5705585392308193311 := by rw [dataWord_of_bytes 2320 (by unfold dataLen; omega)]; rfl
theorem dataWord_291 : image.dataWord 2328 = BitVec.ofNat 64 5560342088088571565 := by rw [dataWord_of_bytes 2328 (by unfold dataLen; omega)]; rfl
theorem dataWord_292 : image.dataWord 2336 = BitVec.ofNat 64 5415098783868931241 := by rw [dataWord_of_bytes 2336 (by unfold dataLen; omega)]; rfl
theorem dataWord_293 : image.dataWord 2344 = BitVec.ofNat 64 5269855479649290917 := by rw [dataWord_of_bytes 2344 (by unfold dataLen; omega)]; rfl
theorem dataWord_294 : image.dataWord 2352 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2352 (by unfold dataLen; omega)]; rfl
theorem dataWord_295 : image.dataWord 2360 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2360 (by unfold dataLen; omega)]; rfl
theorem dataWord_296 : image.dataWord 2368 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2368 (by unfold dataLen; omega)]; rfl
theorem dataWord_297 : image.dataWord 2376 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2376 (by unfold dataLen; omega)]; rfl
theorem dataWord_298 : image.dataWord 2384 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2384 (by unfold dataLen; omega)]; rfl
theorem dataWord_299 : image.dataWord 2392 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2392 (by unfold dataLen; omega)]; rfl
theorem dataWord_300 : image.dataWord 2400 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2400 (by unfold dataLen; omega)]; rfl
theorem dataWord_301 : image.dataWord 2408 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2408 (by unfold dataLen; omega)]; rfl
theorem dataWord_302 : image.dataWord 2416 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2416 (by unfold dataLen; omega)]; rfl
theorem dataWord_303 : image.dataWord 2424 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2424 (by unfold dataLen; omega)]; rfl
theorem dataWord_304 : image.dataWord 2432 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2432 (by unfold dataLen; omega)]; rfl
theorem dataWord_305 : image.dataWord 2440 = BitVec.ofNat 64 1166512160087492769 := by rw [dataWord_of_bytes 2440 (by unfold dataLen; omega)]; rfl
theorem dataWord_306 : image.dataWord 2448 = BitVec.ofNat 64 5124612175438039201 := by rw [dataWord_of_bytes 2448 (by unfold dataLen; omega)]; rfl
theorem dataWord_307 : image.dataWord 2456 = BitVec.ofNat 64 4979368871210010269 := by rw [dataWord_of_bytes 2456 (by unfold dataLen; omega)]; rfl
theorem dataWord_308 : image.dataWord 2464 = BitVec.ofNat 64 4834125566990369945 := by rw [dataWord_of_bytes 2464 (by unfold dataLen; omega)]; rfl
theorem dataWord_309 : image.dataWord 2472 = BitVec.ofNat 64 4688882262770729621 := by rw [dataWord_of_bytes 2472 (by unfold dataLen; omega)]; rfl
theorem dataWord_310 : image.dataWord 2480 = BitVec.ofNat 64 4616197998610759825 := by rw [dataWord_of_bytes 2480 (by unfold dataLen; omega)]; rfl
theorem dataWord_311 : image.dataWord 2488 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2488 (by unfold dataLen; omega)]; rfl
theorem dataWord_312 : image.dataWord 2496 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2496 (by unfold dataLen; omega)]; rfl
theorem dataWord_313 : image.dataWord 2504 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2504 (by unfold dataLen; omega)]; rfl
theorem dataWord_314 : image.dataWord 2512 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2512 (by unfold dataLen; omega)]; rfl
theorem dataWord_315 : image.dataWord 2520 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2520 (by unfold dataLen; omega)]; rfl
theorem dataWord_316 : image.dataWord 2528 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2528 (by unfold dataLen; omega)]; rfl
theorem dataWord_317 : image.dataWord 2536 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2536 (by unfold dataLen; omega)]; rfl
theorem dataWord_318 : image.dataWord 2544 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2544 (by unfold dataLen; omega)]; rfl
theorem dataWord_319 : image.dataWord 2552 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2552 (by unfold dataLen; omega)]; rfl
theorem dataWord_320 : image.dataWord 2560 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2560 (by unfold dataLen; omega)]; rfl
theorem dataWord_321 : image.dataWord 2568 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2568 (by unfold dataLen; omega)]; rfl
theorem dataWord_322 : image.dataWord 2576 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2576 (by unfold dataLen; omega)]; rfl
theorem dataWord_323 : image.dataWord 2584 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2584 (by unfold dataLen; omega)]; rfl
theorem dataWord_324 : image.dataWord 2592 = BitVec.ofNat 64 4616197998610745247 := by rw [dataWord_of_bytes 2592 (by unfold dataLen; omega)]; rfl
theorem dataWord_325 : image.dataWord 2600 = BitVec.ofNat 64 1050527 := by rw [dataWord_of_bytes 2600 (by unfold dataLen; omega)]; rfl
theorem dataWord_326 : image.dataWord 2608 = BitVec.ofNat 64 0 := by rw [dataWord_of_bytes 2608 (by unfold dataLen; omega)]; rfl
theorem dataWord_327 : image.dataWord 2616 = BitVec.ofNat 64 0 := by rw [dataWord_of_bytes 2616 (by unfold dataLen; omega)]; rfl

def dataTableWords : Array Nat := #[
  1114114, 1179652, 1245191, 1376265, 1572876, 1769487, 2031635, 2359321,
  2818080, 3342379, 4063287, 4980806, 6160476, 7667831, 9633949, 12255450,
  15860046, 1065105, 4511979227973277, 476543852994037018, 68847339294, 403922200884216856, 549165505103857180, 16,
  294989722719486613, 440233026939126937, 4511979227973277, 186057244554756370, 331300548774396694, 476543852994037018, 68847339294, 113435592444936208,
  258678896664576532, 403922200884216856, 549165505103857180, 69802723360, 113435592444936208, 258678896664576532, 403922200884216856, 549165505103857180,
  694408809323497504, 4652571436715819540, 16, 5378787957814021160, 5233544653594380836, 5124612174220642336, 4979368871210010269, 4834125566990369945,
  4688882262770729621, 4616197998610759825, 4511980183357343, 113435592444936208, 5523949811014107668, 5451330376358691735, 5306166305704200998, 5160923001484560674,
  5015679697264920350, 839714726548686106, 40813940538033176, 4870436391920795922, 4725193088825639702, 69802737938, 113435592444936208, 258678896664576532,
  403922200884216856, 5451409609923841322, 5306166305704200998, 5160923001484560674, 5015679697264920350, 5015617085214756138, 4518074834947370, 149746418499846289,
  5015606557133898389, 4870436393045280026, 4725193088825639702, 69802737938, 113435592444936208, 258678896664576532, 403922200884216856, 549165505103857180,
  694408809323497504, 5524031262033644068, 5378787957814021160, 5233544653594380836, 5124612174220642336, 4979368871210010269, 4834125566990369945, 4688882262770729621,
  4616197998610759825, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 1050527, 113435592444936208, 258678896664576532,
  403922200884216856, 549165505103857180, 694408809323497504, 4797814739980061220, 4652571436715819540, 694408809323497504, 839652113543137828, 5524031262033661484,
  5378787957814021160, 5233544653594380836, 5124612174220642336, 4979368871210010269, 4834125566990369945, 4688882262770729621, 4616197998610759825, 4616197998610745247,
  4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4511980183357343, 5560342088088571565, 5415098783868931241, 5269855479649290917,
  5124612175429650593, 4979368871210010269, 4834125566990369945, 4688882262770729621, 4616197998610759825, 4616197998610745247, 5632963738989379599, 5487720435978751403,
  5342477131759111079, 5197233827539470755, 5124549563379500959, 5124549563379486381, 5124549563379486381, 5124549563379486381, 1093546421906181805, 5088301349374722064,
  4943058045155100188, 4797814740935459864, 4652571436715819540, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392,
  549228117154021392, 549228117154021392, 68847353872, 5596652914143481646, 5451409609923841322, 5306166305704200998, 5160923001484560674, 5015679697264920350,
  912273766608356634, 1057517069872598314, 5124612174220627758, 4979368871210010269, 4834125566990369945, 4688882262770729621, 4616197998610759825, 4616197998610745247,
  4616197998610745247, 4616197998610745247, 5596652914143481646, 5451409609923841322, 5306166305704200998, 5160923001484560674, 5160860389434396462, 5160860389434396462,
  5160860389434396462, 5160860389434396462, 5160860389434396462, 5160860389434396462, 5160860389434396462, 5015679697264920350, 4870436393045280026, 4725193088825639702,
  549228118109405458, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392,
  549228117154021392, 549228117154021392, 16, 5632963740198391727, 5487720435978751403, 5342477131759111079, 5197233827539470755, 5088301349374722064,
  4943058045155100188, 4797814740935459864, 4652571436715819540, 549228117154021392, 5632963740198391727, 5487720435978751403, 5342477131759111079, 5197233827539470755,
  5197171215489306543, 5197171215489306543, 5197171215489306543, 5160843767919415215, 5015679697264920350, 4870436393045280026, 4725193088825639702, 549228118109405458,
  549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392, 5705585391090745360, 5560342088088571565, 5415098783868931241,
  5269855479649290917, 5197171215489321121, 5197171215489306543, 5197171215489306543, 5197171215489306543, 5197171215489306543, 5197171215489306543, 5197171215489306543,
  5197171215489306543, 5197171215489306543, 5051990523319830431, 4906747219100190107, 4761503914880549783, 4616260610660909459, 4616197998610745247, 4616197998610745247,
  4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247,
  4616197998610745247, 1050527, 113435592444936208, 258678896664576532, 403922200884216856, 549165505103857180, 694408809323497504, 4725193088825625124,
  5741896218092585234, 5596652914143481646, 5451409609923841322, 5306166305704200998, 1130201334987966754, 1130201334032582688, 1130201334032582688, 4582902166669344,
  5051990523319830431, 4906747219100190107, 4761503914880549783, 4616260610660909459, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247,
  585194857137440671, 5705585392308193441, 5560342088088571565, 5415098783868931241, 5269855479649290917, 1166512160087492769, 1166512160087492769, 1166512160087492769,
  1166512160087492769, 1166512160087492769, 1166512160087492769, 1166512160087492769, 5160843767927818401, 5015679697264920350, 4870436393045280026, 4725193088825639702,
  549228118109405458, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392, 549228117154021392,
  549228117154021392, 549228117154021392, 5705585392308193311, 5560342088088571565, 5415098783868931241, 5269855479649290917, 1166512160087492769, 1166512160087492769,
  1166512160087492769, 1166512160087492769, 1166512160087492769, 1166512160087492769, 1166512160087492769, 1166512160087492769, 1166512160087492769, 1166512160087492769,
  1166512160087492769, 1166512160087492769, 5124612175438039201, 4979368871210010269, 4834125566990369945, 4688882262770729621, 4616197998610759825, 4616197998610745247,
  4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247,
  4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 4616197998610745247, 1050527, 0, 0
]

private theorem dataWord_eq_table_c0 (idx : Nat) (hlo : 0 ≤ idx) (hhi : idx < 32) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_0
  · exact dataWord_1
  · exact dataWord_2
  · exact dataWord_3
  · exact dataWord_4
  · exact dataWord_5
  · exact dataWord_6
  · exact dataWord_7
  · exact dataWord_8
  · exact dataWord_9
  · exact dataWord_10
  · exact dataWord_11
  · exact dataWord_12
  · exact dataWord_13
  · exact dataWord_14
  · exact dataWord_15
  · exact dataWord_16
  · exact dataWord_17
  · exact dataWord_18
  · exact dataWord_19
  · exact dataWord_20
  · exact dataWord_21
  · exact dataWord_22
  · exact dataWord_23
  · exact dataWord_24
  · exact dataWord_25
  · exact dataWord_26
  · exact dataWord_27
  · exact dataWord_28
  · exact dataWord_29
  · exact dataWord_30
  · exact dataWord_31

private theorem dataWord_eq_table_c1 (idx : Nat) (hlo : 32 ≤ idx) (hhi : idx < 64) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_32
  · exact dataWord_33
  · exact dataWord_34
  · exact dataWord_35
  · exact dataWord_36
  · exact dataWord_37
  · exact dataWord_38
  · exact dataWord_39
  · exact dataWord_40
  · exact dataWord_41
  · exact dataWord_42
  · exact dataWord_43
  · exact dataWord_44
  · exact dataWord_45
  · exact dataWord_46
  · exact dataWord_47
  · exact dataWord_48
  · exact dataWord_49
  · exact dataWord_50
  · exact dataWord_51
  · exact dataWord_52
  · exact dataWord_53
  · exact dataWord_54
  · exact dataWord_55
  · exact dataWord_56
  · exact dataWord_57
  · exact dataWord_58
  · exact dataWord_59
  · exact dataWord_60
  · exact dataWord_61
  · exact dataWord_62
  · exact dataWord_63

private theorem dataWord_eq_table_c2 (idx : Nat) (hlo : 64 ≤ idx) (hhi : idx < 96) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_64
  · exact dataWord_65
  · exact dataWord_66
  · exact dataWord_67
  · exact dataWord_68
  · exact dataWord_69
  · exact dataWord_70
  · exact dataWord_71
  · exact dataWord_72
  · exact dataWord_73
  · exact dataWord_74
  · exact dataWord_75
  · exact dataWord_76
  · exact dataWord_77
  · exact dataWord_78
  · exact dataWord_79
  · exact dataWord_80
  · exact dataWord_81
  · exact dataWord_82
  · exact dataWord_83
  · exact dataWord_84
  · exact dataWord_85
  · exact dataWord_86
  · exact dataWord_87
  · exact dataWord_88
  · exact dataWord_89
  · exact dataWord_90
  · exact dataWord_91
  · exact dataWord_92
  · exact dataWord_93
  · exact dataWord_94
  · exact dataWord_95

private theorem dataWord_eq_table_c3 (idx : Nat) (hlo : 96 ≤ idx) (hhi : idx < 128) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_96
  · exact dataWord_97
  · exact dataWord_98
  · exact dataWord_99
  · exact dataWord_100
  · exact dataWord_101
  · exact dataWord_102
  · exact dataWord_103
  · exact dataWord_104
  · exact dataWord_105
  · exact dataWord_106
  · exact dataWord_107
  · exact dataWord_108
  · exact dataWord_109
  · exact dataWord_110
  · exact dataWord_111
  · exact dataWord_112
  · exact dataWord_113
  · exact dataWord_114
  · exact dataWord_115
  · exact dataWord_116
  · exact dataWord_117
  · exact dataWord_118
  · exact dataWord_119
  · exact dataWord_120
  · exact dataWord_121
  · exact dataWord_122
  · exact dataWord_123
  · exact dataWord_124
  · exact dataWord_125
  · exact dataWord_126
  · exact dataWord_127

private theorem dataWord_eq_table_c4 (idx : Nat) (hlo : 128 ≤ idx) (hhi : idx < 160) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_128
  · exact dataWord_129
  · exact dataWord_130
  · exact dataWord_131
  · exact dataWord_132
  · exact dataWord_133
  · exact dataWord_134
  · exact dataWord_135
  · exact dataWord_136
  · exact dataWord_137
  · exact dataWord_138
  · exact dataWord_139
  · exact dataWord_140
  · exact dataWord_141
  · exact dataWord_142
  · exact dataWord_143
  · exact dataWord_144
  · exact dataWord_145
  · exact dataWord_146
  · exact dataWord_147
  · exact dataWord_148
  · exact dataWord_149
  · exact dataWord_150
  · exact dataWord_151
  · exact dataWord_152
  · exact dataWord_153
  · exact dataWord_154
  · exact dataWord_155
  · exact dataWord_156
  · exact dataWord_157
  · exact dataWord_158
  · exact dataWord_159

private theorem dataWord_eq_table_c5 (idx : Nat) (hlo : 160 ≤ idx) (hhi : idx < 192) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_160
  · exact dataWord_161
  · exact dataWord_162
  · exact dataWord_163
  · exact dataWord_164
  · exact dataWord_165
  · exact dataWord_166
  · exact dataWord_167
  · exact dataWord_168
  · exact dataWord_169
  · exact dataWord_170
  · exact dataWord_171
  · exact dataWord_172
  · exact dataWord_173
  · exact dataWord_174
  · exact dataWord_175
  · exact dataWord_176
  · exact dataWord_177
  · exact dataWord_178
  · exact dataWord_179
  · exact dataWord_180
  · exact dataWord_181
  · exact dataWord_182
  · exact dataWord_183
  · exact dataWord_184
  · exact dataWord_185
  · exact dataWord_186
  · exact dataWord_187
  · exact dataWord_188
  · exact dataWord_189
  · exact dataWord_190
  · exact dataWord_191

private theorem dataWord_eq_table_c6 (idx : Nat) (hlo : 192 ≤ idx) (hhi : idx < 224) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_192
  · exact dataWord_193
  · exact dataWord_194
  · exact dataWord_195
  · exact dataWord_196
  · exact dataWord_197
  · exact dataWord_198
  · exact dataWord_199
  · exact dataWord_200
  · exact dataWord_201
  · exact dataWord_202
  · exact dataWord_203
  · exact dataWord_204
  · exact dataWord_205
  · exact dataWord_206
  · exact dataWord_207
  · exact dataWord_208
  · exact dataWord_209
  · exact dataWord_210
  · exact dataWord_211
  · exact dataWord_212
  · exact dataWord_213
  · exact dataWord_214
  · exact dataWord_215
  · exact dataWord_216
  · exact dataWord_217
  · exact dataWord_218
  · exact dataWord_219
  · exact dataWord_220
  · exact dataWord_221
  · exact dataWord_222
  · exact dataWord_223

private theorem dataWord_eq_table_c7 (idx : Nat) (hlo : 224 ≤ idx) (hhi : idx < 256) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_224
  · exact dataWord_225
  · exact dataWord_226
  · exact dataWord_227
  · exact dataWord_228
  · exact dataWord_229
  · exact dataWord_230
  · exact dataWord_231
  · exact dataWord_232
  · exact dataWord_233
  · exact dataWord_234
  · exact dataWord_235
  · exact dataWord_236
  · exact dataWord_237
  · exact dataWord_238
  · exact dataWord_239
  · exact dataWord_240
  · exact dataWord_241
  · exact dataWord_242
  · exact dataWord_243
  · exact dataWord_244
  · exact dataWord_245
  · exact dataWord_246
  · exact dataWord_247
  · exact dataWord_248
  · exact dataWord_249
  · exact dataWord_250
  · exact dataWord_251
  · exact dataWord_252
  · exact dataWord_253
  · exact dataWord_254
  · exact dataWord_255

private theorem dataWord_eq_table_c8 (idx : Nat) (hlo : 256 ≤ idx) (hhi : idx < 288) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_256
  · exact dataWord_257
  · exact dataWord_258
  · exact dataWord_259
  · exact dataWord_260
  · exact dataWord_261
  · exact dataWord_262
  · exact dataWord_263
  · exact dataWord_264
  · exact dataWord_265
  · exact dataWord_266
  · exact dataWord_267
  · exact dataWord_268
  · exact dataWord_269
  · exact dataWord_270
  · exact dataWord_271
  · exact dataWord_272
  · exact dataWord_273
  · exact dataWord_274
  · exact dataWord_275
  · exact dataWord_276
  · exact dataWord_277
  · exact dataWord_278
  · exact dataWord_279
  · exact dataWord_280
  · exact dataWord_281
  · exact dataWord_282
  · exact dataWord_283
  · exact dataWord_284
  · exact dataWord_285
  · exact dataWord_286
  · exact dataWord_287

private theorem dataWord_eq_table_c9 (idx : Nat) (hlo : 288 ≤ idx) (hhi : idx < 320) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_288
  · exact dataWord_289
  · exact dataWord_290
  · exact dataWord_291
  · exact dataWord_292
  · exact dataWord_293
  · exact dataWord_294
  · exact dataWord_295
  · exact dataWord_296
  · exact dataWord_297
  · exact dataWord_298
  · exact dataWord_299
  · exact dataWord_300
  · exact dataWord_301
  · exact dataWord_302
  · exact dataWord_303
  · exact dataWord_304
  · exact dataWord_305
  · exact dataWord_306
  · exact dataWord_307
  · exact dataWord_308
  · exact dataWord_309
  · exact dataWord_310
  · exact dataWord_311
  · exact dataWord_312
  · exact dataWord_313
  · exact dataWord_314
  · exact dataWord_315
  · exact dataWord_316
  · exact dataWord_317
  · exact dataWord_318
  · exact dataWord_319

private theorem dataWord_eq_table_c10 (idx : Nat) (hlo : 320 ≤ idx) (hhi : idx < 328) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  interval_cases idx
  · exact dataWord_320
  · exact dataWord_321
  · exact dataWord_322
  · exact dataWord_323
  · exact dataWord_324
  · exact dataWord_325
  · exact dataWord_326
  · exact dataWord_327

theorem dataWord_eq_table (idx : Nat) (h : idx < 328) :
    image.dataWord (8 * idx) = BitVec.ofNat 64 (dataTableWords.getD idx 0) := by
  if h0 : idx < 32 then exact dataWord_eq_table_c0 idx (by omega) h0
  else
  if h1 : idx < 64 then exact dataWord_eq_table_c1 idx (by omega) h1
  else
  if h2 : idx < 96 then exact dataWord_eq_table_c2 idx (by omega) h2
  else
  if h3 : idx < 128 then exact dataWord_eq_table_c3 idx (by omega) h3
  else
  if h4 : idx < 160 then exact dataWord_eq_table_c4 idx (by omega) h4
  else
  if h5 : idx < 192 then exact dataWord_eq_table_c5 idx (by omega) h5
  else
  if h6 : idx < 224 then exact dataWord_eq_table_c6 idx (by omega) h6
  else
  if h7 : idx < 256 then exact dataWord_eq_table_c7 idx (by omega) h7
  else
  if h8 : idx < 288 then exact dataWord_eq_table_c8 idx (by omega) h8
  else
  if h9 : idx < 320 then exact dataWord_eq_table_c9 idx (by omega) h9
  else
  exact dataWord_eq_table_c10 idx (by omega) h

end HermiteSVP.Gen
