import Submission.FPSlideDualCerts32
import Submission.FPSlideDualCerts64A
import Submission.FPSlideDualCerts64B
import Submission.FPSlideDualCerts64C
import Submission.FPSlideDualCerts64D
import Submission.FPSlideDualCerts64Cut
import Submission.Vendor.License

/-!
# Certified `FPSlideDualCertProvider106` Instances (`32 → 64` & `64 → 104`)

Assembles all 72 verified convex-secant `SecantBundle106` certificates for `FP-SlideDual-104`:
- `fpCertProvider32`: `32 → 64` (`pbCap = 63`, `LLL = 5052206`, `slack = 1790000`, `nodeCap32 ≤ 2^124.12`)
- `fpCertProvider64`: `64 → 104` (`pbCap = 104`, `LLL = 5052206`, `slack = 136500`, `nodeCap64 ≤ 2^212.37`)
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

set_option autoImplicit false
set_option maxRecDepth 5000000
set_option maxHeartbeats 8000000

namespace HermiteSVP.Gen.FPSlideDualCerts64CutV2S104

open HermiteSVP.Bkz.Theta3Convex HermiteSVP.Gen.FPSlideDualCut106

private def tree_0 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_0)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_1))
private def tree_1 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_2)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_3))
private def tree_2 : SecantCutTree :=
  (.split 33 493286736
    (tree_0)
    (tree_1))
private def tree_3 : SecantCutTree :=
  (.split 24 505418304
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_4)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_5))
private def tree_4 : SecantCutTree :=
  (.split 47 483115799
    (tree_3)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_6))
private def tree_5 : SecantCutTree :=
  (.split 24 505418304
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_7)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_8))
private def tree_6 : SecantCutTree :=
  (.split 47 483115799
    (tree_5)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_9))
private def tree_7 : SecantCutTree :=
  (.split 33 493286736
    (tree_4)
    (tree_6))
private def tree_8 : SecantCutTree :=
  (.split 26 502608899
    (tree_2)
    (tree_7))
private def tree_9 : SecantCutTree :=
  (.split 33 494398086
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_10)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_11))
private def tree_10 : SecantCutTree :=
  (.split 36 489526383
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_12)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_13))
private def tree_11 : SecantCutTree :=
  (.split 24 505281384
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_14)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_15))
private def tree_12 : SecantCutTree :=
  (.split 33 493149815
    (tree_10)
    (tree_11))
private def tree_13 : SecantCutTree :=
  (.split 26 502471978
    (tree_9)
    (tree_12))
private def tree_14 : SecantCutTree :=
  (.split 45 484887929
    (tree_8)
    (tree_13))
private def tree_15 : SecantCutTree :=
  (.split 26 502608899
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_16)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_17))
private def tree_16 : SecantCutTree :=
  (.split 26 502471978
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_18)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_19))
private def tree_17 : SecantCutTree :=
  (.split 45 484887929
    (tree_15)
    (tree_16))
private def tree_18 : SecantCutTree :=
  (.split 103 436195976
    (tree_14)
    (tree_17))
private def tree_19 : SecantCutTree :=
  (.split 45 482736908
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_20)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_21))
private def tree_20 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_22)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_23))
private def tree_21 : SecantCutTree :=
  (.split 33 493030809
    (tree_19)
    (tree_20))
private def tree_22 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_24)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_25))
private def tree_23 : SecantCutTree :=
  (.split 24 505288824
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_26)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_27))
private def tree_24 : SecantCutTree :=
  (.split 47 483115799
    (tree_23)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_28))
private def tree_25 : SecantCutTree :=
  (.split 33 493157255
    (tree_22)
    (tree_24))
private def tree_26 : SecantCutTree :=
  (.split 26 502352972
    (tree_21)
    (tree_25))
private def tree_27 : SecantCutTree :=
  (.split 33 493157255
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_30)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_31))
private def tree_28 : SecantCutTree :=
  (.split 26 502352972
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_29)
    (tree_27))
private def tree_29 : SecantCutTree :=
  (.split 103 436195976
    (tree_26)
    (tree_28))
private def tree_30 : SecantCutTree :=
  (.split 43 486646782
    (tree_18)
    (tree_29))
private def tree_31 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_33)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_34))
private def tree_32 : SecantCutTree :=
  (.split 27 499022214
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_32)
    (tree_31))
private def tree_33 : SecantCutTree :=
  (.split 103 436195976
    (tree_32)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_35))
private def tree_34 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_37)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_38))
private def tree_35 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_36)
    (tree_34))
private def tree_36 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_40)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_41))
private def tree_37 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_39)
    (tree_36))
private def tree_38 : SecantCutTree :=
  (.split 36 491052166
    (tree_35)
    (tree_37))
private def tree_39 : SecantCutTree :=
  (.split 103 436195976
    (tree_38)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_42))
private def tree_40 : SecantCutTree :=
  (.split 26 502608899
    (tree_33)
    (tree_39))
private def tree_41 : SecantCutTree :=
  (.split 27 499022214
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_43)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_44))
private def tree_42 : SecantCutTree :=
  (.split 103 436195976
    (tree_41)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_45))
private def tree_43 : SecantCutTree :=
  (.split 36 491052166
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_47)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_48))
private def tree_44 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_46)
    (tree_43))
private def tree_45 : SecantCutTree :=
  (.split 103 436195976
    (tree_44)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_49))
private def tree_46 : SecantCutTree :=
  (.split 26 502467414
    (tree_42)
    (tree_45))
private def tree_47 : SecantCutTree :=
  (.split 45 484887929
    (tree_40)
    (tree_46))
private def tree_48 : SecantCutTree :=
  (.split 46 484820641
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_50)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_51))
private def tree_49 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_52)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_53))
private def tree_50 : SecantCutTree :=
  (.split 27 499022214
    (tree_48)
    (tree_49))
private def tree_51 : SecantCutTree :=
  (.split 103 436195976
    (tree_50)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_54))
private def tree_52 : SecantCutTree :=
  (.split 36 491052166
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_55)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_56))
private def tree_53 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_57)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_58))
private def tree_54 : SecantCutTree :=
  (.split 24 505773644
    (tree_52)
    (tree_53))
private def tree_55 : SecantCutTree :=
  (.split 103 436195976
    (tree_54)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_59))
private def tree_56 : SecantCutTree :=
  (.split 26 502475102
    (tree_51)
    (tree_55))
private def tree_57 : SecantCutTree :=
  (.split 43 486646782
    (tree_47)
    (tree_56))
private def tree_58 : SecantCutTree :=
  (.split 31 495816937
    (tree_30)
    (tree_57))
private def tree_59 : SecantCutTree :=
  (.split 26 501168771
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_60)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_61))
private def tree_60 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_62)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_63))
private def tree_61 : SecantCutTree :=
  (.split 25 503801777
    (tree_59)
    (tree_60))
private def tree_62 : SecantCutTree :=
  (.split 26 501168771
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_64)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_65))
private def tree_63 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_66)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_67))
private def tree_64 : SecantCutTree :=
  (.split 25 503801777
    (tree_62)
    (tree_63))
private def tree_65 : SecantCutTree :=
  (.split 33 494398086
    (tree_61)
    (tree_64))
private def tree_66 : SecantCutTree :=
  (.split 26 501168771
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_68)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_69))
private def tree_67 : SecantCutTree :=
  (.split 33 493020357
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_70)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_71))
private def tree_68 : SecantCutTree :=
  (.split 25 503801777
    (tree_66)
    (tree_67))
private def tree_69 : SecantCutTree :=
  (.split 63 465532776
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_72)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_73))
private def tree_70 : SecantCutTree :=
  (.split 33 492700290
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_74)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_75))
private def tree_71 : SecantCutTree :=
  (.split 26 502022453
    (tree_69)
    (tree_70))
private def tree_72 : SecantCutTree :=
  (.split 44 486986791
    (tree_68)
    (tree_71))
private def tree_73 : SecantCutTree :=
  (.split 45 484887929
    (tree_65)
    (tree_72))
private def tree_74 : SecantCutTree :=
  (.split 33 494398086
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_76)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_77))
private def tree_75 : SecantCutTree :=
  (.split 44 486986791
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_78)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_79))
private def tree_76 : SecantCutTree :=
  (.split 45 484887929
    (tree_74)
    (tree_75))
private def tree_77 : SecantCutTree :=
  (.split 103 436195976
    (tree_73)
    (tree_76))
private def tree_78 : SecantCutTree :=
  (.split 36 491052166
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_81)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_82))
private def tree_79 : SecantCutTree :=
  (.split 27 499022214
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_80)
    (tree_78))
private def tree_80 : SecantCutTree :=
  (.split 103 436195976
    (tree_79)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_83))
private def tree_81 : SecantCutTree :=
  (.split 36 491052166
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_84)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_85))
private def tree_82 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_86)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_87))
private def tree_83 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_88)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_89))
private def tree_84 : SecantCutTree :=
  (.split 36 491052166
    (tree_82)
    (tree_83))
private def tree_85 : SecantCutTree :=
  (.split 24 505773644
    (tree_81)
    (tree_84))
private def tree_86 : SecantCutTree :=
  (.split 103 436195976
    (tree_85)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_90))
private def tree_87 : SecantCutTree :=
  (.split 26 502491562
    (tree_80)
    (tree_86))
private def tree_88 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_91)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_92))
private def tree_89 : SecantCutTree :=
  (.split 23 507790141
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_93)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_94))
private def tree_90 : SecantCutTree :=
  (.split 103 436195976
    (tree_89)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_95))
private def tree_91 : SecantCutTree :=
  (.split 25 503807052
    (tree_88)
    (tree_90))
private def tree_92 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_96)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_97))
private def tree_93 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_98)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_99))
private def tree_94 : SecantCutTree :=
  (.split 103 436195976
    (tree_93)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_100))
private def tree_95 : SecantCutTree :=
  (.split 26 502190769
    (tree_92)
    (tree_94))
private def tree_96 : SecantCutTree :=
  (.split 44 486986791
    (tree_91)
    (tree_95))
private def tree_97 : SecantCutTree :=
  (.split 45 484887929
    (tree_87)
    (tree_96))
private def tree_98 : SecantCutTree :=
  (.split 31 495550558
    (tree_77)
    (tree_97))
private def tree_99 : SecantCutTree :=
  (.split 41 488379036
    (tree_58)
    (tree_98))
private def tree_100 : SecantCutTree :=
  (.split 26 501301961
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_101)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_102))
private def tree_101 : SecantCutTree :=
  (.split 34 491821485
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_103)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_104))
private def tree_102 : SecantCutTree :=
  (.split 32 494539518
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_105)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_106))
private def tree_103 : SecantCutTree :=
  (.split 33 493286736
    (tree_101)
    (tree_102))
private def tree_104 : SecantCutTree :=
  (.split 25 504068156
    (tree_100)
    (tree_103))
private def tree_105 : SecantCutTree :=
  (.split 33 493147237
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_107)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_108))
private def tree_106 : SecantCutTree :=
  (.split 33 493147237
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_109)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_110))
private def tree_107 : SecantCutTree :=
  (.split 26 502469400
    (tree_105)
    (tree_106))
private def tree_108 : SecantCutTree :=
  (.split 46 484023097
    (tree_104)
    (tree_107))
private def tree_109 : SecantCutTree :=
  (.split 27 499022214
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_112)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_113))
private def tree_110 : SecantCutTree :=
  (.split 33 493035631
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_111)
    (tree_109))
private def tree_111 : SecantCutTree :=
  (.split 63 465532776
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_114)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_115))
private def tree_112 : SecantCutTree :=
  (.split 24 505284477
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_116)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_117))
private def tree_113 : SecantCutTree :=
  (.split 33 493152909
    (tree_111)
    (tree_112))
private def tree_114 : SecantCutTree :=
  (.split 26 502357794
    (tree_110)
    (tree_113))
private def tree_115 : SecantCutTree :=
  (.split 44 485776119
    (tree_108)
    (tree_114))
private def tree_116 : SecantCutTree :=
  (.split 36 491052166
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_118)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_119))
private def tree_117 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_120)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_121))
private def tree_118 : SecantCutTree :=
  (.split 26 501419766
    (tree_116)
    (tree_117))
private def tree_119 : SecantCutTree :=
  (.split 23 507790141
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_122)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_123))
private def tree_120 : SecantCutTree :=
  (.split 47 483115799
    (tree_119)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_124))
private def tree_121 : SecantCutTree :=
  (.split 23 507790141
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_125)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_126))
private def tree_122 : SecantCutTree :=
  (.split 47 483115799
    (tree_121)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_127))
private def tree_123 : SecantCutTree :=
  (.split 36 491052166
    (tree_120)
    (tree_122))
private def tree_124 : SecantCutTree :=
  (.split 25 504068156
    (tree_118)
    (tree_123))
private def tree_125 : SecantCutTree :=
  (.split 27 499022214
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_129)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_130))
private def tree_126 : SecantCutTree :=
  (.split 44 485776119
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_128)
    (tree_125))
private def tree_127 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_131)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_132))
private def tree_128 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_133)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_134))
private def tree_129 : SecantCutTree :=
  (.split 44 485776119
    (tree_127)
    (tree_128))
private def tree_130 : SecantCutTree :=
  (.split 26 502467414
    (tree_126)
    (tree_129))
private def tree_131 : SecantCutTree :=
  (.split 45 484887929
    (tree_124)
    (tree_130))
private def tree_132 : SecantCutTree :=
  (.split 31 495816937
    (tree_115)
    (tree_131))
private def tree_133 : SecantCutTree :=
  (.split 33 494398086
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_135)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_136))
private def tree_134 : SecantCutTree :=
  (.split 46 484023097
    (tree_133)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_137))
private def tree_135 : SecantCutTree :=
  (.split 33 493162710
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_138)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_139))
private def tree_136 : SecantCutTree :=
  (.split 33 492885279
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_140)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_141))
private def tree_137 : SecantCutTree :=
  (.split 46 484023097
    (tree_135)
    (tree_136))
private def tree_138 : SecantCutTree :=
  (.split 26 502346941
    (tree_134)
    (tree_137))
private def tree_139 : SecantCutTree :=
  (.split 33 493050799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_142)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_143))
private def tree_140 : SecantCutTree :=
  (.split 33 493050799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_144)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_145))
private def tree_141 : SecantCutTree :=
  (.split 26 502372962
    (tree_139)
    (tree_140))
private def tree_142 : SecantCutTree :=
  (.split 33 492665333
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_147)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_148))
private def tree_143 : SecantCutTree :=
  (.split 26 501987496
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_146)
    (tree_142))
private def tree_144 : SecantCutTree :=
  (.split 46 484023097
    (tree_141)
    (tree_143))
private def tree_145 : SecantCutTree :=
  (.split 41 488379036
    (tree_138)
    (tree_144))
private def tree_146 : SecantCutTree :=
  (.split 26 501419766
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_149)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_150))
private def tree_147 : SecantCutTree :=
  (.split 30 496994200
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_151)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_152))
private def tree_148 : SecantCutTree :=
  (.split 30 496949534
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_153)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_154))
private def tree_149 : SecantCutTree :=
  (.split 36 491052166
    (tree_147)
    (tree_148))
private def tree_150 : SecantCutTree :=
  (.split 25 503944130
    (tree_146)
    (tree_149))
private def tree_151 : SecantCutTree :=
  (.split 41 488379036
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_155)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_156))
private def tree_152 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_158)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_159))
private def tree_153 : SecantCutTree :=
  (.split 41 488379036
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_157)
    (tree_152))
private def tree_154 : SecantCutTree :=
  (.split 26 502333693
    (tree_151)
    (tree_153))
private def tree_155 : SecantCutTree :=
  (.split 46 484023097
    (tree_150)
    (tree_154))
private def tree_156 : SecantCutTree :=
  (.split 31 495692911
    (tree_145)
    (tree_155))
private def tree_157 : SecantCutTree :=
  (.split 42 487516297
    (tree_132)
    (tree_156))
private def tree_158 : SecantCutTree :=
  (.split 42 487516297
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_160)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_161))
private def tree_159 : SecantCutTree :=
  (.split 84 450436764
    (tree_157)
    (tree_158))
private def tree_160 : SecantCutTree :=
  (.split 94 438937876
    (tree_99)
    (tree_159))
private def tree_161 : SecantCutTree :=
  (.split 36 491052166
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_163)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_164))
private def tree_162 : SecantCutTree :=
  (.split 24 504929491
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_162)
    (tree_161))
private def tree_163 : SecantCutTree :=
  (.split 25 503293852
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_165)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_166))
private def tree_164 : SecantCutTree :=
  (.split 47 483115799
    (tree_162)
    (tree_163))
private def tree_165 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_167)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_168))
private def tree_166 : SecantCutTree :=
  (.split 103 436195976
    (tree_164)
    (tree_165))
private def tree_167 : SecantCutTree :=
  (.split 36 491052166
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_170)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_171))
private def tree_168 : SecantCutTree :=
  (.split 25 503297353
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_169)
    (tree_167))
private def tree_169 : SecantCutTree :=
  (.split 103 436195976
    (tree_168)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_172))
private def tree_170 : SecantCutTree :=
  (.split 45 484887929
    (tree_166)
    (tree_169))
private def tree_171 : SecantCutTree :=
  (.split 24 504800010
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_173)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_174))
private def tree_172 : SecantCutTree :=
  (.split 25 503157684
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_175)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_176))
private def tree_173 : SecantCutTree :=
  (.split 47 483115799
    (tree_171)
    (tree_172))
private def tree_174 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_177)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_178))
private def tree_175 : SecantCutTree :=
  (.split 103 436195976
    (tree_173)
    (tree_174))
private def tree_176 : SecantCutTree :=
  (.split 43 486646782
    (tree_170)
    (tree_175))
private def tree_177 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_179)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_180))
private def tree_178 : SecantCutTree :=
  (.split 45 484887929
    (tree_177)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_181))
private def tree_179 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_183)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_184))
private def tree_180 : SecantCutTree :=
  (.split 23 505181543
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_182)
    (tree_179))
private def tree_181 : SecantCutTree :=
  (.split 23 505044622
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_185)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_186))
private def tree_182 : SecantCutTree :=
  (.split 45 484887929
    (tree_180)
    (tree_181))
private def tree_183 : SecantCutTree :=
  (.split 25 503051705
    (tree_178)
    (tree_182))
private def tree_184 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_187)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_188))
private def tree_185 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_189)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_190))
private def tree_186 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_191)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_192))
private def tree_187 : SecantCutTree :=
  (.split 103 436195976
    (tree_186)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_193))
private def tree_188 : SecantCutTree :=
  (.split 23 505052062
    (tree_185)
    (tree_187))
private def tree_189 : SecantCutTree :=
  (.split 25 502922224
    (tree_184)
    (tree_188))
private def tree_190 : SecantCutTree :=
  (.split 43 486646782
    (tree_183)
    (tree_189))
private def tree_191 : SecantCutTree :=
  (.split 27 506477044
    (tree_176)
    (tree_190))
private def tree_192 : SecantCutTree :=
  (.split 24 505092033
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_194)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_195))
private def tree_193 : SecantCutTree :=
  (.split 47 483115799
    (tree_192)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_196))
private def tree_194 : SecantCutTree :=
  (.split 24 504769119
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_197)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_198))
private def tree_195 : SecantCutTree :=
  (.split 47 483115799
    (tree_194)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_199))
private def tree_196 : SecantCutTree :=
  (.split 36 491052166
    (tree_193)
    (tree_195))
private def tree_197 : SecantCutTree :=
  (.split 103 436195976
    (tree_196)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_200))
private def tree_198 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_202)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_203))
private def tree_199 : SecantCutTree :=
  (.split 25 503173169
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_201)
    (tree_198))
private def tree_200 : SecantCutTree :=
  (.split 25 503021039
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_204)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_205))
private def tree_201 : SecantCutTree :=
  (.split 103 436195976
    (tree_200)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_206))
private def tree_202 : SecantCutTree :=
  (.split 44 486986791
    (tree_199)
    (tree_201))
private def tree_203 : SecantCutTree :=
  (.split 45 484887929
    (tree_197)
    (tree_202))
private def tree_204 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_207)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_208))
private def tree_205 : SecantCutTree :=
  (.split 44 486986791
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_209)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_210))
private def tree_206 : SecantCutTree :=
  (.split 45 484887929
    (tree_204)
    (tree_205))
private def tree_207 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_212)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_213))
private def tree_208 : SecantCutTree :=
  (.split 23 505064206
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_211)
    (tree_207))
private def tree_209 : SecantCutTree :=
  (.split 44 486986791
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_215)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_216))
private def tree_210 : SecantCutTree :=
  (.split 23 504920439
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_214)
    (tree_209))
private def tree_211 : SecantCutTree :=
  (.split 45 484887929
    (tree_208)
    (tree_210))
private def tree_212 : SecantCutTree :=
  (.split 25 502934368
    (tree_206)
    (tree_211))
private def tree_213 : SecantCutTree :=
  (.split 27 506477044
    (tree_203)
    (tree_212))
private def tree_214 : SecantCutTree :=
  (.split 41 488379036
    (tree_191)
    (tree_213))
private def tree_215 : SecantCutTree :=
  (.split 27 496101964
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_217)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_218))
private def tree_216 : SecantCutTree :=
  (.split 46 484023097
    (tree_215)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_219))
private def tree_217 : SecantCutTree :=
  (.split 27 496101964
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_220)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_221))
private def tree_218 : SecantCutTree :=
  (.split 44 485776119
    (tree_216)
    (tree_217))
private def tree_219 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_222)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_223))
private def tree_220 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_224)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_225))
private def tree_221 : SecantCutTree :=
  (.split 23 506529017
    (tree_219)
    (tree_220))
private def tree_222 : SecantCutTree :=
  (.split 23 506385631
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_226)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_227))
private def tree_223 : SecantCutTree :=
  (.split 44 485776119
    (tree_221)
    (tree_222))
private def tree_224 : SecantCutTree :=
  (.split 26 502254896
    (tree_218)
    (tree_223))
private def tree_225 : SecantCutTree :=
  (.split 24 505085344
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_228)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_229))
private def tree_226 : SecantCutTree :=
  (.split 25 503267022
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_230)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_231))
private def tree_227 : SecantCutTree :=
  (.split 36 491052166
    (tree_225)
    (tree_226))
private def tree_228 : SecantCutTree :=
  (.split 25 503163944
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_232)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_233))
private def tree_229 : SecantCutTree :=
  (.split 45 485911487
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_234)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_235))
private def tree_230 : SecantCutTree :=
  (.split 41 488379036
    (tree_228)
    (tree_229))
private def tree_231 : SecantCutTree :=
  (.split 46 484023097
    (tree_227)
    (tree_230))
private def tree_232 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_237)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_238))
private def tree_233 : SecantCutTree :=
  (.split 24 504422896
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_236)
    (tree_232))
private def tree_234 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_240)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_241))
private def tree_235 : SecantCutTree :=
  (.split 24 504310985
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_239)
    (tree_234))
private def tree_236 : SecantCutTree :=
  (.split 41 488379036
    (tree_233)
    (tree_235))
private def tree_237 : SecantCutTree :=
  (.split 27 506477044
    (tree_231)
    (tree_236))
private def tree_238 : SecantCutTree :=
  (.split 42 487516297
    (tree_224)
    (tree_237))
private def tree_239 : SecantCutTree :=
  (.split 42 487516297
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_242)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_243))
private def tree_240 : SecantCutTree :=
  (.split 84 450436764
    (tree_238)
    (tree_239))
private def tree_241 : SecantCutTree :=
  (.split 94 438937876
    (tree_214)
    (tree_240))
private def tree_242 : SecantCutTree :=
  (.split 29 502867231
    (tree_160)
    (tree_241))
private def tree_243 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_245)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_246))
private def tree_244 : SecantCutTree :=
  (.split 26 502331964
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_244)
    (tree_243))
private def tree_245 : SecantCutTree :=
  (.split 63 465532776
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_248)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_249))
private def tree_246 : SecantCutTree :=
  (.split 26 502331964
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_247)
    (tree_245))
private def tree_247 : SecantCutTree :=
  (.split 33 494398086
    (tree_244)
    (tree_246))
private def tree_248 : SecantCutTree :=
  (.split 33 494398086
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_250)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_251))
private def tree_249 : SecantCutTree :=
  (.split 103 436195976
    (tree_247)
    (tree_248))
private def tree_250 : SecantCutTree :=
  (.split 25 503791221
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_252)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_253))
private def tree_251 : SecantCutTree :=
  (.split 26 502321906
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_254)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_255))
private def tree_252 : SecantCutTree :=
  (.split 33 494398086
    (tree_250)
    (tree_251))
private def tree_253 : SecantCutTree :=
  (.split 103 436195976
    (tree_252)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_256))
private def tree_254 : SecantCutTree :=
  (.split 45 484887929
    (tree_249)
    (tree_253))
private def tree_255 : SecantCutTree :=
  (.split 25 503698267
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_257)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_258))
private def tree_256 : SecantCutTree :=
  (.split 63 465532776
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_260)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_261))
private def tree_257 : SecantCutTree :=
  (.split 26 501235001
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_259)
    (tree_256))
private def tree_258 : SecantCutTree :=
  (.split 42 489116099
    (tree_255)
    (tree_257))
private def tree_259 : SecantCutTree :=
  (.split 42 489116099
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_262)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_263))
private def tree_260 : SecantCutTree :=
  (.split 42 489116099
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_264)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_265))
private def tree_261 : SecantCutTree :=
  (.split 26 502155053
    (tree_259)
    (tree_260))
private def tree_262 : SecantCutTree :=
  (.split 33 494398086
    (tree_258)
    (tree_261))
private def tree_263 : SecantCutTree :=
  (.split 42 489116099
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_266)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_267))
private def tree_264 : SecantCutTree :=
  (.split 26 502155053
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_268)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_269))
private def tree_265 : SecantCutTree :=
  (.split 33 494398086
    (tree_263)
    (tree_264))
private def tree_266 : SecantCutTree :=
  (.split 103 436195976
    (tree_262)
    (tree_265))
private def tree_267 : SecantCutTree :=
  (.split 43 486646782
    (tree_254)
    (tree_266))
private def tree_268 : SecantCutTree :=
  (.split 27 498744176
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_270)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_271))
private def tree_269 : SecantCutTree :=
  (.split 47 483115799
    (tree_268)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_272))
private def tree_270 : SecantCutTree :=
  (.split 24 505495606
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_273)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_274))
private def tree_271 : SecantCutTree :=
  (.split 63 465532776
    (tree_270)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_275))
private def tree_272 : SecantCutTree :=
  (.split 26 502506575
    (tree_269)
    (tree_271))
private def tree_273 : SecantCutTree :=
  (.split 26 502506575
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_276)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_277))
private def tree_274 : SecantCutTree :=
  (.split 103 436195976
    (tree_272)
    (tree_273))
private def tree_275 : SecantCutTree :=
  (.split 27 498744176
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_278)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_279))
private def tree_276 : SecantCutTree :=
  (.split 30 496873607
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_280)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_281))
private def tree_277 : SecantCutTree :=
  (.split 63 465532776
    (tree_276)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_282))
private def tree_278 : SecantCutTree :=
  (.split 26 502364280
    (tree_275)
    (tree_277))
private def tree_279 : SecantCutTree :=
  (.split 103 436195976
    (tree_278)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_283))
private def tree_280 : SecantCutTree :=
  (.split 45 484887929
    (tree_274)
    (tree_279))
private def tree_281 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_284)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_285))
private def tree_282 : SecantCutTree :=
  (.split 47 483115799
    (tree_281)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_286))
private def tree_283 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_287)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_288))
private def tree_284 : SecantCutTree :=
  (.split 103 436195976
    (tree_283)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_289))
private def tree_285 : SecantCutTree :=
  (.split 26 502372112
    (tree_282)
    (tree_284))
private def tree_286 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_290)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_291))
private def tree_287 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_293)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_294))
private def tree_288 : SecantCutTree :=
  (.split 38 486929028
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_292)
    (tree_287))
private def tree_289 : SecantCutTree :=
  (.split 103 436195976
    (tree_288)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_295))
private def tree_290 : SecantCutTree :=
  (.split 26 502008273
    (tree_286)
    (tree_289))
private def tree_291 : SecantCutTree :=
  (.split 42 489116099
    (tree_285)
    (tree_290))
private def tree_292 : SecantCutTree :=
  (.split 43 486646782
    (tree_280)
    (tree_291))
private def tree_293 : SecantCutTree :=
  (.split 31 495540002
    (tree_267)
    (tree_292))
private def tree_294 : SecantCutTree :=
  (.split 25 503965832
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_296)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_297))
private def tree_295 : SecantCutTree :=
  (.split 63 465532776
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_299)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_300))
private def tree_296 : SecantCutTree :=
  (.split 26 502468647
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_298)
    (tree_295))
private def tree_297 : SecantCutTree :=
  (.split 33 494398086
    (tree_294)
    (tree_296))
private def tree_298 : SecantCutTree :=
  (.split 25 503823537
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_301)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_302))
private def tree_299 : SecantCutTree :=
  (.split 26 502321906
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_303)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_304))
private def tree_300 : SecantCutTree :=
  (.split 33 494398086
    (tree_298)
    (tree_299))
private def tree_301 : SecantCutTree :=
  (.split 45 484887929
    (tree_297)
    (tree_300))
private def tree_302 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_305)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_306))
private def tree_303 : SecantCutTree :=
  (.split 24 505495606
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_307)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_308))
private def tree_304 : SecantCutTree :=
  (.split 63 465532776
    (tree_303)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_309))
private def tree_305 : SecantCutTree :=
  (.split 26 502506575
    (tree_302)
    (tree_304))
private def tree_306 : SecantCutTree :=
  (.split 63 465532776
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_311)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_312))
private def tree_307 : SecantCutTree :=
  (.split 26 502359537
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_310)
    (tree_306))
private def tree_308 : SecantCutTree :=
  (.split 45 484887929
    (tree_305)
    (tree_307))
private def tree_309 : SecantCutTree :=
  (.split 31 495714613
    (tree_301)
    (tree_308))
private def tree_310 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_313)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_314))
private def tree_311 : SecantCutTree :=
  (.split 33 494398086
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_315)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_316))
private def tree_312 : SecantCutTree :=
  (.split 26 502202483
    (tree_310)
    (tree_311))
private def tree_313 : SecantCutTree :=
  (.split 42 492797956
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_317)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_318))
private def tree_314 : SecantCutTree :=
  (.split 26 501977580
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_319)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_320))
private def tree_315 : SecantCutTree :=
  (.split 63 465532776
    (tree_314)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_321))
private def tree_316 : SecantCutTree :=
  (.split 33 492117842
    (tree_313)
    (tree_315))
private def tree_317 : SecantCutTree :=
  (.split 41 486745904
    (tree_312)
    (tree_316))
private def tree_318 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_322)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_323))
private def tree_319 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_324)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_325))
private def tree_320 : SecantCutTree :=
  (.split 38 486929028
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_326)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_327))
private def tree_321 : SecantCutTree :=
  (.split 42 489116099
    (tree_319)
    (tree_320))
private def tree_322 : SecantCutTree :=
  (.split 26 502202483
    (tree_318)
    (tree_321))
private def tree_323 : SecantCutTree :=
  (.split 31 495410521
    (tree_317)
    (tree_322))
private def tree_324 : SecantCutTree :=
  (.split 43 486646782
    (tree_309)
    (tree_323))
private def tree_325 : SecantCutTree :=
  (.split 84 450436764
    (tree_324)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_328))
private def tree_326 : SecantCutTree :=
  (.split 94 438937876
    (tree_293)
    (tree_325))
private def tree_327 : SecantCutTree :=
  (.split 24 505107046
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_329)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_330))
private def tree_328 : SecantCutTree :=
  (.split 24 504961066
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_331)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_332))
private def tree_329 : SecantCutTree :=
  (.split 47 483115799
    (tree_327)
    (tree_328))
private def tree_330 : SecantCutTree :=
  (.split 103 436195976
    (tree_329)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_333))
private def tree_331 : SecantCutTree :=
  (.split 24 504964751
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_334)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_335))
private def tree_332 : SecantCutTree :=
  (.split 103 436195976
    (tree_331)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_336))
private def tree_333 : SecantCutTree :=
  (.split 45 484887929
    (tree_330)
    (tree_332))
private def tree_334 : SecantCutTree :=
  (.split 24 504972583
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_337)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_338))
private def tree_335 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_339)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_340))
private def tree_336 : SecantCutTree :=
  (.split 47 483115799
    (tree_334)
    (tree_335))
private def tree_337 : SecantCutTree :=
  (.split 24 504811868
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_341)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_342))
private def tree_338 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_343)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_344))
private def tree_339 : SecantCutTree :=
  (.split 47 483115799
    (tree_337)
    (tree_338))
private def tree_340 : SecantCutTree :=
  (.split 42 489116099
    (tree_336)
    (tree_339))
private def tree_341 : SecantCutTree :=
  (.split 43 486646782
    (tree_333)
    (tree_340))
private def tree_342 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_345)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_346))
private def tree_343 : SecantCutTree :=
  (.split 45 484887929
    (tree_342)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_347))
private def tree_344 : SecantCutTree :=
  (.split 23 505079218
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_348)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_349))
private def tree_345 : SecantCutTree :=
  (.split 103 436195976
    (tree_344)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_350))
private def tree_346 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_351)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_352))
private def tree_347 : SecantCutTree :=
  (.split 45 484887929
    (tree_345)
    (tree_346))
private def tree_348 : SecantCutTree :=
  (.split 25 502949381
    (tree_343)
    (tree_347))
private def tree_349 : SecantCutTree :=
  (.split 42 489116099
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_353)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_354))
private def tree_350 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_355)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_356))
private def tree_351 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_357)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_358))
private def tree_352 : SecantCutTree :=
  (.split 42 489116099
    (tree_350)
    (tree_351))
private def tree_353 : SecantCutTree :=
  (.split 25 502814918
    (tree_349)
    (tree_352))
private def tree_354 : SecantCutTree :=
  (.split 43 486646782
    (tree_348)
    (tree_353))
private def tree_355 : SecantCutTree :=
  (.split 27 505629560
    (tree_341)
    (tree_354))
private def tree_356 : SecantCutTree :=
  (.split 27 495678222
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_359)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_360))
private def tree_357 : SecantCutTree :=
  (.split 45 484887929
    (tree_356)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_361))
private def tree_358 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_363)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_364))
private def tree_359 : SecantCutTree :=
  (.split 24 504925447
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_362)
    (tree_358))
private def tree_360 : SecantCutTree :=
  (.split 24 504772988
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_365)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_366))
private def tree_361 : SecantCutTree :=
  (.split 45 484887929
    (tree_359)
    (tree_360))
private def tree_362 : SecantCutTree :=
  (.split 26 502152571
    (tree_357)
    (tree_361))
private def tree_363 : SecantCutTree :=
  (.split 42 489116099
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_367)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_368))
private def tree_364 : SecantCutTree :=
  (.split 23 506315036
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_369)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_370))
private def tree_365 : SecantCutTree :=
  (.split 23 506142842
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_371)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_372))
private def tree_366 : SecantCutTree :=
  (.split 42 489116099
    (tree_364)
    (tree_365))
private def tree_367 : SecantCutTree :=
  (.split 26 502018109
    (tree_363)
    (tree_366))
private def tree_368 : SecantCutTree :=
  (.split 43 486646782
    (tree_362)
    (tree_367))
private def tree_369 : SecantCutTree :=
  (.split 84 450436764
    (tree_368)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_373))
private def tree_370 : SecantCutTree :=
  (.split 94 438937876
    (tree_355)
    (tree_369))
private def tree_371 : SecantCutTree :=
  (.split 29 502311155
    (tree_326)
    (tree_370))
private def tree_372 : SecantCutTree :=
  (.split 25 503274563
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_374)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_375))
private def tree_373 : SecantCutTree :=
  (.split 26 501815306
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_376)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_377))
private def tree_374 : SecantCutTree :=
  (.split 46 484023097
    (tree_372)
    (tree_373))
private def tree_375 : SecantCutTree :=
  (.split 26 501815306
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_378)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_379))
private def tree_376 : SecantCutTree :=
  (.split 26 501815306
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_380)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_381))
private def tree_377 : SecantCutTree :=
  (.split 45 484887929
    (tree_375)
    (tree_376))
private def tree_378 : SecantCutTree :=
  (.split 33 494398086
    (tree_374)
    (tree_377))
private def tree_379 : SecantCutTree :=
  (.split 33 494398086
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_382)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_383))
private def tree_380 : SecantCutTree :=
  (.split 103 436195976
    (tree_378)
    (tree_379))
private def tree_381 : SecantCutTree :=
  (.split 33 493457072
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_384)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_385))
private def tree_382 : SecantCutTree :=
  (.split 26 501502057
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_386)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_387))
private def tree_383 : SecantCutTree :=
  (.split 63 465532776
    (tree_382)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_388))
private def tree_384 : SecantCutTree :=
  (.split 42 489116099
    (tree_381)
    (tree_383))
private def tree_385 : SecantCutTree :=
  (.split 25 503274563
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_389)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_390))
private def tree_386 : SecantCutTree :=
  (.split 63 465532776
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_391)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_392))
private def tree_387 : SecantCutTree :=
  (.split 42 489116099
    (tree_385)
    (tree_386))
private def tree_388 : SecantCutTree :=
  (.split 36 492727805
    (tree_384)
    (tree_387))
private def tree_389 : SecantCutTree :=
  (.split 36 492727805
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_393)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_394))
private def tree_390 : SecantCutTree :=
  (.split 103 436195976
    (tree_388)
    (tree_389))
private def tree_391 : SecantCutTree :=
  (.split 43 486646782
    (tree_380)
    (tree_390))
private def tree_392 : SecantCutTree :=
  (.split 27 499022214
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_395)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_396))
private def tree_393 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_397)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_398))
private def tree_394 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_399)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_400))
private def tree_395 : SecantCutTree :=
  (.split 36 489465025
    (tree_393)
    (tree_394))
private def tree_396 : SecantCutTree :=
  (.split 26 502410621
    (tree_392)
    (tree_395))
private def tree_397 : SecantCutTree :=
  (.split 36 489318778
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_402)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_403))
private def tree_398 : SecantCutTree :=
  (.split 26 502264374
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_401)
    (tree_397))
private def tree_399 : SecantCutTree :=
  (.split 45 484887929
    (tree_396)
    (tree_398))
private def tree_400 : SecantCutTree :=
  (.split 26 502410621
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_404)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_405))
private def tree_401 : SecantCutTree :=
  (.split 45 484887929
    (tree_400)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_406))
private def tree_402 : SecantCutTree :=
  (.split 103 436195976
    (tree_399)
    (tree_401))
private def tree_403 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_407)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_408))
private def tree_404 : SecantCutTree :=
  (.split 103 436195976
    (tree_403)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_409))
private def tree_405 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_410)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_411))
private def tree_406 : SecantCutTree :=
  (.split 103 436195976
    (tree_405)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_412))
private def tree_407 : SecantCutTree :=
  (.split 26 502272423
    (tree_404)
    (tree_406))
private def tree_408 : SecantCutTree :=
  (.split 36 492727805
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_413)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_414))
private def tree_409 : SecantCutTree :=
  (.split 103 436195976
    (tree_408)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_415))
private def tree_410 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_416)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_417))
private def tree_411 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_418)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_419))
private def tree_412 : SecantCutTree :=
  (.split 36 492727805
    (tree_410)
    (tree_411))
private def tree_413 : SecantCutTree :=
  (.split 26 501778483
    (tree_409)
    (tree_412))
private def tree_414 : SecantCutTree :=
  (.split 42 489116099
    (tree_407)
    (tree_413))
private def tree_415 : SecantCutTree :=
  (.split 43 486646782
    (tree_402)
    (tree_414))
private def tree_416 : SecantCutTree :=
  (.split 31 495023344
    (tree_391)
    (tree_415))
private def tree_417 : SecantCutTree :=
  (.split 25 503869878
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_420)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_421))
private def tree_418 : SecantCutTree :=
  (.split 26 502261585
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_422)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_423))
private def tree_419 : SecantCutTree :=
  (.split 46 484023097
    (tree_417)
    (tree_418))
private def tree_420 : SecantCutTree :=
  (.split 26 502410621
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_424)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_425))
private def tree_421 : SecantCutTree :=
  (.split 26 502259804
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_426)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_427))
private def tree_422 : SecantCutTree :=
  (.split 45 484887929
    (tree_420)
    (tree_421))
private def tree_423 : SecantCutTree :=
  (.split 33 493088458
    (tree_419)
    (tree_422))
private def tree_424 : SecantCutTree :=
  (.split 27 499022214
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_428)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_429))
private def tree_425 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_431)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_432))
private def tree_426 : SecantCutTree :=
  (.split 36 489465025
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_430)
    (tree_425))
private def tree_427 : SecantCutTree :=
  (.split 26 502410621
    (tree_424)
    (tree_426))
private def tree_428 : SecantCutTree :=
  (.split 26 502259499
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_433)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_434))
private def tree_429 : SecantCutTree :=
  (.split 45 484887929
    (tree_427)
    (tree_428))
private def tree_430 : SecantCutTree :=
  (.split 31 495618659
    (tree_423)
    (tree_429))
private def tree_431 : SecantCutTree :=
  (.split 46 480982993
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_435)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_436))
private def tree_432 : SecantCutTree :=
  (.split 63 465532776
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_437)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_438))
private def tree_433 : SecantCutTree :=
  (.split 42 489116099
    (tree_431)
    (tree_432))
private def tree_434 : SecantCutTree :=
  (.split 25 503145082
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_439)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_440))
private def tree_435 : SecantCutTree :=
  (.split 63 465532776
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_441)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_442))
private def tree_436 : SecantCutTree :=
  (.split 42 489116099
    (tree_434)
    (tree_435))
private def tree_437 : SecantCutTree :=
  (.split 36 492727805
    (tree_433)
    (tree_436))
private def tree_438 : SecantCutTree :=
  (.split 42 489116099
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_443)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_444))
private def tree_439 : SecantCutTree :=
  (.split 42 489116099
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_445)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_446))
private def tree_440 : SecantCutTree :=
  (.split 24 505773644
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_447)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_448))
private def tree_441 : SecantCutTree :=
  (.split 36 492727805
    (tree_439)
    (tree_440))
private def tree_442 : SecantCutTree :=
  (.split 26 501949314
    (tree_438)
    (tree_441))
private def tree_443 : SecantCutTree :=
  (.split 31 494893863
    (tree_437)
    (tree_442))
private def tree_444 : SecantCutTree :=
  (.split 43 486646782
    (tree_430)
    (tree_443))
private def tree_445 : SecantCutTree :=
  (.split 84 450436764
    (tree_444)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_449))
private def tree_446 : SecantCutTree :=
  (.split 94 438937876
    (tree_416)
    (tree_445))
private def tree_447 : SecantCutTree :=
  (.split 24 504731213
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_450)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_451))
private def tree_448 : SecantCutTree :=
  (.split 47 483115799
    (tree_447)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_452))
private def tree_449 : SecantCutTree :=
  (.split 25 503089749
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_453)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_454))
private def tree_450 : SecantCutTree :=
  (.split 45 484887929
    (tree_448)
    (tree_449))
private def tree_451 : SecantCutTree :=
  (.split 45 484887929
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_455)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_456))
private def tree_452 : SecantCutTree :=
  (.split 103 436195976
    (tree_450)
    (tree_451))
private def tree_453 : SecantCutTree :=
  (.split 47 483115799
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_457)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_458))
private def tree_454 : SecantCutTree :=
  (.split 103 436195976
    (tree_453)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_459))
private def tree_455 : SecantCutTree :=
  (.split 24 504495844
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_460)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_461))
private def tree_456 : SecantCutTree :=
  (.split 47 483115799
    (tree_455)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_462))
private def tree_457 : SecantCutTree :=
  (.split 36 492727805
    (tree_454)
    (tree_456))
private def tree_458 : SecantCutTree :=
  (.split 43 486646782
    (tree_452)
    (tree_457))
private def tree_459 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_463)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_464))
private def tree_460 : SecantCutTree :=
  (.split 23 504983265
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_465)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_466))
private def tree_461 : SecantCutTree :=
  (.split 45 484887929
    (tree_460)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_467))
private def tree_462 : SecantCutTree :=
  (.split 103 436195976
    (tree_461)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_468))
private def tree_463 : SecantCutTree :=
  (.split 25 502853427
    (tree_459)
    (tree_462))
private def tree_464 : SecantCutTree :=
  (.split 24 504201574
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_469)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_470))
private def tree_465 : SecantCutTree :=
  (.split 24 504012982
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_471)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_472))
private def tree_466 : SecantCutTree :=
  (.split 36 492727805
    (tree_464)
    (tree_465))
private def tree_467 : SecantCutTree :=
  (.split 43 486646782
    (tree_463)
    (tree_466))
private def tree_468 : SecantCutTree :=
  (.split 27 506477044
    (tree_458)
    (tree_467))
private def tree_469 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_474)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_475))
private def tree_470 : SecantCutTree :=
  (.split 27 496101964
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_473)
    (tree_469))
private def tree_471 : SecantCutTree :=
  (.split 36 492727805
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_476)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_477))
private def tree_472 : SecantCutTree :=
  (.split 43 486646782
    (tree_470)
    (tree_471))
private def tree_473 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_479)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_480))
private def tree_474 : SecantCutTree :=
  (.split 24 504782920
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_478)
    (tree_473))
private def tree_475 : SecantCutTree :=
  (.split 36 492727805
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_482)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_483))
private def tree_476 : SecantCutTree :=
  (.split 43 486646782
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_481)
    (tree_475))
private def tree_477 : SecantCutTree :=
  (.split 44 485776119
    (tree_474)
    (tree_476))
private def tree_478 : SecantCutTree :=
  (.split 26 502044011
    (tree_472)
    (tree_477))
private def tree_479 : SecantCutTree :=
  (.split 84 450436764
    (tree_478)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_484))
private def tree_480 : SecantCutTree :=
  (.split 94 438937876
    (tree_468)
    (tree_479))
private def tree_481 : SecantCutTree :=
  (.split 29 502867231
    (tree_446)
    (tree_480))
private def tree_482 : SecantCutTree :=
  (.split 37 491855274
    (tree_371)
    (tree_481))
private def tree_483 : SecantCutTree :=
  (.split 39 490124495
    (tree_242)
    (tree_482))
private def tree_484 : SecantCutTree :=
  (.split 63 471364172
    (tree_483)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_485))
private def tree_485 : SecantCutTree :=
  (.split 42 487516297
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_486)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_487))
private def tree_486 : SecantCutTree :=
  (.split 28 504707622
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_488)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_489))
private def tree_487 : SecantCutTree :=
  (.split 30 500931922
    (tree_485)
    (tree_486))
private def tree_488 : SecantCutTree :=
  (.split 36 489559146
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_490)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_491))
private def tree_489 : SecantCutTree :=
  (.split 37 491855274
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_492)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_493))
private def tree_490 : SecantCutTree :=
  (.split 29 502867231
    (tree_488)
    (tree_489))
private def tree_491 : SecantCutTree :=
  (.split 39 490124495
    (tree_487)
    (tree_490))
private def tree_492 : SecantCutTree :=
  (.split 63 471364172
    (tree_491)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_494))
private def tree_493 : SecantCutTree :=
  (.split 70 473914083
    (tree_484)
    (tree_492))
private def tree_494 : SecantCutTree :=
  (.split 33 489916465
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_496)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_497))
private def tree_495 : SecantCutTree :=
  (.split 26 501777293
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_495)
    (tree_494))
private def tree_496 : SecantCutTree :=
  (.split 26 501777293
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_498)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_499))
private def tree_497 : SecantCutTree :=
  (.split 45 484887929
    (tree_495)
    (tree_496))
private def tree_498 : SecantCutTree :=
  (.split 34 497267107
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_500)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_501))
private def tree_499 : SecantCutTree :=
  (.split 34 497267107
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_502)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_503))
private def tree_500 : SecantCutTree :=
  (.split 26 501777293
    (tree_498)
    (tree_499))
private def tree_501 : SecantCutTree :=
  (.split 43 486646782
    (tree_497)
    (tree_500))
private def tree_502 : SecantCutTree :=
  (.split 45 484887929
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_504)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_505))
private def tree_503 : SecantCutTree :=
  (.split 43 486646782
    (tree_502)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_506))
private def tree_504 : SecantCutTree :=
  (.split 103 436195976
    (tree_501)
    (tree_503))
private def tree_505 : SecantCutTree :=
  (.split 33 489916465
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_508)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_509))
private def tree_506 : SecantCutTree :=
  (.split 26 501777293
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_507)
    (tree_505))
private def tree_507 : SecantCutTree :=
  (.split 26 501777293
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_510)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_511))
private def tree_508 : SecantCutTree :=
  (.split 45 484887929
    (tree_506)
    (tree_507))
private def tree_509 : SecantCutTree :=
  (.split 34 497267107
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_513)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_514))
private def tree_510 : SecantCutTree :=
  (.split 26 501777293
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_512)
    (tree_509))
private def tree_511 : SecantCutTree :=
  (.split 43 486646782
    (tree_508)
    (tree_510))
private def tree_512 : SecantCutTree :=
  (.split 84 450436764
    (tree_511)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_515))
private def tree_513 : SecantCutTree :=
  (.split 94 438937876
    (tree_504)
    (tree_512))
private def tree_514 : SecantCutTree :=
  (.split 27 499794710
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_516)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_517))
private def tree_515 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_518)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_519))
private def tree_516 : SecantCutTree :=
  (.split 26 501777293
    (tree_514)
    (tree_515))
private def tree_517 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_521)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_522))
private def tree_518 : SecantCutTree :=
  (.split 26 501777293
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_520)
    (tree_517))
private def tree_519 : SecantCutTree :=
  (.split 45 484887929
    (tree_516)
    (tree_518))
private def tree_520 : SecantCutTree :=
  (.split 26 501777293
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_523)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_524))
private def tree_521 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_525)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_526))
private def tree_522 : SecantCutTree :=
  (.split 45 484887929
    (tree_520)
    (tree_521))
private def tree_523 : SecantCutTree :=
  (.split 26 501767992
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_527)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_528))
private def tree_524 : SecantCutTree :=
  (.split 103 436195976
    (tree_523)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_529))
private def tree_525 : SecantCutTree :=
  (.split 63 465532776
    (tree_524)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_530))
private def tree_526 : SecantCutTree :=
  (.split 34 494484290
    (tree_522)
    (tree_525))
private def tree_527 : SecantCutTree :=
  (.split 40 491063149
    (tree_519)
    (tree_526))
private def tree_528 : SecantCutTree :=
  (.split 26 501777293
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_531)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_532))
private def tree_529 : SecantCutTree :=
  (.split 26 501777293
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_533)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_534))
private def tree_530 : SecantCutTree :=
  (.split 45 484887929
    (tree_528)
    (tree_529))
private def tree_531 : SecantCutTree :=
  (.split 26 501767992
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_535)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_536))
private def tree_532 : SecantCutTree :=
  (.split 34 494484290
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_537)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_538))
private def tree_533 : SecantCutTree :=
  (.split 45 484887929
    (tree_531)
    (tree_532))
private def tree_534 : SecantCutTree :=
  (.split 39 493888047
    (tree_530)
    (tree_533))
private def tree_535 : SecantCutTree :=
  (.split 84 450436764
    (tree_534)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_539))
private def tree_536 : SecantCutTree :=
  (.split 94 438937876
    (tree_527)
    (tree_535))
private def tree_537 : SecantCutTree :=
  (.split 41 488398919
    (tree_513)
    (tree_536))
private def tree_538 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_540)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_541))
private def tree_539 : SecantCutTree :=
  (.split 46 484023097
    (tree_538)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_542))
private def tree_540 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_543)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_544))
private def tree_541 : SecantCutTree :=
  (.split 103 436195976
    (tree_540)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_545))
private def tree_542 : SecantCutTree :=
  (.split 29 497770957
    (tree_539)
    (tree_541))
private def tree_543 : SecantCutTree :=
  (.split 29 497770957
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_546)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_547))
private def tree_544 : SecantCutTree :=
  (.split 103 436195976
    (tree_543)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_548))
private def tree_545 : SecantCutTree :=
  (.split 44 485776119
    (tree_542)
    (tree_544))
private def tree_546 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_549)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_550))
private def tree_547 : SecantCutTree :=
  (.split 103 436195976
    (tree_546)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_551))
private def tree_548 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_552)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_553))
private def tree_549 : SecantCutTree :=
  (.split 103 436195976
    (tree_548)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_554))
private def tree_550 : SecantCutTree :=
  (.split 25 506406303
    (tree_547)
    (tree_549))
private def tree_551 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_555)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_556))
private def tree_552 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_557)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_558))
private def tree_553 : SecantCutTree :=
  (.split 25 506406303
    (tree_551)
    (tree_552))
private def tree_554 : SecantCutTree :=
  (.split 44 485776119
    (tree_550)
    (tree_553))
private def tree_555 : SecantCutTree :=
  (.split 27 502332846
    (tree_545)
    (tree_554))
private def tree_556 : SecantCutTree :=
  (.split 29 497770957
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_559)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_560))
private def tree_557 : SecantCutTree :=
  (.split 44 485776119
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_561)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_562))
private def tree_558 : SecantCutTree :=
  (.split 45 484887929
    (tree_556)
    (tree_557))
private def tree_559 : SecantCutTree :=
  (.split 24 505070254
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_563)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_564))
private def tree_560 : SecantCutTree :=
  (.split 24 504924618
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_565)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_566))
private def tree_561 : SecantCutTree :=
  (.split 44 485776119
    (tree_559)
    (tree_560))
private def tree_562 : SecantCutTree :=
  (.split 27 502332846
    (tree_558)
    (tree_561))
private def tree_563 : SecantCutTree :=
  (.split 84 450436764
    (tree_562)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_567))
private def tree_564 : SecantCutTree :=
  (.split 94 438937876
    (tree_555)
    (tree_563))
private def tree_565 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_568)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_569))
private def tree_566 : SecantCutTree :=
  (.split 46 484023097
    (tree_565)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_570))
private def tree_567 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_572)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_573))
private def tree_568 : SecantCutTree :=
  (.split 24 504935284
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_571)
    (tree_567))
private def tree_569 : SecantCutTree :=
  (.split 27 502332846
    (tree_566)
    (tree_568))
private def tree_570 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_574)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_575))
private def tree_571 : SecantCutTree :=
  (.split 46 484023097
    (tree_570)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_576))
private def tree_572 : SecantCutTree :=
  (.split 29 496008551
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_577)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_578))
private def tree_573 : SecantCutTree :=
  (.split 103 436195976
    (tree_572)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_579))
private def tree_574 : SecantCutTree :=
  (.split 40 491063149
    (tree_571)
    (tree_573))
private def tree_575 : SecantCutTree :=
  (.split 24 504812957
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_580)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_581))
private def tree_576 : SecantCutTree :=
  (.split 25 506406303
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_582)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_583))
private def tree_577 : SecantCutTree :=
  (.split 40 491063149
    (tree_575)
    (tree_576))
private def tree_578 : SecantCutTree :=
  (.split 27 502332846
    (tree_574)
    (tree_577))
private def tree_579 : SecantCutTree :=
  (.split 41 488398919
    (tree_569)
    (tree_578))
private def tree_580 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_584)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_585))
private def tree_581 : SecantCutTree :=
  (.split 29 496131011
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_586)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_587))
private def tree_582 : SecantCutTree :=
  (.split 40 491063149
    (tree_580)
    (tree_581))
private def tree_583 : SecantCutTree :=
  (.split 24 504935284
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_588)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_589))
private def tree_584 : SecantCutTree :=
  (.split 40 491063149
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_590)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_591))
private def tree_585 : SecantCutTree :=
  (.split 41 488398919
    (tree_583)
    (tree_584))
private def tree_586 : SecantCutTree :=
  (.split 27 502332846
    (tree_582)
    (tree_585))
private def tree_587 : SecantCutTree :=
  (.split 84 450436764
    (tree_586)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_592))
private def tree_588 : SecantCutTree :=
  (.split 94 438937876
    (tree_579)
    (tree_587))
private def tree_589 : SecantCutTree :=
  (.split 42 487516297
    (tree_564)
    (tree_588))
private def tree_590 : SecantCutTree :=
  (.split 32 493707912
    (tree_537)
    (tree_589))
private def tree_591 : SecantCutTree :=
  (.split 63 471364172
    (tree_590)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_593))
private def tree_592 : SecantCutTree :=
  (.split 41 488398919
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_594)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_595))
private def tree_593 : SecantCutTree :=
  (.split 63 471364172
    (tree_592)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_596))
private def tree_594 : SecantCutTree :=
  (.split 70 473914083
    (tree_591)
    (tree_593))
private def tree_595 : SecantCutTree :=
  (.split 45 484887929
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_597)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_598))
private def tree_596 : SecantCutTree :=
  (.split 43 486646782
    (tree_595)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_599))
private def tree_597 : SecantCutTree :=
  (.split 45 484887929
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_600)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_601))
private def tree_598 : SecantCutTree :=
  (.split 43 486646782
    (tree_597)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_602))
private def tree_599 : SecantCutTree :=
  (.split 29 497498007
    (tree_596)
    (tree_598))
private def tree_600 : SecantCutTree :=
  (.split 63 465532776
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_604)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_605))
private def tree_601 : SecantCutTree :=
  (.split 39 490322378
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_603)
    (tree_600))
private def tree_602 : SecantCutTree :=
  (.split 46 484023097
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_606)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_607))
private def tree_603 : SecantCutTree :=
  (.split 45 484887929
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_608)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_609))
private def tree_604 : SecantCutTree :=
  (.split 40 491063149
    (tree_602)
    (tree_603))
private def tree_605 : SecantCutTree :=
  (.split 29 495883201
    (tree_601)
    (tree_604))
private def tree_606 : SecantCutTree :=
  (.split 41 488398919
    (tree_599)
    (tree_605))
private def tree_607 : SecantCutTree :=
  (.split 44 485776119
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_610)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_611))
private def tree_608 : SecantCutTree :=
  (.split 44 485776119
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_612)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_613))
private def tree_609 : SecantCutTree :=
  (.split 29 497498007
    (tree_607)
    (tree_608))
private def tree_610 : SecantCutTree :=
  (.split 39 490322378
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_614)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_615))
private def tree_611 : SecantCutTree :=
  (.split 45 484887929
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_616)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_617))
private def tree_612 : SecantCutTree :=
  (.split 29 495883201
    (tree_610)
    (tree_611))
private def tree_613 : SecantCutTree :=
  (.split 41 488398919
    (tree_609)
    (tree_612))
private def tree_614 : SecantCutTree :=
  (.split 84 450436764
    (tree_613)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_618))
private def tree_615 : SecantCutTree :=
  (.split 94 438937876
    (tree_606)
    (tree_614))
private def tree_616 : SecantCutTree :=
  (.split 45 484887929
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_619)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_620))
private def tree_617 : SecantCutTree :=
  (.split 23 505721829
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_621)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_622))
private def tree_618 : SecantCutTree :=
  (.split 45 484887929
    (tree_617)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_623))
private def tree_619 : SecantCutTree :=
  (.split 25 503239522
    (tree_616)
    (tree_618))
private def tree_620 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_625)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_626))
private def tree_621 : SecantCutTree :=
  (.split 25 503098616
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_624)
    (tree_620))
private def tree_622 : SecantCutTree :=
  (.split 43 486646782
    (tree_619)
    (tree_621))
private def tree_623 : SecantCutTree :=
  (.split 24 504734739
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_627)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_628))
private def tree_624 : SecantCutTree :=
  (.split 24 504593833
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_629)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_630))
private def tree_625 : SecantCutTree :=
  (.split 43 486646782
    (tree_623)
    (tree_624))
private def tree_626 : SecantCutTree :=
  (.split 84 450436764
    (tree_625)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_631))
private def tree_627 : SecantCutTree :=
  (.split 94 438937876
    (tree_622)
    (tree_626))
private def tree_628 : SecantCutTree :=
  (.split 103 436195976
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_632)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_633))
private def tree_629 : SecantCutTree :=
  (.split 63 465532776
    (tree_628)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_634))
private def tree_630 : SecantCutTree :=
  (.split 45 484887929
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_635)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_636))
private def tree_631 : SecantCutTree :=
  (.split 45 484887929
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_637)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_638))
private def tree_632 : SecantCutTree :=
  (.split 40 491063149
    (tree_630)
    (tree_631))
private def tree_633 : SecantCutTree :=
  (.split 24 504370571
    (tree_629)
    (tree_632))
private def tree_634 : SecantCutTree :=
  (.split 40 491063149
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_639)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_640))
private def tree_635 : SecantCutTree :=
  (.split 45 484887929
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_641)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_642))
private def tree_636 : SecantCutTree :=
  (.split 24 504370571
    (tree_634)
    (tree_635))
private def tree_637 : SecantCutTree :=
  (.split 84 450436764
    (tree_636)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_643))
private def tree_638 : SecantCutTree :=
  (.split 94 438937876
    (tree_633)
    (tree_637))
private def tree_639 : SecantCutTree :=
  (.split 41 488398919
    (tree_627)
    (tree_638))
private def tree_640 : SecantCutTree :=
  (.split 27 500864713
    (tree_615)
    (tree_639))
private def tree_641 : SecantCutTree :=
  (.split 27 500864713
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_644)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_645))
private def tree_642 : SecantCutTree :=
  (.split 70 473914083
    (tree_640)
    (tree_641))
private def tree_643 : SecantCutTree :=
  (.split 63 471364172
    (tree_642)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_646))
private def tree_644 : SecantCutTree :=
  (.split 31 502052309
    (tree_594)
    (tree_643))
private def tree_645 : SecantCutTree :=
  (.split 35 498499459
    (tree_493)
    (tree_644))
private def tree_646 : SecantCutTree :=
  (.split 38 490984233
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_647)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_648))
private def tree_647 : SecantCutTree :=
  (.split 63 471364172
    (tree_646)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_649))
private def tree_648 : SecantCutTree :=
  (.split 63 471364172
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_650)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_651))
private def tree_649 : SecantCutTree :=
  (.split 84 450436764
    (tree_648)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_652))
private def tree_650 : SecantCutTree :=
  (.split 94 438937876
    (tree_647)
    (tree_649))
private def tree_651 : SecantCutTree :=
  (.split 100 468337979
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_653)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_654))
private def tree_652 : SecantCutTree :=
  (.split 84 450436764
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_655)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_656))
private def tree_653 : SecantCutTree :=
  (.split 95 431534329
    (tree_651)
    (tree_652))
private def tree_654 : SecantCutTree :=
  (.split 100 441047022
    (tree_650)
    (tree_653))
private def tree_655 : SecantCutTree :=
  (.split 30 498088259
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_657)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_658))
private def tree_656 : SecantCutTree :=
  (.split 94 438937876
    (tree_655)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_659))
private def tree_657 : SecantCutTree :=
  (.split 63 471364172
    (tree_656)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_660))
private def tree_658 : SecantCutTree :=
  (.split 63 471364172
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_661)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_662))
private def tree_659 : SecantCutTree :=
  (.split 84 450436764
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_663)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_664))
private def tree_660 : SecantCutTree :=
  (.split 95 431534329
    (tree_658)
    (tree_659))
private def tree_661 : SecantCutTree :=
  (.split 100 441047022
    (tree_657)
    (tree_660))
private def tree_662 : SecantCutTree :=
  (.split 34 499377957
    (tree_654)
    (tree_661))
private def tree_663 : SecantCutTree :=
  (.split 102 472618037
    (tree_645)
    (tree_662))
private def tree_664 : SecantCutTree :=
  (.split 64 489637550
    (tree_663)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_665))
private def tree_665 : SecantCutTree :=
  (.split 70 471289429
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_666)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_667))
private def tree_666 : SecantCutTree :=
  (.split 38 492556285
    (tree_665)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_668))
private def tree_667 : SecantCutTree :=
  (.split 39 491704988
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_669)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_670))
private def tree_668 : SecantCutTree :=
  (.split 39 491704988
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_671)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_672))
private def tree_669 : SecantCutTree :=
  (.split 30 499606438
    (tree_667)
    (tree_668))
private def tree_670 : SecantCutTree :=
  (.split 34 496025291
    (tree_666)
    (tree_669))
private def tree_671 : SecantCutTree :=
  (.split 84 460652051
    (tree_670)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_673))
private def tree_672 : SecantCutTree :=
  (.split 63 471480283
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_674)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_675))
private def tree_673 : SecantCutTree :=
  (.split 31 502168419
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_676)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_677))
private def tree_674 : SecantCutTree :=
  (.split 35 498615570
    (tree_672)
    (tree_673))
private def tree_675 : SecantCutTree :=
  (.split 64 490101992
    (tree_674)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_678))
private def tree_676 : SecantCutTree :=
  (.split 64 476226888
    (tree_671)
    (tree_675))
private def tree_677 : SecantCutTree :=
  (.split 64 475587013
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_679)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_680))
private def tree_678 : SecantCutTree :=
  (.split 84 460824228
    (tree_677)
    (HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_681))
private def tree_679 : SecantCutTree :=
  (.split 100 456813279
    (tree_676)
    (tree_678))
private def tree_680 : SecantCutTree :=
  (.split 94 448876467
    (tree_664)
    (tree_679))
private theorem tree_ok_0 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 493286736), (26, true, 502608899), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_0 = true := by
  unfold tree_0
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_0_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_1_ok
private theorem tree_ok_1 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 493286736), (26, true, 502608899), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_1 = true := by
  unfold tree_1
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_2_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_3_ok
private theorem tree_ok_2 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502608899), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_2 = true := by
  unfold tree_2
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_0
  · exact tree_ok_1
private theorem tree_ok_3 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (33, true, 493286736), (26, false, 502608899), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_3 = true := by
  unfold tree_3
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_4_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_5_ok
private theorem tree_ok_4 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 493286736), (26, false, 502608899), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_4 = true := by
  unfold tree_4
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_3
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_6_ok
private theorem tree_ok_5 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (33, false, 493286736), (26, false, 502608899), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_5 = true := by
  unfold tree_5
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_7_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_8_ok
private theorem tree_ok_6 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 493286736), (26, false, 502608899), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_6 = true := by
  unfold tree_6
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_5
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_9_ok
private theorem tree_ok_7 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502608899), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_7 = true := by
  unfold tree_7
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_4
  · exact tree_ok_6
private theorem tree_ok_8 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_8 = true := by
  unfold tree_8
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_2
  · exact tree_ok_7
private theorem tree_ok_9 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502471978), (45, false, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_9 = true := by
  unfold tree_9
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_10_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_11_ok
private theorem tree_ok_10 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 493149815), (26, false, 502471978), (45, false, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_10 = true := by
  unfold tree_10
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_12_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_13_ok
private theorem tree_ok_11 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 493149815), (26, false, 502471978), (45, false, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_11 = true := by
  unfold tree_11
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_14_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_15_ok
private theorem tree_ok_12 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502471978), (45, false, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_12 = true := by
  unfold tree_12
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_10
  · exact tree_ok_11
private theorem tree_ok_13 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_13 = true := by
  unfold tree_13
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_9
  · exact tree_ok_12
private theorem tree_ok_14 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_14 = true := by
  unfold tree_14
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_8
  · exact tree_ok_13
private theorem tree_ok_15 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (103, false, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_15 = true := by
  unfold tree_15
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_16_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_17_ok
private theorem tree_ok_16 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (103, false, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_16 = true := by
  unfold tree_16
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_18_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_19_ok
private theorem tree_ok_17 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_17 = true := by
  unfold tree_17
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_15
  · exact tree_ok_16
private theorem tree_ok_18 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_18 = true := by
  unfold tree_18
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_14
  · exact tree_ok_17
private theorem tree_ok_19 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 493030809), (26, true, 502352972), (103, true, 436195976), (43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_19 = true := by
  unfold tree_19
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_20_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_21_ok
private theorem tree_ok_20 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 493030809), (26, true, 502352972), (103, true, 436195976), (43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_20 = true := by
  unfold tree_20
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_22_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_23_ok
private theorem tree_ok_21 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502352972), (103, true, 436195976), (43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_21 = true := by
  unfold tree_21
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_19
  · exact tree_ok_20
private theorem tree_ok_22 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 493157255), (26, false, 502352972), (103, true, 436195976), (43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_22 = true := by
  unfold tree_22
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_24_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_25_ok
private theorem tree_ok_23 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (33, false, 493157255), (26, false, 502352972), (103, true, 436195976), (43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_23 = true := by
  unfold tree_23
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_26_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_27_ok
private theorem tree_ok_24 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 493157255), (26, false, 502352972), (103, true, 436195976), (43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_24 = true := by
  unfold tree_24
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_23
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_28_ok
private theorem tree_ok_25 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502352972), (103, true, 436195976), (43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_25 = true := by
  unfold tree_25
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_22
  · exact tree_ok_24
private theorem tree_ok_26 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_26 = true := by
  unfold tree_26
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_21
  · exact tree_ok_25
private theorem tree_ok_27 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502352972), (103, false, 436195976), (43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_27 = true := by
  unfold tree_27
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_30_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_31_ok
private theorem tree_ok_28 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_28 = true := by
  unfold tree_28
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_29_ok
  · exact tree_ok_27
private theorem tree_ok_29 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_29 = true := by
  unfold tree_29
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_26
  · exact tree_ok_28
private theorem tree_ok_30 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_30 = true := by
  unfold tree_30
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_18
  · exact tree_ok_29
private theorem tree_ok_31 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 499022214), (103, true, 436195976), (26, true, 502608899), (45, true, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_31 = true := by
  unfold tree_31
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_33_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_34_ok
private theorem tree_ok_32 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, true, 502608899), (45, true, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_32 = true := by
  unfold tree_32
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_32_ok
  · exact tree_ok_31
private theorem tree_ok_33 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502608899), (45, true, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_33 = true := by
  unfold tree_33
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_32
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_35_ok
private theorem tree_ok_34 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 505773644), (36, true, 491052166), (103, true, 436195976), (26, false, 502608899), (45, true, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_34 = true := by
  unfold tree_34
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_37_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_38_ok
private theorem tree_ok_35 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 491052166), (103, true, 436195976), (26, false, 502608899), (45, true, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_35 = true := by
  unfold tree_35
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_36_ok
  · exact tree_ok_34
private theorem tree_ok_36 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 505773644), (36, false, 491052166), (103, true, 436195976), (26, false, 502608899), (45, true, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_36 = true := by
  unfold tree_36
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_40_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_41_ok
private theorem tree_ok_37 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 491052166), (103, true, 436195976), (26, false, 502608899), (45, true, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_37 = true := by
  unfold tree_37
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_39_ok
  · exact tree_ok_36
private theorem tree_ok_38 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, false, 502608899), (45, true, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_38 = true := by
  unfold tree_38
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_35
  · exact tree_ok_37
private theorem tree_ok_39 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502608899), (45, true, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_39 = true := by
  unfold tree_39
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_38
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_42_ok
private theorem tree_ok_40 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_40 = true := by
  unfold tree_40
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_33
  · exact tree_ok_39
private theorem tree_ok_41 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, true, 502467414), (45, false, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_41 = true := by
  unfold tree_41
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_43_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_44_ok
private theorem tree_ok_42 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502467414), (45, false, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_42 = true := by
  unfold tree_42
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_41
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_45_ok
private theorem tree_ok_43 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 505773644), (103, true, 436195976), (26, false, 502467414), (45, false, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_43 = true := by
  unfold tree_43
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_47_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_48_ok
private theorem tree_ok_44 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, false, 502467414), (45, false, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_44 = true := by
  unfold tree_44
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_46_ok
  · exact tree_ok_43
private theorem tree_ok_45 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502467414), (45, false, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_45 = true := by
  unfold tree_45
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_44
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf0.lf_49_ok
private theorem tree_ok_46 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_46 = true := by
  unfold tree_46
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_42
  · exact tree_ok_45
private theorem tree_ok_47 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_47 = true := by
  unfold tree_47
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_40
  · exact tree_ok_46
private theorem tree_ok_48 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 499022214), (103, true, 436195976), (26, true, 502475102), (43, false, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_48 = true := by
  unfold tree_48
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_50_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_51_ok
private theorem tree_ok_49 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 499022214), (103, true, 436195976), (26, true, 502475102), (43, false, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_49 = true := by
  unfold tree_49
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_52_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_53_ok
private theorem tree_ok_50 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, true, 502475102), (43, false, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_50 = true := by
  unfold tree_50
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_48
  · exact tree_ok_49
private theorem tree_ok_51 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502475102), (43, false, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_51 = true := by
  unfold tree_51
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_50
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_54_ok
private theorem tree_ok_52 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, true, 505773644), (103, true, 436195976), (26, false, 502475102), (43, false, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_52 = true := by
  unfold tree_52
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_55_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_56_ok
private theorem tree_ok_53 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 505773644), (103, true, 436195976), (26, false, 502475102), (43, false, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_53 = true := by
  unfold tree_53
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_57_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_58_ok
private theorem tree_ok_54 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, false, 502475102), (43, false, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_54 = true := by
  unfold tree_54
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_52
  · exact tree_ok_53
private theorem tree_ok_55 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502475102), (43, false, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_55 = true := by
  unfold tree_55
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_54
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_59_ok
private theorem tree_ok_56 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_56 = true := by
  unfold tree_56
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_51
  · exact tree_ok_55
private theorem tree_ok_57 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 495816937), (41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_57 = true := by
  unfold tree_57
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_47
  · exact tree_ok_56
private theorem tree_ok_58 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_58 = true := by
  unfold tree_58
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_30
  · exact tree_ok_57
private theorem tree_ok_59 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 503801777), (33, true, 494398086), (45, true, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_59 = true := by
  unfold tree_59
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_60_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_61_ok
private theorem tree_ok_60 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 503801777), (33, true, 494398086), (45, true, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_60 = true := by
  unfold tree_60
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_62_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_63_ok
private theorem tree_ok_61 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 494398086), (45, true, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_61 = true := by
  unfold tree_61
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_59
  · exact tree_ok_60
private theorem tree_ok_62 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 503801777), (33, false, 494398086), (45, true, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_62 = true := by
  unfold tree_62
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_64_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_65_ok
private theorem tree_ok_63 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 503801777), (33, false, 494398086), (45, true, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_63 = true := by
  unfold tree_63
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_66_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_67_ok
private theorem tree_ok_64 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 494398086), (45, true, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_64 = true := by
  unfold tree_64
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_62
  · exact tree_ok_63
private theorem tree_ok_65 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_65 = true := by
  unfold tree_65
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_61
  · exact tree_ok_64
private theorem tree_ok_66 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 503801777), (44, true, 486986791), (45, false, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_66 = true := by
  unfold tree_66
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_68_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_69_ok
private theorem tree_ok_67 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 503801777), (44, true, 486986791), (45, false, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_67 = true := by
  unfold tree_67
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_70_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_71_ok
private theorem tree_ok_68 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 486986791), (45, false, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_68 = true := by
  unfold tree_68
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_66
  · exact tree_ok_67
private theorem tree_ok_69 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502022453), (44, false, 486986791), (45, false, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_69 = true := by
  unfold tree_69
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_72_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_73_ok
private theorem tree_ok_70 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502022453), (44, false, 486986791), (45, false, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_70 = true := by
  unfold tree_70
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_74_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_75_ok
private theorem tree_ok_71 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 486986791), (45, false, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_71 = true := by
  unfold tree_71
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_69
  · exact tree_ok_70
private theorem tree_ok_72 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_72 = true := by
  unfold tree_72
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_68
  · exact tree_ok_71
private theorem tree_ok_73 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_73 = true := by
  unfold tree_73
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_65
  · exact tree_ok_72
private theorem tree_ok_74 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (103, false, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_74 = true := by
  unfold tree_74
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_76_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_77_ok
private theorem tree_ok_75 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (103, false, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_75 = true := by
  unfold tree_75
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_78_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_79_ok
private theorem tree_ok_76 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_76 = true := by
  unfold tree_76
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_74
  · exact tree_ok_75
private theorem tree_ok_77 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_77 = true := by
  unfold tree_77
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_73
  · exact tree_ok_76
private theorem tree_ok_78 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 499022214), (103, true, 436195976), (26, true, 502491562), (45, true, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_78 = true := by
  unfold tree_78
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_81_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_82_ok
private theorem tree_ok_79 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, true, 502491562), (45, true, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_79 = true := by
  unfold tree_79
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_80_ok
  · exact tree_ok_78
private theorem tree_ok_80 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502491562), (45, true, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_80 = true := by
  unfold tree_80
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_79
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_83_ok
private theorem tree_ok_81 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, true, 505773644), (103, true, 436195976), (26, false, 502491562), (45, true, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_81 = true := by
  unfold tree_81
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_84_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_85_ok
private theorem tree_ok_82 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 491052166), (24, false, 505773644), (103, true, 436195976), (26, false, 502491562), (45, true, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_82 = true := by
  unfold tree_82
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_86_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_87_ok
private theorem tree_ok_83 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 491052166), (24, false, 505773644), (103, true, 436195976), (26, false, 502491562), (45, true, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_83 = true := by
  unfold tree_83
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_88_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_89_ok
private theorem tree_ok_84 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 505773644), (103, true, 436195976), (26, false, 502491562), (45, true, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_84 = true := by
  unfold tree_84
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_82
  · exact tree_ok_83
private theorem tree_ok_85 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, false, 502491562), (45, true, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_85 = true := by
  unfold tree_85
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_81
  · exact tree_ok_84
private theorem tree_ok_86 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502491562), (45, true, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_86 = true := by
  unfold tree_86
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_85
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_90_ok
private theorem tree_ok_87 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_87 = true := by
  unfold tree_87
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_80
  · exact tree_ok_86
private theorem tree_ok_88 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 503807052), (44, true, 486986791), (45, false, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_88 = true := by
  unfold tree_88
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_91_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_92_ok
private theorem tree_ok_89 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (25, false, 503807052), (44, true, 486986791), (45, false, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_89 = true := by
  unfold tree_89
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_93_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_94_ok
private theorem tree_ok_90 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 503807052), (44, true, 486986791), (45, false, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_90 = true := by
  unfold tree_90
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_89
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_95_ok
private theorem tree_ok_91 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 486986791), (45, false, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_91 = true := by
  unfold tree_91
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_88
  · exact tree_ok_90
private theorem tree_ok_92 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502190769), (44, false, 486986791), (45, false, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_92 = true := by
  unfold tree_92
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_96_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_97_ok
private theorem tree_ok_93 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, false, 502190769), (44, false, 486986791), (45, false, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_93 = true := by
  unfold tree_93
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_98_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf1.lf_99_ok
private theorem tree_ok_94 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502190769), (44, false, 486986791), (45, false, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_94 = true := by
  unfold tree_94
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_93
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_100_ok
private theorem tree_ok_95 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 486986791), (45, false, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_95 = true := by
  unfold tree_95
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_92
  · exact tree_ok_94
private theorem tree_ok_96 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_96 = true := by
  unfold tree_96
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_91
  · exact tree_ok_95
private theorem tree_ok_97 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 495550558), (41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_97 = true := by
  unfold tree_97
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_87
  · exact tree_ok_96
private theorem tree_ok_98 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488379036), (94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_98 = true := by
  unfold tree_98
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_77
  · exact tree_ok_97
private theorem tree_ok_99 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_99 = true := by
  unfold tree_99
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_58
  · exact tree_ok_98
private theorem tree_ok_100 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 504068156), (46, true, 484023097), (44, true, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_100 = true := by
  unfold tree_100
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_101_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_102_ok
private theorem tree_ok_101 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 493286736), (25, false, 504068156), (46, true, 484023097), (44, true, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_101 = true := by
  unfold tree_101
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_103_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_104_ok
private theorem tree_ok_102 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 493286736), (25, false, 504068156), (46, true, 484023097), (44, true, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_102 = true := by
  unfold tree_102
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_105_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_106_ok
private theorem tree_ok_103 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 504068156), (46, true, 484023097), (44, true, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_103 = true := by
  unfold tree_103
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_101
  · exact tree_ok_102
private theorem tree_ok_104 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (44, true, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_104 = true := by
  unfold tree_104
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_100
  · exact tree_ok_103
private theorem tree_ok_105 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502469400), (46, false, 484023097), (44, true, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_105 = true := by
  unfold tree_105
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_107_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_108_ok
private theorem tree_ok_106 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502469400), (46, false, 484023097), (44, true, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_106 = true := by
  unfold tree_106
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_109_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_110_ok
private theorem tree_ok_107 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, false, 484023097), (44, true, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_107 = true := by
  unfold tree_107
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_105
  · exact tree_ok_106
private theorem tree_ok_108 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_108 = true := by
  unfold tree_108
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_104
  · exact tree_ok_107
private theorem tree_ok_109 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 493035631), (26, true, 502357794), (44, false, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_109 = true := by
  unfold tree_109
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_112_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_113_ok
private theorem tree_ok_110 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502357794), (44, false, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_110 = true := by
  unfold tree_110
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_111_ok
  · exact tree_ok_109
private theorem tree_ok_111 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 493152909), (26, false, 502357794), (44, false, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_111 = true := by
  unfold tree_111
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_114_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_115_ok
private theorem tree_ok_112 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 493152909), (26, false, 502357794), (44, false, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_112 = true := by
  unfold tree_112
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_116_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_117_ok
private theorem tree_ok_113 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502357794), (44, false, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_113 = true := by
  unfold tree_113
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_111
  · exact tree_ok_112
private theorem tree_ok_114 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 485776119), (31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_114 = true := by
  unfold tree_114
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_110
  · exact tree_ok_113
private theorem tree_ok_115 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_115 = true := by
  unfold tree_115
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_108
  · exact tree_ok_114
private theorem tree_ok_116 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 501419766), (25, true, 504068156), (45, true, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_116 = true := by
  unfold tree_116
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_118_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_119_ok
private theorem tree_ok_117 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501419766), (25, true, 504068156), (45, true, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_117 = true := by
  unfold tree_117
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_120_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_121_ok
private theorem tree_ok_118 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 504068156), (45, true, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_118 = true := by
  unfold tree_118
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_116
  · exact tree_ok_117
private theorem tree_ok_119 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (36, true, 491052166), (25, false, 504068156), (45, true, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_119 = true := by
  unfold tree_119
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_122_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_123_ok
private theorem tree_ok_120 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 491052166), (25, false, 504068156), (45, true, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_120 = true := by
  unfold tree_120
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_119
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_124_ok
private theorem tree_ok_121 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (36, false, 491052166), (25, false, 504068156), (45, true, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_121 = true := by
  unfold tree_121
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_125_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_126_ok
private theorem tree_ok_122 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 491052166), (25, false, 504068156), (45, true, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_122 = true := by
  unfold tree_122
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_121
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_127_ok
private theorem tree_ok_123 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 504068156), (45, true, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_123 = true := by
  unfold tree_123
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_120
  · exact tree_ok_122
private theorem tree_ok_124 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_124 = true := by
  unfold tree_124
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_118
  · exact tree_ok_123
private theorem tree_ok_125 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 485776119), (26, true, 502467414), (45, false, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_125 = true := by
  unfold tree_125
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_129_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_130_ok
private theorem tree_ok_126 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502467414), (45, false, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_126 = true := by
  unfold tree_126
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_128_ok
  · exact tree_ok_125
private theorem tree_ok_127 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 485776119), (26, false, 502467414), (45, false, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_127 = true := by
  unfold tree_127
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_131_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_132_ok
private theorem tree_ok_128 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 485776119), (26, false, 502467414), (45, false, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_128 = true := by
  unfold tree_128
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_133_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_134_ok
private theorem tree_ok_129 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502467414), (45, false, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_129 = true := by
  unfold tree_129
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_127
  · exact tree_ok_128
private theorem tree_ok_130 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_130 = true := by
  unfold tree_130
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_126
  · exact tree_ok_129
private theorem tree_ok_131 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 495816937), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_131 = true := by
  unfold tree_131
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_124
  · exact tree_ok_130
private theorem tree_ok_132 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_132 = true := by
  unfold tree_132
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_115
  · exact tree_ok_131
private theorem tree_ok_133 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (26, true, 502346941), (41, true, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_133 = true := by
  unfold tree_133
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_135_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_136_ok
private theorem tree_ok_134 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502346941), (41, true, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_134 = true := by
  unfold tree_134
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_133
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_137_ok
private theorem tree_ok_135 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (26, false, 502346941), (41, true, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_135 = true := by
  unfold tree_135
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_138_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_139_ok
private theorem tree_ok_136 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, false, 484023097), (26, false, 502346941), (41, true, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_136 = true := by
  unfold tree_136
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_140_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_141_ok
private theorem tree_ok_137 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502346941), (41, true, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_137 = true := by
  unfold tree_137
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_135
  · exact tree_ok_136
private theorem tree_ok_138 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_138 = true := by
  unfold tree_138
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_134
  · exact tree_ok_137
private theorem tree_ok_139 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502372962), (46, true, 484023097), (41, false, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_139 = true := by
  unfold tree_139
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_142_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_143_ok
private theorem tree_ok_140 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502372962), (46, true, 484023097), (41, false, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_140 = true := by
  unfold tree_140
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_144_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_145_ok
private theorem tree_ok_141 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (41, false, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_141 = true := by
  unfold tree_141
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_139
  · exact tree_ok_140
private theorem tree_ok_142 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501987496), (46, false, 484023097), (41, false, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_142 = true := by
  unfold tree_142
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_147_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_148_ok
private theorem tree_ok_143 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, false, 484023097), (41, false, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_143 = true := by
  unfold tree_143
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_146_ok
  · exact tree_ok_142
private theorem tree_ok_144 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488379036), (31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_144 = true := by
  unfold tree_144
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_141
  · exact tree_ok_143
private theorem tree_ok_145 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_145 = true := by
  unfold tree_145
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_138
  · exact tree_ok_144
private theorem tree_ok_146 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 503944130), (46, true, 484023097), (31, false, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_146 = true := by
  unfold tree_146
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf2.lf_149_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_150_ok
private theorem tree_ok_147 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 491052166), (25, false, 503944130), (46, true, 484023097), (31, false, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_147 = true := by
  unfold tree_147
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_151_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_152_ok
private theorem tree_ok_148 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 491052166), (25, false, 503944130), (46, true, 484023097), (31, false, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_148 = true := by
  unfold tree_148
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_153_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_154_ok
private theorem tree_ok_149 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 503944130), (46, true, 484023097), (31, false, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_149 = true := by
  unfold tree_149
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_147
  · exact tree_ok_148
private theorem tree_ok_150 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (31, false, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_150 = true := by
  unfold tree_150
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_146
  · exact tree_ok_149
private theorem tree_ok_151 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502333693), (46, false, 484023097), (31, false, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_151 = true := by
  unfold tree_151
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_155_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_156_ok
private theorem tree_ok_152 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488379036), (26, false, 502333693), (46, false, 484023097), (31, false, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_152 = true := by
  unfold tree_152
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_158_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_159_ok
private theorem tree_ok_153 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502333693), (46, false, 484023097), (31, false, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_153 = true := by
  unfold tree_153
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_157_ok
  · exact tree_ok_152
private theorem tree_ok_154 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, false, 484023097), (31, false, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_154 = true := by
  unfold tree_154
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_151
  · exact tree_ok_153
private theorem tree_ok_155 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 495692911), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_155 = true := by
  unfold tree_155
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_150
  · exact tree_ok_154
private theorem tree_ok_156 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_156 = true := by
  unfold tree_156
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_145
  · exact tree_ok_155
private theorem tree_ok_157 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_157 = true := by
  unfold tree_157
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_132
  · exact tree_ok_156
private theorem tree_ok_158 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, false, 450436764), (94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_158 = true := by
  unfold tree_158
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_160_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_161_ok
private theorem tree_ok_159 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_159 = true := by
  unfold tree_159
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_157
  · exact tree_ok_158
private theorem tree_ok_160 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, true, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_160 = true := by
  unfold tree_160
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_99
  · exact tree_ok_159
private theorem tree_ok_161 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 504929491), (47, true, 483115799), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_161 = true := by
  unfold tree_161
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_163_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_164_ok
private theorem tree_ok_162 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_162 = true := by
  unfold tree_162
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_162_ok
  · exact tree_ok_161
private theorem tree_ok_163 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, false, 483115799), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_163 = true := by
  unfold tree_163
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_165_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_166_ok
private theorem tree_ok_164 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_164 = true := by
  unfold tree_164
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_162
  · exact tree_ok_163
private theorem tree_ok_165 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (45, true, 484887929), (43, true, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_165 = true := by
  unfold tree_165
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_167_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_168_ok
private theorem tree_ok_166 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (43, true, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_166 = true := by
  unfold tree_166
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_164
  · exact tree_ok_165
private theorem tree_ok_167 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 503297353), (103, true, 436195976), (45, false, 484887929), (43, true, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_167 = true := by
  unfold tree_167
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_170_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_171_ok
private theorem tree_ok_168 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (45, false, 484887929), (43, true, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_168 = true := by
  unfold tree_168
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_169_ok
  · exact tree_ok_167
private theorem tree_ok_169 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (43, true, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_169 = true := by
  unfold tree_169
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_168
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_172_ok
private theorem tree_ok_170 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_170 = true := by
  unfold tree_170
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_166
  · exact tree_ok_169
private theorem tree_ok_171 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (103, true, 436195976), (43, false, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_171 = true := by
  unfold tree_171
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_173_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_174_ok
private theorem tree_ok_172 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, false, 483115799), (103, true, 436195976), (43, false, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_172 = true := by
  unfold tree_172
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_175_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_176_ok
private theorem tree_ok_173 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (43, false, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_173 = true := by
  unfold tree_173
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_171
  · exact tree_ok_172
private theorem tree_ok_174 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (43, false, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_174 = true := by
  unfold tree_174
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_177_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_178_ok
private theorem tree_ok_175 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_175 = true := by
  unfold tree_175
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_173
  · exact tree_ok_174
private theorem tree_ok_176 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_176 = true := by
  unfold tree_176
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_170
  · exact tree_ok_175
private theorem tree_ok_177 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (25, true, 503051705), (43, true, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_177 = true := by
  unfold tree_177
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_179_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_180_ok
private theorem tree_ok_178 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 503051705), (43, true, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_178 = true := by
  unfold tree_178
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_177
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_181_ok
private theorem tree_ok_179 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(23, false, 505181543), (45, true, 484887929), (25, false, 503051705), (43, true, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_179 = true := by
  unfold tree_179
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_183_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_184_ok
private theorem tree_ok_180 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (25, false, 503051705), (43, true, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_180 = true := by
  unfold tree_180
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_182_ok
  · exact tree_ok_179
private theorem tree_ok_181 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (25, false, 503051705), (43, true, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_181 = true := by
  unfold tree_181
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_185_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_186_ok
private theorem tree_ok_182 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 503051705), (43, true, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_182 = true := by
  unfold tree_182
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_180
  · exact tree_ok_181
private theorem tree_ok_183 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_183 = true := by
  unfold tree_183
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_178
  · exact tree_ok_182
private theorem tree_ok_184 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 502922224), (43, false, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_184 = true := by
  unfold tree_184
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_187_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_188_ok
private theorem tree_ok_185 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(23, true, 505052062), (25, false, 502922224), (43, false, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_185 = true := by
  unfold tree_185
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_189_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_190_ok
private theorem tree_ok_186 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (23, false, 505052062), (25, false, 502922224), (43, false, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_186 = true := by
  unfold tree_186
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_191_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_192_ok
private theorem tree_ok_187 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(23, false, 505052062), (25, false, 502922224), (43, false, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_187 = true := by
  unfold tree_187
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_186
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_193_ok
private theorem tree_ok_188 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 502922224), (43, false, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_188 = true := by
  unfold tree_188
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_185
  · exact tree_ok_187
private theorem tree_ok_189 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_189 = true := by
  unfold tree_189
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_184
  · exact tree_ok_188
private theorem tree_ok_190 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 506477044), (41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_190 = true := by
  unfold tree_190
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_183
  · exact tree_ok_189
private theorem tree_ok_191 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_191 = true := by
  unfold tree_191
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_176
  · exact tree_ok_190
private theorem tree_ok_192 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (36, true, 491052166), (103, true, 436195976), (45, true, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_192 = true := by
  unfold tree_192
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_194_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_195_ok
private theorem tree_ok_193 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 491052166), (103, true, 436195976), (45, true, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_193 = true := by
  unfold tree_193
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_192
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_196_ok
private theorem tree_ok_194 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (36, false, 491052166), (103, true, 436195976), (45, true, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_194 = true := by
  unfold tree_194
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_197_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_198_ok
private theorem tree_ok_195 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 491052166), (103, true, 436195976), (45, true, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_195 = true := by
  unfold tree_195
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_194
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf3.lf_199_ok
private theorem tree_ok_196 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (45, true, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_196 = true := by
  unfold tree_196
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_193
  · exact tree_ok_195
private theorem tree_ok_197 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_197 = true := by
  unfold tree_197
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_196
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_200_ok
private theorem tree_ok_198 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 503173169), (44, true, 486986791), (45, false, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_198 = true := by
  unfold tree_198
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_202_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_203_ok
private theorem tree_ok_199 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 486986791), (45, false, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_199 = true := by
  unfold tree_199
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_201_ok
  · exact tree_ok_198
private theorem tree_ok_200 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (44, false, 486986791), (45, false, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_200 = true := by
  unfold tree_200
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_204_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_205_ok
private theorem tree_ok_201 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 486986791), (45, false, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_201 = true := by
  unfold tree_201
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_200
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_206_ok
private theorem tree_ok_202 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_202 = true := by
  unfold tree_202
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_199
  · exact tree_ok_201
private theorem tree_ok_203 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_203 = true := by
  unfold tree_203
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_197
  · exact tree_ok_202
private theorem tree_ok_204 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (25, true, 502934368), (27, false, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_204 = true := by
  unfold tree_204
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_207_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_208_ok
private theorem tree_ok_205 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (25, true, 502934368), (27, false, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_205 = true := by
  unfold tree_205
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_209_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_210_ok
private theorem tree_ok_206 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 502934368), (27, false, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_206 = true := by
  unfold tree_206
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_204
  · exact tree_ok_205
private theorem tree_ok_207 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(23, false, 505064206), (45, true, 484887929), (25, false, 502934368), (27, false, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_207 = true := by
  unfold tree_207
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_212_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_213_ok
private theorem tree_ok_208 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (25, false, 502934368), (27, false, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_208 = true := by
  unfold tree_208
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_211_ok
  · exact tree_ok_207
private theorem tree_ok_209 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(23, false, 504920439), (45, false, 484887929), (25, false, 502934368), (27, false, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_209 = true := by
  unfold tree_209
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_215_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_216_ok
private theorem tree_ok_210 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (25, false, 502934368), (27, false, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_210 = true := by
  unfold tree_210
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_214_ok
  · exact tree_ok_209
private theorem tree_ok_211 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 502934368), (27, false, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_211 = true := by
  unfold tree_211
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_208
  · exact tree_ok_210
private theorem tree_ok_212 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 506477044), (41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_212 = true := by
  unfold tree_212
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_206
  · exact tree_ok_211
private theorem tree_ok_213 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488379036), (94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_213 = true := by
  unfold tree_213
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_203
  · exact tree_ok_212
private theorem tree_ok_214 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_214 = true := by
  unfold tree_214
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_191
  · exact tree_ok_213
private theorem tree_ok_215 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (44, true, 485776119), (26, true, 502254896), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_215 = true := by
  unfold tree_215
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_217_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_218_ok
private theorem tree_ok_216 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 485776119), (26, true, 502254896), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_216 = true := by
  unfold tree_216
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_215
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_219_ok
private theorem tree_ok_217 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 485776119), (26, true, 502254896), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_217 = true := by
  unfold tree_217
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_220_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_221_ok
private theorem tree_ok_218 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502254896), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_218 = true := by
  unfold tree_218
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_216
  · exact tree_ok_217
private theorem tree_ok_219 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(23, true, 506529017), (44, true, 485776119), (26, false, 502254896), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_219 = true := by
  unfold tree_219
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_222_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_223_ok
private theorem tree_ok_220 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(23, false, 506529017), (44, true, 485776119), (26, false, 502254896), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_220 = true := by
  unfold tree_220
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_224_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_225_ok
private theorem tree_ok_221 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 485776119), (26, false, 502254896), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_221 = true := by
  unfold tree_221
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_219
  · exact tree_ok_220
private theorem tree_ok_222 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 485776119), (26, false, 502254896), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_222 = true := by
  unfold tree_222
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_226_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_227_ok
private theorem tree_ok_223 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502254896), (42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_223 = true := by
  unfold tree_223
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_221
  · exact tree_ok_222
private theorem tree_ok_224 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_224 = true := by
  unfold tree_224
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_218
  · exact tree_ok_223
private theorem tree_ok_225 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 491052166), (46, true, 484023097), (27, true, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_225 = true := by
  unfold tree_225
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_228_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_229_ok
private theorem tree_ok_226 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 491052166), (46, true, 484023097), (27, true, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_226 = true := by
  unfold tree_226
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_230_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_231_ok
private theorem tree_ok_227 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (27, true, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_227 = true := by
  unfold tree_227
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_225
  · exact tree_ok_226
private theorem tree_ok_228 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488379036), (46, false, 484023097), (27, true, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_228 = true := by
  unfold tree_228
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_232_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_233_ok
private theorem tree_ok_229 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488379036), (46, false, 484023097), (27, true, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_229 = true := by
  unfold tree_229
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_234_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_235_ok
private theorem tree_ok_230 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, false, 484023097), (27, true, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_230 = true := by
  unfold tree_230
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_228
  · exact tree_ok_229
private theorem tree_ok_231 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_231 = true := by
  unfold tree_231
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_227
  · exact tree_ok_230
private theorem tree_ok_232 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 504422896), (41, true, 488379036), (27, false, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_232 = true := by
  unfold tree_232
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_237_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_238_ok
private theorem tree_ok_233 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488379036), (27, false, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_233 = true := by
  unfold tree_233
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_236_ok
  · exact tree_ok_232
private theorem tree_ok_234 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 504310985), (41, false, 488379036), (27, false, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_234 = true := by
  unfold tree_234
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_240_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_241_ok
private theorem tree_ok_235 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488379036), (27, false, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_235 = true := by
  unfold tree_235
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_239_ok
  · exact tree_ok_234
private theorem tree_ok_236 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 506477044), (42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_236 = true := by
  unfold tree_236
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_233
  · exact tree_ok_235
private theorem tree_ok_237 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 487516297), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_237 = true := by
  unfold tree_237
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_231
  · exact tree_ok_236
private theorem tree_ok_238 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_238 = true := by
  unfold tree_238
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_224
  · exact tree_ok_237
private theorem tree_ok_239 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, false, 450436764), (94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_239 = true := by
  unfold tree_239
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_242_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_243_ok
private theorem tree_ok_240 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_240 = true := by
  unfold tree_240
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_238
  · exact tree_ok_239
private theorem tree_ok_241 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, false, 502867231), (39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_241 = true := by
  unfold tree_241
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_214
  · exact tree_ok_240
private theorem tree_ok_242 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(39, true, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_242 = true := by
  unfold tree_242
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_160
  · exact tree_ok_241
private theorem tree_ok_243 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502331964), (33, true, 494398086), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_243 = true := by
  unfold tree_243
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_245_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_246_ok
private theorem tree_ok_244 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 494398086), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_244 = true := by
  unfold tree_244
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_244_ok
  · exact tree_ok_243
private theorem tree_ok_245 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502331964), (33, false, 494398086), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_245 = true := by
  unfold tree_245
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_248_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_249_ok
private theorem tree_ok_246 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 494398086), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_246 = true := by
  unfold tree_246
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf4.lf_247_ok
  · exact tree_ok_245
private theorem tree_ok_247 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_247 = true := by
  unfold tree_247
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_244
  · exact tree_ok_246
private theorem tree_ok_248 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (45, true, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_248 = true := by
  unfold tree_248
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_250_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_251_ok
private theorem tree_ok_249 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_249 = true := by
  unfold tree_249
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_247
  · exact tree_ok_248
private theorem tree_ok_250 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 494398086), (103, true, 436195976), (45, false, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_250 = true := by
  unfold tree_250
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_252_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_253_ok
private theorem tree_ok_251 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 494398086), (103, true, 436195976), (45, false, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_251 = true := by
  unfold tree_251
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_254_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_255_ok
private theorem tree_ok_252 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (45, false, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_252 = true := by
  unfold tree_252
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_250
  · exact tree_ok_251
private theorem tree_ok_253 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_253 = true := by
  unfold tree_253
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_252
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_256_ok
private theorem tree_ok_254 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_254 = true := by
  unfold tree_254
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_249
  · exact tree_ok_253
private theorem tree_ok_255 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (33, true, 494398086), (103, true, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_255 = true := by
  unfold tree_255
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_257_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_258_ok
private theorem tree_ok_256 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501235001), (42, false, 489116099), (33, true, 494398086), (103, true, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_256 = true := by
  unfold tree_256
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_260_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_261_ok
private theorem tree_ok_257 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (33, true, 494398086), (103, true, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_257 = true := by
  unfold tree_257
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_259_ok
  · exact tree_ok_256
private theorem tree_ok_258 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 494398086), (103, true, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_258 = true := by
  unfold tree_258
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_255
  · exact tree_ok_257
private theorem tree_ok_259 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502155053), (33, false, 494398086), (103, true, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_259 = true := by
  unfold tree_259
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_262_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_263_ok
private theorem tree_ok_260 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502155053), (33, false, 494398086), (103, true, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_260 = true := by
  unfold tree_260
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_264_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_265_ok
private theorem tree_ok_261 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 494398086), (103, true, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_261 = true := by
  unfold tree_261
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_259
  · exact tree_ok_260
private theorem tree_ok_262 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_262 = true := by
  unfold tree_262
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_258
  · exact tree_ok_261
private theorem tree_ok_263 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 494398086), (103, false, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_263 = true := by
  unfold tree_263
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_266_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_267_ok
private theorem tree_ok_264 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 494398086), (103, false, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_264 = true := by
  unfold tree_264
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_268_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_269_ok
private theorem tree_ok_265 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_265 = true := by
  unfold tree_265
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_263
  · exact tree_ok_264
private theorem tree_ok_266 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_266 = true := by
  unfold tree_266
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_262
  · exact tree_ok_265
private theorem tree_ok_267 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_267 = true := by
  unfold tree_267
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_254
  · exact tree_ok_266
private theorem tree_ok_268 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (26, true, 502506575), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_268 = true := by
  unfold tree_268
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_270_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_271_ok
private theorem tree_ok_269 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502506575), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_269 = true := by
  unfold tree_269
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_268
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_272_ok
private theorem tree_ok_270 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 465532776), (26, false, 502506575), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_270 = true := by
  unfold tree_270
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_273_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_274_ok
private theorem tree_ok_271 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502506575), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_271 = true := by
  unfold tree_271
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_270
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_275_ok
private theorem tree_ok_272 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_272 = true := by
  unfold tree_272
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_269
  · exact tree_ok_271
private theorem tree_ok_273 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (45, true, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_273 = true := by
  unfold tree_273
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_276_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_277_ok
private theorem tree_ok_274 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_274 = true := by
  unfold tree_274
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_272
  · exact tree_ok_273
private theorem tree_ok_275 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502364280), (103, true, 436195976), (45, false, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_275 = true := by
  unfold tree_275
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_278_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_279_ok
private theorem tree_ok_276 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 465532776), (26, false, 502364280), (103, true, 436195976), (45, false, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_276 = true := by
  unfold tree_276
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_280_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_281_ok
private theorem tree_ok_277 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502364280), (103, true, 436195976), (45, false, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_277 = true := by
  unfold tree_277
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_276
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_282_ok
private theorem tree_ok_278 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (45, false, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_278 = true := by
  unfold tree_278
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_275
  · exact tree_ok_277
private theorem tree_ok_279 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_279 = true := by
  unfold tree_279
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_278
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_283_ok
private theorem tree_ok_280 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_280 = true := by
  unfold tree_280
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_274
  · exact tree_ok_279
private theorem tree_ok_281 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (26, true, 502372112), (42, true, 489116099), (43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_281 = true := by
  unfold tree_281
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_284_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_285_ok
private theorem tree_ok_282 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502372112), (42, true, 489116099), (43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_282 = true := by
  unfold tree_282
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_281
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_286_ok
private theorem tree_ok_283 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, false, 502372112), (42, true, 489116099), (43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_283 = true := by
  unfold tree_283
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_287_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_288_ok
private theorem tree_ok_284 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502372112), (42, true, 489116099), (43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_284 = true := by
  unfold tree_284
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_283
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_289_ok
private theorem tree_ok_285 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_285 = true := by
  unfold tree_285
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_282
  · exact tree_ok_284
private theorem tree_ok_286 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502008273), (42, false, 489116099), (43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_286 = true := by
  unfold tree_286
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_290_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_291_ok
private theorem tree_ok_287 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(38, false, 486929028), (103, true, 436195976), (26, false, 502008273), (42, false, 489116099), (43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_287 = true := by
  unfold tree_287
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_293_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_294_ok
private theorem tree_ok_288 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, false, 502008273), (42, false, 489116099), (43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_288 = true := by
  unfold tree_288
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_292_ok
  · exact tree_ok_287
private theorem tree_ok_289 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502008273), (42, false, 489116099), (43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_289 = true := by
  unfold tree_289
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_288
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_295_ok
private theorem tree_ok_290 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_290 = true := by
  unfold tree_290
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_286
  · exact tree_ok_289
private theorem tree_ok_291 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_291 = true := by
  unfold tree_291
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_285
  · exact tree_ok_290
private theorem tree_ok_292 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 495540002), (94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_292 = true := by
  unfold tree_292
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_280
  · exact tree_ok_291
private theorem tree_ok_293 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_293 = true := by
  unfold tree_293
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_267
  · exact tree_ok_292
private theorem tree_ok_294 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 494398086), (45, true, 484887929), (31, true, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_294 = true := by
  unfold tree_294
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_296_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_297_ok
private theorem tree_ok_295 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502468647), (33, false, 494398086), (45, true, 484887929), (31, true, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_295 = true := by
  unfold tree_295
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_299_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_300_ok
private theorem tree_ok_296 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 494398086), (45, true, 484887929), (31, true, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_296 = true := by
  unfold tree_296
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf5.lf_298_ok
  · exact tree_ok_295
private theorem tree_ok_297 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (31, true, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_297 = true := by
  unfold tree_297
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_294
  · exact tree_ok_296
private theorem tree_ok_298 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 494398086), (45, false, 484887929), (31, true, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_298 = true := by
  unfold tree_298
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_301_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_302_ok
private theorem tree_ok_299 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 494398086), (45, false, 484887929), (31, true, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_299 = true := by
  unfold tree_299
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_303_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_304_ok
private theorem tree_ok_300 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (31, true, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_300 = true := by
  unfold tree_300
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_298
  · exact tree_ok_299
private theorem tree_ok_301 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_301 = true := by
  unfold tree_301
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_297
  · exact tree_ok_300
private theorem tree_ok_302 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502506575), (45, true, 484887929), (31, false, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_302 = true := by
  unfold tree_302
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_305_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_306_ok
private theorem tree_ok_303 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 465532776), (26, false, 502506575), (45, true, 484887929), (31, false, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_303 = true := by
  unfold tree_303
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_307_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_308_ok
private theorem tree_ok_304 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502506575), (45, true, 484887929), (31, false, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_304 = true := by
  unfold tree_304
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_303
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_309_ok
private theorem tree_ok_305 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (31, false, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_305 = true := by
  unfold tree_305
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_302
  · exact tree_ok_304
private theorem tree_ok_306 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502359537), (45, false, 484887929), (31, false, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_306 = true := by
  unfold tree_306
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_311_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_312_ok
private theorem tree_ok_307 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (31, false, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_307 = true := by
  unfold tree_307
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_310_ok
  · exact tree_ok_306
private theorem tree_ok_308 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 495714613), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_308 = true := by
  unfold tree_308
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_305
  · exact tree_ok_307
private theorem tree_ok_309 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_309 = true := by
  unfold tree_309
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_301
  · exact tree_ok_308
private theorem tree_ok_310 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502202483), (41, true, 486745904), (31, true, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_310 = true := by
  unfold tree_310
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_313_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_314_ok
private theorem tree_ok_311 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502202483), (41, true, 486745904), (31, true, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_311 = true := by
  unfold tree_311
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_315_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_316_ok
private theorem tree_ok_312 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 486745904), (31, true, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_312 = true := by
  unfold tree_312
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_310
  · exact tree_ok_311
private theorem tree_ok_313 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 492117842), (41, false, 486745904), (31, true, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_313 = true := by
  unfold tree_313
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_317_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_318_ok
private theorem tree_ok_314 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 465532776), (33, false, 492117842), (41, false, 486745904), (31, true, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_314 = true := by
  unfold tree_314
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_319_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_320_ok
private theorem tree_ok_315 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 492117842), (41, false, 486745904), (31, true, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_315 = true := by
  unfold tree_315
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_314
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_321_ok
private theorem tree_ok_316 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 486745904), (31, true, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_316 = true := by
  unfold tree_316
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_313
  · exact tree_ok_315
private theorem tree_ok_317 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_317 = true := by
  unfold tree_317
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_312
  · exact tree_ok_316
private theorem tree_ok_318 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502202483), (31, false, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_318 = true := by
  unfold tree_318
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_322_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_323_ok
private theorem tree_ok_319 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (26, false, 502202483), (31, false, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_319 = true := by
  unfold tree_319
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_324_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_325_ok
private theorem tree_ok_320 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (26, false, 502202483), (31, false, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_320 = true := by
  unfold tree_320
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_326_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_327_ok
private theorem tree_ok_321 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502202483), (31, false, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_321 = true := by
  unfold tree_321
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_319
  · exact tree_ok_320
private theorem tree_ok_322 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 495410521), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_322 = true := by
  unfold tree_322
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_318
  · exact tree_ok_321
private theorem tree_ok_323 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_323 = true := by
  unfold tree_323
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_317
  · exact tree_ok_322
private theorem tree_ok_324 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_324 = true := by
  unfold tree_324
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_309
  · exact tree_ok_323
private theorem tree_ok_325 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_325 = true := by
  unfold tree_325
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_324
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_328_ok
private theorem tree_ok_326 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, true, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_326 = true := by
  unfold tree_326
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_293
  · exact tree_ok_325
private theorem tree_ok_327 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_327 = true := by
  unfold tree_327
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_329_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_330_ok
private theorem tree_ok_328 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, false, 483115799), (103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_328 = true := by
  unfold tree_328
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_331_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_332_ok
private theorem tree_ok_329 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (45, true, 484887929), (43, true, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_329 = true := by
  unfold tree_329
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_327
  · exact tree_ok_328
private theorem tree_ok_330 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (43, true, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_330 = true := by
  unfold tree_330
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_329
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_333_ok
private theorem tree_ok_331 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (45, false, 484887929), (43, true, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_331 = true := by
  unfold tree_331
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_334_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_335_ok
private theorem tree_ok_332 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (43, true, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_332 = true := by
  unfold tree_332
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_331
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_336_ok
private theorem tree_ok_333 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_333 = true := by
  unfold tree_333
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_330
  · exact tree_ok_332
private theorem tree_ok_334 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (42, true, 489116099), (43, false, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_334 = true := by
  unfold tree_334
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_337_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_338_ok
private theorem tree_ok_335 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, false, 483115799), (42, true, 489116099), (43, false, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_335 = true := by
  unfold tree_335
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_339_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_340_ok
private theorem tree_ok_336 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (43, false, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_336 = true := by
  unfold tree_336
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_334
  · exact tree_ok_335
private theorem tree_ok_337 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (42, false, 489116099), (43, false, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_337 = true := by
  unfold tree_337
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_341_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_342_ok
private theorem tree_ok_338 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, false, 483115799), (42, false, 489116099), (43, false, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_338 = true := by
  unfold tree_338
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_343_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_344_ok
private theorem tree_ok_339 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (43, false, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_339 = true := by
  unfold tree_339
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_337
  · exact tree_ok_338
private theorem tree_ok_340 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_340 = true := by
  unfold tree_340
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_336
  · exact tree_ok_339
private theorem tree_ok_341 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_341 = true := by
  unfold tree_341
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_333
  · exact tree_ok_340
private theorem tree_ok_342 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (25, true, 502949381), (43, true, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_342 = true := by
  unfold tree_342
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_345_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_346_ok
private theorem tree_ok_343 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 502949381), (43, true, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_343 = true := by
  unfold tree_343
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_342
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_347_ok
private theorem tree_ok_344 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (45, true, 484887929), (25, false, 502949381), (43, true, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_344 = true := by
  unfold tree_344
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_348_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf6.lf_349_ok
private theorem tree_ok_345 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (25, false, 502949381), (43, true, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_345 = true := by
  unfold tree_345
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_344
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_350_ok
private theorem tree_ok_346 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (25, false, 502949381), (43, true, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_346 = true := by
  unfold tree_346
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_351_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_352_ok
private theorem tree_ok_347 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 502949381), (43, true, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_347 = true := by
  unfold tree_347
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_345
  · exact tree_ok_346
private theorem tree_ok_348 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_348 = true := by
  unfold tree_348
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_343
  · exact tree_ok_347
private theorem tree_ok_349 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 502814918), (43, false, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_349 = true := by
  unfold tree_349
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_353_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_354_ok
private theorem tree_ok_350 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (25, false, 502814918), (43, false, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_350 = true := by
  unfold tree_350
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_355_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_356_ok
private theorem tree_ok_351 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (25, false, 502814918), (43, false, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_351 = true := by
  unfold tree_351
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_357_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_358_ok
private theorem tree_ok_352 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 502814918), (43, false, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_352 = true := by
  unfold tree_352
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_350
  · exact tree_ok_351
private theorem tree_ok_353 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_353 = true := by
  unfold tree_353
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_349
  · exact tree_ok_352
private theorem tree_ok_354 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 505629560), (94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_354 = true := by
  unfold tree_354
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_348
  · exact tree_ok_353
private theorem tree_ok_355 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_355 = true := by
  unfold tree_355
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_341
  · exact tree_ok_354
private theorem tree_ok_356 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (26, true, 502152571), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_356 = true := by
  unfold tree_356
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_359_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_360_ok
private theorem tree_ok_357 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502152571), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_357 = true := by
  unfold tree_357
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_356
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_361_ok
private theorem tree_ok_358 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 504925447), (45, true, 484887929), (26, false, 502152571), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_358 = true := by
  unfold tree_358
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_363_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_364_ok
private theorem tree_ok_359 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (26, false, 502152571), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_359 = true := by
  unfold tree_359
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_362_ok
  · exact tree_ok_358
private theorem tree_ok_360 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (26, false, 502152571), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_360 = true := by
  unfold tree_360
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_365_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_366_ok
private theorem tree_ok_361 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502152571), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_361 = true := by
  unfold tree_361
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_359
  · exact tree_ok_360
private theorem tree_ok_362 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_362 = true := by
  unfold tree_362
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_357
  · exact tree_ok_361
private theorem tree_ok_363 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502018109), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_363 = true := by
  unfold tree_363
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_367_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_368_ok
private theorem tree_ok_364 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (26, false, 502018109), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_364 = true := by
  unfold tree_364
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_369_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_370_ok
private theorem tree_ok_365 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (26, false, 502018109), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_365 = true := by
  unfold tree_365
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_371_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_372_ok
private theorem tree_ok_366 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502018109), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_366 = true := by
  unfold tree_366
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_364
  · exact tree_ok_365
private theorem tree_ok_367 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_367 = true := by
  unfold tree_367
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_363
  · exact tree_ok_366
private theorem tree_ok_368 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_368 = true := by
  unfold tree_368
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_362
  · exact tree_ok_367
private theorem tree_ok_369 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_369 = true := by
  unfold tree_369
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_368
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_373_ok
private theorem tree_ok_370 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, false, 502311155), (37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_370 = true := by
  unfold tree_370
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_355
  · exact tree_ok_369
private theorem tree_ok_371 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(37, true, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_371 = true := by
  unfold tree_371
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_326
  · exact tree_ok_370
private theorem tree_ok_372 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (33, true, 494398086), (103, true, 436195976), (43, true, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_372 = true := by
  unfold tree_372
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_374_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_375_ok
private theorem tree_ok_373 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, false, 484023097), (33, true, 494398086), (103, true, 436195976), (43, true, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_373 = true := by
  unfold tree_373
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_376_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_377_ok
private theorem tree_ok_374 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 494398086), (103, true, 436195976), (43, true, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_374 = true := by
  unfold tree_374
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_372
  · exact tree_ok_373
private theorem tree_ok_375 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (33, false, 494398086), (103, true, 436195976), (43, true, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_375 = true := by
  unfold tree_375
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_378_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_379_ok
private theorem tree_ok_376 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (33, false, 494398086), (103, true, 436195976), (43, true, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_376 = true := by
  unfold tree_376
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_380_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_381_ok
private theorem tree_ok_377 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 494398086), (103, true, 436195976), (43, true, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_377 = true := by
  unfold tree_377
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_375
  · exact tree_ok_376
private theorem tree_ok_378 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (43, true, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_378 = true := by
  unfold tree_378
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_374
  · exact tree_ok_377
private theorem tree_ok_379 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (43, true, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_379 = true := by
  unfold tree_379
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_382_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_383_ok
private theorem tree_ok_380 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_380 = true := by
  unfold tree_380
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_378
  · exact tree_ok_379
private theorem tree_ok_381 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (36, true, 492727805), (103, true, 436195976), (43, false, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_381 = true := by
  unfold tree_381
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_384_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_385_ok
private theorem tree_ok_382 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 465532776), (42, false, 489116099), (36, true, 492727805), (103, true, 436195976), (43, false, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_382 = true := by
  unfold tree_382
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_386_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_387_ok
private theorem tree_ok_383 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (36, true, 492727805), (103, true, 436195976), (43, false, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_383 = true := by
  unfold tree_383
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_382
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_388_ok
private theorem tree_ok_384 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 492727805), (103, true, 436195976), (43, false, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_384 = true := by
  unfold tree_384
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_381
  · exact tree_ok_383
private theorem tree_ok_385 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (36, false, 492727805), (103, true, 436195976), (43, false, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_385 = true := by
  unfold tree_385
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_389_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_390_ok
private theorem tree_ok_386 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (36, false, 492727805), (103, true, 436195976), (43, false, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_386 = true := by
  unfold tree_386
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_391_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_392_ok
private theorem tree_ok_387 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 492727805), (103, true, 436195976), (43, false, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_387 = true := by
  unfold tree_387
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_385
  · exact tree_ok_386
private theorem tree_ok_388 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (43, false, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_388 = true := by
  unfold tree_388
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_384
  · exact tree_ok_387
private theorem tree_ok_389 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (43, false, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_389 = true := by
  unfold tree_389
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_393_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_394_ok
private theorem tree_ok_390 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_390 = true := by
  unfold tree_390
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_388
  · exact tree_ok_389
private theorem tree_ok_391 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_391 = true := by
  unfold tree_391
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_380
  · exact tree_ok_390
private theorem tree_ok_392 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502410621), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_392 = true := by
  unfold tree_392
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_395_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_396_ok
private theorem tree_ok_393 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 489465025), (26, false, 502410621), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_393 = true := by
  unfold tree_393
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_397_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_398_ok
private theorem tree_ok_394 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 489465025), (26, false, 502410621), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_394 = true := by
  unfold tree_394
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf7.lf_399_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_400_ok
private theorem tree_ok_395 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502410621), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_395 = true := by
  unfold tree_395
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_393
  · exact tree_ok_394
private theorem tree_ok_396 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_396 = true := by
  unfold tree_396
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_392
  · exact tree_ok_395
private theorem tree_ok_397 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502264374), (45, false, 484887929), (103, true, 436195976), (43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_397 = true := by
  unfold tree_397
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_402_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_403_ok
private theorem tree_ok_398 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (103, true, 436195976), (43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_398 = true := by
  unfold tree_398
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_401_ok
  · exact tree_ok_397
private theorem tree_ok_399 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_399 = true := by
  unfold tree_399
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_396
  · exact tree_ok_398
private theorem tree_ok_400 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (103, false, 436195976), (43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_400 = true := by
  unfold tree_400
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_404_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_405_ok
private theorem tree_ok_401 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_401 = true := by
  unfold tree_401
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_400
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_406_ok
private theorem tree_ok_402 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_402 = true := by
  unfold tree_402
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_399
  · exact tree_ok_401
private theorem tree_ok_403 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, true, 502272423), (42, true, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_403 = true := by
  unfold tree_403
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_407_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_408_ok
private theorem tree_ok_404 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502272423), (42, true, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_404 = true := by
  unfold tree_404
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_403
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_409_ok
private theorem tree_ok_405 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, false, 502272423), (42, true, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_405 = true := by
  unfold tree_405
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_410_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_411_ok
private theorem tree_ok_406 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502272423), (42, true, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_406 = true := by
  unfold tree_406
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_405
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_412_ok
private theorem tree_ok_407 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_407 = true := by
  unfold tree_407
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_404
  · exact tree_ok_406
private theorem tree_ok_408 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (26, true, 501778483), (42, false, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_408 = true := by
  unfold tree_408
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_413_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_414_ok
private theorem tree_ok_409 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 501778483), (42, false, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_409 = true := by
  unfold tree_409
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_408
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_415_ok
private theorem tree_ok_410 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 492727805), (26, false, 501778483), (42, false, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_410 = true := by
  unfold tree_410
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_416_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_417_ok
private theorem tree_ok_411 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 492727805), (26, false, 501778483), (42, false, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_411 = true := by
  unfold tree_411
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_418_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_419_ok
private theorem tree_ok_412 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501778483), (42, false, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_412 = true := by
  unfold tree_412
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_410
  · exact tree_ok_411
private theorem tree_ok_413 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_413 = true := by
  unfold tree_413
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_409
  · exact tree_ok_412
private theorem tree_ok_414 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_414 = true := by
  unfold tree_414
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_407
  · exact tree_ok_413
private theorem tree_ok_415 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 495023344), (94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_415 = true := by
  unfold tree_415
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_402
  · exact tree_ok_414
private theorem tree_ok_416 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_416 = true := by
  unfold tree_416
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_391
  · exact tree_ok_415
private theorem tree_ok_417 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (33, true, 493088458), (31, true, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_417 = true := by
  unfold tree_417
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_420_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_421_ok
private theorem tree_ok_418 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, false, 484023097), (33, true, 493088458), (31, true, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_418 = true := by
  unfold tree_418
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_422_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_423_ok
private theorem tree_ok_419 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, true, 493088458), (31, true, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_419 = true := by
  unfold tree_419
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_417
  · exact tree_ok_418
private theorem tree_ok_420 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (33, false, 493088458), (31, true, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_420 = true := by
  unfold tree_420
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_424_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_425_ok
private theorem tree_ok_421 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (33, false, 493088458), (31, true, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_421 = true := by
  unfold tree_421
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_426_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_427_ok
private theorem tree_ok_422 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(33, false, 493088458), (31, true, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_422 = true := by
  unfold tree_422
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_420
  · exact tree_ok_421
private theorem tree_ok_423 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_423 = true := by
  unfold tree_423
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_419
  · exact tree_ok_422
private theorem tree_ok_424 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502410621), (45, true, 484887929), (31, false, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_424 = true := by
  unfold tree_424
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_428_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_429_ok
private theorem tree_ok_425 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 489465025), (26, false, 502410621), (45, true, 484887929), (31, false, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_425 = true := by
  unfold tree_425
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_431_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_432_ok
private theorem tree_ok_426 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502410621), (45, true, 484887929), (31, false, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_426 = true := by
  unfold tree_426
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_430_ok
  · exact tree_ok_425
private theorem tree_ok_427 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (31, false, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_427 = true := by
  unfold tree_427
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_424
  · exact tree_ok_426
private theorem tree_ok_428 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (31, false, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_428 = true := by
  unfold tree_428
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_433_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_434_ok
private theorem tree_ok_429 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 495618659), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_429 = true := by
  unfold tree_429
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_427
  · exact tree_ok_428
private theorem tree_ok_430 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_430 = true := by
  unfold tree_430
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_423
  · exact tree_ok_429
private theorem tree_ok_431 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (36, true, 492727805), (31, true, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_431 = true := by
  unfold tree_431
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_435_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_436_ok
private theorem tree_ok_432 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (36, true, 492727805), (31, true, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_432 = true := by
  unfold tree_432
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_437_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_438_ok
private theorem tree_ok_433 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 492727805), (31, true, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_433 = true := by
  unfold tree_433
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_431
  · exact tree_ok_432
private theorem tree_ok_434 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 489116099), (36, false, 492727805), (31, true, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_434 = true := by
  unfold tree_434
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_439_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_440_ok
private theorem tree_ok_435 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 489116099), (36, false, 492727805), (31, true, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_435 = true := by
  unfold tree_435
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_441_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_442_ok
private theorem tree_ok_436 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 492727805), (31, true, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_436 = true := by
  unfold tree_436
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_434
  · exact tree_ok_435
private theorem tree_ok_437 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_437 = true := by
  unfold tree_437
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_433
  · exact tree_ok_436
private theorem tree_ok_438 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 501949314), (31, false, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_438 = true := by
  unfold tree_438
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_443_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_444_ok
private theorem tree_ok_439 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 492727805), (26, false, 501949314), (31, false, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_439 = true := by
  unfold tree_439
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_445_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_446_ok
private theorem tree_ok_440 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 492727805), (26, false, 501949314), (31, false, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_440 = true := by
  unfold tree_440
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_447_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_448_ok
private theorem tree_ok_441 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501949314), (31, false, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_441 = true := by
  unfold tree_441
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_439
  · exact tree_ok_440
private theorem tree_ok_442 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 494893863), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_442 = true := by
  unfold tree_442
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_438
  · exact tree_ok_441
private theorem tree_ok_443 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_443 = true := by
  unfold tree_443
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_437
  · exact tree_ok_442
private theorem tree_ok_444 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_444 = true := by
  unfold tree_444
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_430
  · exact tree_ok_443
private theorem tree_ok_445 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_445 = true := by
  unfold tree_445
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_444
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf8.lf_449_ok
private theorem tree_ok_446 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, true, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_446 = true := by
  unfold tree_446
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_416
  · exact tree_ok_445
private theorem tree_ok_447 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_447 = true := by
  unfold tree_447
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_450_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_451_ok
private theorem tree_ok_448 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (103, true, 436195976), (43, true, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_448 = true := by
  unfold tree_448
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_447
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_452_ok
private theorem tree_ok_449 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (103, true, 436195976), (43, true, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_449 = true := by
  unfold tree_449
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_453_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_454_ok
private theorem tree_ok_450 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (43, true, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_450 = true := by
  unfold tree_450
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_448
  · exact tree_ok_449
private theorem tree_ok_451 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (43, true, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_451 = true := by
  unfold tree_451
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_455_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_456_ok
private theorem tree_ok_452 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_452 = true := by
  unfold tree_452
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_450
  · exact tree_ok_451
private theorem tree_ok_453 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (36, true, 492727805), (43, false, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_453 = true := by
  unfold tree_453
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_457_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_458_ok
private theorem tree_ok_454 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 492727805), (43, false, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_454 = true := by
  unfold tree_454
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_453
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_459_ok
private theorem tree_ok_455 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(47, true, 483115799), (36, false, 492727805), (43, false, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_455 = true := by
  unfold tree_455
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_460_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_461_ok
private theorem tree_ok_456 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 492727805), (43, false, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_456 = true := by
  unfold tree_456
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_455
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_462_ok
private theorem tree_ok_457 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_457 = true := by
  unfold tree_457
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_454
  · exact tree_ok_456
private theorem tree_ok_458 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_458 = true := by
  unfold tree_458
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_452
  · exact tree_ok_457
private theorem tree_ok_459 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 502853427), (43, true, 486646782), (27, false, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_459 = true := by
  unfold tree_459
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_463_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_464_ok
private theorem tree_ok_460 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (103, true, 436195976), (25, false, 502853427), (43, true, 486646782), (27, false, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_460 = true := by
  unfold tree_460
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_465_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_466_ok
private theorem tree_ok_461 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (25, false, 502853427), (43, true, 486646782), (27, false, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_461 = true := by
  unfold tree_461
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_460
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_467_ok
private theorem tree_ok_462 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 502853427), (43, true, 486646782), (27, false, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_462 = true := by
  unfold tree_462
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_461
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_468_ok
private theorem tree_ok_463 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (27, false, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_463 = true := by
  unfold tree_463
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_459
  · exact tree_ok_462
private theorem tree_ok_464 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, true, 492727805), (43, false, 486646782), (27, false, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_464 = true := by
  unfold tree_464
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_469_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_470_ok
private theorem tree_ok_465 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(36, false, 492727805), (43, false, 486646782), (27, false, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_465 = true := by
  unfold tree_465
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_471_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_472_ok
private theorem tree_ok_466 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (27, false, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_466 = true := by
  unfold tree_466
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_464
  · exact tree_ok_465
private theorem tree_ok_467 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 506477044), (94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_467 = true := by
  unfold tree_467
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_463
  · exact tree_ok_466
private theorem tree_ok_468 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_468 = true := by
  unfold tree_468
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_458
  · exact tree_ok_467
private theorem tree_ok_469 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 496101964), (43, true, 486646782), (26, true, 502044011), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_469 = true := by
  unfold tree_469
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_474_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_475_ok
private theorem tree_ok_470 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (26, true, 502044011), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_470 = true := by
  unfold tree_470
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_473_ok
  · exact tree_ok_469
private theorem tree_ok_471 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (26, true, 502044011), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_471 = true := by
  unfold tree_471
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_476_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_477_ok
private theorem tree_ok_472 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 502044011), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_472 = true := by
  unfold tree_472
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_470
  · exact tree_ok_471
private theorem tree_ok_473 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 504782920), (44, true, 485776119), (26, false, 502044011), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_473 = true := by
  unfold tree_473
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_479_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_480_ok
private theorem tree_ok_474 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 485776119), (26, false, 502044011), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_474 = true := by
  unfold tree_474
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_478_ok
  · exact tree_ok_473
private theorem tree_ok_475 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (44, false, 485776119), (26, false, 502044011), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_475 = true := by
  unfold tree_475
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_482_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_483_ok
private theorem tree_ok_476 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 485776119), (26, false, 502044011), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_476 = true := by
  unfold tree_476
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_481_ok
  · exact tree_ok_475
private theorem tree_ok_477 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 502044011), (84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_477 = true := by
  unfold tree_477
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_474
  · exact tree_ok_476
private theorem tree_ok_478 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_478 = true := by
  unfold tree_478
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_472
  · exact tree_ok_477
private theorem tree_ok_479 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_479 = true := by
  unfold tree_479
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_478
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_484_ok
private theorem tree_ok_480 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, false, 502867231), (37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_480 = true := by
  unfold tree_480
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_468
  · exact tree_ok_479
private theorem tree_ok_481 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(37, false, 491855274), (39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_481 = true := by
  unfold tree_481
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_446
  · exact tree_ok_480
private theorem tree_ok_482 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(39, false, 490124495), (63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_482 = true := by
  unfold tree_482
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_371
  · exact tree_ok_481
private theorem tree_ok_483 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 471364172), (70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_483 = true := by
  unfold tree_483
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_242
  · exact tree_ok_482
private theorem tree_ok_484 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(70, true, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_484 = true := by
  unfold tree_484
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_483
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_485_ok
private theorem tree_ok_485 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(30, true, 500931922), (39, true, 490124495), (63, true, 471364172), (70, false, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_485 = true := by
  unfold tree_485
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_486_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_487_ok
private theorem tree_ok_486 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(30, false, 500931922), (39, true, 490124495), (63, true, 471364172), (70, false, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_486 = true := by
  unfold tree_486
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_488_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_489_ok
private theorem tree_ok_487 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(39, true, 490124495), (63, true, 471364172), (70, false, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_487 = true := by
  unfold tree_487
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_485
  · exact tree_ok_486
private theorem tree_ok_488 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, true, 502867231), (39, false, 490124495), (63, true, 471364172), (70, false, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_488 = true := by
  unfold tree_488
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_490_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_491_ok
private theorem tree_ok_489 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, false, 502867231), (39, false, 490124495), (63, true, 471364172), (70, false, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_489 = true := by
  unfold tree_489
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_492_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_493_ok
private theorem tree_ok_490 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(39, false, 490124495), (63, true, 471364172), (70, false, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_490 = true := by
  unfold tree_490
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_488
  · exact tree_ok_489
private theorem tree_ok_491 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 471364172), (70, false, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_491 = true := by
  unfold tree_491
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_487
  · exact tree_ok_490
private theorem tree_ok_492 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(70, false, 473914083), (35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_492 = true := by
  unfold tree_492
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_491
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_494_ok
private theorem tree_ok_493 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(35, true, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_493 = true := by
  unfold tree_493
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_484
  · exact tree_ok_492
private theorem tree_ok_494 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501777293), (45, true, 484887929), (43, true, 486646782), (103, true, 436195976), (94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_494 = true := by
  unfold tree_494
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_496_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_497_ok
private theorem tree_ok_495 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (43, true, 486646782), (103, true, 436195976), (94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_495 = true := by
  unfold tree_495
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_495_ok
  · exact tree_ok_494
private theorem tree_ok_496 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (43, true, 486646782), (103, true, 436195976), (94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_496 = true := by
  unfold tree_496
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_498_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf9.lf_499_ok
private theorem tree_ok_497 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (103, true, 436195976), (94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_497 = true := by
  unfold tree_497
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_495
  · exact tree_ok_496
private theorem tree_ok_498 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 501777293), (43, false, 486646782), (103, true, 436195976), (94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_498 = true := by
  unfold tree_498
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_500_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_501_ok
private theorem tree_ok_499 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501777293), (43, false, 486646782), (103, true, 436195976), (94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_499 = true := by
  unfold tree_499
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_502_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_503_ok
private theorem tree_ok_500 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (103, true, 436195976), (94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_500 = true := by
  unfold tree_500
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_498
  · exact tree_ok_499
private theorem tree_ok_501 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_501 = true := by
  unfold tree_501
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_497
  · exact tree_ok_500
private theorem tree_ok_502 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (103, false, 436195976), (94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_502 = true := by
  unfold tree_502
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_504_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_505_ok
private theorem tree_ok_503 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, false, 436195976), (94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_503 = true := by
  unfold tree_503
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_502
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_506_ok
private theorem tree_ok_504 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_504 = true := by
  unfold tree_504
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_501
  · exact tree_ok_503
private theorem tree_ok_505 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501777293), (45, true, 484887929), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_505 = true := by
  unfold tree_505
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_508_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_509_ok
private theorem tree_ok_506 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_506 = true := by
  unfold tree_506
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_507_ok
  · exact tree_ok_505
private theorem tree_ok_507 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_507 = true := by
  unfold tree_507
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_510_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_511_ok
private theorem tree_ok_508 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_508 = true := by
  unfold tree_508
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_506
  · exact tree_ok_507
private theorem tree_ok_509 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501777293), (43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_509 = true := by
  unfold tree_509
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_513_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_514_ok
private theorem tree_ok_510 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_510 = true := by
  unfold tree_510
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_512_ok
  · exact tree_ok_509
private theorem tree_ok_511 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_511 = true := by
  unfold tree_511
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_508
  · exact tree_ok_510
private theorem tree_ok_512 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_512 = true := by
  unfold tree_512
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_511
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_515_ok
private theorem tree_ok_513 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_513 = true := by
  unfold tree_513
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_504
  · exact tree_ok_512
private theorem tree_ok_514 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, true, 501777293), (45, true, 484887929), (40, true, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_514 = true := by
  unfold tree_514
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_516_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_517_ok
private theorem tree_ok_515 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501777293), (45, true, 484887929), (40, true, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_515 = true := by
  unfold tree_515
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_518_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_519_ok
private theorem tree_ok_516 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (40, true, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_516 = true := by
  unfold tree_516
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_514
  · exact tree_ok_515
private theorem tree_ok_517 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(26, false, 501777293), (45, false, 484887929), (40, true, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_517 = true := by
  unfold tree_517
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_521_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_522_ok
private theorem tree_ok_518 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (40, true, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_518 = true := by
  unfold tree_518
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_520_ok
  · exact tree_ok_517
private theorem tree_ok_519 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, true, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_519 = true := by
  unfold tree_519
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_516
  · exact tree_ok_518
private theorem tree_ok_520 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (34, true, 494484290), (40, false, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_520 = true := by
  unfold tree_520
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_523_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_524_ok
private theorem tree_ok_521 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (34, true, 494484290), (40, false, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_521 = true := by
  unfold tree_521
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_525_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_526_ok
private theorem tree_ok_522 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(34, true, 494484290), (40, false, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_522 = true := by
  unfold tree_522
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_520
  · exact tree_ok_521
private theorem tree_ok_523 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (63, true, 465532776), (34, false, 494484290), (40, false, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_523 = true := by
  unfold tree_523
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_527_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_528_ok
private theorem tree_ok_524 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 465532776), (34, false, 494484290), (40, false, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_524 = true := by
  unfold tree_524
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_523
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_529_ok
private theorem tree_ok_525 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(34, false, 494484290), (40, false, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_525 = true := by
  unfold tree_525
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_524
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_530_ok
private theorem tree_ok_526 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, false, 491063149), (94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_526 = true := by
  unfold tree_526
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_522
  · exact tree_ok_525
private theorem tree_ok_527 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_527 = true := by
  unfold tree_527
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_519
  · exact tree_ok_526
private theorem tree_ok_528 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (39, true, 493888047), (84, true, 450436764), (94, false, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_528 = true := by
  unfold tree_528
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_531_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_532_ok
private theorem tree_ok_529 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (39, true, 493888047), (84, true, 450436764), (94, false, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_529 = true := by
  unfold tree_529
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_533_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_534_ok
private theorem tree_ok_530 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(39, true, 493888047), (84, true, 450436764), (94, false, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_530 = true := by
  unfold tree_530
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_528
  · exact tree_ok_529
private theorem tree_ok_531 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (39, false, 493888047), (84, true, 450436764), (94, false, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_531 = true := by
  unfold tree_531
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_535_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_536_ok
private theorem tree_ok_532 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (39, false, 493888047), (84, true, 450436764), (94, false, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_532 = true := by
  unfold tree_532
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_537_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_538_ok
private theorem tree_ok_533 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(39, false, 493888047), (84, true, 450436764), (94, false, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_533 = true := by
  unfold tree_533
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_531
  · exact tree_ok_532
private theorem tree_ok_534 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_534 = true := by
  unfold tree_534
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_530
  · exact tree_ok_533
private theorem tree_ok_535 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_535 = true := by
  unfold tree_535
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_534
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_539_ok
private theorem tree_ok_536 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488398919), (32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_536 = true := by
  unfold tree_536
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_527
  · exact tree_ok_535
private theorem tree_ok_537 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(32, true, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_537 = true := by
  unfold tree_537
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_513
  · exact tree_ok_536
private theorem tree_ok_538 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (29, true, 497770957), (44, true, 485776119), (27, true, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_538 = true := by
  unfold tree_538
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_540_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_541_ok
private theorem tree_ok_539 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, true, 497770957), (44, true, 485776119), (27, true, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_539 = true := by
  unfold tree_539
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_538
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_542_ok
private theorem tree_ok_540 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (29, false, 497770957), (44, true, 485776119), (27, true, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_540 = true := by
  unfold tree_540
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_543_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_544_ok
private theorem tree_ok_541 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, false, 497770957), (44, true, 485776119), (27, true, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_541 = true := by
  unfold tree_541
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_540
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_545_ok
private theorem tree_ok_542 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 485776119), (27, true, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_542 = true := by
  unfold tree_542
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_539
  · exact tree_ok_541
private theorem tree_ok_543 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (44, false, 485776119), (27, true, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_543 = true := by
  unfold tree_543
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_546_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_547_ok
private theorem tree_ok_544 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 485776119), (27, true, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_544 = true := by
  unfold tree_544
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_543
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_548_ok
private theorem tree_ok_545 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_545 = true := by
  unfold tree_545
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_542
  · exact tree_ok_544
private theorem tree_ok_546 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (25, true, 506406303), (44, true, 485776119), (27, false, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_546 = true := by
  unfold tree_546
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf10.lf_549_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_550_ok
private theorem tree_ok_547 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 506406303), (44, true, 485776119), (27, false, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_547 = true := by
  unfold tree_547
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_546
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_551_ok
private theorem tree_ok_548 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (25, false, 506406303), (44, true, 485776119), (27, false, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_548 = true := by
  unfold tree_548
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_552_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_553_ok
private theorem tree_ok_549 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 506406303), (44, true, 485776119), (27, false, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_549 = true := by
  unfold tree_549
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_548
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_554_ok
private theorem tree_ok_550 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 485776119), (27, false, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_550 = true := by
  unfold tree_550
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_547
  · exact tree_ok_549
private theorem tree_ok_551 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 506406303), (44, false, 485776119), (27, false, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_551 = true := by
  unfold tree_551
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_555_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_556_ok
private theorem tree_ok_552 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 506406303), (44, false, 485776119), (27, false, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_552 = true := by
  unfold tree_552
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_557_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_558_ok
private theorem tree_ok_553 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 485776119), (27, false, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_553 = true := by
  unfold tree_553
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_551
  · exact tree_ok_552
private theorem tree_ok_554 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 502332846), (94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_554 = true := by
  unfold tree_554
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_550
  · exact tree_ok_553
private theorem tree_ok_555 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_555 = true := by
  unfold tree_555
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_545
  · exact tree_ok_554
private theorem tree_ok_556 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (27, true, 502332846), (84, true, 450436764), (94, false, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_556 = true := by
  unfold tree_556
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_559_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_560_ok
private theorem tree_ok_557 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, false, 484887929), (27, true, 502332846), (84, true, 450436764), (94, false, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_557 = true := by
  unfold tree_557
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_561_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_562_ok
private theorem tree_ok_558 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 502332846), (84, true, 450436764), (94, false, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_558 = true := by
  unfold tree_558
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_556
  · exact tree_ok_557
private theorem tree_ok_559 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, true, 485776119), (27, false, 502332846), (84, true, 450436764), (94, false, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_559 = true := by
  unfold tree_559
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_563_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_564_ok
private theorem tree_ok_560 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(44, false, 485776119), (27, false, 502332846), (84, true, 450436764), (94, false, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_560 = true := by
  unfold tree_560
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_565_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_566_ok
private theorem tree_ok_561 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 502332846), (84, true, 450436764), (94, false, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_561 = true := by
  unfold tree_561
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_559
  · exact tree_ok_560
private theorem tree_ok_562 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_562 = true := by
  unfold tree_562
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_558
  · exact tree_ok_561
private theorem tree_ok_563 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_563 = true := by
  unfold tree_563
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_562
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_567_ok
private theorem tree_ok_564 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, true, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_564 = true := by
  unfold tree_564
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_555
  · exact tree_ok_563
private theorem tree_ok_565 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (27, true, 502332846), (41, true, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_565 = true := by
  unfold tree_565
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_568_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_569_ok
private theorem tree_ok_566 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 502332846), (41, true, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_566 = true := by
  unfold tree_566
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_565
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_570_ok
private theorem tree_ok_567 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 504935284), (27, false, 502332846), (41, true, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_567 = true := by
  unfold tree_567
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_572_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_573_ok
private theorem tree_ok_568 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 502332846), (41, true, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_568 = true := by
  unfold tree_568
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_571_ok
  · exact tree_ok_567
private theorem tree_ok_569 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_569 = true := by
  unfold tree_569
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_566
  · exact tree_ok_568
private theorem tree_ok_570 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(46, true, 484023097), (40, true, 491063149), (27, true, 502332846), (41, false, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_570 = true := by
  unfold tree_570
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_574_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_575_ok
private theorem tree_ok_571 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, true, 491063149), (27, true, 502332846), (41, false, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_571 = true := by
  unfold tree_571
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_570
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_576_ok
private theorem tree_ok_572 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(103, true, 436195976), (40, false, 491063149), (27, true, 502332846), (41, false, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_572 = true := by
  unfold tree_572
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_577_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_578_ok
private theorem tree_ok_573 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, false, 491063149), (27, true, 502332846), (41, false, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_573 = true := by
  unfold tree_573
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_572
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_579_ok
private theorem tree_ok_574 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 502332846), (41, false, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_574 = true := by
  unfold tree_574
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_571
  · exact tree_ok_573
private theorem tree_ok_575 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, true, 491063149), (27, false, 502332846), (41, false, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_575 = true := by
  unfold tree_575
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_580_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_581_ok
private theorem tree_ok_576 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, false, 491063149), (27, false, 502332846), (41, false, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_576 = true := by
  unfold tree_576
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_582_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_583_ok
private theorem tree_ok_577 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 502332846), (41, false, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_577 = true := by
  unfold tree_577
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_575
  · exact tree_ok_576
private theorem tree_ok_578 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488398919), (94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_578 = true := by
  unfold tree_578
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_574
  · exact tree_ok_577
private theorem tree_ok_579 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_579 = true := by
  unfold tree_579
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_569
  · exact tree_ok_578
private theorem tree_ok_580 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, true, 491063149), (27, true, 502332846), (84, true, 450436764), (94, false, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_580 = true := by
  unfold tree_580
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_584_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_585_ok
private theorem tree_ok_581 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, false, 491063149), (27, true, 502332846), (84, true, 450436764), (94, false, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_581 = true := by
  unfold tree_581
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_586_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_587_ok
private theorem tree_ok_582 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 502332846), (84, true, 450436764), (94, false, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_582 = true := by
  unfold tree_582
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_580
  · exact tree_ok_581
private theorem tree_ok_583 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488398919), (27, false, 502332846), (84, true, 450436764), (94, false, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_583 = true := by
  unfold tree_583
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_588_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_589_ok
private theorem tree_ok_584 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488398919), (27, false, 502332846), (84, true, 450436764), (94, false, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_584 = true := by
  unfold tree_584
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_590_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_591_ok
private theorem tree_ok_585 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 502332846), (84, true, 450436764), (94, false, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_585 = true := by
  unfold tree_585
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_583
  · exact tree_ok_584
private theorem tree_ok_586 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_586 = true := by
  unfold tree_586
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_582
  · exact tree_ok_585
private theorem tree_ok_587 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_587 = true := by
  unfold tree_587
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_586
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_592_ok
private theorem tree_ok_588 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(42, false, 487516297), (32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_588 = true := by
  unfold tree_588
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_579
  · exact tree_ok_587
private theorem tree_ok_589 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(32, false, 493707912), (63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_589 = true := by
  unfold tree_589
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_564
  · exact tree_ok_588
private theorem tree_ok_590 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 471364172), (70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_590 = true := by
  unfold tree_590
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_537
  · exact tree_ok_589
private theorem tree_ok_591 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(70, true, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_591 = true := by
  unfold tree_591
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_590
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_593_ok
private theorem tree_ok_592 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 471364172), (70, false, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_592 = true := by
  unfold tree_592
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_594_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_595_ok
private theorem tree_ok_593 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(70, false, 473914083), (31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_593 = true := by
  unfold tree_593
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_592
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_596_ok
private theorem tree_ok_594 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, true, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_594 = true := by
  unfold tree_594
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_591
  · exact tree_ok_593
private theorem tree_ok_595 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (29, true, 497498007), (41, true, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_595 = true := by
  unfold tree_595
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_597_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_598_ok
private theorem tree_ok_596 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, true, 497498007), (41, true, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_596 = true := by
  unfold tree_596
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_595
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf11.lf_599_ok
private theorem tree_ok_597 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (29, false, 497498007), (41, true, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_597 = true := by
  unfold tree_597
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_600_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_601_ok
private theorem tree_ok_598 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, false, 497498007), (41, true, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_598 = true := by
  unfold tree_598
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_597
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_602_ok
private theorem tree_ok_599 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_599 = true := by
  unfold tree_599
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_596
  · exact tree_ok_598
private theorem tree_ok_600 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(39, false, 490322378), (29, true, 495883201), (41, false, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_600 = true := by
  unfold tree_600
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_604_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_605_ok
private theorem tree_ok_601 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, true, 495883201), (41, false, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_601 = true := by
  unfold tree_601
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_603_ok
  · exact tree_ok_600
private theorem tree_ok_602 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, true, 491063149), (29, false, 495883201), (41, false, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_602 = true := by
  unfold tree_602
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_606_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_607_ok
private theorem tree_ok_603 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, false, 491063149), (29, false, 495883201), (41, false, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_603 = true := by
  unfold tree_603
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_608_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_609_ok
private theorem tree_ok_604 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, false, 495883201), (41, false, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_604 = true := by
  unfold tree_604
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_602
  · exact tree_ok_603
private theorem tree_ok_605 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488398919), (94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_605 = true := by
  unfold tree_605
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_601
  · exact tree_ok_604
private theorem tree_ok_606 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_606 = true := by
  unfold tree_606
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_599
  · exact tree_ok_605
private theorem tree_ok_607 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, true, 497498007), (41, true, 488398919), (84, true, 450436764), (94, false, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_607 = true := by
  unfold tree_607
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_610_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_611_ok
private theorem tree_ok_608 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, false, 497498007), (41, true, 488398919), (84, true, 450436764), (94, false, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_608 = true := by
  unfold tree_608
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_612_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_613_ok
private theorem tree_ok_609 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488398919), (84, true, 450436764), (94, false, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_609 = true := by
  unfold tree_609
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_607
  · exact tree_ok_608
private theorem tree_ok_610 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, true, 495883201), (41, false, 488398919), (84, true, 450436764), (94, false, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_610 = true := by
  unfold tree_610
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_614_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_615_ok
private theorem tree_ok_611 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(29, false, 495883201), (41, false, 488398919), (84, true, 450436764), (94, false, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_611 = true := by
  unfold tree_611
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_616_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_617_ok
private theorem tree_ok_612 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488398919), (84, true, 450436764), (94, false, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_612 = true := by
  unfold tree_612
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_610
  · exact tree_ok_611
private theorem tree_ok_613 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_613 = true := by
  unfold tree_613
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_609
  · exact tree_ok_612
private theorem tree_ok_614 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_614 = true := by
  unfold tree_614
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_613
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_618_ok
private theorem tree_ok_615 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, true, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_615 = true := by
  unfold tree_615
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_606
  · exact tree_ok_614
private theorem tree_ok_616 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, true, 503239522), (43, true, 486646782), (94, true, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_616 = true := by
  unfold tree_616
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_619_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_620_ok
private theorem tree_ok_617 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(45, true, 484887929), (25, false, 503239522), (43, true, 486646782), (94, true, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_617 = true := by
  unfold tree_617
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_621_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_622_ok
private theorem tree_ok_618 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 503239522), (43, true, 486646782), (94, true, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_618 = true := by
  unfold tree_618
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_617
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_623_ok
private theorem tree_ok_619 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (94, true, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_619 = true := by
  unfold tree_619
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_616
  · exact tree_ok_618
private theorem tree_ok_620 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(25, false, 503098616), (43, false, 486646782), (94, true, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_620 = true := by
  unfold tree_620
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_625_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_626_ok
private theorem tree_ok_621 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (94, true, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_621 = true := by
  unfold tree_621
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_624_ok
  · exact tree_ok_620
private theorem tree_ok_622 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_622 = true := by
  unfold tree_622
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_619
  · exact tree_ok_621
private theorem tree_ok_623 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, true, 486646782), (84, true, 450436764), (94, false, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_623 = true := by
  unfold tree_623
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_627_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_628_ok
private theorem tree_ok_624 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(43, false, 486646782), (84, true, 450436764), (94, false, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_624 = true := by
  unfold tree_624
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_629_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_630_ok
private theorem tree_ok_625 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_625 = true := by
  unfold tree_625
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_623
  · exact tree_ok_624
private theorem tree_ok_626 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_626 = true := by
  unfold tree_626
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_625
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_631_ok
private theorem tree_ok_627 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, true, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_627 = true := by
  unfold tree_627
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_622
  · exact tree_ok_626
private theorem tree_ok_628 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 465532776), (24, true, 504370571), (94, true, 438937876), (41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_628 = true := by
  unfold tree_628
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_632_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_633_ok
private theorem tree_ok_629 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, true, 504370571), (94, true, 438937876), (41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_629 = true := by
  unfold tree_629
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_628
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_634_ok
private theorem tree_ok_630 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, true, 491063149), (24, false, 504370571), (94, true, 438937876), (41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_630 = true := by
  unfold tree_630
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_635_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_636_ok
private theorem tree_ok_631 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(40, false, 491063149), (24, false, 504370571), (94, true, 438937876), (41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_631 = true := by
  unfold tree_631
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_637_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_638_ok
private theorem tree_ok_632 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 504370571), (94, true, 438937876), (41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_632 = true := by
  unfold tree_632
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_630
  · exact tree_ok_631
private theorem tree_ok_633 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_633 = true := by
  unfold tree_633
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_629
  · exact tree_ok_632
private theorem tree_ok_634 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, true, 504370571), (84, true, 450436764), (94, false, 438937876), (41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_634 = true := by
  unfold tree_634
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_639_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_640_ok
private theorem tree_ok_635 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(24, false, 504370571), (84, true, 450436764), (94, false, 438937876), (41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_635 = true := by
  unfold tree_635
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_641_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_642_ok
private theorem tree_ok_636 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_636 = true := by
  unfold tree_636
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_634
  · exact tree_ok_635
private theorem tree_ok_637 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_637 = true := by
  unfold tree_637
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_636
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_643_ok
private theorem tree_ok_638 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(41, false, 488398919), (27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_638 = true := by
  unfold tree_638
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_633
  · exact tree_ok_637
private theorem tree_ok_639 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(27, false, 500864713), (70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_639 = true := by
  unfold tree_639
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_627
  · exact tree_ok_638
private theorem tree_ok_640 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(70, true, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_640 = true := by
  unfold tree_640
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_615
  · exact tree_ok_639
private theorem tree_ok_641 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(70, false, 473914083), (63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_641 = true := by
  unfold tree_641
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_644_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_645_ok
private theorem tree_ok_642 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 471364172), (31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_642 = true := by
  unfold tree_642
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_640
  · exact tree_ok_641
private theorem tree_ok_643 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(31, false, 502052309), (35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_643 = true := by
  unfold tree_643
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_642
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_646_ok
private theorem tree_ok_644 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(35, false, 498499459), (102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_644 = true := by
  unfold tree_644
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_594
  · exact tree_ok_643
private theorem tree_ok_645 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(102, true, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_645 = true := by
  unfold tree_645
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_493
  · exact tree_ok_644
private theorem tree_ok_646 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 471364172), (94, true, 438937876), (100, true, 441047022), (34, true, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_646 = true := by
  unfold tree_646
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_647_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_648_ok
private theorem tree_ok_647 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (100, true, 441047022), (34, true, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_647 = true := by
  unfold tree_647
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_646
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf12.lf_649_ok
private theorem tree_ok_648 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 450436764), (94, false, 438937876), (100, true, 441047022), (34, true, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_648 = true := by
  unfold tree_648
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_650_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_651_ok
private theorem tree_ok_649 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 438937876), (100, true, 441047022), (34, true, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_649 = true := by
  unfold tree_649
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_648
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_652_ok
private theorem tree_ok_650 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(100, true, 441047022), (34, true, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_650 = true := by
  unfold tree_650
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_647
  · exact tree_ok_649
private theorem tree_ok_651 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(95, true, 431534329), (100, false, 441047022), (34, true, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_651 = true := by
  unfold tree_651
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_653_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_654_ok
private theorem tree_ok_652 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(95, false, 431534329), (100, false, 441047022), (34, true, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_652 = true := by
  unfold tree_652
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_655_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_656_ok
private theorem tree_ok_653 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(100, false, 441047022), (34, true, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_653 = true := by
  unfold tree_653
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_651
  · exact tree_ok_652
private theorem tree_ok_654 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(34, true, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_654 = true := by
  unfold tree_654
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_650
  · exact tree_ok_653
private theorem tree_ok_655 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 438937876), (63, true, 471364172), (100, true, 441047022), (34, false, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_655 = true := by
  unfold tree_655
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_657_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_658_ok
private theorem tree_ok_656 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(63, true, 471364172), (100, true, 441047022), (34, false, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_656 = true := by
  unfold tree_656
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_655
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_659_ok
private theorem tree_ok_657 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(100, true, 441047022), (34, false, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_657 = true := by
  unfold tree_657
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_656
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_660_ok
private theorem tree_ok_658 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(95, true, 431534329), (100, false, 441047022), (34, false, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_658 = true := by
  unfold tree_658
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_661_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_662_ok
private theorem tree_ok_659 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(95, false, 431534329), (100, false, 441047022), (34, false, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_659 = true := by
  unfold tree_659
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_663_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_664_ok
private theorem tree_ok_660 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(100, false, 441047022), (34, false, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_660 = true := by
  unfold tree_660
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_658
  · exact tree_ok_659
private theorem tree_ok_661 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(34, false, 499377957), (102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_661 = true := by
  unfold tree_661
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_657
  · exact tree_ok_660
private theorem tree_ok_662 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(102, false, 472618037), (64, true, 489637550), (94, true, 448876467)] tree_662 = true := by
  unfold tree_662
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_654
  · exact tree_ok_661
private theorem tree_ok_663 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(64, true, 489637550), (94, true, 448876467)] tree_663 = true := by
  unfold tree_663
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_645
  · exact tree_ok_662
private theorem tree_ok_664 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, true, 448876467)] tree_664 = true := by
  unfold tree_664
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_663
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_665_ok
private theorem tree_ok_665 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(38, true, 492556285), (34, true, 496025291), (84, true, 460652051), (64, true, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_665 = true := by
  unfold tree_665
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_666_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_667_ok
private theorem tree_ok_666 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(34, true, 496025291), (84, true, 460652051), (64, true, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_666 = true := by
  unfold tree_666
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_665
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_668_ok
private theorem tree_ok_667 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(30, true, 499606438), (34, false, 496025291), (84, true, 460652051), (64, true, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_667 = true := by
  unfold tree_667
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_669_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_670_ok
private theorem tree_ok_668 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(30, false, 499606438), (34, false, 496025291), (84, true, 460652051), (64, true, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_668 = true := by
  unfold tree_668
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_671_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_672_ok
private theorem tree_ok_669 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(34, false, 496025291), (84, true, 460652051), (64, true, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_669 = true := by
  unfold tree_669
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_667
  · exact tree_ok_668
private theorem tree_ok_670 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 460652051), (64, true, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_670 = true := by
  unfold tree_670
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_666
  · exact tree_ok_669
private theorem tree_ok_671 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(64, true, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_671 = true := by
  unfold tree_671
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_670
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_673_ok
private theorem tree_ok_672 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(35, true, 498615570), (64, true, 490101992), (64, false, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_672 = true := by
  unfold tree_672
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_674_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_675_ok
private theorem tree_ok_673 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(35, false, 498615570), (64, true, 490101992), (64, false, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_673 = true := by
  unfold tree_673
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_676_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_677_ok
private theorem tree_ok_674 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(64, true, 490101992), (64, false, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_674 = true := by
  unfold tree_674
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_672
  · exact tree_ok_673
private theorem tree_ok_675 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(64, false, 476226888), (100, true, 456813279), (94, false, 448876467)] tree_675 = true := by
  unfold tree_675
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_674
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_678_ok
private theorem tree_ok_676 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(100, true, 456813279), (94, false, 448876467)] tree_676 = true := by
  unfold tree_676
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_671
  · exact tree_ok_675
private theorem tree_ok_677 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(84, true, 460824228), (100, false, 456813279), (94, false, 448876467)] tree_677 = true := by
  unfold tree_677
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_679_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_680_ok
private theorem tree_ok_678 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(100, false, 456813279), (94, false, 448876467)] tree_678 = true := by
  unfold tree_678
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_677
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutV2S104Leaf13.lf_681_ok
private theorem tree_ok_679 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [(94, false, 448876467)] tree_679 = true := by
  unfold tree_679
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_676
  · exact tree_ok_678
private theorem tree_ok_680 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104
      [] tree_680 = true := by
  unfold tree_680
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_664
  · exact tree_ok_679

def sd104_64_104_v2 : SecantBundle106 :=
  ⟨100000, HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104, tree_680⟩

theorem sd104_64_104_v2_ok :
    checkSecantBundle106 104 64 104 5052206 136500 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 sd104_64_104_v2 = true := by
  unfold sd104_64_104_v2 checkSecantBundle106
  rw [HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.rootBox104_ok, tree_ok_680]
  decide

end HermiteSVP.Gen.FPSlideDualCerts64CutV2S104

namespace HermiteSVP.Gen.FPSlideDualCertsAll104

open HermiteSVP.Gen.FPSlideDualCut106
open HermiteSVP.Gen.FPSlideDualCerts32
open HermiteSVP.Gen.FPSlideDualCerts64A
open HermiteSVP.Gen.FPSlideDualCerts64B
open HermiteSVP.Gen.FPSlideDualCerts64C
open HermiteSVP.Gen.FPSlideDualCerts64D
open HermiteSVP.Gen.FPSlideDualCerts64Cut

private theorem checkSecantLeaf106_cap_mono {s β1 pbCap lllNat slackNat cap1 cap2 : Nat}
    {rootBox : List RootBound106} {cuts : List (Nat × Bool × Nat)} {cert : SecantLeafCert}
    (h : checkSecantLeaf106 s β1 pbCap lllNat slackNat cap1 rootBox cuts cert = true)
    (hle : cap1 ≤ cap2) :
    checkSecantLeaf106 s β1 pbCap lllNat slackNat cap2 rootBox cuts cert = true := by
  have hnode : cert.nodeUB ≤ cap1 := by
    unfold checkSecantLeaf106 at h
    simp only [Bool.and_eq_true] at h
    exact Nat.le_of_ble_eq_true h.1.1.1.1.1.2
  unfold checkSecantLeaf106 at h ⊢
  simp_all only [Bool.and_eq_true, Nat.ble_eq_true_of_le (Nat.le_trans hnode hle), and_true, true_and, and_self]

private theorem checkSecantCutTree106_cap_mono {s β1 pbCap lllNat slackNat cap1 cap2 : Nat}
    {rootBox : List RootBound106} {cuts : List (Nat × Bool × Nat)}
    (hle : cap1 ≤ cap2) : ∀ (t : SecantCutTree),
    checkSecantCutTree106 s β1 pbCap lllNat slackNat cap1 rootBox cuts t = true →
    checkSecantCutTree106 s β1 pbCap lllNat slackNat cap2 rootBox cuts t = true
  | .leaf cert => by
      intro h
      simp only [checkSecantCutTree106] at h ⊢
      exact checkSecantLeaf106_cap_mono h hle
  | .split j cutNat leT geT => by
      intro h
      simp only [checkSecantCutTree106] at h ⊢
      simp only [Bool.and_eq_true] at h ⊢
      refine ⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩
      · exact h.1.1.1
      · exact h.1.1.2
      · exact checkSecantCutTree106_cap_mono hle leT h.1.2
      · exact checkSecantCutTree106_cap_mono hle geT h.2

private theorem checkSecantBundle106_cap_mono {s β1 pbCap lllNat slackNat cap1 cap2 : Nat}
    {b : SecantBundle106} (hle : cap1 ≤ cap2)
    (h : checkSecantBundle106 s β1 pbCap lllNat slackNat cap1 b = true) :
    checkSecantBundle106 s β1 pbCap lllNat slackNat cap2 b = true := by
  unfold checkSecantBundle106 at h ⊢
  simp only [Bool.and_eq_true] at h ⊢
  refine ⟨⟨⟨⟨⟨?_, ?_⟩, ?_⟩, ?_⟩, ?_⟩, ?_⟩
  · exact h.1.1.1.1.1
  · exact h.1.1.1.1.2
  · exact h.1.1.1.2
  · exact h.1.1.2
  · exact h.1.2
  · exact checkSecantCutTree106_cap_mono hle b.tree h.2

def nodeCap64 : Nat := 47447068004588278294250051772089256767157034252293464040490

theorem fpCertProvider32 : FPSlideDualCertProvider106 32 63 64 5052206 136500 nodeCap32 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hcases : s = 33 ∨ s = 34 ∨ s = 35 ∨ s = 36 ∨ s = 37 ∨ s = 38 ∨ s = 39 ∨ s = 40 ∨ s = 41 ∨ s = 42 ∨ s = 43 ∨ s = 44 ∨ s = 45 ∨ s = 46 ∨ s = 47 ∨ s = 48 ∨ s = 49 ∨ s = 50 ∨ s = 51 ∨ s = 52 ∨ s = 53 ∨ s = 54 ∨ s = 55 ∨ s = 56 ∨ s = 57 ∨ s = 58 ∨ s = 59 ∨ s = 60 ∨ s = 61 ∨ s = 62 ∨ s = 63 ∨ s = 64 := by omega
    rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
    · exact secantBundle106_to_provider sd104_32_33 sd104_32_33_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_34 sd104_32_34_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_35 sd104_32_35_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_36 sd104_32_36_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_37 sd104_32_37_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_38 sd104_32_38_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_39 sd104_32_39_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_40 sd104_32_40_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_41 sd104_32_41_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_42 sd104_32_42_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_43 sd104_32_43_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_44 sd104_32_44_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_45 sd104_32_45_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_46 sd104_32_46_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_47 sd104_32_47_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_48 sd104_32_48_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_49 sd104_32_49_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_50 sd104_32_50_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_51 sd104_32_51_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_52 sd104_32_52_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_53 sd104_32_53_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_54 sd104_32_54_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_55 sd104_32_55_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_56 sd104_32_56_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_57 sd104_32_57_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_58 sd104_32_58_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_59 sd104_32_59_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_60 sd104_32_60_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_61 sd104_32_61_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_62 sd104_32_62_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_63 sd104_32_63_ok hpos hprof
    · exact secantBundle106_to_provider sd104_32_64 sd104_32_64_ok hpos hprof


-- =====================================================================
-- Per-`maxS` Level-2 Node Caps (`nodeCapLvl2`) & Tighter Providers
-- =====================================================================

/-- Prefix-max Level-2 node cap: maximum certificate `nodeUB` over `65 ≤ s ≤ M`,
with `nodeCapLvl2 104 = nodeCap64Cut`. -/
def nodeCapLvl2 : Nat → Nat
  | 65 => 2203727398172405033031716750804156
  | 66 => 2203727398172405033031716750804156
  | 67 => 2203727398172405033031716750804156
  | 68 => 2203727398172405033031716750804156
  | 69 => 2203727398172405033031716750804156
  | 70 => 2203727398172405033031716750804156
  | 71 => 2203727398172405033031716750804156
  | 72 => 2203727398172405033031716750804156
  | 73 => 2203727398172405033031716750804156
  | 74 => 2627605956161975283123227390584429176851373
  | 75 => 2627605956161975283123227390584429176851373
  | 76 => 2627605956161975283123227390584429176851373
  | 77 => 2627605956161975283123227390584429176851373
  | 78 => 2627605956161975283123227390584429176851373
  | 79 => 2627605956161975283123227390584429176851373
  | 80 => 2627605956161975283123227390584429176851373
  | 81 => 2627605956161975283123227390584429176851373
  | 82 => 2627605956161975283123227390584429176851373
  | 83 => 2627605956161975283123227390584429176851373
  | 84 => 32549573587456046456450699327954717812481680689113697
  | 85 => 32549573587456046456450699327954717812481680689113697
  | 86 => 32549573587456046456450699327954717812481680689113697
  | 87 => 32549573587456046456450699327954717812481680689113697
  | 88 => 32549573587456046456450699327954717812481680689113697
  | 89 => 32549573587456046456450699327954717812481680689113697
  | 90 => 32549573587456046456450699327954717812481680689113697
  | 91 => 32549573587456046456450699327954717812481680689113697
  | 92 => 32549573587456046456450699327954717812481680689113697
  | 93 => 32549573587456046456450699327954717812481680689113697
  | 94 => 365202048067676347627123987597065661428714537052183113
  | 95 => 4176271210307391390003988307527958969448102835540323279
  | 96 => 48558129655255835822647108480134108596845115923598304663
  | 97 => 570678604603190517459470154935648226083434768432464207651
  | 98 => 6849064655208611596730292846551971408664348700622715612325
  | 99 => 6849064655208611596730292846551971408664348700622715612325
  | 100 => 6849064655208611596730292846551971408664348700622715612325
  | 101 => 6849064655208611596730292846551971408664348700622715612325
  | 102 => 6849064655208611596730292846551971408664348700622715612325
  | 103 => 47447068004588278294250051772089256767157034252293464040490
  | 104 => 47447068004588278294250051772089256767157034252293464040490
  | _ => 47447068004588278294250051772089256767157034252293464040490

private def nodeCapLvl2StepCheck (s : Nat) : Bool :=
  if 65 ≤ s ∧ s < 104 then decide (nodeCapLvl2 s ≤ nodeCapLvl2 (s + 1)) else true

private theorem nodeCapLvl2_step_all :
    (List.range 105).all nodeCapLvl2StepCheck = true := by decide

theorem nodeCapLvl2_mono {a b : Nat} (ha : 65 ≤ a) (hab : a ≤ b) (hb : b ≤ 104) :
    nodeCapLvl2 a ≤ nodeCapLvl2 b := by
  have hnat : ∀ k, a + k ≤ 104 → nodeCapLvl2 a ≤ nodeCapLvl2 (a + k) := by
    intro k
    induction k with
    | zero => intro _; exact le_rfl
    | succ k ih =>
        intro hle
        have h1 := ih (by omega)
        have hchk := List.all_eq_true.mp nodeCapLvl2_step_all (a + k)
          (List.mem_range.mpr (by omega))
        unfold nodeCapLvl2StepCheck at hchk
        have hcond : 65 ≤ a + k ∧ a + k < 104 := ⟨by omega, by omega⟩
        simp only [hcond, and_self, ↓reduceIte] at hchk
        exact h1.trans (of_decide_eq_true hchk)
  simpa [Nat.add_sub_of_le hab] using hnat (b - a) (by omega)

private theorem sd104_64_94_okCap :
    checkSecantBundle106 94 64 104 5052206 136500 (nodeCapLvl2 94) sd104_64_94 = true := by decide
private theorem sd104_64_95_okCap :
    checkSecantBundle106 95 64 104 5052206 136500 (nodeCapLvl2 95) sd104_64_95 = true := by decide
private theorem sd104_64_96_okCap :
    checkSecantBundle106 96 64 104 5052206 136500 (nodeCapLvl2 96) sd104_64_96 = true := by decide
private theorem sd104_64_97_okCap :
    checkSecantBundle106 97 64 104 5052206 136500 (nodeCapLvl2 97) sd104_64_97 = true := by decide
private theorem sd104_64_98_okCap :
    checkSecantBundle106 98 64 104 5052206 136500 (nodeCapLvl2 98) sd104_64_98 = true := by decide
private theorem sd104_64_99_okCap :
    checkSecantBundle106 99 64 104 5052206 136500 (nodeCapLvl2 99) sd104_64_99 = true := by decide
private def bundle64 : Nat → SecantBundle106
  | 65 => sd104_64_65
  | 66 => sd104_64_66
  | 67 => sd104_64_67
  | 68 => sd104_64_68
  | 69 => sd104_64_69
  | 70 => sd104_64_70
  | 71 => sd104_64_71
  | 72 => sd104_64_72
  | 73 => sd104_64_73
  | 74 => sd104_64_74
  | 75 => sd104_64_75
  | 76 => sd104_64_76
  | 77 => sd104_64_77
  | 78 => sd104_64_78
  | 79 => sd104_64_79
  | 80 => sd104_64_80
  | 81 => sd104_64_81
  | 82 => sd104_64_82
  | 83 => sd104_64_83
  | 84 => sd104_64_84
  | 85 => sd104_64_85
  | 86 => sd104_64_86
  | 87 => sd104_64_87
  | 88 => sd104_64_88
  | 89 => sd104_64_89
  | 90 => sd104_64_90
  | 91 => sd104_64_91
  | 92 => sd104_64_92
  | 93 => sd104_64_93
  | 94 => sd104_64_94
  | 95 => sd104_64_95
  | 96 => sd104_64_96
  | 97 => sd104_64_97
  | 98 => sd104_64_98
  | 99 => sd104_64_99
  | 100 => HermiteSVP.Gen.FPSlideDualCerts64CutV2S100.sd104_64_100_v2
  | 101 => HermiteSVP.Gen.FPSlideDualCerts64CutV2S101.sd104_64_101_v2
  | 102 => HermiteSVP.Gen.FPSlideDualCerts64CutV2S102.sd104_64_102_v2
  | 103 => sd104_64_103
  | 104 => HermiteSVP.Gen.FPSlideDualCerts64CutV2S104.sd104_64_104_v2
  | _ => sd104_64_65

private theorem capCheck_at {s : Nat} (hs65 : 65 ≤ s) (hs104 : s ≤ 104) :
    checkSecantBundle106 s 64 104 5052206 136500 (nodeCapLvl2 s) (bundle64 s) = true := by
  have hcases : s = 65 ∨ s = 66 ∨ s = 67 ∨ s = 68 ∨ s = 69 ∨ s = 70 ∨ s = 71 ∨ s = 72 ∨ s = 73 ∨ s = 74 ∨ s = 75 ∨ s = 76 ∨ s = 77 ∨ s = 78 ∨ s = 79 ∨ s = 80 ∨ s = 81 ∨ s = 82 ∨ s = 83 ∨ s = 84 ∨ s = 85 ∨ s = 86 ∨ s = 87 ∨ s = 88 ∨ s = 89 ∨ s = 90 ∨ s = 91 ∨ s = 92 ∨ s = 93 ∨ s = 94 ∨ s = 95 ∨ s = 96 ∨ s = 97 ∨ s = 98 ∨ s = 99 ∨ s = 100 ∨ s = 101 ∨ s = 102 ∨ s = 103 ∨ s = 104 := by omega
  rcases hcases with rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl|rfl
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_65_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_66_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_67_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_68_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_69_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_70_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_71_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_72_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64A] using sd104_64_73_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_74_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_75_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_76_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_77_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_78_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_79_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_80_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_81_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_82_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64B] using sd104_64_83_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_84_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_85_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_86_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_87_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_88_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_89_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_90_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_91_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_92_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64C] using sd104_64_93_ok
  · simpa [nodeCapLvl2, bundle64] using sd104_64_94_okCap
  · simpa [nodeCapLvl2, bundle64] using sd104_64_95_okCap
  · simpa [nodeCapLvl2, bundle64] using sd104_64_96_okCap
  · simpa [nodeCapLvl2, bundle64] using sd104_64_97_okCap
  · simpa [nodeCapLvl2, bundle64] using sd104_64_98_okCap
  · simpa [nodeCapLvl2, bundle64] using sd104_64_99_okCap
  · simpa [nodeCapLvl2, bundle64, HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap100] using HermiteSVP.Gen.FPSlideDualCerts64CutV2S100.sd104_64_100_v2_ok
  · simpa [nodeCapLvl2, bundle64, HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap101] using HermiteSVP.Gen.FPSlideDualCerts64CutV2S101.sd104_64_101_v2_ok
  · simpa [nodeCapLvl2, bundle64, HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap102] using HermiteSVP.Gen.FPSlideDualCerts64CutV2S102.sd104_64_102_v2_ok
  · simpa [nodeCapLvl2, bundle64, nodeCap64D] using sd104_64_103_ok
  · have hle : HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104 ≤ nodeCapLvl2 104 := by
      unfold nodeCapLvl2 HermiteSVP.Gen.FPSlideDualCerts64CutV2Base.nodeCap104; decide
    exact checkSecantBundle106_cap_mono hle (by simpa [bundle64] using HermiteSVP.Gen.FPSlideDualCerts64CutV2S104.sd104_64_104_v2_ok)

theorem fpCertProvider64 : FPSlideDualCertProvider106 64 104 104 5052206 136500 nodeCap64 where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hs65 : 65 ≤ s := by omega
    have hs104 : s ≤ 104 := by omega
    obtain ⟨⟨ch, hcap, hc1, hc2, hfZ⟩, hlo⟩ :=
      secantBundle106_to_provider (bundle64 s) (capCheck_at hs65 hs104) hpos hprof
    have hle : nodeCapLvl2 s ≤ nodeCap64 := by
      have hmono := nodeCapLvl2_mono (a := s) (b := 104) hs65 hsHi (le_refl 104)
      simpa [nodeCapLvl2, nodeCap64] using hmono
    exact ⟨⟨ch, hcap.trans hle, hc1, hc2, hfZ⟩, hlo⟩

theorem fpCertProvider64_cap (M : Nat) (h65 : 65 ≤ M) (h104 : M ≤ 104) :
    FPSlideDualCertProvider106 64 104 M 5052206 136500 (nodeCapLvl2 M) where
  provide s gsRatio hsLo hsHi hpos hprof := by
    have hs65 : 65 ≤ s := by omega
    have hs104 : s ≤ 104 := by omega
    obtain ⟨⟨ch, hcap, hc1, hc2, hfZ⟩, hlo⟩ :=
      secantBundle106_to_provider (bundle64 s) (capCheck_at hs65 hs104) hpos hprof
    exact ⟨⟨ch, hcap.trans (nodeCapLvl2_mono hs65 hsHi h104), hc1, hc2, hfZ⟩, hlo⟩

end HermiteSVP.Gen.FPSlideDualCertsAll104
