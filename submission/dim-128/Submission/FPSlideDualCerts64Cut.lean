import Submission.BkzMath.Wave7Prog
import Submission.FPSlideDualCerts64A
import Submission.FPSlideDualCerts64B
import Submission.FPSlideDualCerts64C
import Submission.FPSlideDualCerts64D
import Submission.FPSlideDualCerts32
import Submission.GenFPDirectStep
set_option autoImplicit false
set_option maxRecDepth 5000000
set_option maxHeartbeats 8000000

namespace HermiteSVP.Gen.FPSlideDualCerts64Cut

open HermiteSVP.Bkz.Theta3Convex HermiteSVP.Gen.FPSlideDualCut106

abbrev nodeCap64Cut : Nat := HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut

private def tree_0 : SecantCutTree :=
  (.split 45 486887150
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_0)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_0))
private def tree_1 : SecantCutTree :=
  (.split 103 436748250
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_0)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_0))
private def tree_2 : SecantCutTree :=
  (.split 72 467001979
    (tree_1)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_1))
private def tree_3 : SecantCutTree :=
  (.split 103 436748250
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_1)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_0))
private def tree_4 : SecantCutTree :=
  (.split 44 486271360
    (tree_2)
    (tree_3))
private def tree_5 : SecantCutTree :=
  (.split 24 504970924
    (tree_0)
    (tree_4))
private def tree_6 : SecantCutTree :=
  (.split 24 504970924
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_0)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_1))
private def tree_7 : SecantCutTree :=
  (.split 84 441548789
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_1)
    (tree_6))
private def tree_8 : SecantCutTree :=
  (.split 84 441548789
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_1)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_2))
private def tree_9 : SecantCutTree :=
  (.split 44 486271360
    (tree_7)
    (tree_8))
private def tree_10 : SecantCutTree :=
  (.split 70 467646591
    (tree_5)
    (tree_9))
private def tree_11 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_1)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_2))
private def tree_12 : SecantCutTree :=
  (.split 24 504940063
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_2)
    (tree_11))
private def tree_13 : SecantCutTree :=
  (.split 45 485187128
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_3)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_2))
private def tree_14 : SecantCutTree :=
  (.split 70 467646591
    (tree_12)
    (tree_13))
private def tree_15 : SecantCutTree :=
  (.split 24 504926656
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_3)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_3))
private def tree_16 : SecantCutTree :=
  (.split 24 504818506
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_4)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_4))
private def tree_17 : SecantCutTree :=
  (.split 44 486271360
    (tree_15)
    (tree_16))
private def tree_18 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_3)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_5))
private def tree_19 : SecantCutTree :=
  (.split 70 467646591
    (tree_17)
    (tree_18))
private def tree_20 : SecantCutTree :=
  (.split 33 493899283
    (tree_14)
    (tree_19))
private def tree_21 : SecantCutTree :=
  (.split 36 491325056
    (tree_10)
    (tree_20))
private def tree_22 : SecantCutTree :=
  (.split 45 485187128
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_4)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_5))
private def tree_23 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_4)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_5))
private def tree_24 : SecantCutTree :=
  (.split 33 493923022
    (tree_22)
    (tree_23))
private def tree_25 : SecantCutTree :=
  (.split 45 485187128
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_6)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_6))
private def tree_26 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_5)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_7))
private def tree_27 : SecantCutTree :=
  (.split 33 493923022
    (tree_25)
    (tree_26))
private def tree_28 : SecantCutTree :=
  (.split 84 441047211
    (tree_24)
    (tree_27))
private def tree_29 : SecantCutTree :=
  (.split 67 472883402
    (tree_21)
    (tree_28))
private def tree_30 : SecantCutTree :=
  (.split 44 490981694
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_2)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_7))
private def tree_31 : SecantCutTree :=
  (.split 72 467001979
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_6)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_7))
private def tree_32 : SecantCutTree :=
  (.split 41 489372257
    (tree_31)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_8))
private def tree_33 : SecantCutTree :=
  (.split 24 504800651
    (tree_30)
    (tree_32))
private def tree_34 : SecantCutTree :=
  (.split 24 504800651
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_3)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_6))
private def tree_35 : SecantCutTree :=
  (.split 84 441548789
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_9)
    (tree_34))
private def tree_36 : SecantCutTree :=
  (.split 70 467646591
    (tree_33)
    (tree_35))
private def tree_37 : SecantCutTree :=
  (.split 24 504829697
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_8)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_2))
private def tree_38 : SecantCutTree :=
  (.split 70 467646591
    (tree_37)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_8))
private def tree_39 : SecantCutTree :=
  (.split 24 504814566
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_10)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_9))
private def tree_40 : SecantCutTree :=
  (.split 70 467646591
    (tree_39)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_4))
private def tree_41 : SecantCutTree :=
  (.split 33 493814386
    (tree_38)
    (tree_40))
private def tree_42 : SecantCutTree :=
  (.split 36 491215783
    (tree_36)
    (tree_41))
private def tree_43 : SecantCutTree :=
  (.split 36 491215783
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_5)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_11))
private def tree_44 : SecantCutTree :=
  (.split 36 491215783
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_6)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_3))
private def tree_45 : SecantCutTree :=
  (.split 84 441047211
    (tree_43)
    (tree_44))
private def tree_46 : SecantCutTree :=
  (.split 67 472883402
    (tree_42)
    (tree_45))
private def tree_47 : SecantCutTree :=
  (.split 42 488420072
    (tree_29)
    (tree_46))
private def tree_48 : SecantCutTree :=
  (.split 67 472249156
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_7)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_9))
private def tree_49 : SecantCutTree :=
  (.split 42 488420072
    (tree_48)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_10))
private def tree_50 : SecantCutTree :=
  (.split 102 446333592
    (tree_47)
    (tree_49))
private def tree_51 : SecantCutTree :=
  (.split 36 491325056
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_7)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_4))
private def tree_52 : SecantCutTree :=
  (.split 44 486271360
    (tree_51)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_12))
private def tree_53 : SecantCutTree :=
  (.split 37 490395859
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_8)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_13))
private def tree_54 : SecantCutTree :=
  (.split 44 486271360
    (tree_53)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_9))
private def tree_55 : SecantCutTree :=
  (.split 24 504889137
    (tree_52)
    (tree_54))
private def tree_56 : SecantCutTree :=
  (.split 37 490395859
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_5)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_10))
private def tree_57 : SecantCutTree :=
  (.split 44 486271360
    (tree_56)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_14))
private def tree_58 : SecantCutTree :=
  (.split 70 467646591
    (tree_55)
    (tree_57))
private def tree_59 : SecantCutTree :=
  (.split 24 504779864
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_11)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_10))
private def tree_60 : SecantCutTree :=
  (.split 24 504744175
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_6)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_8))
private def tree_61 : SecantCutTree :=
  (.split 37 490311803
    (tree_59)
    (tree_60))
private def tree_62 : SecantCutTree :=
  (.split 37 490311803
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_11)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_9))
private def tree_63 : SecantCutTree :=
  (.split 70 467646591
    (tree_61)
    (tree_62))
private def tree_64 : SecantCutTree :=
  (.split 42 488420072
    (tree_58)
    (tree_63))
private def tree_65 : SecantCutTree :=
  (.split 24 504889137
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_12)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_13))
private def tree_66 : SecantCutTree :=
  (.split 24 504889137
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_12)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_11))
private def tree_67 : SecantCutTree :=
  (.split 84 441047211
    (tree_65)
    (tree_66))
private def tree_68 : SecantCutTree :=
  (.split 42 488314794
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_7)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_13))
private def tree_69 : SecantCutTree :=
  (.split 43 487328942
    (tree_67)
    (tree_68))
private def tree_70 : SecantCutTree :=
  (.split 67 472883402
    (tree_64)
    (tree_69))
private def tree_71 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_12)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_10))
private def tree_72 : SecantCutTree :=
  (.split 72 467001979
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_11)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_12))
private def tree_73 : SecantCutTree :=
  (.split 44 486271360
    (tree_72)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_14))
private def tree_74 : SecantCutTree :=
  (.split 24 504836029
    (tree_71)
    (tree_73))
private def tree_75 : SecantCutTree :=
  (.split 84 441548789
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_8)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_14))
private def tree_76 : SecantCutTree :=
  (.split 44 486271360
    (tree_75)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_13))
private def tree_77 : SecantCutTree :=
  (.split 70 467646591
    (tree_74)
    (tree_76))
private def tree_78 : SecantCutTree :=
  (.split 24 504716098
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_15)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_13))
private def tree_79 : SecantCutTree :=
  (.split 24 504611225
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_16)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_14))
private def tree_80 : SecantCutTree :=
  (.split 44 486271360
    (tree_78)
    (tree_79))
private def tree_81 : SecantCutTree :=
  (.split 24 504716098
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_15)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_15))
private def tree_82 : SecantCutTree :=
  (.split 44 486271360
    (tree_81)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_17))
private def tree_83 : SecantCutTree :=
  (.split 70 467646591
    (tree_80)
    (tree_82))
private def tree_84 : SecantCutTree :=
  (.split 36 491325056
    (tree_77)
    (tree_83))
private def tree_85 : SecantCutTree :=
  (.split 24 504746959
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_14)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_18))
private def tree_86 : SecantCutTree :=
  (.split 44 486271360
    (tree_85)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_15))
private def tree_87 : SecantCutTree :=
  (.split 24 504746959
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_9)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_10))
private def tree_88 : SecantCutTree :=
  (.split 44 486271360
    (tree_87)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_15))
private def tree_89 : SecantCutTree :=
  (.split 84 441047211
    (tree_86)
    (tree_88))
private def tree_90 : SecantCutTree :=
  (.split 67 472883402
    (tree_84)
    (tree_89))
private def tree_91 : SecantCutTree :=
  (.split 24 504719220
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_16)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_16))
private def tree_92 : SecantCutTree :=
  (.split 72 467001979
    (tree_91)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_16))
private def tree_93 : SecantCutTree :=
  (.split 84 441548789
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_17)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_16))
private def tree_94 : SecantCutTree :=
  (.split 70 467646591
    (tree_92)
    (tree_93))
private def tree_95 : SecantCutTree :=
  (.split 24 504605732
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_19)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_18))
private def tree_96 : SecantCutTree :=
  (.split 70 467646591
    (tree_95)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_17))
private def tree_97 : SecantCutTree :=
  (.split 36 491215783
    (tree_94)
    (tree_96))
private def tree_98 : SecantCutTree :=
  (.split 84 441047211
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_11)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_17))
private def tree_99 : SecantCutTree :=
  (.split 67 472883402
    (tree_97)
    (tree_98))
private def tree_100 : SecantCutTree :=
  (.split 42 488420072
    (tree_90)
    (tree_99))
private def tree_101 : SecantCutTree :=
  (.split 30 499086789
    (tree_70)
    (tree_100))
private def tree_102 : SecantCutTree :=
  (.split 42 488420072
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_19)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_20))
private def tree_103 : SecantCutTree :=
  (.split 42 488420072
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_18)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_20))
private def tree_104 : SecantCutTree :=
  (.split 30 499086789
    (tree_102)
    (tree_103))
private def tree_105 : SecantCutTree :=
  (.split 102 446333592
    (tree_101)
    (tree_104))
private def tree_106 : SecantCutTree :=
  (.split 31 496950686
    (tree_50)
    (tree_105))
private def tree_107 : SecantCutTree :=
  (.split 63 467626690
    (tree_106)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_19))
private def tree_108 : SecantCutTree :=
  (.split 103 436748250
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_17)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_12))
private def tree_109 : SecantCutTree :=
  (.split 44 486271360
    (tree_108)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_18))
private def tree_110 : SecantCutTree :=
  (.split 71 468306473
    (tree_109)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_18))
private def tree_111 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_13)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_19))
private def tree_112 : SecantCutTree :=
  (.split 71 468306473
    (tree_111)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_21))
private def tree_113 : SecantCutTree :=
  (.split 36 491325056
    (tree_110)
    (tree_112))
private def tree_114 : SecantCutTree :=
  (.split 36 491325056
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_20)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_21))
private def tree_115 : SecantCutTree :=
  (.split 69 471261100
    (tree_113)
    (tree_114))
private def tree_116 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_19)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_22))
private def tree_117 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_21)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_22))
private def tree_118 : SecantCutTree :=
  (.split 84 441047211
    (tree_116)
    (tree_117))
private def tree_119 : SecantCutTree :=
  (.split 67 472883402
    (tree_115)
    (tree_118))
private def tree_120 : SecantCutTree :=
  (.split 103 436748250
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_20)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_14))
private def tree_121 : SecantCutTree :=
  (.split 71 468306473
    (tree_120)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_15))
private def tree_122 : SecantCutTree :=
  (.split 71 468306473
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_23)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_21))
private def tree_123 : SecantCutTree :=
  (.split 36 491215783
    (tree_121)
    (tree_122))
private def tree_124 : SecantCutTree :=
  (.split 69 471261100
    (tree_123)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_16))
private def tree_125 : SecantCutTree :=
  (.split 84 441047211
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_22)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_23))
private def tree_126 : SecantCutTree :=
  (.split 67 472883402
    (tree_124)
    (tree_125))
private def tree_127 : SecantCutTree :=
  (.split 42 488420072
    (tree_119)
    (tree_126))
private def tree_128 : SecantCutTree :=
  (.split 72 467001979
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_22)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_17))
private def tree_129 : SecantCutTree :=
  (.split 44 486271360
    (tree_128)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_23))
private def tree_130 : SecantCutTree :=
  (.split 70 469691683
    (tree_129)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_24))
private def tree_131 : SecantCutTree :=
  (.split 72 467001979
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_24)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_24))
private def tree_132 : SecantCutTree :=
  (.split 44 486271360
    (tree_131)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_25))
private def tree_133 : SecantCutTree :=
  (.split 70 469691683
    (tree_132)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_25))
private def tree_134 : SecantCutTree :=
  (.split 36 491413452
    (tree_130)
    (tree_133))
private def tree_135 : SecantCutTree :=
  (.split 27 502373524
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_18)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_25))
private def tree_136 : SecantCutTree :=
  (.split 72 467001979
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_23)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_24))
private def tree_137 : SecantCutTree :=
  (.split 36 491304178
    (tree_135)
    (tree_136))
private def tree_138 : SecantCutTree :=
  (.split 70 469691683
    (tree_137)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_25))
private def tree_139 : SecantCutTree :=
  (.split 42 488420072
    (tree_134)
    (tree_138))
private def tree_140 : SecantCutTree :=
  (.split 36 491413452
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_19)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_20))
private def tree_141 : SecantCutTree :=
  (.split 42 488420072
    (tree_140)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_26))
private def tree_142 : SecantCutTree :=
  (.split 68 472925363
    (tree_139)
    (tree_141))
private def tree_143 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_27)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_20))
private def tree_144 : SecantCutTree :=
  (.split 42 488420072
    (tree_143)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_26))
private def tree_145 : SecantCutTree :=
  (.split 66 476634607
    (tree_142)
    (tree_144))
private def tree_146 : SecantCutTree :=
  (.split 32 496031516
    (tree_127)
    (tree_145))
private def tree_147 : SecantCutTree :=
  (.split 32 496031516
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_26)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_26))
private def tree_148 : SecantCutTree :=
  (.split 102 446333592
    (tree_146)
    (tree_147))
private def tree_149 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_21)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_21))
private def tree_150 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_27)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_28))
private def tree_151 : SecantCutTree :=
  (.split 36 491325056
    (tree_149)
    (tree_150))
private def tree_152 : SecantCutTree :=
  (.split 36 491325056
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_22)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_27))
private def tree_153 : SecantCutTree :=
  (.split 44 486271360
    (tree_152)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_27))
private def tree_154 : SecantCutTree :=
  (.split 23 507667010
    (tree_151)
    (tree_153))
private def tree_155 : SecantCutTree :=
  (.split 23 507667010
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_23)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_22))
private def tree_156 : SecantCutTree :=
  (.split 69 471261100
    (tree_154)
    (tree_155))
private def tree_157 : SecantCutTree :=
  (.split 36 491215783
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_28)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_23))
private def tree_158 : SecantCutTree :=
  (.split 36 491215783
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_24)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_25))
private def tree_159 : SecantCutTree :=
  (.split 23 507579840
    (tree_157)
    (tree_158))
private def tree_160 : SecantCutTree :=
  (.split 69 471261100
    (tree_159)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_29))
private def tree_161 : SecantCutTree :=
  (.split 42 488420072
    (tree_156)
    (tree_160))
private def tree_162 : SecantCutTree :=
  (.split 84 441047211
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_29)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_30))
private def tree_163 : SecantCutTree :=
  (.split 42 488314794
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_24)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_30))
private def tree_164 : SecantCutTree :=
  (.split 43 487328942
    (tree_162)
    (tree_163))
private def tree_165 : SecantCutTree :=
  (.split 67 472883402
    (tree_161)
    (tree_164))
private def tree_166 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_31)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_26))
private def tree_167 : SecantCutTree :=
  (.split 71 468306473
    (tree_166)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_28))
private def tree_168 : SecantCutTree :=
  (.split 69 471261100
    (tree_167)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_29))
private def tree_169 : SecantCutTree :=
  (.split 67 472883402
    (tree_168)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_27))
private def tree_170 : SecantCutTree :=
  (.split 71 468306473
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_32)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_28))
private def tree_171 : SecantCutTree :=
  (.split 69 471261100
    (tree_170)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_28))
private def tree_172 : SecantCutTree :=
  (.split 67 472883402
    (tree_171)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_29))
private def tree_173 : SecantCutTree :=
  (.split 42 488420072
    (tree_169)
    (tree_172))
private def tree_174 : SecantCutTree :=
  (.split 44 486271360
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_25)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_33))
private def tree_175 : SecantCutTree :=
  (.split 70 467646591
    (tree_174)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_29))
private def tree_176 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_26)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_30))
private def tree_177 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_30)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_31))
private def tree_178 : SecantCutTree :=
  (.split 21 512253631
    (tree_176)
    (tree_177))
private def tree_179 : SecantCutTree :=
  (.split 36 491525351
    (tree_175)
    (tree_178))
private def tree_180 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_32)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_30))
private def tree_181 : SecantCutTree :=
  (.split 21 512165996
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_27)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_28))
private def tree_182 : SecantCutTree :=
  (.split 36 491416078
    (tree_180)
    (tree_181))
private def tree_183 : SecantCutTree :=
  (.split 42 488420072
    (tree_179)
    (tree_182))
private def tree_184 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_31)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_31))
private def tree_185 : SecantCutTree :=
  (.split 67 472883402
    (tree_183)
    (tree_184))
private def tree_186 : SecantCutTree :=
  (.split 23 509876556
    (tree_173)
    (tree_185))
private def tree_187 : SecantCutTree :=
  (.split 32 496670943
    (tree_165)
    (tree_186))
private def tree_188 : SecantCutTree :=
  (.split 32 496670943
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_32)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_31))
private def tree_189 : SecantCutTree :=
  (.split 102 446333592
    (tree_187)
    (tree_188))
private def tree_190 : SecantCutTree :=
  (.split 25 505918446
    (tree_148)
    (tree_189))
private def tree_191 : SecantCutTree :=
  (.split 63 467626690
    (tree_190)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_34))
private def tree_192 : SecantCutTree :=
  (.split 28 502329392
    (tree_107)
    (tree_191))
private def tree_193 : SecantCutTree :=
  (.split 24 504454338
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_33)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_32))
private def tree_194 : SecantCutTree :=
  (.split 70 467646591
    (tree_193)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_35))
private def tree_195 : SecantCutTree :=
  (.split 24 504605149
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_33)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_29))
private def tree_196 : SecantCutTree :=
  (.split 70 467646591
    (tree_195)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_34))
private def tree_197 : SecantCutTree :=
  (.split 33 493678257
    (tree_194)
    (tree_196))
private def tree_198 : SecantCutTree :=
  (.split 84 441047211
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_30)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_35))
private def tree_199 : SecantCutTree :=
  (.split 67 472883402
    (tree_197)
    (tree_198))
private def tree_200 : SecantCutTree :=
  (.split 71 466210651
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_36)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_34))
private def tree_201 : SecantCutTree :=
  (.split 71 466210651
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_36)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_31))
private def tree_202 : SecantCutTree :=
  (.split 24 504541258
    (tree_200)
    (tree_201))
private def tree_203 : SecantCutTree :=
  (.split 24 504541258
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_32)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_32))
private def tree_204 : SecantCutTree :=
  (.split 68 469519419
    (tree_202)
    (tree_203))
private def tree_205 : SecantCutTree :=
  (.split 24 504496758
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_33)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_33))
private def tree_206 : SecantCutTree :=
  (.split 24 504496758
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_33)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_37))
private def tree_207 : SecantCutTree :=
  (.split 70 467646591
    (tree_205)
    (tree_206))
private def tree_208 : SecantCutTree :=
  (.split 67 472883402
    (tree_207)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_34))
private def tree_209 : SecantCutTree :=
  (.split 30 498916810
    (tree_204)
    (tree_208))
private def tree_210 : SecantCutTree :=
  (.split 31 496632491
    (tree_199)
    (tree_209))
private def tree_211 : SecantCutTree :=
  (.split 102 446333592
    (tree_210)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_34))
private def tree_212 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_34)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_37))
private def tree_213 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_35)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_35))
private def tree_214 : SecantCutTree :=
  (.split 33 493220414
    (tree_212)
    (tree_213))
private def tree_215 : SecantCutTree :=
  (.split 67 472883402
    (tree_214)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_35))
private def tree_216 : SecantCutTree :=
  (.split 33 492570780
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_36)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_38))
private def tree_217 : SecantCutTree :=
  (.split 71 468306473
    (tree_216)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_36))
private def tree_218 : SecantCutTree :=
  (.split 69 471261100
    (tree_217)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_37))
private def tree_219 : SecantCutTree :=
  (.split 67 472883402
    (tree_218)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_38))
private def tree_220 : SecantCutTree :=
  (.split 37 495663626
    (tree_215)
    (tree_219))
private def tree_221 : SecantCutTree :=
  (.split 30 498633153
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_36)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_37))
private def tree_222 : SecantCutTree :=
  (.split 70 467646591
    (tree_221)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_38))
private def tree_223 : SecantCutTree :=
  (.split 67 472883402
    (tree_222)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_37))
private def tree_224 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_38)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_35))
private def tree_225 : SecantCutTree :=
  (.split 67 472883402
    (tree_224)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_39))
private def tree_226 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_38)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_36))
private def tree_227 : SecantCutTree :=
  (.split 67 472883402
    (tree_226)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_37))
private def tree_228 : SecantCutTree :=
  (.split 30 498452610
    (tree_225)
    (tree_227))
private def tree_229 : SecantCutTree :=
  (.split 37 495935807
    (tree_223)
    (tree_228))
private def tree_230 : SecantCutTree :=
  (.split 31 496367760
    (tree_220)
    (tree_229))
private def tree_231 : SecantCutTree :=
  (.split 102 446333592
    (tree_230)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_39))
private def tree_232 : SecantCutTree :=
  (.split 38 492558728
    (tree_211)
    (tree_231))
private def tree_233 : SecantCutTree :=
  (.split 72 467001979
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_40)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_39))
private def tree_234 : SecantCutTree :=
  (.split 45 485244826
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_41)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_40))
private def tree_235 : SecantCutTree :=
  (.split 32 495781315
    (tree_233)
    (tree_234))
private def tree_236 : SecantCutTree :=
  (.split 32 495781315
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_39)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_40))
private def tree_237 : SecantCutTree :=
  (.split 70 467646591
    (tree_235)
    (tree_236))
private def tree_238 : SecantCutTree :=
  (.split 84 441047211
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_41)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_39))
private def tree_239 : SecantCutTree :=
  (.split 67 472883402
    (tree_237)
    (tree_238))
private def tree_240 : SecantCutTree :=
  (.split 102 446333592
    (tree_239)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_42))
private def tree_241 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_40)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_38))
private def tree_242 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_39)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_43))
private def tree_243 : SecantCutTree :=
  (.split 24 505694260
    (tree_241)
    (tree_242))
private def tree_244 : SecantCutTree :=
  (.split 67 472883402
    (tree_243)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_41))
private def tree_245 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_44)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_45))
private def tree_246 : SecantCutTree :=
  (.split 67 472883402
    (tree_245)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_42))
private def tree_247 : SecantCutTree :=
  (.split 22 510461639
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_41)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_40))
private def tree_248 : SecantCutTree :=
  (.split 67 472883402
    (tree_247)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_46))
private def tree_249 : SecantCutTree :=
  (.split 24 507884238
    (tree_246)
    (tree_248))
private def tree_250 : SecantCutTree :=
  (.split 32 496458908
    (tree_244)
    (tree_249))
private def tree_251 : SecantCutTree :=
  (.split 32 496458908
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_40)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_43))
private def tree_252 : SecantCutTree :=
  (.split 102 438448259
    (tree_250)
    (tree_251))
private def tree_253 : SecantCutTree :=
  (.split 26 505133274
    (tree_240)
    (tree_252))
private def tree_254 : SecantCutTree :=
  (.split 25 504009612
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_41)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_42))
private def tree_255 : SecantCutTree :=
  (.split 24 505422936
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_45)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_41))
private def tree_256 : SecantCutTree :=
  (.split 26 502160139
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_44)
    (tree_255))
private def tree_257 : SecantCutTree :=
  (.split 37 493546311
    (tree_254)
    (tree_256))
private def tree_258 : SecantCutTree :=
  (.split 37 495753630
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_42)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_42))
private def tree_259 : SecantCutTree :=
  (.split 67 472883402
    (tree_257)
    (tree_258))
private def tree_260 : SecantCutTree :=
  (.split 102 438448259
    (tree_259)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_46))
private def tree_261 : SecantCutTree :=
  (.split 68 469519419
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_47)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_48))
private def tree_262 : SecantCutTree :=
  (.split 67 472883402
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_42)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_49))
private def tree_263 : SecantCutTree :=
  (.split 37 493546311
    (tree_261)
    (tree_262))
private def tree_264 : SecantCutTree :=
  (.split 67 472883402
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_43)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_43))
private def tree_265 : SecantCutTree :=
  (.split 24 507545825
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_43)
    (tree_264))
private def tree_266 : SecantCutTree :=
  (.split 67 472883402
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_44)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_45))
private def tree_267 : SecantCutTree :=
  (.split 24 507706146
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_43)
    (tree_266))
private def tree_268 : SecantCutTree :=
  (.split 37 493546311
    (tree_265)
    (tree_267))
private def tree_269 : SecantCutTree :=
  (.split 26 504998687
    (tree_263)
    (tree_268))
private def tree_270 : SecantCutTree :=
  (.split 102 446333592
    (tree_269)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_44))
private def tree_271 : SecantCutTree :=
  (.split 32 496362309
    (tree_260)
    (tree_270))
private def tree_272 : SecantCutTree :=
  (.split 38 492558728
    (tree_253)
    (tree_271))
private def tree_273 : SecantCutTree :=
  (.split 28 502159764
    (tree_232)
    (tree_272))
private def tree_274 : SecantCutTree :=
  (.split 63 467626690
    (tree_273)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_44))
private def tree_275 : SecantCutTree :=
  (.split 40 493295937
    (tree_192)
    (tree_274))
private def tree_276 : SecantCutTree :=
  (.split 31 495195369
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_46)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_47))
private def tree_277 : SecantCutTree :=
  (.split 70 467646591
    (tree_276)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_50))
private def tree_278 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_47)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_51))
private def tree_279 : SecantCutTree :=
  (.split 43 487328942
    (tree_277)
    (tree_278))
private def tree_280 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_45)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_46))
private def tree_281 : SecantCutTree :=
  (.split 67 472883402
    (tree_279)
    (tree_280))
private def tree_282 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_44)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_48))
private def tree_283 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_47)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_45))
private def tree_284 : SecantCutTree :=
  (.split 43 487328942
    (tree_282)
    (tree_283))
private def tree_285 : SecantCutTree :=
  (.split 67 472883402
    (tree_284)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_52))
private def tree_286 : SecantCutTree :=
  (.split 29 498644671
    (tree_281)
    (tree_285))
private def tree_287 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_48)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_49))
private def tree_288 : SecantCutTree :=
  (.split 40 494233963
    (tree_287)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_48))
private def tree_289 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_45)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_49))
private def tree_290 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_46)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_50))
private def tree_291 : SecantCutTree :=
  (.split 40 490954057
    (tree_289)
    (tree_290))
private def tree_292 : SecantCutTree :=
  (.split 30 496570825
    (tree_288)
    (tree_291))
private def tree_293 : SecantCutTree :=
  (.split 30 496570825
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_49)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_51))
private def tree_294 : SecantCutTree :=
  (.split 67 472883402
    (tree_292)
    (tree_293))
private def tree_295 : SecantCutTree :=
  (.split 41 489542597
    (tree_286)
    (tree_294))
private def tree_296 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_53)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_47))
private def tree_297 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_50)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_48))
private def tree_298 : SecantCutTree :=
  (.split 33 495257976
    (tree_296)
    (tree_297))
private def tree_299 : SecantCutTree :=
  (.split 67 472883402
    (tree_298)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_49))
private def tree_300 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_54)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_55))
private def tree_301 : SecantCutTree :=
  (.split 67 472883402
    (tree_300)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_51))
private def tree_302 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_50)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_56))
private def tree_303 : SecantCutTree :=
  (.split 67 472883402
    (tree_302)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_51))
private def tree_304 : SecantCutTree :=
  (.split 41 491822535
    (tree_301)
    (tree_303))
private def tree_305 : SecantCutTree :=
  (.split 42 488420072
    (tree_299)
    (tree_304))
private def tree_306 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_46)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_50))
private def tree_307 : SecantCutTree :=
  (.split 43 487328942
    (tree_306)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_52))
private def tree_308 : SecantCutTree :=
  (.split 67 472883402
    (tree_307)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_57))
private def tree_309 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_58)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_53))
private def tree_310 : SecantCutTree :=
  (.split 43 487328942
    (tree_309)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_47))
private def tree_311 : SecantCutTree :=
  (.split 67 472883402
    (tree_310)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_52))
private def tree_312 : SecantCutTree :=
  (.split 33 495078717
    (tree_308)
    (tree_311))
private def tree_313 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_48)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_49))
private def tree_314 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_51)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_54))
private def tree_315 : SecantCutTree :=
  (.split 40 490954057
    (tree_313)
    (tree_314))
private def tree_316 : SecantCutTree :=
  (.split 67 472883402
    (tree_315)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_50))
private def tree_317 : SecantCutTree :=
  (.split 41 489542597
    (tree_312)
    (tree_316))
private def tree_318 : SecantCutTree :=
  (.split 29 497898021
    (tree_305)
    (tree_317))
private def tree_319 : SecantCutTree :=
  (.split 34 499117322
    (tree_295)
    (tree_318))
private def tree_320 : SecantCutTree :=
  (.split 34 499117322
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_52)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_53))
private def tree_321 : SecantCutTree :=
  (.split 102 446333592
    (tree_319)
    (tree_320))
private def tree_322 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_51)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_54))
private def tree_323 : SecantCutTree :=
  (.split 43 487328942
    (tree_322)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_55))
private def tree_324 : SecantCutTree :=
  (.split 67 472883402
    (tree_323)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_55))
private def tree_325 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_52)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_59))
private def tree_326 : SecantCutTree :=
  (.split 43 487328942
    (tree_325)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_53))
private def tree_327 : SecantCutTree :=
  (.split 67 472883402
    (tree_326)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_60))
private def tree_328 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_56)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_61))
private def tree_329 : SecantCutTree :=
  (.split 43 487328942
    (tree_328)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_56))
private def tree_330 : SecantCutTree :=
  (.split 67 472883402
    (tree_329)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_57))
private def tree_331 : SecantCutTree :=
  (.split 23 508709967
    (tree_327)
    (tree_330))
private def tree_332 : SecantCutTree :=
  (.split 25 505685537
    (tree_324)
    (tree_331))
private def tree_333 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_52)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_54))
private def tree_334 : SecantCutTree :=
  (.split 40 490954057
    (tree_333)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_55))
private def tree_335 : SecantCutTree :=
  (.split 67 472883402
    (tree_334)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_58))
private def tree_336 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_53)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_62))
private def tree_337 : SecantCutTree :=
  (.split 67 472883402
    (tree_336)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_63))
private def tree_338 : SecantCutTree :=
  (.split 24 506431795
    (tree_335)
    (tree_337))
private def tree_339 : SecantCutTree :=
  (.split 41 489542597
    (tree_332)
    (tree_338))
private def tree_340 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_56)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_54))
private def tree_341 : SecantCutTree :=
  (.split 67 472883402
    (tree_340)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_53))
private def tree_342 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_59)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_64))
private def tree_343 : SecantCutTree :=
  (.split 67 472883402
    (tree_342)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_57))
private def tree_344 : SecantCutTree :=
  (.split 33 495049821
    (tree_341)
    (tree_343))
private def tree_345 : SecantCutTree :=
  (.split 40 490954057
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_55)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_65))
private def tree_346 : SecantCutTree :=
  (.split 67 472883402
    (tree_345)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_58))
private def tree_347 : SecantCutTree :=
  (.split 41 489542597
    (tree_344)
    (tree_346))
private def tree_348 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_57)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_54))
private def tree_349 : SecantCutTree :=
  (.split 23 507682635
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_59)
    (tree_348))
private def tree_350 : SecantCutTree :=
  (.split 67 472883402
    (tree_349)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_56))
private def tree_351 : SecantCutTree :=
  (.split 67 472883402
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_58)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_60))
private def tree_352 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_55)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_57))
private def tree_353 : SecantCutTree :=
  (.split 67 472883402
    (tree_352)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_56))
private def tree_354 : SecantCutTree :=
  (.split 23 508541726
    (tree_351)
    (tree_353))
private def tree_355 : SecantCutTree :=
  (.split 33 496090256
    (tree_350)
    (tree_354))
private def tree_356 : SecantCutTree :=
  (.split 67 472883402
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_60)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_61))
private def tree_357 : SecantCutTree :=
  (.split 40 490954057
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_59)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_66))
private def tree_358 : SecantCutTree :=
  (.split 67 472883402
    (tree_357)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_60))
private def tree_359 : SecantCutTree :=
  (.split 23 508387353
    (tree_356)
    (tree_358))
private def tree_360 : SecantCutTree :=
  (.split 41 489542597
    (tree_355)
    (tree_359))
private def tree_361 : SecantCutTree :=
  (.split 25 505450681
    (tree_347)
    (tree_360))
private def tree_362 : SecantCutTree :=
  (.split 34 499259878
    (tree_339)
    (tree_361))
private def tree_363 : SecantCutTree :=
  (.split 41 489542597
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_67)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_62))
private def tree_364 : SecantCutTree :=
  (.split 25 505450681
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_58)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_61))
private def tree_365 : SecantCutTree :=
  (.split 34 499259878
    (tree_363)
    (tree_364))
private def tree_366 : SecantCutTree :=
  (.split 102 446333592
    (tree_362)
    (tree_365))
private def tree_367 : SecantCutTree :=
  (.split 27 502298935
    (tree_321)
    (tree_366))
private def tree_368 : SecantCutTree :=
  (.split 63 467626690
    (tree_367)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_57))
private def tree_369 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_62)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_61))
private def tree_370 : SecantCutTree :=
  (.split 67 472883402
    (tree_369)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_63))
private def tree_371 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_59)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_60))
private def tree_372 : SecantCutTree :=
  (.split 67 472883402
    (tree_371)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_58))
private def tree_373 : SecantCutTree :=
  (.split 25 503028627
    (tree_370)
    (tree_372))
private def tree_374 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_68)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_62))
private def tree_375 : SecantCutTree :=
  (.split 23 506681212
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_61)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_62))
private def tree_376 : SecantCutTree :=
  (.split 43 487328942
    (tree_375)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_64))
private def tree_377 : SecantCutTree :=
  (.split 25 502808621
    (tree_374)
    (tree_376))
private def tree_378 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_63)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_64))
private def tree_379 : SecantCutTree :=
  (.split 67 472883402
    (tree_377)
    (tree_378))
private def tree_380 : SecantCutTree :=
  (.split 31 498614763
    (tree_373)
    (tree_379))
private def tree_381 : SecantCutTree :=
  (.split 31 501661992
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_59)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_63))
private def tree_382 : SecantCutTree :=
  (.split 40 490954057
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_60)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_63))
private def tree_383 : SecantCutTree :=
  (.split 23 506128412
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_65)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_64))
private def tree_384 : SecantCutTree :=
  (.split 31 499656241
    (tree_382)
    (tree_383))
private def tree_385 : SecantCutTree :=
  (.split 25 502646535
    (tree_381)
    (tree_384))
private def tree_386 : SecantCutTree :=
  (.split 25 502646535
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_64)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_65))
private def tree_387 : SecantCutTree :=
  (.split 67 472883402
    (tree_385)
    (tree_386))
private def tree_388 : SecantCutTree :=
  (.split 41 489542597
    (tree_380)
    (tree_387))
private def tree_389 : SecantCutTree :=
  (.split 102 446333592
    (tree_388)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_66))
private def tree_390 : SecantCutTree :=
  (.split 70 467646591
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_65)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_61))
private def tree_391 : SecantCutTree :=
  (.split 67 472883402
    (tree_390)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_66))
private def tree_392 : SecantCutTree :=
  (.split 43 487328942
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_69)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_67))
private def tree_393 : SecantCutTree :=
  (.split 67 472883402
    (tree_392)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_62))
private def tree_394 : SecantCutTree :=
  (.split 28 502620714
    (tree_391)
    (tree_393))
private def tree_395 : SecantCutTree :=
  (.split 40 490954057
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_65)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_66))
private def tree_396 : SecantCutTree :=
  (.split 67 472883402
    (tree_395)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_63))
private def tree_397 : SecantCutTree :=
  (.split 41 489542597
    (tree_394)
    (tree_396))
private def tree_398 : SecantCutTree :=
  (.split 102 446333592
    (tree_397)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_67))
private def tree_399 : SecantCutTree :=
  (.split 67 472883402
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_67)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_66))
private def tree_400 : SecantCutTree :=
  (.split 102 446333592
    (tree_399)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_67))
private def tree_401 : SecantCutTree :=
  (.split 102 446333592
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_64)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_68))
private def tree_402 : SecantCutTree :=
  (.split 41 489542597
    (tree_400)
    (tree_401))
private def tree_403 : SecantCutTree :=
  (.split 67 472883402
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_68)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_65))
private def tree_404 : SecantCutTree :=
  (.split 102 446333592
    (tree_403)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_70))
private def tree_405 : SecantCutTree :=
  (.split 102 446333592
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_66)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_71))
private def tree_406 : SecantCutTree :=
  (.split 41 489542597
    (tree_404)
    (tree_405))
private def tree_407 : SecantCutTree :=
  (.split 24 508188056
    (tree_402)
    (tree_406))
private def tree_408 : SecantCutTree :=
  (.split 26 506253614
    (tree_398)
    (tree_407))
private def tree_409 : SecantCutTree :=
  (.split 29 502325527
    (tree_389)
    (tree_408))
private def tree_410 : SecantCutTree :=
  (.split 63 467626690
    (tree_409)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_69))
private def tree_411 : SecantCutTree :=
  (.split 32 502040402
    (tree_368)
    (tree_410))
private def tree_412 : SecantCutTree :=
  (.split 35 498821903
    (tree_275)
    (tree_411))
private def tree_413 : SecantCutTree :=
  (.split 70 467323675
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_67)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_68))
private def tree_414 : SecantCutTree :=
  (.split 67 472777172
    (tree_413)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_70))
private def tree_415 : SecantCutTree :=
  (.split 41 489481530
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_68)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_69))
private def tree_416 : SecantCutTree :=
  (.split 67 472777172
    (tree_415)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_68))
private def tree_417 : SecantCutTree :=
  (.split 30 498137603
    (tree_414)
    (tree_416))
private def tree_418 : SecantCutTree :=
  (.split 63 467626690
    (tree_417)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_69))
private def tree_419 : SecantCutTree :=
  (.split 70 467323675
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_69)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_70))
private def tree_420 : SecantCutTree :=
  (.split 67 472777172
    (tree_419)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_69))
private def tree_421 : SecantCutTree :=
  (.split 70 467323675
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_70)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_72))
private def tree_422 : SecantCutTree :=
  (.split 67 472777172
    (tree_421)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_70))
private def tree_423 : SecantCutTree :=
  (.split 25 506545631
    (tree_420)
    (tree_422))
private def tree_424 : SecantCutTree :=
  (.split 63 467626690
    (tree_423)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_71))
private def tree_425 : SecantCutTree :=
  (.split 27 502823029
    (tree_418)
    (tree_424))
private def tree_426 : SecantCutTree :=
  (.split 30 497811408
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_70)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_71))
private def tree_427 : SecantCutTree :=
  (.split 25 506371487
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_72)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_72))
private def tree_428 : SecantCutTree :=
  (.split 27 502496834
    (tree_426)
    (tree_427))
private def tree_429 : SecantCutTree :=
  (.split 36 496753670
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_73)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_71))
private def tree_430 : SecantCutTree :=
  (.split 36 494657755
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_71)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_72))
private def tree_431 : SecantCutTree :=
  (.split 27 502225601
    (tree_429)
    (tree_430))
private def tree_432 : SecantCutTree :=
  (.split 37 493666019
    (tree_428)
    (tree_431))
private def tree_433 : SecantCutTree :=
  (.split 63 467626690
    (tree_432)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_73))
private def tree_434 : SecantCutTree :=
  (.split 39 494380724
    (tree_425)
    (tree_433))
private def tree_435 : SecantCutTree :=
  (.split 63 467626690
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_74)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_71))
private def tree_436 : SecantCutTree :=
  (.split 63 467626690
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_73)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_73))
private def tree_437 : SecantCutTree :=
  (.split 27 502823029
    (tree_435)
    (tree_436))
private def tree_438 : SecantCutTree :=
  (.split 63 467626690
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_75)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_74))
private def tree_439 : SecantCutTree :=
  (.split 39 494380724
    (tree_437)
    (tree_438))
private def tree_440 : SecantCutTree :=
  (.split 39 494380724
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_72)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_76))
private def tree_441 : SecantCutTree :=
  (.split 100 474111233
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_77)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_73))
private def tree_442 : SecantCutTree :=
  (.split 102 465032218
    (tree_440)
    (tree_441))
private def tree_443 : SecantCutTree :=
  (.split 100 457968889
    (tree_439)
    (tree_442))
private def tree_444 : SecantCutTree :=
  (.split 102 448722027
    (tree_434)
    (tree_443))
private def tree_445 : SecantCutTree :=
  (.split 67 472777172
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_72)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_75))
private def tree_446 : SecantCutTree :=
  (.split 27 501827671
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_74)
    (tree_445))
private def tree_447 : SecantCutTree :=
  (.split 67 472777172
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_74)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_73))
private def tree_448 : SecantCutTree :=
  (.split 27 501510467
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_74)
    (tree_447))
private def tree_449 : SecantCutTree :=
  (.split 41 489481530
    (tree_446)
    (tree_448))
private def tree_450 : SecantCutTree :=
  (.split 63 467626690
    (tree_449)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_76))
private def tree_451 : SecantCutTree :=
  (.split 63 467626690
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_75)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_74))
private def tree_452 : SecantCutTree :=
  (.split 102 465032218
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_75)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_76))
private def tree_453 : SecantCutTree :=
  (.split 100 457968889
    (tree_451)
    (tree_452))
private def tree_454 : SecantCutTree :=
  (.split 102 448722027
    (tree_450)
    (tree_453))
private def tree_455 : SecantCutTree :=
  (.split 41 489481530
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_77)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_77))
private def tree_456 : SecantCutTree :=
  (.split 25 507062207
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_75)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_76))
private def tree_457 : SecantCutTree :=
  (.split 28 503527678
    (tree_455)
    (tree_456))
private def tree_458 : SecantCutTree :=
  (.split 63 467626690
    (tree_457)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_76))
private def tree_459 : SecantCutTree :=
  (.split 63 467626690
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_77)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_75))
private def tree_460 : SecantCutTree :=
  (.split 102 465032218
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_78)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_76))
private def tree_461 : SecantCutTree :=
  (.split 100 457968889
    (tree_459)
    (tree_460))
private def tree_462 : SecantCutTree :=
  (.split 102 448722027
    (tree_458)
    (tree_461))
private def tree_463 : SecantCutTree :=
  (.split 31 503107715
    (tree_454)
    (tree_462))
private def tree_464 : SecantCutTree :=
  (.split 34 499965204
    (tree_444)
    (tree_463))
private def tree_465 : SecantCutTree :=
  (.split 100 438402412
    (tree_412)
    (tree_464))
private def tree_466 : SecantCutTree :=
  (.split 63 467699872
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_79)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_78))
private def tree_467 : SecantCutTree :=
  (.split 25 506192673
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_78)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_77))
private def tree_468 : SecantCutTree :=
  (.split 63 467699872
    (tree_467)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_79))
private def tree_469 : SecantCutTree :=
  (.split 28 501694241
    (tree_466)
    (tree_468))
private def tree_470 : SecantCutTree :=
  (.split 28 501446704
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_77)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_78))
private def tree_471 : SecantCutTree :=
  (.split 63 467699872
    (tree_470)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_78))
private def tree_472 : SecantCutTree :=
  (.split 41 492885824
    (tree_469)
    (tree_471))
private def tree_473 : SecantCutTree :=
  (.split 31 500532970
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_79)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_78))
private def tree_474 : SecantCutTree :=
  (.split 63 467699872
    (tree_473)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_79))
private def tree_475 : SecantCutTree :=
  (.split 35 499545813
    (tree_472)
    (tree_474))
private def tree_476 : SecantCutTree :=
  (.split 63 487079797
    (tree_475)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_80))
private def tree_477 : SecantCutTree :=
  (.split 64 481609410
    (tree_465)
    (tree_476))
private def tree_478 : SecantCutTree :=
  (.split 35 498102932
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_80)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_79))
private def tree_479 : SecantCutTree :=
  (.split 100 449202130
    (tree_478)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_79))
private def tree_480 : SecantCutTree :=
  (.split 63 479984011
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_80)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_80))
private def tree_481 : SecantCutTree :=
  (.split 64 477501007
    (tree_479)
    (tree_480))
private def tree_482 : SecantCutTree :=
  (.split 84 475181214
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_80)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_80))
private def tree_483 : SecantCutTree :=
  (.split 63 487079797
    (tree_482)
    (HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_81))
private def tree_484 : SecantCutTree :=
  (.split 84 451178553
    (tree_481)
    (tree_483))
private def tree_485 : SecantCutTree :=
  (.split 94 450971748
    (tree_477)
    (tree_484))

private theorem tree_ok_0 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, true, 504970924), (70, true, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_0 = true := by
  unfold tree_0
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_0_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_0_ok
private theorem tree_ok_1 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(72, true, 467001979), (44, true, 486271360), (24, false, 504970924), (70, true, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_1 = true := by
  unfold tree_1
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_0_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_0_ok
private theorem tree_ok_2 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (24, false, 504970924), (70, true, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_2 = true := by
  unfold tree_2
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_1
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_1_ok
private theorem tree_ok_3 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, false, 486271360), (24, false, 504970924), (70, true, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_3 = true := by
  unfold tree_3
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_1_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_0_ok
private theorem tree_ok_4 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 504970924), (70, true, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_4 = true := by
  unfold tree_4
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_2
  · exact tree_ok_3
private theorem tree_ok_5 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_5 = true := by
  unfold tree_5
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_0
  · exact tree_ok_4
private theorem tree_ok_6 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, false, 441548789), (44, true, 486271360), (70, false, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_6 = true := by
  unfold tree_6
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_0_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_1_ok
private theorem tree_ok_7 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (70, false, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_7 = true := by
  unfold tree_7
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_1_ok
  · exact tree_ok_6
private theorem tree_ok_8 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, false, 486271360), (70, false, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_8 = true := by
  unfold tree_8
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_1_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_2_ok
private theorem tree_ok_9 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_9 = true := by
  unfold tree_9
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_7
  · exact tree_ok_8
private theorem tree_ok_10 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_10 = true := by
  unfold tree_10
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_5
  · exact tree_ok_9
private theorem tree_ok_11 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 504940063), (70, true, 467646591), (33, true, 493899283), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_11 = true := by
  unfold tree_11
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_1_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_2_ok
private theorem tree_ok_12 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (33, true, 493899283), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_12 = true := by
  unfold tree_12
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_2_ok
  · exact tree_ok_11
private theorem tree_ok_13 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (33, true, 493899283), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_13 = true := by
  unfold tree_13
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_3_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_2_ok
private theorem tree_ok_14 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, true, 493899283), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_14 = true := by
  unfold tree_14
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_12
  · exact tree_ok_13
private theorem tree_ok_15 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (70, true, 467646591), (33, false, 493899283), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_15 = true := by
  unfold tree_15
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_3_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_3_ok
private theorem tree_ok_16 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, false, 486271360), (70, true, 467646591), (33, false, 493899283), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_16 = true := by
  unfold tree_16
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_4_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_4_ok
private theorem tree_ok_17 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (33, false, 493899283), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_17 = true := by
  unfold tree_17
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_15
  · exact tree_ok_16
private theorem tree_ok_18 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (33, false, 493899283), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_18 = true := by
  unfold tree_18
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_3_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_5_ok
private theorem tree_ok_19 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, false, 493899283), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_19 = true := by
  unfold tree_19
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_17
  · exact tree_ok_18
private theorem tree_ok_20 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_20 = true := by
  unfold tree_20
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_14
  · exact tree_ok_19
private theorem tree_ok_21 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_21 = true := by
  unfold tree_21
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_10
  · exact tree_ok_20
private theorem tree_ok_22 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, true, 493923022), (84, true, 441047211), (67, false, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_22 = true := by
  unfold tree_22
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_4_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_5_ok
private theorem tree_ok_23 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, false, 493923022), (84, true, 441047211), (67, false, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_23 = true := by
  unfold tree_23
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_4_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_5_ok
private theorem tree_ok_24 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, true, 441047211), (67, false, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_24 = true := by
  unfold tree_24
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_22
  · exact tree_ok_23
private theorem tree_ok_25 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, true, 493923022), (84, false, 441047211), (67, false, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_25 = true := by
  unfold tree_25
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_6_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_6_ok
private theorem tree_ok_26 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, false, 493923022), (84, false, 441047211), (67, false, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_26 = true := by
  unfold tree_26
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_5_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_7_ok
private theorem tree_ok_27 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, false, 441047211), (67, false, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_27 = true := by
  unfold tree_27
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_25
  · exact tree_ok_26
private theorem tree_ok_28 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_28 = true := by
  unfold tree_28
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_24
  · exact tree_ok_27
private theorem tree_ok_29 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_29 = true := by
  unfold tree_29
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_21
  · exact tree_ok_28
private theorem tree_ok_30 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, true, 504800651), (70, true, 467646591), (36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_30 = true := by
  unfold tree_30
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_2_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_7_ok
private theorem tree_ok_31 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489372257), (24, false, 504800651), (70, true, 467646591), (36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_31 = true := by
  unfold tree_31
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_6_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_7_ok
private theorem tree_ok_32 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 504800651), (70, true, 467646591), (36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_32 = true := by
  unfold tree_32
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_31
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_8_ok
private theorem tree_ok_33 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_33 = true := by
  unfold tree_33
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_30
  · exact tree_ok_32
private theorem tree_ok_34 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, false, 441548789), (70, false, 467646591), (36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_34 = true := by
  unfold tree_34
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_3_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_6_ok
private theorem tree_ok_35 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_35 = true := by
  unfold tree_35
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_9_ok
  · exact tree_ok_34
private theorem tree_ok_36 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_36 = true := by
  unfold tree_36
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_33
  · exact tree_ok_35
private theorem tree_ok_37 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (33, true, 493814386), (36, false, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_37 = true := by
  unfold tree_37
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_8_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_2_ok
private theorem tree_ok_38 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, true, 493814386), (36, false, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_38 = true := by
  unfold tree_38
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_37
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_8_ok
private theorem tree_ok_39 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (33, false, 493814386), (36, false, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_39 = true := by
  unfold tree_39
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_10_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_9_ok
private theorem tree_ok_40 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, false, 493814386), (36, false, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_40 = true := by
  unfold tree_40
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_39
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_4_ok
private theorem tree_ok_41 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491215783), (67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_41 = true := by
  unfold tree_41
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_38
  · exact tree_ok_40
private theorem tree_ok_42 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_42 = true := by
  unfold tree_42
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_36
  · exact tree_ok_41
private theorem tree_ok_43 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, true, 441047211), (67, false, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_43 = true := by
  unfold tree_43
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_5_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_11_ok
private theorem tree_ok_44 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, false, 441047211), (67, false, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_44 = true := by
  unfold tree_44
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_6_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_3_ok
private theorem tree_ok_45 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_45 = true := by
  unfold tree_45
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_43
  · exact tree_ok_44
private theorem tree_ok_46 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, false, 488420072), (102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_46 = true := by
  unfold tree_46
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_42
  · exact tree_ok_45
private theorem tree_ok_47 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_47 = true := by
  unfold tree_47
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_29
  · exact tree_ok_46
private theorem tree_ok_48 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (102, false, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_48 = true := by
  unfold tree_48
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_7_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_9_ok
private theorem tree_ok_49 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 446333592), (31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_49 = true := by
  unfold tree_49
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_48
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_10_ok
private theorem tree_ok_50 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, true, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_50 = true := by
  unfold tree_50
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_47
  · exact tree_ok_49
private theorem tree_ok_51 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (24, true, 504889137), (70, true, 467646591), (42, true, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_51 = true := by
  unfold tree_51
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_7_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_4_ok
private theorem tree_ok_52 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, true, 504889137), (70, true, 467646591), (42, true, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_52 = true := by
  unfold tree_52
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_51
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_12_ok
private theorem tree_ok_53 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (24, false, 504889137), (70, true, 467646591), (42, true, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_53 = true := by
  unfold tree_53
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_8_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_13_ok
private theorem tree_ok_54 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 504889137), (70, true, 467646591), (42, true, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_54 = true := by
  unfold tree_54
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_53
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_9_ok
private theorem tree_ok_55 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (42, true, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_55 = true := by
  unfold tree_55
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_52
  · exact tree_ok_54
private theorem tree_ok_56 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (70, false, 467646591), (42, true, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_56 = true := by
  unfold tree_56
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_5_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_10_ok
private theorem tree_ok_57 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (42, true, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_57 = true := by
  unfold tree_57
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_56
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_14_ok
private theorem tree_ok_58 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_58 = true := by
  unfold tree_58
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_55
  · exact tree_ok_57
private theorem tree_ok_59 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, true, 490311803), (70, true, 467646591), (42, false, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_59 = true := by
  unfold tree_59
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_11_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_10_ok
private theorem tree_ok_60 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, false, 490311803), (70, true, 467646591), (42, false, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_60 = true := by
  unfold tree_60
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_6_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_8_ok
private theorem tree_ok_61 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (42, false, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_61 = true := by
  unfold tree_61
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_59
  · exact tree_ok_60
private theorem tree_ok_62 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (42, false, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_62 = true := by
  unfold tree_62
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_11_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_9_ok
private theorem tree_ok_63 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, false, 488420072), (67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_63 = true := by
  unfold tree_63
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_61
  · exact tree_ok_62
private theorem tree_ok_64 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_64 = true := by
  unfold tree_64
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_58
  · exact tree_ok_63
private theorem tree_ok_65 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, true, 441047211), (43, true, 487328942), (67, false, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_65 = true := by
  unfold tree_65
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_12_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_13_ok
private theorem tree_ok_66 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, false, 441047211), (43, true, 487328942), (67, false, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_66 = true := by
  unfold tree_66
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_12_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_11_ok
private theorem tree_ok_67 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, true, 487328942), (67, false, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_67 = true := by
  unfold tree_67
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_65
  · exact tree_ok_66
private theorem tree_ok_68 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, false, 487328942), (67, false, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_68 = true := by
  unfold tree_68
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_7_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_13_ok
private theorem tree_ok_69 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_69 = true := by
  unfold tree_69
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_67
  · exact tree_ok_68
private theorem tree_ok_70 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, true, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_70 = true := by
  unfold tree_70
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_64
  · exact tree_ok_69
private theorem tree_ok_71 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, true, 504836029), (70, true, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_71 = true := by
  unfold tree_71
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_12_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_10_ok
private theorem tree_ok_72 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (24, false, 504836029), (70, true, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_72 = true := by
  unfold tree_72
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_11_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_12_ok
private theorem tree_ok_73 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 504836029), (70, true, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_73 = true := by
  unfold tree_73
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_72
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_14_ok
private theorem tree_ok_74 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_74 = true := by
  unfold tree_74
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_71
  · exact tree_ok_73
private theorem tree_ok_75 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (70, false, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_75 = true := by
  unfold tree_75
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_8_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_14_ok
private theorem tree_ok_76 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_76 = true := by
  unfold tree_76
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_75
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_13_ok
private theorem tree_ok_77 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_77 = true := by
  unfold tree_77
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_74
  · exact tree_ok_76
private theorem tree_ok_78 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (70, true, 467646591), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_78 = true := by
  unfold tree_78
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_15_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_13_ok
private theorem tree_ok_79 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, false, 486271360), (70, true, 467646591), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_79 = true := by
  unfold tree_79
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_16_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_14_ok
private theorem tree_ok_80 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_80 = true := by
  unfold tree_80
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_78
  · exact tree_ok_79
private theorem tree_ok_81 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (70, false, 467646591), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_81 = true := by
  unfold tree_81
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_15_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_15_ok
private theorem tree_ok_82 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_82 = true := by
  unfold tree_82
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_81
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_17_ok
private theorem tree_ok_83 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491325056), (67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_83 = true := by
  unfold tree_83
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_80
  · exact tree_ok_82
private theorem tree_ok_84 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_84 = true := by
  unfold tree_84
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_77
  · exact tree_ok_83
private theorem tree_ok_85 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (84, true, 441047211), (67, false, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_85 = true := by
  unfold tree_85
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_14_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_18_ok
private theorem tree_ok_86 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, true, 441047211), (67, false, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_86 = true := by
  unfold tree_86
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_85
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_15_ok
private theorem tree_ok_87 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (84, false, 441047211), (67, false, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_87 = true := by
  unfold tree_87
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_9_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_10_ok
private theorem tree_ok_88 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, false, 441047211), (67, false, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_88 = true := by
  unfold tree_88
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_87
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_15_ok
private theorem tree_ok_89 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_89 = true := by
  unfold tree_89
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_86
  · exact tree_ok_88
private theorem tree_ok_90 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_90 = true := by
  unfold tree_90
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_84
  · exact tree_ok_89
private theorem tree_ok_91 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(72, true, 467001979), (70, true, 467646591), (36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_91 = true := by
  unfold tree_91
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_16_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_16_ok
private theorem tree_ok_92 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_92 = true := by
  unfold tree_92
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_91
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_16_ok
private theorem tree_ok_93 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_93 = true := by
  unfold tree_93
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_17_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_16_ok
private theorem tree_ok_94 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491215783), (67, true, 472883402), (42, false, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_94 = true := by
  unfold tree_94
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_92
  · exact tree_ok_93
private theorem tree_ok_95 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (36, false, 491215783), (67, true, 472883402), (42, false, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_95 = true := by
  unfold tree_95
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_19_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_18_ok
private theorem tree_ok_96 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491215783), (67, true, 472883402), (42, false, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_96 = true := by
  unfold tree_96
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_95
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_17_ok
private theorem tree_ok_97 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (42, false, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_97 = true := by
  unfold tree_97
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_94
  · exact tree_ok_96
private theorem tree_ok_98 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (42, false, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_98 = true := by
  unfold tree_98
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_11_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_17_ok
private theorem tree_ok_99 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, false, 488420072), (30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_99 = true := by
  unfold tree_99
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_97
  · exact tree_ok_98
private theorem tree_ok_100 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, false, 499086789), (102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_100 = true := by
  unfold tree_100
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_90
  · exact tree_ok_99
private theorem tree_ok_101 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_101 = true := by
  unfold tree_101
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_70
  · exact tree_ok_100
private theorem tree_ok_102 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, true, 499086789), (102, false, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_102 = true := by
  unfold tree_102
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_19_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_20_ok
private theorem tree_ok_103 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, false, 499086789), (102, false, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_103 = true := by
  unfold tree_103
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_18_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_20_ok
private theorem tree_ok_104 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 446333592), (31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_104 = true := by
  unfold tree_104
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_102
  · exact tree_ok_103
private theorem tree_ok_105 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, false, 496950686), (63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_105 = true := by
  unfold tree_105
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_101
  · exact tree_ok_104
private theorem tree_ok_106 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467626690), (28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_106 = true := by
  unfold tree_106
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_50
  · exact tree_ok_105
private theorem tree_ok_107 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(28, true, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_107 = true := by
  unfold tree_107
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_106
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_19_ok
private theorem tree_ok_108 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (71, true, 468306473), (36, true, 491325056), (69, true, 471261100), (67, true, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_108 = true := by
  unfold tree_108
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_17_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_12_ok
private theorem tree_ok_109 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(71, true, 468306473), (36, true, 491325056), (69, true, 471261100), (67, true, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_109 = true := by
  unfold tree_109
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_108
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_18_ok
private theorem tree_ok_110 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491325056), (69, true, 471261100), (67, true, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_110 = true := by
  unfold tree_110
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_109
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_18_ok
private theorem tree_ok_111 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(71, true, 468306473), (36, false, 491325056), (69, true, 471261100), (67, true, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_111 = true := by
  unfold tree_111
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_13_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_19_ok
private theorem tree_ok_112 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491325056), (69, true, 471261100), (67, true, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_112 = true := by
  unfold tree_112
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_111
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_21_ok
private theorem tree_ok_113 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(69, true, 471261100), (67, true, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_113 = true := by
  unfold tree_113
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_110
  · exact tree_ok_112
private theorem tree_ok_114 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(69, false, 471261100), (67, true, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_114 = true := by
  unfold tree_114
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_20_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_21_ok
private theorem tree_ok_115 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_115 = true := by
  unfold tree_115
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_113
  · exact tree_ok_114
private theorem tree_ok_116 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, true, 441047211), (67, false, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_116 = true := by
  unfold tree_116
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_19_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_22_ok
private theorem tree_ok_117 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, false, 441047211), (67, false, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_117 = true := by
  unfold tree_117
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_21_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_22_ok
private theorem tree_ok_118 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_118 = true := by
  unfold tree_118
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_116
  · exact tree_ok_117
private theorem tree_ok_119 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_119 = true := by
  unfold tree_119
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_115
  · exact tree_ok_118
private theorem tree_ok_120 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(71, true, 468306473), (36, true, 491215783), (69, true, 471261100), (67, true, 472883402), (42, false, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_120 = true := by
  unfold tree_120
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_20_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_14_ok
private theorem tree_ok_121 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491215783), (69, true, 471261100), (67, true, 472883402), (42, false, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_121 = true := by
  unfold tree_121
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_120
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_15_ok
private theorem tree_ok_122 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491215783), (69, true, 471261100), (67, true, 472883402), (42, false, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_122 = true := by
  unfold tree_122
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_23_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_21_ok
private theorem tree_ok_123 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(69, true, 471261100), (67, true, 472883402), (42, false, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_123 = true := by
  unfold tree_123
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_121
  · exact tree_ok_122
private theorem tree_ok_124 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (42, false, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_124 = true := by
  unfold tree_124
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_123
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_16_ok
private theorem tree_ok_125 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (42, false, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_125 = true := by
  unfold tree_125
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_22_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_23_ok
private theorem tree_ok_126 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, false, 488420072), (32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_126 = true := by
  unfold tree_126
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_124
  · exact tree_ok_125
private theorem tree_ok_127 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, true, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_127 = true := by
  unfold tree_127
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_119
  · exact tree_ok_126
private theorem tree_ok_128 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (70, true, 469691683), (36, true, 491413452), (42, true, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_128 = true := by
  unfold tree_128
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_22_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_17_ok
private theorem tree_ok_129 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 469691683), (36, true, 491413452), (42, true, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_129 = true := by
  unfold tree_129
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_128
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_23_ok
private theorem tree_ok_130 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491413452), (42, true, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_130 = true := by
  unfold tree_130
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_129
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_24_ok
private theorem tree_ok_131 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (70, true, 469691683), (36, false, 491413452), (42, true, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_131 = true := by
  unfold tree_131
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_24_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_24_ok
private theorem tree_ok_132 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 469691683), (36, false, 491413452), (42, true, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_132 = true := by
  unfold tree_132
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_131
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_25_ok
private theorem tree_ok_133 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491413452), (42, true, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_133 = true := by
  unfold tree_133
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_132
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_25_ok
private theorem tree_ok_134 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_134 = true := by
  unfold tree_134
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_130
  · exact tree_ok_133
private theorem tree_ok_135 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491304178), (70, true, 469691683), (42, false, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_135 = true := by
  unfold tree_135
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_18_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_25_ok
private theorem tree_ok_136 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491304178), (70, true, 469691683), (42, false, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_136 = true := by
  unfold tree_136
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_23_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_24_ok
private theorem tree_ok_137 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 469691683), (42, false, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_137 = true := by
  unfold tree_137
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_135
  · exact tree_ok_136
private theorem tree_ok_138 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, false, 488420072), (68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_138 = true := by
  unfold tree_138
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_137
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_25_ok
private theorem tree_ok_139 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(68, true, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_139 = true := by
  unfold tree_139
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_134
  · exact tree_ok_138
private theorem tree_ok_140 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (68, false, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_140 = true := by
  unfold tree_140
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_19_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_20_ok
private theorem tree_ok_141 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(68, false, 472925363), (66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_141 = true := by
  unfold tree_141
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_140
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_26_ok
private theorem tree_ok_142 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(66, true, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_142 = true := by
  unfold tree_142
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_139
  · exact tree_ok_141
private theorem tree_ok_143 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (66, false, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_143 = true := by
  unfold tree_143
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_27_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_20_ok
private theorem tree_ok_144 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(66, false, 476634607), (32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_144 = true := by
  unfold tree_144
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_143
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_26_ok
private theorem tree_ok_145 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, false, 496031516), (102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_145 = true := by
  unfold tree_145
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_142
  · exact tree_ok_144
private theorem tree_ok_146 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_146 = true := by
  unfold tree_146
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_127
  · exact tree_ok_145
private theorem tree_ok_147 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 446333592), (25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_147 = true := by
  unfold tree_147
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_26_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_26_ok
private theorem tree_ok_148 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, true, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_148 = true := by
  unfold tree_148
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_146
  · exact tree_ok_147
private theorem tree_ok_149 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491325056), (23, true, 507667010), (69, true, 471261100), (42, true, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_149 = true := by
  unfold tree_149
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_21_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_21_ok
private theorem tree_ok_150 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491325056), (23, true, 507667010), (69, true, 471261100), (42, true, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_150 = true := by
  unfold tree_150
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_27_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_28_ok
private theorem tree_ok_151 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, true, 507667010), (69, true, 471261100), (42, true, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_151 = true := by
  unfold tree_151
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_149
  · exact tree_ok_150
private theorem tree_ok_152 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(44, true, 486271360), (23, false, 507667010), (69, true, 471261100), (42, true, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_152 = true := by
  unfold tree_152
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_22_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_27_ok
private theorem tree_ok_153 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, false, 507667010), (69, true, 471261100), (42, true, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_153 = true := by
  unfold tree_153
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_152
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_27_ok
private theorem tree_ok_154 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(69, true, 471261100), (42, true, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_154 = true := by
  unfold tree_154
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_151
  · exact tree_ok_153
private theorem tree_ok_155 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(69, false, 471261100), (42, true, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_155 = true := by
  unfold tree_155
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_23_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_22_ok
private theorem tree_ok_156 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_156 = true := by
  unfold tree_156
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_154
  · exact tree_ok_155
private theorem tree_ok_157 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, true, 507579840), (69, true, 471261100), (42, false, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_157 = true := by
  unfold tree_157
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_28_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_23_ok
private theorem tree_ok_158 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, false, 507579840), (69, true, 471261100), (42, false, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_158 = true := by
  unfold tree_158
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_24_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_25_ok
private theorem tree_ok_159 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(69, true, 471261100), (42, false, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_159 = true := by
  unfold tree_159
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_157
  · exact tree_ok_158
private theorem tree_ok_160 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, false, 488420072), (67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_160 = true := by
  unfold tree_160
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_159
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_29_ok
private theorem tree_ok_161 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_161 = true := by
  unfold tree_161
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_156
  · exact tree_ok_160
private theorem tree_ok_162 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, true, 487328942), (67, false, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_162 = true := by
  unfold tree_162
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_29_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_30_ok
private theorem tree_ok_163 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, false, 487328942), (67, false, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_163 = true := by
  unfold tree_163
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_24_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_30_ok
private theorem tree_ok_164 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_164 = true := by
  unfold tree_164
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_162
  · exact tree_ok_163
private theorem tree_ok_165 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, true, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_165 = true := by
  unfold tree_165
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_161
  · exact tree_ok_164
private theorem tree_ok_166 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(71, true, 468306473), (69, true, 471261100), (67, true, 472883402), (42, true, 488420072), (23, true, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_166 = true := by
  unfold tree_166
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_31_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_26_ok
private theorem tree_ok_167 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(69, true, 471261100), (67, true, 472883402), (42, true, 488420072), (23, true, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_167 = true := by
  unfold tree_167
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_166
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_28_ok
private theorem tree_ok_168 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (42, true, 488420072), (23, true, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_168 = true := by
  unfold tree_168
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_167
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_29_ok
private theorem tree_ok_169 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (23, true, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_169 = true := by
  unfold tree_169
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_168
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_27_ok
private theorem tree_ok_170 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(69, true, 471261100), (67, true, 472883402), (42, false, 488420072), (23, true, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_170 = true := by
  unfold tree_170
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_32_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_28_ok
private theorem tree_ok_171 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (42, false, 488420072), (23, true, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_171 = true := by
  unfold tree_171
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_170
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_28_ok
private theorem tree_ok_172 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, false, 488420072), (23, true, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_172 = true := by
  unfold tree_172
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_171
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_29_ok
private theorem tree_ok_173 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, true, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_173 = true := by
  unfold tree_173
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_169
  · exact tree_ok_172
private theorem tree_ok_174 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (36, true, 491525351), (42, true, 488420072), (67, true, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_174 = true := by
  unfold tree_174
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_25_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_33_ok
private theorem tree_ok_175 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491525351), (42, true, 488420072), (67, true, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_175 = true := by
  unfold tree_175
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_174
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_29_ok
private theorem tree_ok_176 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(21, true, 512253631), (36, false, 491525351), (42, true, 488420072), (67, true, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_176 = true := by
  unfold tree_176
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_26_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_30_ok
private theorem tree_ok_177 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(21, false, 512253631), (36, false, 491525351), (42, true, 488420072), (67, true, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_177 = true := by
  unfold tree_177
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_30_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_31_ok
private theorem tree_ok_178 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491525351), (42, true, 488420072), (67, true, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_178 = true := by
  unfold tree_178
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_176
  · exact tree_ok_177
private theorem tree_ok_179 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (67, true, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_179 = true := by
  unfold tree_179
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_175
  · exact tree_ok_178
private theorem tree_ok_180 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, true, 491416078), (42, false, 488420072), (67, true, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_180 = true := by
  unfold tree_180
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_32_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_30_ok
private theorem tree_ok_181 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(36, false, 491416078), (42, false, 488420072), (67, true, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_181 = true := by
  unfold tree_181
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_27_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_28_ok
private theorem tree_ok_182 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, false, 488420072), (67, true, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_182 = true := by
  unfold tree_182
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_180
  · exact tree_ok_181
private theorem tree_ok_183 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_183 = true := by
  unfold tree_183
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_179
  · exact tree_ok_182
private theorem tree_ok_184 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_184 = true := by
  unfold tree_184
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_31_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_31_ok
private theorem tree_ok_185 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, false, 509876556), (32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_185 = true := by
  unfold tree_185
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_183
  · exact tree_ok_184
private theorem tree_ok_186 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, false, 496670943), (102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_186 = true := by
  unfold tree_186
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_173
  · exact tree_ok_185
private theorem tree_ok_187 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_187 = true := by
  unfold tree_187
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_165
  · exact tree_ok_186
private theorem tree_ok_188 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 446333592), (25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_188 = true := by
  unfold tree_188
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_32_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_31_ok
private theorem tree_ok_189 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, false, 505918446), (63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_189 = true := by
  unfold tree_189
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_187
  · exact tree_ok_188
private theorem tree_ok_190 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467626690), (28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_190 = true := by
  unfold tree_190
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_148
  · exact tree_ok_189
private theorem tree_ok_191 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(28, false, 502329392), (40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_191 = true := by
  unfold tree_191
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_190
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_34_ok
private theorem tree_ok_192 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(40, true, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_192 = true := by
  unfold tree_192
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_107
  · exact tree_ok_191
private theorem tree_ok_193 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (33, true, 493678257), (67, true, 472883402), (31, true, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_193 = true := by
  unfold tree_193
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_33_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_32_ok
private theorem tree_ok_194 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, true, 493678257), (67, true, 472883402), (31, true, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_194 = true := by
  unfold tree_194
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_193
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_35_ok
private theorem tree_ok_195 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (33, false, 493678257), (67, true, 472883402), (31, true, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_195 = true := by
  unfold tree_195
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_33_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_29_ok
private theorem tree_ok_196 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, false, 493678257), (67, true, 472883402), (31, true, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_196 = true := by
  unfold tree_196
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_195
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_34_ok
private theorem tree_ok_197 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (31, true, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_197 = true := by
  unfold tree_197
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_194
  · exact tree_ok_196
private theorem tree_ok_198 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (31, true, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_198 = true := by
  unfold tree_198
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_30_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_35_ok
private theorem tree_ok_199 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, true, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_199 = true := by
  unfold tree_199
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_197
  · exact tree_ok_198
private theorem tree_ok_200 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, true, 504541258), (68, true, 469519419), (30, true, 498916810), (31, false, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_200 = true := by
  unfold tree_200
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_36_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_34_ok
private theorem tree_ok_201 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 504541258), (68, true, 469519419), (30, true, 498916810), (31, false, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_201 = true := by
  unfold tree_201
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_36_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_31_ok
private theorem tree_ok_202 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(68, true, 469519419), (30, true, 498916810), (31, false, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_202 = true := by
  unfold tree_202
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_200
  · exact tree_ok_201
private theorem tree_ok_203 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(68, false, 469519419), (30, true, 498916810), (31, false, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_203 = true := by
  unfold tree_203
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_32_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_32_ok
private theorem tree_ok_204 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, true, 498916810), (31, false, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_204 = true := by
  unfold tree_204
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_202
  · exact tree_ok_203
private theorem tree_ok_205 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (67, true, 472883402), (30, false, 498916810), (31, false, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_205 = true := by
  unfold tree_205
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_33_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_33_ok
private theorem tree_ok_206 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (67, true, 472883402), (30, false, 498916810), (31, false, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_206 = true := by
  unfold tree_206
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_33_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_37_ok
private theorem tree_ok_207 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (30, false, 498916810), (31, false, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_207 = true := by
  unfold tree_207
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_205
  · exact tree_ok_206
private theorem tree_ok_208 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, false, 498916810), (31, false, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_208 = true := by
  unfold tree_208
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_207
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_34_ok
private theorem tree_ok_209 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, false, 496632491), (102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_209 = true := by
  unfold tree_209
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_204
  · exact tree_ok_208
private theorem tree_ok_210 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_210 = true := by
  unfold tree_210
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_199
  · exact tree_ok_209
private theorem tree_ok_211 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(38, true, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_211 = true := by
  unfold tree_211
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_210
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_34_ok
private theorem tree_ok_212 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, true, 493220414), (67, true, 472883402), (37, true, 495663626), (31, true, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_212 = true := by
  unfold tree_212
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_34_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_37_ok
private theorem tree_ok_213 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, false, 493220414), (67, true, 472883402), (37, true, 495663626), (31, true, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_213 = true := by
  unfold tree_213
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_35_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_35_ok
private theorem tree_ok_214 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (37, true, 495663626), (31, true, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_214 = true := by
  unfold tree_214
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_212
  · exact tree_ok_213
private theorem tree_ok_215 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, true, 495663626), (31, true, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_215 = true := by
  unfold tree_215
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_214
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_35_ok
private theorem tree_ok_216 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(71, true, 468306473), (69, true, 471261100), (67, true, 472883402), (37, false, 495663626), (31, true, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_216 = true := by
  unfold tree_216
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_36_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_38_ok
private theorem tree_ok_217 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(69, true, 471261100), (67, true, 472883402), (37, false, 495663626), (31, true, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_217 = true := by
  unfold tree_217
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_216
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_36_ok
private theorem tree_ok_218 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (37, false, 495663626), (31, true, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_218 = true := by
  unfold tree_218
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_217
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_37_ok
private theorem tree_ok_219 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, false, 495663626), (31, true, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_219 = true := by
  unfold tree_219
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_218
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_38_ok
private theorem tree_ok_220 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, true, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_220 = true := by
  unfold tree_220
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_215
  · exact tree_ok_219
private theorem tree_ok_221 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (67, true, 472883402), (37, true, 495935807), (31, false, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_221 = true := by
  unfold tree_221
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_36_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_37_ok
private theorem tree_ok_222 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (37, true, 495935807), (31, false, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_222 = true := by
  unfold tree_222
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_221
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_38_ok
private theorem tree_ok_223 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, true, 495935807), (31, false, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_223 = true := by
  unfold tree_223
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_222
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_37_ok
private theorem tree_ok_224 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (30, true, 498452610), (37, false, 495935807), (31, false, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_224 = true := by
  unfold tree_224
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_38_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_35_ok
private theorem tree_ok_225 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, true, 498452610), (37, false, 495935807), (31, false, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_225 = true := by
  unfold tree_225
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_224
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_39_ok
private theorem tree_ok_226 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (30, false, 498452610), (37, false, 495935807), (31, false, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_226 = true := by
  unfold tree_226
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_38_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_36_ok
private theorem tree_ok_227 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, false, 498452610), (37, false, 495935807), (31, false, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_227 = true := by
  unfold tree_227
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_226
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_37_ok
private theorem tree_ok_228 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, false, 495935807), (31, false, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_228 = true := by
  unfold tree_228
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_225
  · exact tree_ok_227
private theorem tree_ok_229 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, false, 496367760), (102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_229 = true := by
  unfold tree_229
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_223
  · exact tree_ok_228
private theorem tree_ok_230 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_230 = true := by
  unfold tree_230
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_220
  · exact tree_ok_229
private theorem tree_ok_231 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(38, false, 492558728), (28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_231 = true := by
  unfold tree_231
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_230
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_39_ok
private theorem tree_ok_232 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(28, true, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_232 = true := by
  unfold tree_232
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_211
  · exact tree_ok_231
private theorem tree_ok_233 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, true, 495781315), (70, true, 467646591), (67, true, 472883402), (102, true, 446333592), (26, true, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_233 = true := by
  unfold tree_233
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_40_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_39_ok
private theorem tree_ok_234 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, false, 495781315), (70, true, 467646591), (67, true, 472883402), (102, true, 446333592), (26, true, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_234 = true := by
  unfold tree_234
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_41_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_40_ok
private theorem tree_ok_235 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (67, true, 472883402), (102, true, 446333592), (26, true, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_235 = true := by
  unfold tree_235
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_233
  · exact tree_ok_234
private theorem tree_ok_236 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, false, 467646591), (67, true, 472883402), (102, true, 446333592), (26, true, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_236 = true := by
  unfold tree_236
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_39_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_40_ok
private theorem tree_ok_237 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (102, true, 446333592), (26, true, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_237 = true := by
  unfold tree_237
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_235
  · exact tree_ok_236
private theorem tree_ok_238 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (102, true, 446333592), (26, true, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_238 = true := by
  unfold tree_238
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_41_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_39_ok
private theorem tree_ok_239 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (26, true, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_239 = true := by
  unfold tree_239
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_237
  · exact tree_ok_238
private theorem tree_ok_240 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(26, true, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_240 = true := by
  unfold tree_240
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_239
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_42_ok
private theorem tree_ok_241 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, true, 505694260), (67, true, 472883402), (32, true, 496458908), (102, true, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_241 = true := by
  unfold tree_241
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_40_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_38_ok
private theorem tree_ok_242 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 505694260), (67, true, 472883402), (32, true, 496458908), (102, true, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_242 = true := by
  unfold tree_242
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_39_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_43_ok
private theorem tree_ok_243 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (32, true, 496458908), (102, true, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_243 = true := by
  unfold tree_243
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_241
  · exact tree_ok_242
private theorem tree_ok_244 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, true, 496458908), (102, true, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_244 = true := by
  unfold tree_244
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_243
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_41_ok
private theorem tree_ok_245 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (24, true, 507884238), (32, false, 496458908), (102, true, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_245 = true := by
  unfold tree_245
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_44_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_45_ok
private theorem tree_ok_246 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, true, 507884238), (32, false, 496458908), (102, true, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_246 = true := by
  unfold tree_246
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_245
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_42_ok
private theorem tree_ok_247 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (24, false, 507884238), (32, false, 496458908), (102, true, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_247 = true := by
  unfold tree_247
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_41_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_40_ok
private theorem tree_ok_248 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 507884238), (32, false, 496458908), (102, true, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_248 = true := by
  unfold tree_248
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_247
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_46_ok
private theorem tree_ok_249 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, false, 496458908), (102, true, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_249 = true := by
  unfold tree_249
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_246
  · exact tree_ok_248
private theorem tree_ok_250 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_250 = true := by
  unfold tree_250
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_244
  · exact tree_ok_249
private theorem tree_ok_251 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 438448259), (26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_251 = true := by
  unfold tree_251
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_40_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_43_ok
private theorem tree_ok_252 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(26, false, 505133274), (38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_252 = true := by
  unfold tree_252
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_250
  · exact tree_ok_251
private theorem tree_ok_253 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(38, true, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_253 = true := by
  unfold tree_253
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_240
  · exact tree_ok_252
private theorem tree_ok_254 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, true, 493546311), (67, true, 472883402), (102, true, 438448259), (32, true, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_254 = true := by
  unfold tree_254
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_41_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_42_ok
private theorem tree_ok_255 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(26, false, 502160139), (37, false, 493546311), (67, true, 472883402), (102, true, 438448259), (32, true, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_255 = true := by
  unfold tree_255
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_45_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_41_ok
private theorem tree_ok_256 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, false, 493546311), (67, true, 472883402), (102, true, 438448259), (32, true, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_256 = true := by
  unfold tree_256
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_44_ok
  · exact tree_ok_255
private theorem tree_ok_257 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (102, true, 438448259), (32, true, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_257 = true := by
  unfold tree_257
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_254
  · exact tree_ok_256
private theorem tree_ok_258 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (102, true, 438448259), (32, true, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_258 = true := by
  unfold tree_258
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_42_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_42_ok
private theorem tree_ok_259 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 438448259), (32, true, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_259 = true := by
  unfold tree_259
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_257
  · exact tree_ok_258
private theorem tree_ok_260 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, true, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_260 = true := by
  unfold tree_260
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_259
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_46_ok
private theorem tree_ok_261 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, true, 493546311), (26, true, 504998687), (102, true, 446333592), (32, false, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_261 = true := by
  unfold tree_261
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_47_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_48_ok
private theorem tree_ok_262 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, false, 493546311), (26, true, 504998687), (102, true, 446333592), (32, false, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_262 = true := by
  unfold tree_262
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_42_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_49_ok
private theorem tree_ok_263 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(26, true, 504998687), (102, true, 446333592), (32, false, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_263 = true := by
  unfold tree_263
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_261
  · exact tree_ok_262
private theorem tree_ok_264 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 507545825), (37, true, 493546311), (26, false, 504998687), (102, true, 446333592), (32, false, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_264 = true := by
  unfold tree_264
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_43_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_43_ok
private theorem tree_ok_265 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, true, 493546311), (26, false, 504998687), (102, true, 446333592), (32, false, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_265 = true := by
  unfold tree_265
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_43_ok
  · exact tree_ok_264
private theorem tree_ok_266 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 507706146), (37, false, 493546311), (26, false, 504998687), (102, true, 446333592), (32, false, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_266 = true := by
  unfold tree_266
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_44_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_45_ok
private theorem tree_ok_267 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, false, 493546311), (26, false, 504998687), (102, true, 446333592), (32, false, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_267 = true := by
  unfold tree_267
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_43_ok
  · exact tree_ok_266
private theorem tree_ok_268 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(26, false, 504998687), (102, true, 446333592), (32, false, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_268 = true := by
  unfold tree_268
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_265
  · exact tree_ok_267
private theorem tree_ok_269 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (32, false, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_269 = true := by
  unfold tree_269
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_263
  · exact tree_ok_268
private theorem tree_ok_270 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, false, 496362309), (38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_270 = true := by
  unfold tree_270
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_269
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_44_ok
private theorem tree_ok_271 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(38, false, 492558728), (28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_271 = true := by
  unfold tree_271
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_260
  · exact tree_ok_270
private theorem tree_ok_272 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(28, false, 502159764), (63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_272 = true := by
  unfold tree_272
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_253
  · exact tree_ok_271
private theorem tree_ok_273 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467626690), (40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_273 = true := by
  unfold tree_273
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_232
  · exact tree_ok_272
private theorem tree_ok_274 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(40, false, 493295937), (35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_274 = true := by
  unfold tree_274
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_273
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_44_ok
private theorem tree_ok_275 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(35, true, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_275 = true := by
  unfold tree_275
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_192
  · exact tree_ok_274
private theorem tree_ok_276 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(70, true, 467646591), (43, true, 487328942), (67, true, 472883402), (29, true, 498644671), (41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_276 = true := by
  unfold tree_276
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_46_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_47_ok
private theorem tree_ok_277 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, true, 487328942), (67, true, 472883402), (29, true, 498644671), (41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_277 = true := by
  unfold tree_277
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_276
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_50_ok
private theorem tree_ok_278 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, false, 487328942), (67, true, 472883402), (29, true, 498644671), (41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_278 = true := by
  unfold tree_278
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_47_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_51_ok
private theorem tree_ok_279 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (29, true, 498644671), (41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_279 = true := by
  unfold tree_279
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_277
  · exact tree_ok_278
private theorem tree_ok_280 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (29, true, 498644671), (41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_280 = true := by
  unfold tree_280
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_45_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_46_ok
private theorem tree_ok_281 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(29, true, 498644671), (41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_281 = true := by
  unfold tree_281
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_279
  · exact tree_ok_280
private theorem tree_ok_282 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, true, 487328942), (67, true, 472883402), (29, false, 498644671), (41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_282 = true := by
  unfold tree_282
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_44_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_48_ok
private theorem tree_ok_283 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, false, 487328942), (67, true, 472883402), (29, false, 498644671), (41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_283 = true := by
  unfold tree_283
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_47_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_45_ok
private theorem tree_ok_284 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (29, false, 498644671), (41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_284 = true := by
  unfold tree_284
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_282
  · exact tree_ok_283
private theorem tree_ok_285 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(29, false, 498644671), (41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_285 = true := by
  unfold tree_285
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_284
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_52_ok
private theorem tree_ok_286 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_286 = true := by
  unfold tree_286
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_281
  · exact tree_ok_285
private theorem tree_ok_287 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(40, true, 494233963), (30, true, 496570825), (67, true, 472883402), (41, false, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_287 = true := by
  unfold tree_287
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_48_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_49_ok
private theorem tree_ok_288 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, true, 496570825), (67, true, 472883402), (41, false, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_288 = true := by
  unfold tree_288
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_287
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_48_ok
private theorem tree_ok_289 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(40, true, 490954057), (30, false, 496570825), (67, true, 472883402), (41, false, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_289 = true := by
  unfold tree_289
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_45_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_49_ok
private theorem tree_ok_290 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(40, false, 490954057), (30, false, 496570825), (67, true, 472883402), (41, false, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_290 = true := by
  unfold tree_290
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_46_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_50_ok
private theorem tree_ok_291 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, false, 496570825), (67, true, 472883402), (41, false, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_291 = true := by
  unfold tree_291
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_289
  · exact tree_ok_290
private theorem tree_ok_292 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (41, false, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_292 = true := by
  unfold tree_292
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_288
  · exact tree_ok_291
private theorem tree_ok_293 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (41, false, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_293 = true := by
  unfold tree_293
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_49_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_51_ok
private theorem tree_ok_294 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 489542597), (34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_294 = true := by
  unfold tree_294
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_292
  · exact tree_ok_293
private theorem tree_ok_295 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(34, true, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_295 = true := by
  unfold tree_295
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_286
  · exact tree_ok_294
private theorem tree_ok_296 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, true, 495257976), (67, true, 472883402), (42, true, 488420072), (29, true, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_296 = true := by
  unfold tree_296
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_53_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_47_ok
private theorem tree_ok_297 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, false, 495257976), (67, true, 472883402), (42, true, 488420072), (29, true, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_297 = true := by
  unfold tree_297
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_50_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_48_ok
private theorem tree_ok_298 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (42, true, 488420072), (29, true, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_298 = true := by
  unfold tree_298
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_296
  · exact tree_ok_297
private theorem tree_ok_299 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, true, 488420072), (29, true, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_299 = true := by
  unfold tree_299
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_298
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_49_ok
private theorem tree_ok_300 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (41, true, 491822535), (42, false, 488420072), (29, true, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_300 = true := by
  unfold tree_300
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_54_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_55_ok
private theorem tree_ok_301 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 491822535), (42, false, 488420072), (29, true, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_301 = true := by
  unfold tree_301
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_300
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_51_ok
private theorem tree_ok_302 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (41, false, 491822535), (42, false, 488420072), (29, true, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_302 = true := by
  unfold tree_302
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_50_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_56_ok
private theorem tree_ok_303 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 491822535), (42, false, 488420072), (29, true, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_303 = true := by
  unfold tree_303
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_302
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_51_ok
private theorem tree_ok_304 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(42, false, 488420072), (29, true, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_304 = true := by
  unfold tree_304
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_301
  · exact tree_ok_303
private theorem tree_ok_305 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(29, true, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_305 = true := by
  unfold tree_305
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_299
  · exact tree_ok_304
private theorem tree_ok_306 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, true, 487328942), (67, true, 472883402), (33, true, 495078717), (41, true, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_306 = true := by
  unfold tree_306
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_46_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_50_ok
private theorem tree_ok_307 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (33, true, 495078717), (41, true, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_307 = true := by
  unfold tree_307
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_306
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_52_ok
private theorem tree_ok_308 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, true, 495078717), (41, true, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_308 = true := by
  unfold tree_308
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_307
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_57_ok
private theorem tree_ok_309 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, true, 487328942), (67, true, 472883402), (33, false, 495078717), (41, true, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_309 = true := by
  unfold tree_309
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_58_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_53_ok
private theorem tree_ok_310 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (33, false, 495078717), (41, true, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_310 = true := by
  unfold tree_310
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_309
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_47_ok
private theorem tree_ok_311 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, false, 495078717), (41, true, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_311 = true := by
  unfold tree_311
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_310
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_52_ok
private theorem tree_ok_312 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_312 = true := by
  unfold tree_312
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_308
  · exact tree_ok_311
private theorem tree_ok_313 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(40, true, 490954057), (67, true, 472883402), (41, false, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_313 = true := by
  unfold tree_313
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_48_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_49_ok
private theorem tree_ok_314 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(40, false, 490954057), (67, true, 472883402), (41, false, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_314 = true := by
  unfold tree_314
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_51_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_54_ok
private theorem tree_ok_315 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (41, false, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_315 = true := by
  unfold tree_315
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_313
  · exact tree_ok_314
private theorem tree_ok_316 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 489542597), (29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_316 = true := by
  unfold tree_316
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_315
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_50_ok
private theorem tree_ok_317 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(29, false, 497898021), (34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_317 = true := by
  unfold tree_317
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_312
  · exact tree_ok_316
private theorem tree_ok_318 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(34, false, 499117322), (102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_318 = true := by
  unfold tree_318
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_305
  · exact tree_ok_317
private theorem tree_ok_319 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_319 = true := by
  unfold tree_319
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_295
  · exact tree_ok_318
private theorem tree_ok_320 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 446333592), (27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_320 = true := by
  unfold tree_320
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_52_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_53_ok
private theorem tree_ok_321 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, true, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_321 = true := by
  unfold tree_321
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_319
  · exact tree_ok_320
private theorem tree_ok_322 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, true, 487328942), (67, true, 472883402), (25, true, 505685537), (41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_322 = true := by
  unfold tree_322
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_51_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_54_ok
private theorem tree_ok_323 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (25, true, 505685537), (41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_323 = true := by
  unfold tree_323
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_322
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_55_ok
private theorem tree_ok_324 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, true, 505685537), (41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_324 = true := by
  unfold tree_324
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_323
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_55_ok
private theorem tree_ok_325 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, true, 487328942), (67, true, 472883402), (23, true, 508709967), (25, false, 505685537), (41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_325 = true := by
  unfold tree_325
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_52_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_59_ok
private theorem tree_ok_326 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (23, true, 508709967), (25, false, 505685537), (41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_326 = true := by
  unfold tree_326
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_325
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_53_ok
private theorem tree_ok_327 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, true, 508709967), (25, false, 505685537), (41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_327 = true := by
  unfold tree_327
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_326
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_60_ok
private theorem tree_ok_328 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, true, 487328942), (67, true, 472883402), (23, false, 508709967), (25, false, 505685537), (41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_328 = true := by
  unfold tree_328
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_56_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_61_ok
private theorem tree_ok_329 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (23, false, 508709967), (25, false, 505685537), (41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_329 = true := by
  unfold tree_329
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_328
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_56_ok
private theorem tree_ok_330 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, false, 508709967), (25, false, 505685537), (41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_330 = true := by
  unfold tree_330
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_329
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_57_ok
private theorem tree_ok_331 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, false, 505685537), (41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_331 = true := by
  unfold tree_331
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_327
  · exact tree_ok_330
private theorem tree_ok_332 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_332 = true := by
  unfold tree_332
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_324
  · exact tree_ok_331
private theorem tree_ok_333 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(40, true, 490954057), (67, true, 472883402), (24, true, 506431795), (41, false, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_333 = true := by
  unfold tree_333
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_52_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_54_ok
private theorem tree_ok_334 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (24, true, 506431795), (41, false, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_334 = true := by
  unfold tree_334
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_333
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_55_ok
private theorem tree_ok_335 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, true, 506431795), (41, false, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_335 = true := by
  unfold tree_335
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_334
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_58_ok
private theorem tree_ok_336 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (24, false, 506431795), (41, false, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_336 = true := by
  unfold tree_336
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_53_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_62_ok
private theorem tree_ok_337 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 506431795), (41, false, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_337 = true := by
  unfold tree_337
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_336
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_63_ok
private theorem tree_ok_338 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 489542597), (34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_338 = true := by
  unfold tree_338
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_335
  · exact tree_ok_337
private theorem tree_ok_339 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(34, true, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_339 = true := by
  unfold tree_339
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_332
  · exact tree_ok_338
private theorem tree_ok_340 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (33, true, 495049821), (41, true, 489542597), (25, true, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_340 = true := by
  unfold tree_340
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_56_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_54_ok
private theorem tree_ok_341 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, true, 495049821), (41, true, 489542597), (25, true, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_341 = true := by
  unfold tree_341
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_340
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_53_ok
private theorem tree_ok_342 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (33, false, 495049821), (41, true, 489542597), (25, true, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_342 = true := by
  unfold tree_342
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_59_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_64_ok
private theorem tree_ok_343 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, false, 495049821), (41, true, 489542597), (25, true, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_343 = true := by
  unfold tree_343
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_342
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_57_ok
private theorem tree_ok_344 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489542597), (25, true, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_344 = true := by
  unfold tree_344
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_341
  · exact tree_ok_343
private theorem tree_ok_345 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (41, false, 489542597), (25, true, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_345 = true := by
  unfold tree_345
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_55_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_65_ok
private theorem tree_ok_346 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 489542597), (25, true, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_346 = true := by
  unfold tree_346
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_345
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_58_ok
private theorem tree_ok_347 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, true, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_347 = true := by
  unfold tree_347
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_344
  · exact tree_ok_346
private theorem tree_ok_348 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, false, 507682635), (67, true, 472883402), (33, true, 496090256), (41, true, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_348 = true := by
  unfold tree_348
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_57_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_54_ok
private theorem tree_ok_349 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (33, true, 496090256), (41, true, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_349 = true := by
  unfold tree_349
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_59_ok
  · exact tree_ok_348
private theorem tree_ok_350 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, true, 496090256), (41, true, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_350 = true := by
  unfold tree_350
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_349
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_56_ok
private theorem tree_ok_351 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, true, 508541726), (33, false, 496090256), (41, true, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_351 = true := by
  unfold tree_351
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_58_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_60_ok
private theorem tree_ok_352 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (23, false, 508541726), (33, false, 496090256), (41, true, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_352 = true := by
  unfold tree_352
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_55_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_57_ok
private theorem tree_ok_353 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, false, 508541726), (33, false, 496090256), (41, true, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_353 = true := by
  unfold tree_353
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_352
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_56_ok
private theorem tree_ok_354 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(33, false, 496090256), (41, true, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_354 = true := by
  unfold tree_354
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_351
  · exact tree_ok_353
private theorem tree_ok_355 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_355 = true := by
  unfold tree_355
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_350
  · exact tree_ok_354
private theorem tree_ok_356 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, true, 508387353), (41, false, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_356 = true := by
  unfold tree_356
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_60_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_61_ok
private theorem tree_ok_357 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (23, false, 508387353), (41, false, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_357 = true := by
  unfold tree_357
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_59_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_66_ok
private theorem tree_ok_358 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(23, false, 508387353), (41, false, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_358 = true := by
  unfold tree_358
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_357
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_60_ok
private theorem tree_ok_359 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 489542597), (25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_359 = true := by
  unfold tree_359
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_356
  · exact tree_ok_358
private theorem tree_ok_360 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, false, 505450681), (34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_360 = true := by
  unfold tree_360
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_355
  · exact tree_ok_359
private theorem tree_ok_361 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(34, false, 499259878), (102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_361 = true := by
  unfold tree_361
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_347
  · exact tree_ok_360
private theorem tree_ok_362 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_362 = true := by
  unfold tree_362
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_339
  · exact tree_ok_361
private theorem tree_ok_363 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(34, true, 499259878), (102, false, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_363 = true := by
  unfold tree_363
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_67_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_62_ok
private theorem tree_ok_364 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(34, false, 499259878), (102, false, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_364 = true := by
  unfold tree_364
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_58_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_61_ok
private theorem tree_ok_365 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 446333592), (27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_365 = true := by
  unfold tree_365
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_363
  · exact tree_ok_364
private theorem tree_ok_366 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, false, 502298935), (63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_366 = true := by
  unfold tree_366
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_362
  · exact tree_ok_365
private theorem tree_ok_367 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467626690), (32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_367 = true := by
  unfold tree_367
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_321
  · exact tree_ok_366
private theorem tree_ok_368 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, true, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_368 = true := by
  unfold tree_368
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_367
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_57_ok
private theorem tree_ok_369 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (25, true, 503028627), (31, true, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_369 = true := by
  unfold tree_369
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_62_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_61_ok
private theorem tree_ok_370 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, true, 503028627), (31, true, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_370 = true := by
  unfold tree_370
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_369
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_63_ok
private theorem tree_ok_371 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (25, false, 503028627), (31, true, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_371 = true := by
  unfold tree_371
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_59_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_60_ok
private theorem tree_ok_372 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, false, 503028627), (31, true, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_372 = true := by
  unfold tree_372
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_371
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_58_ok
private theorem tree_ok_373 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, true, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_373 = true := by
  unfold tree_373
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_370
  · exact tree_ok_372
private theorem tree_ok_374 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, true, 502808621), (67, true, 472883402), (31, false, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_374 = true := by
  unfold tree_374
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_68_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_62_ok
private theorem tree_ok_375 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(43, true, 487328942), (25, false, 502808621), (67, true, 472883402), (31, false, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_375 = true := by
  unfold tree_375
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_61_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_62_ok
private theorem tree_ok_376 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, false, 502808621), (67, true, 472883402), (31, false, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_376 = true := by
  unfold tree_376
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_375
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_64_ok
private theorem tree_ok_377 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (31, false, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_377 = true := by
  unfold tree_377
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_374
  · exact tree_ok_376
private theorem tree_ok_378 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (31, false, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_378 = true := by
  unfold tree_378
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_63_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_64_ok
private theorem tree_ok_379 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, false, 498614763), (41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_379 = true := by
  unfold tree_379
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_377
  · exact tree_ok_378
private theorem tree_ok_380 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_380 = true := by
  unfold tree_380
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_373
  · exact tree_ok_379
private theorem tree_ok_381 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, true, 502646535), (67, true, 472883402), (41, false, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_381 = true := by
  unfold tree_381
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_59_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_63_ok
private theorem tree_ok_382 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, true, 499656241), (25, false, 502646535), (67, true, 472883402), (41, false, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_382 = true := by
  unfold tree_382
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_60_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_63_ok
private theorem tree_ok_383 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, false, 499656241), (25, false, 502646535), (67, true, 472883402), (41, false, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_383 = true := by
  unfold tree_383
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_65_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_64_ok
private theorem tree_ok_384 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, false, 502646535), (67, true, 472883402), (41, false, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_384 = true := by
  unfold tree_384
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_382
  · exact tree_ok_383
private theorem tree_ok_385 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (41, false, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_385 = true := by
  unfold tree_385
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_381
  · exact tree_ok_384
private theorem tree_ok_386 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, false, 472883402), (41, false, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_386 = true := by
  unfold tree_386
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_64_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_65_ok
private theorem tree_ok_387 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 489542597), (102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_387 = true := by
  unfold tree_387
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_385
  · exact tree_ok_386
private theorem tree_ok_388 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_388 = true := by
  unfold tree_388
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_380
  · exact tree_ok_387
private theorem tree_ok_389 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(29, true, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_389 = true := by
  unfold tree_389
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_388
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_66_ok
private theorem tree_ok_390 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (28, true, 502620714), (41, true, 489542597), (102, true, 446333592), (26, true, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_390 = true := by
  unfold tree_390
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_65_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_61_ok
private theorem tree_ok_391 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(28, true, 502620714), (41, true, 489542597), (102, true, 446333592), (26, true, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_391 = true := by
  unfold tree_391
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_390
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_66_ok
private theorem tree_ok_392 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (28, false, 502620714), (41, true, 489542597), (102, true, 446333592), (26, true, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_392 = true := by
  unfold tree_392
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_69_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_67_ok
private theorem tree_ok_393 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(28, false, 502620714), (41, true, 489542597), (102, true, 446333592), (26, true, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_393 = true := by
  unfold tree_393
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_392
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_62_ok
private theorem tree_ok_394 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489542597), (102, true, 446333592), (26, true, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_394 = true := by
  unfold tree_394
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_391
  · exact tree_ok_393
private theorem tree_ok_395 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472883402), (41, false, 489542597), (102, true, 446333592), (26, true, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_395 = true := by
  unfold tree_395
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_65_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_66_ok
private theorem tree_ok_396 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 489542597), (102, true, 446333592), (26, true, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_396 = true := by
  unfold tree_396
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_395
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_63_ok
private theorem tree_ok_397 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (26, true, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_397 = true := by
  unfold tree_397
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_394
  · exact tree_ok_396
private theorem tree_ok_398 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(26, true, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_398 = true := by
  unfold tree_398
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_397
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_67_ok
private theorem tree_ok_399 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (41, true, 489542597), (24, true, 508188056), (26, false, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_399 = true := by
  unfold tree_399
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_67_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_66_ok
private theorem tree_ok_400 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489542597), (24, true, 508188056), (26, false, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_400 = true := by
  unfold tree_400
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_399
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_67_ok
private theorem tree_ok_401 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 489542597), (24, true, 508188056), (26, false, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_401 = true := by
  unfold tree_401
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_64_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_68_ok
private theorem tree_ok_402 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, true, 508188056), (26, false, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_402 = true := by
  unfold tree_402
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_400
  · exact tree_ok_401
private theorem tree_ok_403 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 446333592), (41, true, 489542597), (24, false, 508188056), (26, false, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_403 = true := by
  unfold tree_403
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_68_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_65_ok
private theorem tree_ok_404 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489542597), (24, false, 508188056), (26, false, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_404 = true := by
  unfold tree_404
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_403
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_70_ok
private theorem tree_ok_405 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 489542597), (24, false, 508188056), (26, false, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_405 = true := by
  unfold tree_405
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_66_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_71_ok
private theorem tree_ok_406 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(24, false, 508188056), (26, false, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_406 = true := by
  unfold tree_406
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_404
  · exact tree_ok_405
private theorem tree_ok_407 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(26, false, 506253614), (29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_407 = true := by
  unfold tree_407
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_402
  · exact tree_ok_406
private theorem tree_ok_408 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(29, false, 502325527), (63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_408 = true := by
  unfold tree_408
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_398
  · exact tree_ok_407
private theorem tree_ok_409 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467626690), (32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_409 = true := by
  unfold tree_409
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_389
  · exact tree_ok_408
private theorem tree_ok_410 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(32, false, 502040402), (35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_410 = true := by
  unfold tree_410
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_409
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_69_ok
private theorem tree_ok_411 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(35, false, 498821903), (100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_411 = true := by
  unfold tree_411
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_368
  · exact tree_ok_410
private theorem tree_ok_412 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(100, true, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_412 = true := by
  unfold tree_412
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_275
  · exact tree_ok_411
private theorem tree_ok_413 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472777172), (30, true, 498137603), (63, true, 467626690), (27, true, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_413 = true := by
  unfold tree_413
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_67_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_68_ok
private theorem tree_ok_414 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, true, 498137603), (63, true, 467626690), (27, true, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_414 = true := by
  unfold tree_414
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_413
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_70_ok
private theorem tree_ok_415 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472777172), (30, false, 498137603), (63, true, 467626690), (27, true, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_415 = true := by
  unfold tree_415
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_68_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_69_ok
private theorem tree_ok_416 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(30, false, 498137603), (63, true, 467626690), (27, true, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_416 = true := by
  unfold tree_416
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_415
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_68_ok
private theorem tree_ok_417 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467626690), (27, true, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_417 = true := by
  unfold tree_417
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_414
  · exact tree_ok_416
private theorem tree_ok_418 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, true, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_418 = true := by
  unfold tree_418
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_417
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_69_ok
private theorem tree_ok_419 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472777172), (25, true, 506545631), (63, true, 467626690), (27, false, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_419 = true := by
  unfold tree_419
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_69_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_70_ok
private theorem tree_ok_420 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, true, 506545631), (63, true, 467626690), (27, false, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_420 = true := by
  unfold tree_420
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_419
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_69_ok
private theorem tree_ok_421 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(67, true, 472777172), (25, false, 506545631), (63, true, 467626690), (27, false, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_421 = true := by
  unfold tree_421
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_70_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_72_ok
private theorem tree_ok_422 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(25, false, 506545631), (63, true, 467626690), (27, false, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_422 = true := by
  unfold tree_422
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_421
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_70_ok
private theorem tree_ok_423 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467626690), (27, false, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_423 = true := by
  unfold tree_423
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_420
  · exact tree_ok_422
private theorem tree_ok_424 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, false, 502823029), (39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_424 = true := by
  unfold tree_424
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_423
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_71_ok
private theorem tree_ok_425 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(39, true, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_425 = true := by
  unfold tree_425
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_418
  · exact tree_ok_424
private theorem tree_ok_426 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, true, 502496834), (37, true, 493666019), (63, true, 467626690), (39, false, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_426 = true := by
  unfold tree_426
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_70_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_71_ok
private theorem tree_ok_427 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, false, 502496834), (37, true, 493666019), (63, true, 467626690), (39, false, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_427 = true := by
  unfold tree_427
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_72_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_72_ok
private theorem tree_ok_428 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, true, 493666019), (63, true, 467626690), (39, false, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_428 = true := by
  unfold tree_428
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_426
  · exact tree_ok_427
private theorem tree_ok_429 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, true, 502225601), (37, false, 493666019), (63, true, 467626690), (39, false, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_429 = true := by
  unfold tree_429
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_73_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_71_ok
private theorem tree_ok_430 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, false, 502225601), (37, false, 493666019), (63, true, 467626690), (39, false, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_430 = true := by
  unfold tree_430
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_71_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_72_ok
private theorem tree_ok_431 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(37, false, 493666019), (63, true, 467626690), (39, false, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_431 = true := by
  unfold tree_431
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_429
  · exact tree_ok_430
private theorem tree_ok_432 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467626690), (39, false, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_432 = true := by
  unfold tree_432
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_428
  · exact tree_ok_431
private theorem tree_ok_433 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(39, false, 494380724), (102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_433 = true := by
  unfold tree_433
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_432
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_73_ok
private theorem tree_ok_434 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_434 = true := by
  unfold tree_434
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_425
  · exact tree_ok_433
private theorem tree_ok_435 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, true, 502823029), (39, true, 494380724), (100, true, 457968889), (102, false, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_435 = true := by
  unfold tree_435
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_74_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_71_ok
private theorem tree_ok_436 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, false, 502823029), (39, true, 494380724), (100, true, 457968889), (102, false, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_436 = true := by
  unfold tree_436
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_73_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_73_ok
private theorem tree_ok_437 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(39, true, 494380724), (100, true, 457968889), (102, false, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_437 = true := by
  unfold tree_437
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_435
  · exact tree_ok_436
private theorem tree_ok_438 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(39, false, 494380724), (100, true, 457968889), (102, false, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_438 = true := by
  unfold tree_438
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_75_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_74_ok
private theorem tree_ok_439 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(100, true, 457968889), (102, false, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_439 = true := by
  unfold tree_439
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_437
  · exact tree_ok_438
private theorem tree_ok_440 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 465032218), (100, false, 457968889), (102, false, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_440 = true := by
  unfold tree_440
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_72_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_76_ok
private theorem tree_ok_441 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 465032218), (100, false, 457968889), (102, false, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_441 = true := by
  unfold tree_441
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_77_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_73_ok
private theorem tree_ok_442 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(100, false, 457968889), (102, false, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_442 = true := by
  unfold tree_442
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_440
  · exact tree_ok_441
private theorem tree_ok_443 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 448722027), (34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_443 = true := by
  unfold tree_443
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_439
  · exact tree_ok_442
private theorem tree_ok_444 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(34, true, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_444 = true := by
  unfold tree_444
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_434
  · exact tree_ok_443
private theorem tree_ok_445 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, false, 501827671), (41, true, 489481530), (63, true, 467626690), (102, true, 448722027), (31, true, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_445 = true := by
  unfold tree_445
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_72_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_75_ok
private theorem tree_ok_446 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 489481530), (63, true, 467626690), (102, true, 448722027), (31, true, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_446 = true := by
  unfold tree_446
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_74_ok
  · exact tree_ok_445
private theorem tree_ok_447 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(27, false, 501510467), (41, false, 489481530), (63, true, 467626690), (102, true, 448722027), (31, true, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_447 = true := by
  unfold tree_447
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_74_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_73_ok
private theorem tree_ok_448 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 489481530), (63, true, 467626690), (102, true, 448722027), (31, true, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_448 = true := by
  unfold tree_448
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_74_ok
  · exact tree_ok_447
private theorem tree_ok_449 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467626690), (102, true, 448722027), (31, true, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_449 = true := by
  unfold tree_449
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_446
  · exact tree_ok_448
private theorem tree_ok_450 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 448722027), (31, true, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_450 = true := by
  unfold tree_450
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_449
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_76_ok
private theorem tree_ok_451 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(100, true, 457968889), (102, false, 448722027), (31, true, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_451 = true := by
  unfold tree_451
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_75_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_74_ok
private theorem tree_ok_452 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(100, false, 457968889), (102, false, 448722027), (31, true, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_452 = true := by
  unfold tree_452
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_75_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_76_ok
private theorem tree_ok_453 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 448722027), (31, true, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_453 = true := by
  unfold tree_453
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_451
  · exact tree_ok_452
private theorem tree_ok_454 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, true, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_454 = true := by
  unfold tree_454
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_450
  · exact tree_ok_453
private theorem tree_ok_455 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(28, true, 503527678), (63, true, 467626690), (102, true, 448722027), (31, false, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_455 = true := by
  unfold tree_455
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_77_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_77_ok
private theorem tree_ok_456 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(28, false, 503527678), (63, true, 467626690), (102, true, 448722027), (31, false, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_456 = true := by
  unfold tree_456
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_75_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_76_ok
private theorem tree_ok_457 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467626690), (102, true, 448722027), (31, false, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_457 = true := by
  unfold tree_457
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_455
  · exact tree_ok_456
private theorem tree_ok_458 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, true, 448722027), (31, false, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_458 = true := by
  unfold tree_458
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_457
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_76_ok
private theorem tree_ok_459 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(100, true, 457968889), (102, false, 448722027), (31, false, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_459 = true := by
  unfold tree_459
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_77_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_75_ok
private theorem tree_ok_460 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(100, false, 457968889), (102, false, 448722027), (31, false, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_460 = true := by
  unfold tree_460
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_78_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_76_ok
private theorem tree_ok_461 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(102, false, 448722027), (31, false, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_461 = true := by
  unfold tree_461
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_459
  · exact tree_ok_460
private theorem tree_ok_462 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(31, false, 503107715), (34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_462 = true := by
  unfold tree_462
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_458
  · exact tree_ok_461
private theorem tree_ok_463 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(34, false, 499965204), (100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_463 = true := by
  unfold tree_463
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_454
  · exact tree_ok_462
private theorem tree_ok_464 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(100, false, 438402412), (64, true, 481609410), (94, true, 450971748)] tree_464 = true := by
  unfold tree_464
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_444
  · exact tree_ok_463
private theorem tree_ok_465 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(64, true, 481609410), (94, true, 450971748)] tree_465 = true := by
  unfold tree_465
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_412
  · exact tree_ok_464
private theorem tree_ok_466 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(28, true, 501694241), (41, true, 492885824), (35, true, 499545813), (63, true, 487079797), (64, false, 481609410), (94, true, 450971748)] tree_466 = true := by
  unfold tree_466
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_79_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_78_ok
private theorem tree_ok_467 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467699872), (28, false, 501694241), (41, true, 492885824), (35, true, 499545813), (63, true, 487079797), (64, false, 481609410), (94, true, 450971748)] tree_467 = true := by
  unfold tree_467
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_78_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_77_ok
private theorem tree_ok_468 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(28, false, 501694241), (41, true, 492885824), (35, true, 499545813), (63, true, 487079797), (64, false, 481609410), (94, true, 450971748)] tree_468 = true := by
  unfold tree_468
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_467
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_79_ok
private theorem tree_ok_469 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, true, 492885824), (35, true, 499545813), (63, true, 487079797), (64, false, 481609410), (94, true, 450971748)] tree_469 = true := by
  unfold tree_469
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_466
  · exact tree_ok_468
private theorem tree_ok_470 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467699872), (41, false, 492885824), (35, true, 499545813), (63, true, 487079797), (64, false, 481609410), (94, true, 450971748)] tree_470 = true := by
  unfold tree_470
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_77_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_78_ok
private theorem tree_ok_471 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(41, false, 492885824), (35, true, 499545813), (63, true, 487079797), (64, false, 481609410), (94, true, 450971748)] tree_471 = true := by
  unfold tree_471
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_470
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_78_ok
private theorem tree_ok_472 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(35, true, 499545813), (63, true, 487079797), (64, false, 481609410), (94, true, 450971748)] tree_472 = true := by
  unfold tree_472
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_469
  · exact tree_ok_471
private theorem tree_ok_473 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 467699872), (35, false, 499545813), (63, true, 487079797), (64, false, 481609410), (94, true, 450971748)] tree_473 = true := by
  unfold tree_473
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_79_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_78_ok
private theorem tree_ok_474 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(35, false, 499545813), (63, true, 487079797), (64, false, 481609410), (94, true, 450971748)] tree_474 = true := by
  unfold tree_474
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_473
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_79_ok
private theorem tree_ok_475 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 487079797), (64, false, 481609410), (94, true, 450971748)] tree_475 = true := by
  unfold tree_475
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_472
  · exact tree_ok_474
private theorem tree_ok_476 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(64, false, 481609410), (94, true, 450971748)] tree_476 = true := by
  unfold tree_476
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_475
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf0.lf_80_ok
private theorem tree_ok_477 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(94, true, 450971748)] tree_477 = true := by
  unfold tree_477
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_465
  · exact tree_ok_476
private theorem tree_ok_478 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(100, true, 449202130), (64, true, 477501007), (84, true, 451178553), (94, false, 450971748)] tree_478 = true := by
  unfold tree_478
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf5.lf_80_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_79_ok
private theorem tree_ok_479 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(64, true, 477501007), (84, true, 451178553), (94, false, 450971748)] tree_479 = true := by
  unfold tree_479
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_478
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_79_ok
private theorem tree_ok_480 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(64, false, 477501007), (84, true, 451178553), (94, false, 450971748)] tree_480 = true := by
  unfold tree_480
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf3.lf_80_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_80_ok
private theorem tree_ok_481 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, true, 451178553), (94, false, 450971748)] tree_481 = true := by
  unfold tree_481
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_479
  · exact tree_ok_480
private theorem tree_ok_482 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(63, true, 487079797), (84, false, 451178553), (94, false, 450971748)] tree_482 = true := by
  unfold tree_482
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf1.lf_80_ok
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf4.lf_80_ok
private theorem tree_ok_483 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(84, false, 451178553), (94, false, 450971748)] tree_483 = true := by
  unfold tree_483
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_482
  · exact HermiteSVP.Gen.FPSlideDualCerts64CutLeaf2.lf_81_ok
private theorem tree_ok_484 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [(94, false, 450971748)] tree_484 = true := by
  unfold tree_484
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_481
  · exact tree_ok_483
private theorem tree_ok_485 :
    checkSecantCutTree106 104 64 104 5052206 136500
      HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox
      [] tree_485 = true := by
  unfold tree_485
  apply HermiteSVP.Gen.FPSlideDualCerts64CutBase.checkSecantCutTree106_split
  · decide
  · decide
  · exact tree_ok_477
  · exact tree_ok_484

def sd104_64_104 : SecantBundle106 :=
  ⟨100000, HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox, tree_485⟩

theorem sd104_64_104_ok :
    checkSecantBundle106 104 64 104 5052206 136500 nodeCap64Cut sd104_64_104 = true := by
  change checkSecantBundle106 104 64 104 5052206 136500
    HermiteSVP.Gen.FPSlideDualCerts64CutBase.nodeCap64Cut sd104_64_104 = true
  unfold sd104_64_104 checkSecantBundle106
  rw [HermiteSVP.Gen.FPSlideDualCerts64CutBase.rootBox_ok, tree_ok_485]
  decide

end HermiteSVP.Gen.FPSlideDualCerts64Cut
