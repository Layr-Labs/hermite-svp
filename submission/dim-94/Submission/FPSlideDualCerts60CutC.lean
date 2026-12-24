import Submission.FPSlideDualCerts60CutC0
import Submission.FPSlideDualCerts60CutC1
import Submission.FPSlideDualCerts60CutC2
import Submission.FPSlideDualCerts60CutC3
import Submission.FPSlideDualCerts60CutC4
import Submission.FPSlideDualCerts60CutC5
import Submission.FPSlideDualCerts60CutC6
import Submission.FPSlideDualCerts60CutC7
import Submission.FPSlideDualCerts60CutC8
import Submission.FPSlideDualCerts60CutC9

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCerts60CutC

open HermiteSVP.Bkz.SlideDualCutFast
open HermiteSVP.Gen.FPSlideDualCutFast
open HermiteSVP.Gen.FPSlideDualCerts60CutC0
open HermiteSVP.Gen.FPSlideDualCerts60CutC1
open HermiteSVP.Gen.FPSlideDualCerts60CutC2
open HermiteSVP.Gen.FPSlideDualCerts60CutC3
open HermiteSVP.Gen.FPSlideDualCerts60CutC4
open HermiteSVP.Gen.FPSlideDualCerts60CutC5
open HermiteSVP.Gen.FPSlideDualCerts60CutC6
open HermiteSVP.Gen.FPSlideDualCerts60CutC7
open HermiteSVP.Gen.FPSlideDualCerts60CutC8
open HermiteSVP.Gen.FPSlideDualCerts60CutC9

def nodeCap60Cut : Nat := FPSlideDualCerts60CutC0.nodeCap60Cut

def sdTree60_96 : FastSlideDualBundle :=
⟨10000, rootBox96,
  (.split 32 494136460
    (.split 49 496132215
      (.split 50 503744301
        (.split 51 501471002
          (.split 52 499197703
            subC_1
            subC_2)
          subC_3)
        subC_4)
      (.split 47 496200177
        subC_5
        subC_6))
    (.split 30 494739974
      (.split 47 495833023
        subC_7
        subC_8)
      (.split 29 494651239
        subC_9
        (.split 28 496055686
          subC_10
          (.split 27 497819347
            subC_11
            (.split 26 499613798
              subC_12
              (.split 39 490895958
                subC_13
                (.split 25 501433463
                  subC_14
                  subC_15))))))))⟩

theorem sdTree60_96_ok :
    checkFastSlideDualBundleFP 96 60 96 168621 nodeCap60Cut sdTree60_96 = true := by
  simp only [sdTree60_96, nodeCap60Cut, checkFastSlideDualBundleFP, checkFastSlideDualCutTree,
    rootBox96_ok, rootBox96_len, subC_1_ok, subC_2_ok, subC_3_ok, subC_4_ok, subC_5_ok, subC_6_ok, subC_7_ok, subC_8_ok, subC_9_ok, subC_10_ok, subC_11_ok, subC_12_ok, subC_13_ok, subC_14_ok, subC_15_ok]
  decide

theorem sdTree60_96_c50 :
    checkTreeCLe50 sdTree60_96.tree = true := by
  simp only [sdTree60_96, checkTreeCLe50, subC_1_c50, subC_2_c50, subC_3_c50, subC_4_c50, subC_5_c50, subC_6_c50, subC_7_c50, subC_8_c50, subC_9_c50, subC_10_c50, subC_11_c50, subC_12_c50, subC_13_c50, subC_14_c50, subC_15_c50]
  decide

end HermiteSVP.Gen.FPSlideDualCerts60CutC
