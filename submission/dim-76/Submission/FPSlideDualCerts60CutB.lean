import Submission.FPSlideDualCerts60CutB0
import Submission.FPSlideDualCerts60CutB1
import Submission.FPSlideDualCerts60CutB2
import Submission.FPSlideDualCerts60CutB3
import Submission.FPSlideDualCerts60CutB4

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCerts60CutB

open HermiteSVP.Bkz.SlideDualCutFast
open HermiteSVP.Gen.FPSlideDualCutFast
open HermiteSVP.Gen.FPSlideDualCerts60CutB0
open HermiteSVP.Gen.FPSlideDualCerts60CutB1
open HermiteSVP.Gen.FPSlideDualCerts60CutB2
open HermiteSVP.Gen.FPSlideDualCerts60CutB3
open HermiteSVP.Gen.FPSlideDualCerts60CutB4

def nodeCap60Cut : Nat := FPSlideDualCerts60CutB0.nodeCap60Cut

def sdTree60_95 : FastSlideDualBundle :=
⟨10000, rootBox95,
  (.split 32 494136460
    (.split 49 496132215
      subB_1
      subB_2)
    (.split 30 494739974
      subB_3
      (.split 29 494651239
        subB_4
        (.split 28 495994997
          subB_5
          (.split 27 497758659
            subB_6
            subB_7)))))⟩

theorem sdTree60_95_ok :
    checkFastSlideDualBundleFP 95 60 96 168621 nodeCap60Cut sdTree60_95 = true := by
  simp only [sdTree60_95, nodeCap60Cut, checkFastSlideDualBundleFP, checkFastSlideDualCutTree,
    rootBox95_ok, rootBox95_len, subB_1_ok, subB_2_ok, subB_3_ok, subB_4_ok, subB_5_ok, subB_6_ok, subB_7_ok]
  decide

theorem sdTree60_95_c50 :
    checkTreeCLe50 sdTree60_95.tree = true := by
  simp only [sdTree60_95, checkTreeCLe50, subB_1_c50, subB_2_c50, subB_3_c50, subB_4_c50, subB_5_c50, subB_6_c50, subB_7_c50]
  decide

end HermiteSVP.Gen.FPSlideDualCerts60CutB
