import Submission.FPSlideDualCertsFenchel144_L5S0
import Submission.FPSlideDualCertsFenchel144_L5S1
import Submission.FPSlideDualCertsFenchel144_L5S2

set_option autoImplicit false
namespace HermiteSVP.Gen.FPSlideDualCertsFenchel144_L5
open HermiteSVP.Bkz.Chernoff HermiteSVP.Gen.FPSlideDualCut144
def nodeCap124_144 : Nat := 59970000000000000000000000000000000000000000000000000000000000000
theorem fpFenchelProvider_FPSlideDualCertsFenchel144_L5 (s : Nat) (gsRatio : Nat → ℝ)
    (hs_lo : 125 ≤ s) (hs_hi : s ≤ 144) (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : SlideDualProfile144 s 124 143 6059441 809523 (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap124_144 ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) := by
  by_cases h0 : s ≤ 138
  · exact HermiteSVP.Gen.FPSlideDualCertsFenchel144_L5S0.fpFenchelProvider_FPSlideDualCertsFenchel144_L5S0 s gsRatio (by omega) h0 hpos hprof
  by_cases h1 : s ≤ 143
  · exact HermiteSVP.Gen.FPSlideDualCertsFenchel144_L5S1.fpFenchelProvider_FPSlideDualCertsFenchel144_L5S1 s gsRatio (by omega) h1 hpos hprof
  · exact HermiteSVP.Gen.FPSlideDualCertsFenchel144_L5S2.fpFenchelProvider_FPSlideDualCertsFenchel144_L5S2 s gsRatio (by omega) hs_hi hpos hprof
end HermiteSVP.Gen.FPSlideDualCertsFenchel144_L5
