import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_50_0 : checkJointDZShortCapSlimI jdzCert_50 0 = true := by decide
theorem jdzShort_ok_50_5 : checkJointDZShortCapSlimI jdzCert_50 5 = true := by decide
theorem jdzShort_ok_50_10 : checkJointDZShortCapSlimI jdzCert_50 10 = true := by decide
theorem jdzShort_ok_50_15 : checkJointDZShortCapSlimI jdzCert_50 15 = true := by decide
theorem jdzShort_ok_50_20 : checkJointDZShortCapSlimI jdzCert_50 20 = true := by decide
theorem jdzBin_ok_50_0 : checkJointDZBinSlimI jdzCert_50 jdzP_50 0 4000 4001 100 = true := by decide
theorem jdzBin_ok_50_5 : checkJointDZBinSlimI jdzCert_50 jdzP_50 5 2003 2004 50 = true := by decide
theorem jdzBin_ok_50_10 : checkJointDZBinSlimI jdzCert_50 jdzP_50 10 1004 1025 25 = true := by decide
theorem jdzBin_ok_50_15 : checkJointDZBinSlimI jdzCert_50 jdzP_50 15 53 56 1 = true := by decide
theorem jdzBin_ok_50_20 : checkJointDZBinSlimI jdzCert_50 jdzP_50 20 68 71 1 = true := by decide
theorem jdzBin_ok_50_25 : checkJointDZBinSlimI jdzCert_50 jdzP_50 25 81 82 1 = true := by decide
theorem jdzBin_ok_50_30 : checkJointDZBinSlimI jdzCert_50 jdzP_50 30 86 87 1 = true := by decide
theorem jdzBin_ok_50_35 : checkJointDZBinSlimI jdzCert_50 jdzP_50 35 91 92 1 = true := by decide

end HermiteSVP.Bkz.JointDZData50
