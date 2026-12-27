import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_56_0 : checkJointDZShortCapSlimI jdzCert_56 0 = true := by decide
theorem jdzShort_ok_56_5 : checkJointDZShortCapSlimI jdzCert_56 5 = true := by decide
theorem jdzShort_ok_56_10 : checkJointDZShortCapSlimI jdzCert_56 10 = true := by decide
theorem jdzShort_ok_56_15 : checkJointDZShortCapSlimI jdzCert_56 15 = true := by decide
theorem jdzShort_ok_56_20 : checkJointDZShortCapSlimI jdzCert_56 20 = true := by decide
theorem jdzBin_ok_56_0 : checkJointDZBinSlimI jdzCert_56 jdzP_56 0 4000 4001 80 = true := by decide
theorem jdzBin_ok_56_5 : checkJointDZBinSlimI jdzCert_56 jdzP_56 5 2003 2004 40 = true := by decide
theorem jdzBin_ok_56_10 : checkJointDZBinSlimI jdzCert_56 jdzP_56 10 251 255 5 = true := by decide
theorem jdzBin_ok_56_15 : checkJointDZBinSlimI jdzCert_56 jdzP_56 15 66 70 1 = true := by decide
theorem jdzBin_ok_56_20 : checkJointDZBinSlimI jdzCert_56 jdzP_56 20 86 90 1 = true := by decide
theorem jdzBin_ok_56_25 : checkJointDZBinSlimI jdzCert_56 jdzP_56 25 102 103 1 = true := by decide
theorem jdzBin_ok_56_30 : checkJointDZBinSlimI jdzCert_56 jdzP_56 30 107 108 1 = true := by decide
theorem jdzBin_ok_56_35 : checkJointDZBinSlimI jdzCert_56 jdzP_56 35 112 113 1 = true := by decide

end HermiteSVP.Bkz.JointDZData56
