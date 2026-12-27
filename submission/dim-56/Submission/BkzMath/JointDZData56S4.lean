import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_56_3 : checkJointDZShortCapSlimI jdzCert_56 3 = true := by decide
theorem jdzShort_ok_56_8 : checkJointDZShortCapSlimI jdzCert_56 8 = true := by decide
theorem jdzShort_ok_56_13 : checkJointDZShortCapSlimI jdzCert_56 13 = true := by decide
theorem jdzShort_ok_56_18 : checkJointDZShortCapSlimI jdzCert_56 18 = true := by decide
theorem jdzBin_ok_56_3 : checkJointDZBinSlimI jdzCert_56 jdzP_56 3 4003 4004 80 = true := by decide
theorem jdzBin_ok_56_8 : checkJointDZBinSlimI jdzCert_56 jdzP_56 8 2006 2007 40 = true := by decide
theorem jdzBin_ok_56_13 : checkJointDZBinSlimI jdzCert_56 jdzP_56 13 58 62 1 = true := by decide
theorem jdzBin_ok_56_18 : checkJointDZBinSlimI jdzCert_56 jdzP_56 18 78 82 1 = true := by decide
theorem jdzBin_ok_56_23 : checkJointDZBinSlimI jdzCert_56 jdzP_56 23 100 101 1 = true := by decide
theorem jdzBin_ok_56_28 : checkJointDZBinSlimI jdzCert_56 jdzP_56 28 105 106 1 = true := by decide
theorem jdzBin_ok_56_33 : checkJointDZBinSlimI jdzCert_56 jdzP_56 33 110 111 1 = true := by decide
theorem jdzBin_ok_56_38 : checkJointDZBinSlimI jdzCert_56 jdzP_56 38 229 230 2 = true := by decide

end HermiteSVP.Bkz.JointDZData56
