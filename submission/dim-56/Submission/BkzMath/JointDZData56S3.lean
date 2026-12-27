import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_56_2 : checkJointDZShortCapSlimI jdzCert_56 2 = true := by decide
theorem jdzShort_ok_56_7 : checkJointDZShortCapSlimI jdzCert_56 7 = true := by decide
theorem jdzShort_ok_56_12 : checkJointDZShortCapSlimI jdzCert_56 12 = true := by decide
theorem jdzShort_ok_56_17 : checkJointDZShortCapSlimI jdzCert_56 17 = true := by decide
theorem jdzShort_ok_56_22 : checkJointDZShortCapSlimI jdzCert_56 22 = true := by decide
theorem jdzBin_ok_56_2 : checkJointDZBinSlimI jdzCert_56 jdzP_56 2 4002 4003 80 = true := by decide
theorem jdzBin_ok_56_7 : checkJointDZBinSlimI jdzCert_56 jdzP_56 7 2005 2006 40 = true := by decide
theorem jdzBin_ok_56_12 : checkJointDZBinSlimI jdzCert_56 jdzP_56 12 54 58 1 = true := by decide
theorem jdzBin_ok_56_17 : checkJointDZBinSlimI jdzCert_56 jdzP_56 17 74 78 1 = true := by decide
theorem jdzBin_ok_56_22 : checkJointDZBinSlimI jdzCert_56 jdzP_56 22 95 100 1 = true := by decide
theorem jdzBin_ok_56_27 : checkJointDZBinSlimI jdzCert_56 jdzP_56 27 104 105 1 = true := by decide
theorem jdzBin_ok_56_32 : checkJointDZBinSlimI jdzCert_56 jdzP_56 32 109 110 1 = true := by decide
theorem jdzBin_ok_56_37 : checkJointDZBinSlimI jdzCert_56 jdzP_56 37 228 229 2 = true := by decide

end HermiteSVP.Bkz.JointDZData56
