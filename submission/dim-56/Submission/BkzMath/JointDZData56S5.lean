import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_56_4 : checkJointDZShortCapSlimI jdzCert_56 4 = true := by decide
theorem jdzShort_ok_56_9 : checkJointDZShortCapSlimI jdzCert_56 9 = true := by decide
theorem jdzShort_ok_56_14 : checkJointDZShortCapSlimI jdzCert_56 14 = true := by decide
theorem jdzShort_ok_56_19 : checkJointDZShortCapSlimI jdzCert_56 19 = true := by decide
theorem jdzBin_ok_56_4 : checkJointDZBinSlimI jdzCert_56 jdzP_56 4 2002 2003 40 = true := by decide
theorem jdzBin_ok_56_9 : checkJointDZBinSlimI jdzCert_56 jdzP_56 9 2007 2008 40 = true := by decide
theorem jdzBin_ok_56_14 : checkJointDZBinSlimI jdzCert_56 jdzP_56 14 62 66 1 = true := by decide
theorem jdzBin_ok_56_19 : checkJointDZBinSlimI jdzCert_56 jdzP_56 19 82 86 1 = true := by decide
theorem jdzBin_ok_56_24 : checkJointDZBinSlimI jdzCert_56 jdzP_56 24 101 102 1 = true := by decide
theorem jdzBin_ok_56_29 : checkJointDZBinSlimI jdzCert_56 jdzP_56 29 106 107 1 = true := by decide
theorem jdzBin_ok_56_34 : checkJointDZBinSlimI jdzCert_56 jdzP_56 34 111 112 1 = true := by decide

end HermiteSVP.Bkz.JointDZData56
