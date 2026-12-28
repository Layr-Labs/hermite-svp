import Submission.BkzMath.JointDZData62Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData62

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_62_4 : checkJointDZShortCapSlimI jdzCert_62 4 = true := by decide
theorem jdzShort_ok_62_9 : checkJointDZShortCapSlimI jdzCert_62 9 = true := by decide
theorem jdzShort_ok_62_14 : checkJointDZShortCapSlimI jdzCert_62 14 = true := by decide
theorem jdzShort_ok_62_19 : checkJointDZShortCapSlimI jdzCert_62 19 = true := by decide
theorem jdzBin_ok_62_4 : checkJointDZBinSlimI jdzCert_62 jdzP_62 4 2002 2003 40 = true := by decide
theorem jdzBin_ok_62_9 : checkJointDZBinSlimI jdzCert_62 jdzP_62 9 2007 2008 40 = true := by decide
theorem jdzBin_ok_62_14 : checkJointDZBinSlimI jdzCert_62 jdzP_62 14 62 66 1 = true := by decide
theorem jdzBin_ok_62_19 : checkJointDZBinSlimI jdzCert_62 jdzP_62 19 82 86 1 = true := by decide
theorem jdzBin_ok_62_24 : checkJointDZBinSlimI jdzCert_62 jdzP_62 24 101 102 1 = true := by decide
theorem jdzBin_ok_62_29 : checkJointDZBinSlimI jdzCert_62 jdzP_62 29 106 107 1 = true := by decide
theorem jdzBin_ok_62_34 : checkJointDZBinSlimI jdzCert_62 jdzP_62 34 111 112 1 = true := by decide

end HermiteSVP.Bkz.JointDZData62
