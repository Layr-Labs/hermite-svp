import Submission.BkzMath.JointDZData62Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData62

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_62_3 : checkJointDZShortCapSlimI jdzCert_62 3 = true := by decide
theorem jdzShort_ok_62_8 : checkJointDZShortCapSlimI jdzCert_62 8 = true := by decide
theorem jdzShort_ok_62_13 : checkJointDZShortCapSlimI jdzCert_62 13 = true := by decide
theorem jdzShort_ok_62_18 : checkJointDZShortCapSlimI jdzCert_62 18 = true := by decide
theorem jdzBin_ok_62_3 : checkJointDZBinSlimI jdzCert_62 jdzP_62 3 4003 4004 80 = true := by decide
theorem jdzBin_ok_62_8 : checkJointDZBinSlimI jdzCert_62 jdzP_62 8 2006 2007 40 = true := by decide
theorem jdzBin_ok_62_13 : checkJointDZBinSlimI jdzCert_62 jdzP_62 13 58 62 1 = true := by decide
theorem jdzBin_ok_62_18 : checkJointDZBinSlimI jdzCert_62 jdzP_62 18 78 82 1 = true := by decide
theorem jdzBin_ok_62_23 : checkJointDZBinSlimI jdzCert_62 jdzP_62 23 100 101 1 = true := by decide
theorem jdzBin_ok_62_28 : checkJointDZBinSlimI jdzCert_62 jdzP_62 28 105 106 1 = true := by decide
theorem jdzBin_ok_62_33 : checkJointDZBinSlimI jdzCert_62 jdzP_62 33 110 111 1 = true := by decide

end HermiteSVP.Bkz.JointDZData62
