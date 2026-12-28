import Submission.BkzMath.JointDZData62Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData62

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_62_2 : checkJointDZShortCapSlimI jdzCert_62 2 = true := by decide
theorem jdzShort_ok_62_7 : checkJointDZShortCapSlimI jdzCert_62 7 = true := by decide
theorem jdzShort_ok_62_12 : checkJointDZShortCapSlimI jdzCert_62 12 = true := by decide
theorem jdzShort_ok_62_17 : checkJointDZShortCapSlimI jdzCert_62 17 = true := by decide
theorem jdzShort_ok_62_22 : checkJointDZShortCapSlimI jdzCert_62 22 = true := by decide
theorem jdzBin_ok_62_2 : checkJointDZBinSlimI jdzCert_62 jdzP_62 2 4002 4003 80 = true := by decide
theorem jdzBin_ok_62_7 : checkJointDZBinSlimI jdzCert_62 jdzP_62 7 2005 2006 40 = true := by decide
theorem jdzBin_ok_62_12 : checkJointDZBinSlimI jdzCert_62 jdzP_62 12 54 58 1 = true := by decide
theorem jdzBin_ok_62_17 : checkJointDZBinSlimI jdzCert_62 jdzP_62 17 74 78 1 = true := by decide
theorem jdzBin_ok_62_22 : checkJointDZBinSlimI jdzCert_62 jdzP_62 22 95 100 1 = true := by decide
theorem jdzBin_ok_62_27 : checkJointDZBinSlimI jdzCert_62 jdzP_62 27 104 105 1 = true := by decide
theorem jdzBin_ok_62_32 : checkJointDZBinSlimI jdzCert_62 jdzP_62 32 109 110 1 = true := by decide
theorem jdzBin_ok_62_37 : checkJointDZBinSlimI jdzCert_62 jdzP_62 37 227 228 2 = true := by decide

end HermiteSVP.Bkz.JointDZData62
