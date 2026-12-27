import Submission.BkzMath.JointDZData62Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData62

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_62_1 : checkJointDZShortCapSlimI jdzCert_62 1 = true := by decide
theorem jdzShort_ok_62_6 : checkJointDZShortCapSlimI jdzCert_62 6 = true := by decide
theorem jdzShort_ok_62_11 : checkJointDZShortCapSlimI jdzCert_62 11 = true := by decide
theorem jdzShort_ok_62_16 : checkJointDZShortCapSlimI jdzCert_62 16 = true := by decide
theorem jdzShort_ok_62_21 : checkJointDZShortCapSlimI jdzCert_62 21 = true := by decide
theorem jdzBin_ok_62_1 : checkJointDZBinSlimI jdzCert_62 jdzP_62 1 4001 4002 80 = true := by decide
theorem jdzBin_ok_62_6 : checkJointDZBinSlimI jdzCert_62 jdzP_62 6 2004 2005 40 = true := by decide
theorem jdzBin_ok_62_11 : checkJointDZBinSlimI jdzCert_62 jdzP_62 11 51 54 1 = true := by decide
theorem jdzBin_ok_62_16 : checkJointDZBinSlimI jdzCert_62 jdzP_62 16 70 74 1 = true := by decide
theorem jdzBin_ok_62_21 : checkJointDZBinSlimI jdzCert_62 jdzP_62 21 90 95 1 = true := by decide
theorem jdzBin_ok_62_26 : checkJointDZBinSlimI jdzCert_62 jdzP_62 26 103 104 1 = true := by decide
theorem jdzBin_ok_62_31 : checkJointDZBinSlimI jdzCert_62 jdzP_62 31 108 109 1 = true := by decide
theorem jdzBin_ok_62_36 : checkJointDZBinSlimI jdzCert_62 jdzP_62 36 226 227 2 = true := by decide

end HermiteSVP.Bkz.JointDZData62
