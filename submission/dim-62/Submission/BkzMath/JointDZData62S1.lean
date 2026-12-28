import Submission.BkzMath.JointDZData62Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData62

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_62_0 : checkJointDZShortCapSlimI jdzCert_62 0 = true := by decide
theorem jdzShort_ok_62_5 : checkJointDZShortCapSlimI jdzCert_62 5 = true := by decide
theorem jdzShort_ok_62_10 : checkJointDZShortCapSlimI jdzCert_62 10 = true := by decide
theorem jdzShort_ok_62_15 : checkJointDZShortCapSlimI jdzCert_62 15 = true := by decide
theorem jdzShort_ok_62_20 : checkJointDZShortCapSlimI jdzCert_62 20 = true := by decide
theorem jdzBin_ok_62_0 : checkJointDZBinSlimI jdzCert_62 jdzP_62 0 4000 4001 80 = true := by decide
theorem jdzBin_ok_62_5 : checkJointDZBinSlimI jdzCert_62 jdzP_62 5 2003 2004 40 = true := by decide
theorem jdzBin_ok_62_10 : checkJointDZBinSlimI jdzCert_62 jdzP_62 10 251 255 5 = true := by decide
theorem jdzBin_ok_62_15 : checkJointDZBinSlimI jdzCert_62 jdzP_62 15 66 70 1 = true := by decide
theorem jdzBin_ok_62_20 : checkJointDZBinSlimI jdzCert_62 jdzP_62 20 86 90 1 = true := by decide
theorem jdzBin_ok_62_25 : checkJointDZBinSlimI jdzCert_62 jdzP_62 25 102 103 1 = true := by decide
theorem jdzBin_ok_62_30 : checkJointDZBinSlimI jdzCert_62 jdzP_62 30 107 108 1 = true := by decide
theorem jdzBin_ok_62_35 : checkJointDZBinSlimI jdzCert_62 jdzP_62 35 112 113 1 = true := by decide

end HermiteSVP.Bkz.JointDZData62
