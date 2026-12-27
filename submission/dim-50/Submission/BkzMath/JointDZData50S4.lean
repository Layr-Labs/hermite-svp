import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_50_3 : checkJointDZShortCapSlimI jdzCert_50 3 = true := by decide
theorem jdzShort_ok_50_8 : checkJointDZShortCapSlimI jdzCert_50 8 = true := by decide
theorem jdzShort_ok_50_13 : checkJointDZShortCapSlimI jdzCert_50 13 = true := by decide
theorem jdzShort_ok_50_18 : checkJointDZShortCapSlimI jdzCert_50 18 = true := by decide
theorem jdzShort_ok_50_23 : checkJointDZShortCapSlimI jdzCert_50 23 = true := by decide
theorem jdzBin_ok_50_3 : checkJointDZBinSlimI jdzCert_50 jdzP_50 3 4003 4004 100 = true := by decide
theorem jdzBin_ok_50_8 : checkJointDZBinSlimI jdzCert_50 jdzP_50 8 2006 2007 50 = true := by decide
theorem jdzBin_ok_50_13 : checkJointDZBinSlimI jdzCert_50 jdzP_50 13 47 50 1 = true := by decide
theorem jdzBin_ok_50_18 : checkJointDZBinSlimI jdzCert_50 jdzP_50 18 62 65 1 = true := by decide
theorem jdzBin_ok_50_23 : checkJointDZBinSlimI jdzCert_50 jdzP_50 23 77 80 1 = true := by decide
theorem jdzBin_ok_50_28 : checkJointDZBinSlimI jdzCert_50 jdzP_50 28 84 85 1 = true := by decide
theorem jdzBin_ok_50_33 : checkJointDZBinSlimI jdzCert_50 jdzP_50 33 89 90 1 = true := by decide

end HermiteSVP.Bkz.JointDZData50
