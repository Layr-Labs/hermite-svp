import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_50_2 : checkJointDZShortCapSlimI jdzCert_50 2 = true := by decide
theorem jdzShort_ok_50_7 : checkJointDZShortCapSlimI jdzCert_50 7 = true := by decide
theorem jdzShort_ok_50_12 : checkJointDZShortCapSlimI jdzCert_50 12 = true := by decide
theorem jdzShort_ok_50_17 : checkJointDZShortCapSlimI jdzCert_50 17 = true := by decide
theorem jdzShort_ok_50_22 : checkJointDZShortCapSlimI jdzCert_50 22 = true := by decide
theorem jdzBin_ok_50_2 : checkJointDZBinSlimI jdzCert_50 jdzP_50 2 4002 4003 100 = true := by decide
theorem jdzBin_ok_50_7 : checkJointDZBinSlimI jdzCert_50 jdzP_50 7 2005 2006 50 = true := by decide
theorem jdzBin_ok_50_12 : checkJointDZBinSlimI jdzCert_50 jdzP_50 12 44 47 1 = true := by decide
theorem jdzBin_ok_50_17 : checkJointDZBinSlimI jdzCert_50 jdzP_50 17 59 62 1 = true := by decide
theorem jdzBin_ok_50_22 : checkJointDZBinSlimI jdzCert_50 jdzP_50 22 74 77 1 = true := by decide
theorem jdzBin_ok_50_27 : checkJointDZBinSlimI jdzCert_50 jdzP_50 27 83 84 1 = true := by decide
theorem jdzBin_ok_50_32 : checkJointDZBinSlimI jdzCert_50 jdzP_50 32 88 89 1 = true := by decide
theorem jdzBin_ok_50_37 : checkJointDZBinSlimI jdzCert_50 jdzP_50 37 185 186 2 = true := by decide

end HermiteSVP.Bkz.JointDZData50
