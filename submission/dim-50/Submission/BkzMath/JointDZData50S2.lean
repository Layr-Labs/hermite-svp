import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_50_1 : checkJointDZShortCapSlimI jdzCert_50 1 = true := by decide
theorem jdzShort_ok_50_6 : checkJointDZShortCapSlimI jdzCert_50 6 = true := by decide
theorem jdzShort_ok_50_11 : checkJointDZShortCapSlimI jdzCert_50 11 = true := by decide
theorem jdzShort_ok_50_16 : checkJointDZShortCapSlimI jdzCert_50 16 = true := by decide
theorem jdzShort_ok_50_21 : checkJointDZShortCapSlimI jdzCert_50 21 = true := by decide
theorem jdzBin_ok_50_1 : checkJointDZBinSlimI jdzCert_50 jdzP_50 1 4001 4002 100 = true := by decide
theorem jdzBin_ok_50_6 : checkJointDZBinSlimI jdzCert_50 jdzP_50 6 2004 2005 50 = true := by decide
theorem jdzBin_ok_50_11 : checkJointDZBinSlimI jdzCert_50 jdzP_50 11 41 44 1 = true := by decide
theorem jdzBin_ok_50_16 : checkJointDZBinSlimI jdzCert_50 jdzP_50 16 56 59 1 = true := by decide
theorem jdzBin_ok_50_21 : checkJointDZBinSlimI jdzCert_50 jdzP_50 21 71 74 1 = true := by decide
theorem jdzBin_ok_50_26 : checkJointDZBinSlimI jdzCert_50 jdzP_50 26 82 83 1 = true := by decide
theorem jdzBin_ok_50_31 : checkJointDZBinSlimI jdzCert_50 jdzP_50 31 87 88 1 = true := by decide
theorem jdzBin_ok_50_36 : checkJointDZBinSlimI jdzCert_50 jdzP_50 36 184 185 2 = true := by decide

end HermiteSVP.Bkz.JointDZData50
