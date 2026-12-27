import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_50_4 : checkJointDZShortCapSlimI jdzCert_50 4 = true := by decide
theorem jdzShort_ok_50_9 : checkJointDZShortCapSlimI jdzCert_50 9 = true := by decide
theorem jdzShort_ok_50_14 : checkJointDZShortCapSlimI jdzCert_50 14 = true := by decide
theorem jdzShort_ok_50_19 : checkJointDZShortCapSlimI jdzCert_50 19 = true := by decide
theorem jdzBin_ok_50_4 : checkJointDZBinSlimI jdzCert_50 jdzP_50 4 2002 2003 50 = true := by decide
theorem jdzBin_ok_50_9 : checkJointDZBinSlimI jdzCert_50 jdzP_50 9 2007 2008 50 = true := by decide
theorem jdzBin_ok_50_14 : checkJointDZBinSlimI jdzCert_50 jdzP_50 14 50 53 1 = true := by decide
theorem jdzBin_ok_50_19 : checkJointDZBinSlimI jdzCert_50 jdzP_50 19 65 68 1 = true := by decide
theorem jdzBin_ok_50_24 : checkJointDZBinSlimI jdzCert_50 jdzP_50 24 80 81 1 = true := by decide
theorem jdzBin_ok_50_29 : checkJointDZBinSlimI jdzCert_50 jdzP_50 29 85 86 1 = true := by decide
theorem jdzBin_ok_50_34 : checkJointDZBinSlimI jdzCert_50 jdzP_50 34 90 91 1 = true := by decide

end HermiteSVP.Bkz.JointDZData50
