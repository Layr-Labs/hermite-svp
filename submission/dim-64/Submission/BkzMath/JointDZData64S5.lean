import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_64_4 : checkJointDZShortCapSlimI jdzCert_64 4 = true := by decide
theorem jdzShort_ok_64_9 : checkJointDZShortCapSlimI jdzCert_64 9 = true := by decide
theorem jdzShort_ok_64_14 : checkJointDZShortCapSlimI jdzCert_64 14 = true := by decide
theorem jdzShort_ok_64_19 : checkJointDZShortCapSlimI jdzCert_64 19 = true := by decide
theorem jdzBin_ok_64_4 : checkJointDZBinSlimI jdzCert_64 jdzP_64 4 2002 2003 40 = true := by decide
theorem jdzBin_ok_64_9 : checkJointDZBinSlimI jdzCert_64 jdzP_64 9 2007 2008 40 = true := by decide
theorem jdzBin_ok_64_14 : checkJointDZBinSlimI jdzCert_64 jdzP_64 14 62 66 1 = true := by decide
theorem jdzBin_ok_64_19 : checkJointDZBinSlimI jdzCert_64 jdzP_64 19 82 86 1 = true := by decide
theorem jdzBin_ok_64_24 : checkJointDZBinSlimI jdzCert_64 jdzP_64 24 101 102 1 = true := by decide
theorem jdzBin_ok_64_29 : checkJointDZBinSlimI jdzCert_64 jdzP_64 29 106 107 1 = true := by decide
theorem jdzBin_ok_64_34 : checkJointDZBinSlimI jdzCert_64 jdzP_64 34 111 112 1 = true := by decide

end HermiteSVP.Bkz.JointDZData64
