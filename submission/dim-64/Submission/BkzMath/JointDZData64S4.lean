import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_64_3 : checkJointDZShortCapSlimI jdzCert_64 3 = true := by decide
theorem jdzShort_ok_64_8 : checkJointDZShortCapSlimI jdzCert_64 8 = true := by decide
theorem jdzShort_ok_64_13 : checkJointDZShortCapSlimI jdzCert_64 13 = true := by decide
theorem jdzShort_ok_64_18 : checkJointDZShortCapSlimI jdzCert_64 18 = true := by decide
theorem jdzBin_ok_64_3 : checkJointDZBinSlimI jdzCert_64 jdzP_64 3 4003 4004 80 = true := by decide
theorem jdzBin_ok_64_8 : checkJointDZBinSlimI jdzCert_64 jdzP_64 8 2006 2007 40 = true := by decide
theorem jdzBin_ok_64_13 : checkJointDZBinSlimI jdzCert_64 jdzP_64 13 58 62 1 = true := by decide
theorem jdzBin_ok_64_18 : checkJointDZBinSlimI jdzCert_64 jdzP_64 18 78 82 1 = true := by decide
theorem jdzBin_ok_64_23 : checkJointDZBinSlimI jdzCert_64 jdzP_64 23 100 101 1 = true := by decide
theorem jdzBin_ok_64_28 : checkJointDZBinSlimI jdzCert_64 jdzP_64 28 105 106 1 = true := by decide
theorem jdzBin_ok_64_33 : checkJointDZBinSlimI jdzCert_64 jdzP_64 33 110 111 1 = true := by decide

end HermiteSVP.Bkz.JointDZData64
