import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_64_2 : checkJointDZShortCapSlimI jdzCert_64 2 = true := by decide
theorem jdzShort_ok_64_7 : checkJointDZShortCapSlimI jdzCert_64 7 = true := by decide
theorem jdzShort_ok_64_12 : checkJointDZShortCapSlimI jdzCert_64 12 = true := by decide
theorem jdzShort_ok_64_17 : checkJointDZShortCapSlimI jdzCert_64 17 = true := by decide
theorem jdzShort_ok_64_22 : checkJointDZShortCapSlimI jdzCert_64 22 = true := by decide
theorem jdzBin_ok_64_2 : checkJointDZBinSlimI jdzCert_64 jdzP_64 2 4002 4003 80 = true := by decide
theorem jdzBin_ok_64_7 : checkJointDZBinSlimI jdzCert_64 jdzP_64 7 2005 2006 40 = true := by decide
theorem jdzBin_ok_64_12 : checkJointDZBinSlimI jdzCert_64 jdzP_64 12 54 58 1 = true := by decide
theorem jdzBin_ok_64_17 : checkJointDZBinSlimI jdzCert_64 jdzP_64 17 74 78 1 = true := by decide
theorem jdzBin_ok_64_22 : checkJointDZBinSlimI jdzCert_64 jdzP_64 22 95 100 1 = true := by decide
theorem jdzBin_ok_64_27 : checkJointDZBinSlimI jdzCert_64 jdzP_64 27 104 105 1 = true := by decide
theorem jdzBin_ok_64_32 : checkJointDZBinSlimI jdzCert_64 jdzP_64 32 109 110 1 = true := by decide
theorem jdzBin_ok_64_37 : checkJointDZBinSlimI jdzCert_64 jdzP_64 37 227 228 2 = true := by decide

end HermiteSVP.Bkz.JointDZData64
