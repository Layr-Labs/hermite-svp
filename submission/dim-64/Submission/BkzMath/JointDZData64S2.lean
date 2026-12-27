import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_64_1 : checkJointDZShortCapSlimI jdzCert_64 1 = true := by decide
theorem jdzShort_ok_64_6 : checkJointDZShortCapSlimI jdzCert_64 6 = true := by decide
theorem jdzShort_ok_64_11 : checkJointDZShortCapSlimI jdzCert_64 11 = true := by decide
theorem jdzShort_ok_64_16 : checkJointDZShortCapSlimI jdzCert_64 16 = true := by decide
theorem jdzShort_ok_64_21 : checkJointDZShortCapSlimI jdzCert_64 21 = true := by decide
theorem jdzBin_ok_64_1 : checkJointDZBinSlimI jdzCert_64 jdzP_64 1 4001 4002 80 = true := by decide
theorem jdzBin_ok_64_6 : checkJointDZBinSlimI jdzCert_64 jdzP_64 6 2004 2005 40 = true := by decide
theorem jdzBin_ok_64_11 : checkJointDZBinSlimI jdzCert_64 jdzP_64 11 51 54 1 = true := by decide
theorem jdzBin_ok_64_16 : checkJointDZBinSlimI jdzCert_64 jdzP_64 16 70 74 1 = true := by decide
theorem jdzBin_ok_64_21 : checkJointDZBinSlimI jdzCert_64 jdzP_64 21 90 95 1 = true := by decide
theorem jdzBin_ok_64_26 : checkJointDZBinSlimI jdzCert_64 jdzP_64 26 103 104 1 = true := by decide
theorem jdzBin_ok_64_31 : checkJointDZBinSlimI jdzCert_64 jdzP_64 31 108 109 1 = true := by decide
theorem jdzBin_ok_64_36 : checkJointDZBinSlimI jdzCert_64 jdzP_64 36 226 227 2 = true := by decide

end HermiteSVP.Bkz.JointDZData64
