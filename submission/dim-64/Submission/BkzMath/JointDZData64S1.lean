import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_64_0 : checkJointDZShortCapSlimI jdzCert_64 0 = true := by decide
theorem jdzShort_ok_64_5 : checkJointDZShortCapSlimI jdzCert_64 5 = true := by decide
theorem jdzShort_ok_64_10 : checkJointDZShortCapSlimI jdzCert_64 10 = true := by decide
theorem jdzShort_ok_64_15 : checkJointDZShortCapSlimI jdzCert_64 15 = true := by decide
theorem jdzShort_ok_64_20 : checkJointDZShortCapSlimI jdzCert_64 20 = true := by decide
theorem jdzBin_ok_64_0 : checkJointDZBinSlimI jdzCert_64 jdzP_64 0 4000 4001 80 = true := by decide
theorem jdzBin_ok_64_5 : checkJointDZBinSlimI jdzCert_64 jdzP_64 5 2003 2004 40 = true := by decide
theorem jdzBin_ok_64_10 : checkJointDZBinSlimI jdzCert_64 jdzP_64 10 251 255 5 = true := by decide
theorem jdzBin_ok_64_15 : checkJointDZBinSlimI jdzCert_64 jdzP_64 15 66 70 1 = true := by decide
theorem jdzBin_ok_64_20 : checkJointDZBinSlimI jdzCert_64 jdzP_64 20 86 90 1 = true := by decide
theorem jdzBin_ok_64_25 : checkJointDZBinSlimI jdzCert_64 jdzP_64 25 102 103 1 = true := by decide
theorem jdzBin_ok_64_30 : checkJointDZBinSlimI jdzCert_64 jdzP_64 30 107 108 1 = true := by decide
theorem jdzBin_ok_64_35 : checkJointDZBinSlimI jdzCert_64 jdzP_64 35 112 113 1 = true := by decide

end HermiteSVP.Bkz.JointDZData64
