import Submission.BkzMath.JointDZData63Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData63

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_63_0 : checkJointDZShortCapSlimI jdzCert_63 0 = true := by decide
theorem jdzShort_ok_63_5 : checkJointDZShortCapSlimI jdzCert_63 5 = true := by decide
theorem jdzShort_ok_63_10 : checkJointDZShortCapSlimI jdzCert_63 10 = true := by decide
theorem jdzShort_ok_63_15 : checkJointDZShortCapSlimI jdzCert_63 15 = true := by decide
theorem jdzShort_ok_63_20 : checkJointDZShortCapSlimI jdzCert_63 20 = true := by decide
theorem jdzBin_ok_63_0 : checkJointDZBinSlimI jdzCert_63 jdzP_63 0 4000 4001 80 = true := by decide
theorem jdzBin_ok_63_5 : checkJointDZBinSlimI jdzCert_63 jdzP_63 5 2003 2004 40 = true := by decide
theorem jdzBin_ok_63_10 : checkJointDZBinSlimI jdzCert_63 jdzP_63 10 251 255 5 = true := by decide
theorem jdzBin_ok_63_15 : checkJointDZBinSlimI jdzCert_63 jdzP_63 15 66 70 1 = true := by decide
theorem jdzBin_ok_63_20 : checkJointDZBinSlimI jdzCert_63 jdzP_63 20 86 90 1 = true := by decide
theorem jdzBin_ok_63_25 : checkJointDZBinSlimI jdzCert_63 jdzP_63 25 102 103 1 = true := by decide
theorem jdzBin_ok_63_30 : checkJointDZBinSlimI jdzCert_63 jdzP_63 30 107 108 1 = true := by decide
theorem jdzBin_ok_63_35 : checkJointDZBinSlimI jdzCert_63 jdzP_63 35 112 113 1 = true := by decide

end HermiteSVP.Bkz.JointDZData63
