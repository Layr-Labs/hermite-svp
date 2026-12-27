import Submission.BkzMath.JointDZData63Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData63

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_63_3 : checkJointDZShortCapSlimI jdzCert_63 3 = true := by decide
theorem jdzShort_ok_63_8 : checkJointDZShortCapSlimI jdzCert_63 8 = true := by decide
theorem jdzShort_ok_63_13 : checkJointDZShortCapSlimI jdzCert_63 13 = true := by decide
theorem jdzShort_ok_63_18 : checkJointDZShortCapSlimI jdzCert_63 18 = true := by decide
theorem jdzBin_ok_63_3 : checkJointDZBinSlimI jdzCert_63 jdzP_63 3 4003 4004 80 = true := by decide
theorem jdzBin_ok_63_8 : checkJointDZBinSlimI jdzCert_63 jdzP_63 8 2006 2007 40 = true := by decide
theorem jdzBin_ok_63_13 : checkJointDZBinSlimI jdzCert_63 jdzP_63 13 58 62 1 = true := by decide
theorem jdzBin_ok_63_18 : checkJointDZBinSlimI jdzCert_63 jdzP_63 18 78 82 1 = true := by decide
theorem jdzBin_ok_63_23 : checkJointDZBinSlimI jdzCert_63 jdzP_63 23 100 101 1 = true := by decide
theorem jdzBin_ok_63_28 : checkJointDZBinSlimI jdzCert_63 jdzP_63 28 105 106 1 = true := by decide
theorem jdzBin_ok_63_33 : checkJointDZBinSlimI jdzCert_63 jdzP_63 33 110 111 1 = true := by decide

end HermiteSVP.Bkz.JointDZData63
