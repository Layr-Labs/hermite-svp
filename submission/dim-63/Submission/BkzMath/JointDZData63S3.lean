import Submission.BkzMath.JointDZData63Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData63

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_63_2 : checkJointDZShortCapSlimI jdzCert_63 2 = true := by decide
theorem jdzShort_ok_63_7 : checkJointDZShortCapSlimI jdzCert_63 7 = true := by decide
theorem jdzShort_ok_63_12 : checkJointDZShortCapSlimI jdzCert_63 12 = true := by decide
theorem jdzShort_ok_63_17 : checkJointDZShortCapSlimI jdzCert_63 17 = true := by decide
theorem jdzShort_ok_63_22 : checkJointDZShortCapSlimI jdzCert_63 22 = true := by decide
theorem jdzBin_ok_63_2 : checkJointDZBinSlimI jdzCert_63 jdzP_63 2 4002 4003 80 = true := by decide
theorem jdzBin_ok_63_7 : checkJointDZBinSlimI jdzCert_63 jdzP_63 7 2005 2006 40 = true := by decide
theorem jdzBin_ok_63_12 : checkJointDZBinSlimI jdzCert_63 jdzP_63 12 54 58 1 = true := by decide
theorem jdzBin_ok_63_17 : checkJointDZBinSlimI jdzCert_63 jdzP_63 17 74 78 1 = true := by decide
theorem jdzBin_ok_63_22 : checkJointDZBinSlimI jdzCert_63 jdzP_63 22 95 100 1 = true := by decide
theorem jdzBin_ok_63_27 : checkJointDZBinSlimI jdzCert_63 jdzP_63 27 104 105 1 = true := by decide
theorem jdzBin_ok_63_32 : checkJointDZBinSlimI jdzCert_63 jdzP_63 32 109 110 1 = true := by decide
theorem jdzBin_ok_63_37 : checkJointDZBinSlimI jdzCert_63 jdzP_63 37 227 228 2 = true := by decide

end HermiteSVP.Bkz.JointDZData63
