import Submission.BkzMath.JointDZData63Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData63

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_63_1 : checkJointDZShortCapSlimI jdzCert_63 1 = true := by decide
theorem jdzShort_ok_63_6 : checkJointDZShortCapSlimI jdzCert_63 6 = true := by decide
theorem jdzShort_ok_63_11 : checkJointDZShortCapSlimI jdzCert_63 11 = true := by decide
theorem jdzShort_ok_63_16 : checkJointDZShortCapSlimI jdzCert_63 16 = true := by decide
theorem jdzShort_ok_63_21 : checkJointDZShortCapSlimI jdzCert_63 21 = true := by decide
theorem jdzBin_ok_63_1 : checkJointDZBinSlimI jdzCert_63 jdzP_63 1 4001 4002 80 = true := by decide
theorem jdzBin_ok_63_6 : checkJointDZBinSlimI jdzCert_63 jdzP_63 6 2004 2005 40 = true := by decide
theorem jdzBin_ok_63_11 : checkJointDZBinSlimI jdzCert_63 jdzP_63 11 51 54 1 = true := by decide
theorem jdzBin_ok_63_16 : checkJointDZBinSlimI jdzCert_63 jdzP_63 16 70 74 1 = true := by decide
theorem jdzBin_ok_63_21 : checkJointDZBinSlimI jdzCert_63 jdzP_63 21 90 95 1 = true := by decide
theorem jdzBin_ok_63_26 : checkJointDZBinSlimI jdzCert_63 jdzP_63 26 103 104 1 = true := by decide
theorem jdzBin_ok_63_31 : checkJointDZBinSlimI jdzCert_63 jdzP_63 31 108 109 1 = true := by decide
theorem jdzBin_ok_63_36 : checkJointDZBinSlimI jdzCert_63 jdzP_63 36 226 227 2 = true := by decide

end HermiteSVP.Bkz.JointDZData63
