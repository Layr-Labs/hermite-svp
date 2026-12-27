import Submission.BkzMath.JointDZData63Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData63

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_63_4 : checkJointDZShortCapSlimI jdzCert_63 4 = true := by decide
theorem jdzShort_ok_63_9 : checkJointDZShortCapSlimI jdzCert_63 9 = true := by decide
theorem jdzShort_ok_63_14 : checkJointDZShortCapSlimI jdzCert_63 14 = true := by decide
theorem jdzShort_ok_63_19 : checkJointDZShortCapSlimI jdzCert_63 19 = true := by decide
theorem jdzBin_ok_63_4 : checkJointDZBinSlimI jdzCert_63 jdzP_63 4 2002 2003 40 = true := by decide
theorem jdzBin_ok_63_9 : checkJointDZBinSlimI jdzCert_63 jdzP_63 9 2007 2008 40 = true := by decide
theorem jdzBin_ok_63_14 : checkJointDZBinSlimI jdzCert_63 jdzP_63 14 62 66 1 = true := by decide
theorem jdzBin_ok_63_19 : checkJointDZBinSlimI jdzCert_63 jdzP_63 19 82 86 1 = true := by decide
theorem jdzBin_ok_63_24 : checkJointDZBinSlimI jdzCert_63 jdzP_63 24 101 102 1 = true := by decide
theorem jdzBin_ok_63_29 : checkJointDZBinSlimI jdzCert_63 jdzP_63 29 106 107 1 = true := by decide
theorem jdzBin_ok_63_34 : checkJointDZBinSlimI jdzCert_63 jdzP_63 34 111 112 1 = true := by decide

end HermiteSVP.Bkz.JointDZData63
