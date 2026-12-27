import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzShort_ok_56_1 : checkJointDZShortCapSlimI jdzCert_56 1 = true := by decide
theorem jdzShort_ok_56_6 : checkJointDZShortCapSlimI jdzCert_56 6 = true := by decide
theorem jdzShort_ok_56_11 : checkJointDZShortCapSlimI jdzCert_56 11 = true := by decide
theorem jdzShort_ok_56_16 : checkJointDZShortCapSlimI jdzCert_56 16 = true := by decide
theorem jdzShort_ok_56_21 : checkJointDZShortCapSlimI jdzCert_56 21 = true := by decide
theorem jdzBin_ok_56_1 : checkJointDZBinSlimI jdzCert_56 jdzP_56 1 4001 4002 80 = true := by decide
theorem jdzBin_ok_56_6 : checkJointDZBinSlimI jdzCert_56 jdzP_56 6 2004 2005 40 = true := by decide
theorem jdzBin_ok_56_11 : checkJointDZBinSlimI jdzCert_56 jdzP_56 11 51 54 1 = true := by decide
theorem jdzBin_ok_56_16 : checkJointDZBinSlimI jdzCert_56 jdzP_56 16 70 74 1 = true := by decide
theorem jdzBin_ok_56_21 : checkJointDZBinSlimI jdzCert_56 jdzP_56 21 90 95 1 = true := by decide
theorem jdzBin_ok_56_26 : checkJointDZBinSlimI jdzCert_56 jdzP_56 26 103 104 1 = true := by decide
theorem jdzBin_ok_56_31 : checkJointDZBinSlimI jdzCert_56 jdzP_56 31 108 109 1 = true := by decide
theorem jdzBin_ok_56_36 : checkJointDZBinSlimI jdzCert_56 jdzP_56 36 113 114 1 = true := by decide

end HermiteSVP.Bkz.JointDZData56
