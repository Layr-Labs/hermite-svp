import Submission.BkzMath.ZubrilinaData56HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData56High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_56_3 : checkZubBinI zubCert_56 zubP_56 3 = true := by decide
theorem zubBin_ok_56_8 : checkZubBinI zubCert_56 zubP_56 8 = true := by decide
theorem zubBin_ok_56_13 : checkZubBinI zubCert_56 zubP_56 13 = true := by decide
theorem zubBin_ok_56_18 : checkZubBinI zubCert_56 zubP_56 18 = true := by decide
theorem zubBin_ok_56_23 : checkZubBinI zubCert_56 zubP_56 23 = true := by decide
theorem zubBin_ok_56_28 : checkZubBinI zubCert_56 zubP_56 28 = true := by decide
theorem zubBin_ok_56_33 : checkZubBinI zubCert_56 zubP_56 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData56High
