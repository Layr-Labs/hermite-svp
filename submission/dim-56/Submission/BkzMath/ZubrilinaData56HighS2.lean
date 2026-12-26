import Submission.BkzMath.ZubrilinaData56HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData56High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_56_4 : checkZubBinI zubCert_56 zubP_56 4 = true := by decide
theorem zubBin_ok_56_9 : checkZubBinI zubCert_56 zubP_56 9 = true := by decide
theorem zubBin_ok_56_14 : checkZubBinI zubCert_56 zubP_56 14 = true := by decide
theorem zubBin_ok_56_19 : checkZubBinI zubCert_56 zubP_56 19 = true := by decide
theorem zubBin_ok_56_24 : checkZubBinI zubCert_56 zubP_56 24 = true := by decide
theorem zubBin_ok_56_29 : checkZubBinI zubCert_56 zubP_56 29 = true := by decide
theorem zubBin_ok_56_34 : checkZubBinI zubCert_56 zubP_56 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData56High
