import Submission.BkzMath.ZubrilinaData56HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData56High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_56_7 : checkZubBinI zubCert_56 zubP_56 7 = true := by decide
theorem zubBin_ok_56_12 : checkZubBinI zubCert_56 zubP_56 12 = true := by decide
theorem zubBin_ok_56_17 : checkZubBinI zubCert_56 zubP_56 17 = true := by decide
theorem zubBin_ok_56_22 : checkZubBinI zubCert_56 zubP_56 22 = true := by decide
theorem zubBin_ok_56_27 : checkZubBinI zubCert_56 zubP_56 27 = true := by decide
theorem zubBin_ok_56_32 : checkZubBinI zubCert_56 zubP_56 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData56High
