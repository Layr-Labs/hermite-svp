import Submission.BkzMath.ZubrilinaData56HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData56High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_56_5 : checkZubBinI zubCert_56 zubP_56 5 = true := by decide
theorem zubBin_ok_56_10 : checkZubBinI zubCert_56 zubP_56 10 = true := by decide
theorem zubBin_ok_56_15 : checkZubBinI zubCert_56 zubP_56 15 = true := by decide
theorem zubBin_ok_56_20 : checkZubBinI zubCert_56 zubP_56 20 = true := by decide
theorem zubBin_ok_56_25 : checkZubBinI zubCert_56 zubP_56 25 = true := by decide
theorem zubBin_ok_56_30 : checkZubBinI zubCert_56 zubP_56 30 = true := by decide
theorem zubBin_ok_56_35 : checkZubBinI zubCert_56 zubP_56 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData56High
