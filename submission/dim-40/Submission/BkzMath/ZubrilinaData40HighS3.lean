import Submission.BkzMath.ZubrilinaData40HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData40High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_40_5 : checkZubBinI zubCert_40 zubP_40 5 = true := by decide
theorem zubBin_ok_40_10 : checkZubBinI zubCert_40 zubP_40 10 = true := by decide
theorem zubBin_ok_40_15 : checkZubBinI zubCert_40 zubP_40 15 = true := by decide
theorem zubBin_ok_40_20 : checkZubBinI zubCert_40 zubP_40 20 = true := by decide
theorem zubBin_ok_40_25 : checkZubBinI zubCert_40 zubP_40 25 = true := by decide
theorem zubBin_ok_40_30 : checkZubBinI zubCert_40 zubP_40 30 = true := by decide
theorem zubBin_ok_40_35 : checkZubBinI zubCert_40 zubP_40 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData40High
