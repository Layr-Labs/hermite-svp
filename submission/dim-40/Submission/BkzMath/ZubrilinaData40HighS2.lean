import Submission.BkzMath.ZubrilinaData40HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData40High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_40_4 : checkZubBinI zubCert_40 zubP_40 4 = true := by decide
theorem zubBin_ok_40_9 : checkZubBinI zubCert_40 zubP_40 9 = true := by decide
theorem zubBin_ok_40_14 : checkZubBinI zubCert_40 zubP_40 14 = true := by decide
theorem zubBin_ok_40_19 : checkZubBinI zubCert_40 zubP_40 19 = true := by decide
theorem zubBin_ok_40_24 : checkZubBinI zubCert_40 zubP_40 24 = true := by decide
theorem zubBin_ok_40_29 : checkZubBinI zubCert_40 zubP_40 29 = true := by decide
theorem zubBin_ok_40_34 : checkZubBinI zubCert_40 zubP_40 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData40High
