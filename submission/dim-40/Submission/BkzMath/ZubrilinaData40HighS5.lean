import Submission.BkzMath.ZubrilinaData40HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData40High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_40_7 : checkZubBinI zubCert_40 zubP_40 7 = true := by decide
theorem zubBin_ok_40_12 : checkZubBinI zubCert_40 zubP_40 12 = true := by decide
theorem zubBin_ok_40_17 : checkZubBinI zubCert_40 zubP_40 17 = true := by decide
theorem zubBin_ok_40_22 : checkZubBinI zubCert_40 zubP_40 22 = true := by decide
theorem zubBin_ok_40_27 : checkZubBinI zubCert_40 zubP_40 27 = true := by decide
theorem zubBin_ok_40_32 : checkZubBinI zubCert_40 zubP_40 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData40High
