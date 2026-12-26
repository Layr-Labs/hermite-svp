import Submission.BkzMath.ZubrilinaData40HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData40High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_40_3 : checkZubBinI zubCert_40 zubP_40 3 = true := by decide
theorem zubBin_ok_40_8 : checkZubBinI zubCert_40 zubP_40 8 = true := by decide
theorem zubBin_ok_40_13 : checkZubBinI zubCert_40 zubP_40 13 = true := by decide
theorem zubBin_ok_40_18 : checkZubBinI zubCert_40 zubP_40 18 = true := by decide
theorem zubBin_ok_40_23 : checkZubBinI zubCert_40 zubP_40 23 = true := by decide
theorem zubBin_ok_40_28 : checkZubBinI zubCert_40 zubP_40 28 = true := by decide
theorem zubBin_ok_40_33 : checkZubBinI zubCert_40 zubP_40 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData40High
