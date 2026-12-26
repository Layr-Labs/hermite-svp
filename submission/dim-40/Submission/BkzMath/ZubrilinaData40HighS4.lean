import Submission.BkzMath.ZubrilinaData40HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData40High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_40_6 : checkZubBinI zubCert_40 zubP_40 6 = true := by decide
theorem zubBin_ok_40_11 : checkZubBinI zubCert_40 zubP_40 11 = true := by decide
theorem zubBin_ok_40_16 : checkZubBinI zubCert_40 zubP_40 16 = true := by decide
theorem zubBin_ok_40_21 : checkZubBinI zubCert_40 zubP_40 21 = true := by decide
theorem zubBin_ok_40_26 : checkZubBinI zubCert_40 zubP_40 26 = true := by decide
theorem zubBin_ok_40_31 : checkZubBinI zubCert_40 zubP_40 31 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData40High
