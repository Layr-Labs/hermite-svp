import Submission.BkzMath.ZubrilinaData46HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData46High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_46_5 : checkZubBinI zubCert_46 zubP_46 5 = true := by decide
theorem zubBin_ok_46_10 : checkZubBinI zubCert_46 zubP_46 10 = true := by decide
theorem zubBin_ok_46_15 : checkZubBinI zubCert_46 zubP_46 15 = true := by decide
theorem zubBin_ok_46_20 : checkZubBinI zubCert_46 zubP_46 20 = true := by decide
theorem zubBin_ok_46_25 : checkZubBinI zubCert_46 zubP_46 25 = true := by decide
theorem zubBin_ok_46_30 : checkZubBinI zubCert_46 zubP_46 30 = true := by decide
theorem zubBin_ok_46_35 : checkZubBinI zubCert_46 zubP_46 35 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData46High
