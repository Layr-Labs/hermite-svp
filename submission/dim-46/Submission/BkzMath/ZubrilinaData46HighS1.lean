import Submission.BkzMath.ZubrilinaData46HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData46High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_46_3 : checkZubBinI zubCert_46 zubP_46 3 = true := by decide
theorem zubBin_ok_46_8 : checkZubBinI zubCert_46 zubP_46 8 = true := by decide
theorem zubBin_ok_46_13 : checkZubBinI zubCert_46 zubP_46 13 = true := by decide
theorem zubBin_ok_46_18 : checkZubBinI zubCert_46 zubP_46 18 = true := by decide
theorem zubBin_ok_46_23 : checkZubBinI zubCert_46 zubP_46 23 = true := by decide
theorem zubBin_ok_46_28 : checkZubBinI zubCert_46 zubP_46 28 = true := by decide
theorem zubBin_ok_46_33 : checkZubBinI zubCert_46 zubP_46 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData46High
