import Submission.BkzMath.ZubrilinaData46HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData46High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_46_4 : checkZubBinI zubCert_46 zubP_46 4 = true := by decide
theorem zubBin_ok_46_9 : checkZubBinI zubCert_46 zubP_46 9 = true := by decide
theorem zubBin_ok_46_14 : checkZubBinI zubCert_46 zubP_46 14 = true := by decide
theorem zubBin_ok_46_19 : checkZubBinI zubCert_46 zubP_46 19 = true := by decide
theorem zubBin_ok_46_24 : checkZubBinI zubCert_46 zubP_46 24 = true := by decide
theorem zubBin_ok_46_29 : checkZubBinI zubCert_46 zubP_46 29 = true := by decide
theorem zubBin_ok_46_34 : checkZubBinI zubCert_46 zubP_46 34 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData46High
