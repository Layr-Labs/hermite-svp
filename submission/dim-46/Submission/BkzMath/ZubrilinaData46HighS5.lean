import Submission.BkzMath.ZubrilinaData46HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData46High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_46_7 : checkZubBinI zubCert_46 zubP_46 7 = true := by decide
theorem zubBin_ok_46_12 : checkZubBinI zubCert_46 zubP_46 12 = true := by decide
theorem zubBin_ok_46_17 : checkZubBinI zubCert_46 zubP_46 17 = true := by decide
theorem zubBin_ok_46_22 : checkZubBinI zubCert_46 zubP_46 22 = true := by decide
theorem zubBin_ok_46_27 : checkZubBinI zubCert_46 zubP_46 27 = true := by decide
theorem zubBin_ok_46_32 : checkZubBinI zubCert_46 zubP_46 32 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData46High
