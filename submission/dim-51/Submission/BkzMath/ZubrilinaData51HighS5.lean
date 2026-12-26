import Submission.BkzMath.ZubrilinaData51HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData51High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_51_7 : checkZubBinI zubCert_51 zubP_51 7 = true := by decide
theorem zubBin_ok_51_12 : checkZubBinI zubCert_51 zubP_51 12 = true := by decide
theorem zubBin_ok_51_17 : checkZubBinI zubCert_51 zubP_51 17 = true := by decide
theorem zubBin_ok_51_22 : checkZubBinI zubCert_51 zubP_51 22 = true := by decide
theorem zubBin_ok_51_27 : checkZubBinI zubCert_51 zubP_51 27 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData51High
