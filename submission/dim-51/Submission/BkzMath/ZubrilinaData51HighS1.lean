import Submission.BkzMath.ZubrilinaData51HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData51High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_51_3 : checkZubBinI zubCert_51 zubP_51 3 = true := by decide
theorem zubBin_ok_51_8 : checkZubBinI zubCert_51 zubP_51 8 = true := by decide
theorem zubBin_ok_51_13 : checkZubBinI zubCert_51 zubP_51 13 = true := by decide
theorem zubBin_ok_51_18 : checkZubBinI zubCert_51 zubP_51 18 = true := by decide
theorem zubBin_ok_51_23 : checkZubBinI zubCert_51 zubP_51 23 = true := by decide
theorem zubBin_ok_51_28 : checkZubBinI zubCert_51 zubP_51 28 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData51High
