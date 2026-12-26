import Submission.BkzMath.ZubrilinaData51HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData51High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_51_5 : checkZubBinI zubCert_51 zubP_51 5 = true := by decide
theorem zubBin_ok_51_10 : checkZubBinI zubCert_51 zubP_51 10 = true := by decide
theorem zubBin_ok_51_15 : checkZubBinI zubCert_51 zubP_51 15 = true := by decide
theorem zubBin_ok_51_20 : checkZubBinI zubCert_51 zubP_51 20 = true := by decide
theorem zubBin_ok_51_25 : checkZubBinI zubCert_51 zubP_51 25 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData51High
