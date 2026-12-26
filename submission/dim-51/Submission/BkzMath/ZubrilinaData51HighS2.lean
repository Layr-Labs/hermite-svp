import Submission.BkzMath.ZubrilinaData51HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData51High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_51_4 : checkZubBinI zubCert_51 zubP_51 4 = true := by decide
theorem zubBin_ok_51_9 : checkZubBinI zubCert_51 zubP_51 9 = true := by decide
theorem zubBin_ok_51_14 : checkZubBinI zubCert_51 zubP_51 14 = true := by decide
theorem zubBin_ok_51_19 : checkZubBinI zubCert_51 zubP_51 19 = true := by decide
theorem zubBin_ok_51_24 : checkZubBinI zubCert_51 zubP_51 24 = true := by decide
theorem zubBin_ok_51_29 : checkZubBinI zubCert_51 zubP_51 29 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData51High
