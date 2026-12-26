import Submission.BkzMath.ZubrilinaData51HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData51High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_51_6 : checkZubBinI zubCert_51 zubP_51 6 = true := by decide
theorem zubBin_ok_51_11 : checkZubBinI zubCert_51 zubP_51 11 = true := by decide
theorem zubBin_ok_51_16 : checkZubBinI zubCert_51 zubP_51 16 = true := by decide
theorem zubBin_ok_51_21 : checkZubBinI zubCert_51 zubP_51 21 = true := by decide
theorem zubBin_ok_51_26 : checkZubBinI zubCert_51 zubP_51 26 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData51High
