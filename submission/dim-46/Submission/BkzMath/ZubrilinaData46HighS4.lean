import Submission.BkzMath.ZubrilinaData46HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData46High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_46_6 : checkZubBinI zubCert_46 zubP_46 6 = true := by decide
theorem zubBin_ok_46_11 : checkZubBinI zubCert_46 zubP_46 11 = true := by decide
theorem zubBin_ok_46_16 : checkZubBinI zubCert_46 zubP_46 16 = true := by decide
theorem zubBin_ok_46_21 : checkZubBinI zubCert_46 zubP_46 21 = true := by decide
theorem zubBin_ok_46_26 : checkZubBinI zubCert_46 zubP_46 26 = true := by decide
theorem zubBin_ok_46_31 : checkZubBinI zubCert_46 zubP_46 31 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData46High
