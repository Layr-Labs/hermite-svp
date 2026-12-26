import Submission.BkzMath.ZubrilinaData42HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData42High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_42_6 : checkZubBinI zubCert_42 zubP_42 6 = true := by decide
theorem zubBin_ok_42_11 : checkZubBinI zubCert_42 zubP_42 11 = true := by decide
theorem zubBin_ok_42_16 : checkZubBinI zubCert_42 zubP_42 16 = true := by decide
theorem zubBin_ok_42_21 : checkZubBinI zubCert_42 zubP_42 21 = true := by decide
theorem zubBin_ok_42_26 : checkZubBinI zubCert_42 zubP_42 26 = true := by decide
theorem zubBin_ok_42_31 : checkZubBinI zubCert_42 zubP_42 31 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData42High
