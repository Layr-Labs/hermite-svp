import Submission.BkzMath.ZubrilinaData42HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData42High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubBin_ok_42_3 : checkZubBinI zubCert_42 zubP_42 3 = true := by decide
theorem zubBin_ok_42_8 : checkZubBinI zubCert_42 zubP_42 8 = true := by decide
theorem zubBin_ok_42_13 : checkZubBinI zubCert_42 zubP_42 13 = true := by decide
theorem zubBin_ok_42_18 : checkZubBinI zubCert_42 zubP_42 18 = true := by decide
theorem zubBin_ok_42_23 : checkZubBinI zubCert_42 zubP_42 23 = true := by decide
theorem zubBin_ok_42_28 : checkZubBinI zubCert_42 zubP_42 28 = true := by decide
theorem zubBin_ok_42_33 : checkZubBinI zubCert_42 zubP_42 33 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData42High
