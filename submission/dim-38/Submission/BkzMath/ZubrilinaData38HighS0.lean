import Submission.BkzMath.ZubrilinaData38HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData38High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_38 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_38
    (zubCert_38.tau0Num * zubCert_38.eNums.getD zubCert_38.gamNums.length 0)
    (zubCert_38.tau0Den * zubCert_38.eDen) zubCert_38.scP)) zubCert_38.wP = true := by decide
theorem zubWQR_ok_38 : checkSosI (polyShiftScaleI zubQ_38
    (zubCert_38.tau0Num * zubCert_38.eNums.getD zubCert_38.gamNums.length 0)
    (zubCert_38.tau0Den * zubCert_38.eDen) zubCert_38.scQ) zubCert_38.wQR = true := by decide
theorem zubWQL_ok_38 : checkSosI (polyMobiusLeftI zubQ_38
    (zubCert_38.tau0Num * zubCert_38.eNums.getD zubCert_38.gamNums.length 0)
    (zubCert_38.tau0Den * zubCert_38.eDen)) zubCert_38.wQL = true := by decide
theorem zubBin_ok_38_0 : checkZubBinI zubCert_38 zubP_38 0 = true := by decide
theorem zubBin_ok_38_1 : checkZubBinI zubCert_38 zubP_38 1 = true := by decide
theorem zubBin_ok_38_2 : checkZubBinI zubCert_38 zubP_38 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData38High
