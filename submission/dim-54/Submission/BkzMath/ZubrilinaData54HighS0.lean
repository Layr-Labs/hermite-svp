import Submission.BkzMath.ZubrilinaData54HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData54High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_54 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_54
    (zubCert_54.tau0Num * zubCert_54.eNums.getD zubCert_54.gamNums.length 0)
    (zubCert_54.tau0Den * zubCert_54.eDen) zubCert_54.scP)) zubCert_54.wP = true := by decide
theorem zubWQR_ok_54 : checkSosI (polyShiftScaleI zubQ_54
    (zubCert_54.tau0Num * zubCert_54.eNums.getD zubCert_54.gamNums.length 0)
    (zubCert_54.tau0Den * zubCert_54.eDen) zubCert_54.scQ) zubCert_54.wQR = true := by decide
theorem zubWQL_ok_54 : checkSosI (polyMobiusLeftI zubQ_54
    (zubCert_54.tau0Num * zubCert_54.eNums.getD zubCert_54.gamNums.length 0)
    (zubCert_54.tau0Den * zubCert_54.eDen)) zubCert_54.wQL = true := by decide
theorem zubBin_ok_54_0 : checkZubBinI zubCert_54 zubP_54 0 = true := by decide
theorem zubBin_ok_54_1 : checkZubBinI zubCert_54 zubP_54 1 = true := by decide
theorem zubBin_ok_54_2 : checkZubBinI zubCert_54 zubP_54 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData54High
