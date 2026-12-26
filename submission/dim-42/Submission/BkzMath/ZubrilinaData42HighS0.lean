import Submission.BkzMath.ZubrilinaData42HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData42High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_42 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_42
    (zubCert_42.tau0Num * zubCert_42.eNums.getD zubCert_42.gamNums.length 0)
    (zubCert_42.tau0Den * zubCert_42.eDen) zubCert_42.scP)) zubCert_42.wP = true := by decide
theorem zubWQR_ok_42 : checkSosI (polyShiftScaleI zubQ_42
    (zubCert_42.tau0Num * zubCert_42.eNums.getD zubCert_42.gamNums.length 0)
    (zubCert_42.tau0Den * zubCert_42.eDen) zubCert_42.scQ) zubCert_42.wQR = true := by decide
theorem zubWQL_ok_42 : checkSosI (polyMobiusLeftI zubQ_42
    (zubCert_42.tau0Num * zubCert_42.eNums.getD zubCert_42.gamNums.length 0)
    (zubCert_42.tau0Den * zubCert_42.eDen)) zubCert_42.wQL = true := by decide
theorem zubBin_ok_42_0 : checkZubBinI zubCert_42 zubP_42 0 = true := by decide
theorem zubBin_ok_42_1 : checkZubBinI zubCert_42 zubP_42 1 = true := by decide
theorem zubBin_ok_42_2 : checkZubBinI zubCert_42 zubP_42 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData42High
