import Submission.BkzMath.ZubrilinaData41HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData41High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_41 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_41
    (zubCert_41.tau0Num * zubCert_41.eNums.getD zubCert_41.gamNums.length 0)
    (zubCert_41.tau0Den * zubCert_41.eDen) zubCert_41.scP)) zubCert_41.wP = true := by decide
theorem zubWQR_ok_41 : checkSosI (polyShiftScaleI zubQ_41
    (zubCert_41.tau0Num * zubCert_41.eNums.getD zubCert_41.gamNums.length 0)
    (zubCert_41.tau0Den * zubCert_41.eDen) zubCert_41.scQ) zubCert_41.wQR = true := by decide
theorem zubWQL_ok_41 : checkSosI (polyMobiusLeftI zubQ_41
    (zubCert_41.tau0Num * zubCert_41.eNums.getD zubCert_41.gamNums.length 0)
    (zubCert_41.tau0Den * zubCert_41.eDen)) zubCert_41.wQL = true := by decide
theorem zubBin_ok_41_0 : checkZubBinI zubCert_41 zubP_41 0 = true := by decide
theorem zubBin_ok_41_1 : checkZubBinI zubCert_41 zubP_41 1 = true := by decide
theorem zubBin_ok_41_2 : checkZubBinI zubCert_41 zubP_41 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData41High
