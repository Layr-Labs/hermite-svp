import Submission.BkzMath.ZubrilinaData61HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData61High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_61 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_61
    (zubCert_61.tau0Num * zubCert_61.eNums.getD zubCert_61.gamNums.length 0)
    (zubCert_61.tau0Den * zubCert_61.eDen) zubCert_61.scP)) zubCert_61.wP = true := by decide
theorem zubWQR_ok_61 : checkSosI (polyShiftScaleI zubQ_61
    (zubCert_61.tau0Num * zubCert_61.eNums.getD zubCert_61.gamNums.length 0)
    (zubCert_61.tau0Den * zubCert_61.eDen) zubCert_61.scQ) zubCert_61.wQR = true := by decide
theorem zubWQL_ok_61 : checkSosI (polyMobiusLeftI zubQ_61
    (zubCert_61.tau0Num * zubCert_61.eNums.getD zubCert_61.gamNums.length 0)
    (zubCert_61.tau0Den * zubCert_61.eDen)) zubCert_61.wQL = true := by decide
theorem zubBin_ok_61_0 : checkZubBinI zubCert_61 zubP_61 0 = true := by decide
theorem zubBin_ok_61_1 : checkZubBinI zubCert_61 zubP_61 1 = true := by decide
theorem zubBin_ok_61_2 : checkZubBinI zubCert_61 zubP_61 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData61High
