import Submission.BkzMath.ZubrilinaData45HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData45High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_45 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_45
    (zubCert_45.tau0Num * zubCert_45.eNums.getD zubCert_45.gamNums.length 0)
    (zubCert_45.tau0Den * zubCert_45.eDen) zubCert_45.scP)) zubCert_45.wP = true := by decide
theorem zubWQR_ok_45 : checkSosI (polyShiftScaleI zubQ_45
    (zubCert_45.tau0Num * zubCert_45.eNums.getD zubCert_45.gamNums.length 0)
    (zubCert_45.tau0Den * zubCert_45.eDen) zubCert_45.scQ) zubCert_45.wQR = true := by decide
theorem zubWQL_ok_45 : checkSosI (polyMobiusLeftI zubQ_45
    (zubCert_45.tau0Num * zubCert_45.eNums.getD zubCert_45.gamNums.length 0)
    (zubCert_45.tau0Den * zubCert_45.eDen)) zubCert_45.wQL = true := by decide
theorem zubBin_ok_45_0 : checkZubBinI zubCert_45 zubP_45 0 = true := by decide
theorem zubBin_ok_45_1 : checkZubBinI zubCert_45 zubP_45 1 = true := by decide
theorem zubBin_ok_45_2 : checkZubBinI zubCert_45 zubP_45 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData45High
