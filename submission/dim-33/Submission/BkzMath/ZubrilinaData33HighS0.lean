import Submission.BkzMath.ZubrilinaData33HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData33High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_33 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_33
    (zubCert_33.tau0Num * zubCert_33.eNums.getD zubCert_33.gamNums.length 0)
    (zubCert_33.tau0Den * zubCert_33.eDen) zubCert_33.scP)) zubCert_33.wP = true := by decide
theorem zubWQR_ok_33 : checkSosI (polyShiftScaleI zubQ_33
    (zubCert_33.tau0Num * zubCert_33.eNums.getD zubCert_33.gamNums.length 0)
    (zubCert_33.tau0Den * zubCert_33.eDen) zubCert_33.scQ) zubCert_33.wQR = true := by decide
theorem zubWQL_ok_33 : checkSosI (polyMobiusLeftI zubQ_33
    (zubCert_33.tau0Num * zubCert_33.eNums.getD zubCert_33.gamNums.length 0)
    (zubCert_33.tau0Den * zubCert_33.eDen)) zubCert_33.wQL = true := by decide
theorem zubBin_ok_33_0 : checkZubBinI zubCert_33 zubP_33 0 = true := by decide
theorem zubBin_ok_33_1 : checkZubBinI zubCert_33 zubP_33 1 = true := by decide
theorem zubBin_ok_33_2 : checkZubBinI zubCert_33 zubP_33 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData33High
