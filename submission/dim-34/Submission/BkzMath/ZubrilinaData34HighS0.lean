import Submission.BkzMath.ZubrilinaData34HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData34High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_34 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_34
    (zubCert_34.tau0Num * zubCert_34.eNums.getD zubCert_34.gamNums.length 0)
    (zubCert_34.tau0Den * zubCert_34.eDen) zubCert_34.scP)) zubCert_34.wP = true := by decide
theorem zubWQR_ok_34 : checkSosI (polyShiftScaleI zubQ_34
    (zubCert_34.tau0Num * zubCert_34.eNums.getD zubCert_34.gamNums.length 0)
    (zubCert_34.tau0Den * zubCert_34.eDen) zubCert_34.scQ) zubCert_34.wQR = true := by decide
theorem zubWQL_ok_34 : checkSosI (polyMobiusLeftI zubQ_34
    (zubCert_34.tau0Num * zubCert_34.eNums.getD zubCert_34.gamNums.length 0)
    (zubCert_34.tau0Den * zubCert_34.eDen)) zubCert_34.wQL = true := by decide
theorem zubBin_ok_34_0 : checkZubBinI zubCert_34 zubP_34 0 = true := by decide
theorem zubBin_ok_34_1 : checkZubBinI zubCert_34 zubP_34 1 = true := by decide
theorem zubBin_ok_34_2 : checkZubBinI zubCert_34 zubP_34 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData34High
