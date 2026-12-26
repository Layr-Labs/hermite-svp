import Submission.BkzMath.ZubrilinaData44HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData44High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_44 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_44
    (zubCert_44.tau0Num * zubCert_44.eNums.getD zubCert_44.gamNums.length 0)
    (zubCert_44.tau0Den * zubCert_44.eDen) zubCert_44.scP)) zubCert_44.wP = true := by decide
theorem zubWQR_ok_44 : checkSosI (polyShiftScaleI zubQ_44
    (zubCert_44.tau0Num * zubCert_44.eNums.getD zubCert_44.gamNums.length 0)
    (zubCert_44.tau0Den * zubCert_44.eDen) zubCert_44.scQ) zubCert_44.wQR = true := by decide
theorem zubWQL_ok_44 : checkSosI (polyMobiusLeftI zubQ_44
    (zubCert_44.tau0Num * zubCert_44.eNums.getD zubCert_44.gamNums.length 0)
    (zubCert_44.tau0Den * zubCert_44.eDen)) zubCert_44.wQL = true := by decide
theorem zubBin_ok_44_0 : checkZubBinI zubCert_44 zubP_44 0 = true := by decide
theorem zubBin_ok_44_1 : checkZubBinI zubCert_44 zubP_44 1 = true := by decide
theorem zubBin_ok_44_2 : checkZubBinI zubCert_44 zubP_44 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData44High
