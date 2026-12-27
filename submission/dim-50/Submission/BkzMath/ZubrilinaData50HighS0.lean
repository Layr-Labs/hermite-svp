import Submission.BkzMath.ZubrilinaData50HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData50High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_50 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_50
    (zubCert_50.tau0Num * zubCert_50.eNums.getD zubCert_50.gamNums.length 0)
    (zubCert_50.tau0Den * zubCert_50.eDen) zubCert_50.scP)) zubCert_50.wP = true := by decide
theorem zubWQR_ok_50 : checkSosI (polyShiftScaleI zubQ_50
    (zubCert_50.tau0Num * zubCert_50.eNums.getD zubCert_50.gamNums.length 0)
    (zubCert_50.tau0Den * zubCert_50.eDen) zubCert_50.scQ) zubCert_50.wQR = true := by decide
theorem zubWQL_ok_50 : checkSosI (polyMobiusLeftI zubQ_50
    (zubCert_50.tau0Num * zubCert_50.eNums.getD zubCert_50.gamNums.length 0)
    (zubCert_50.tau0Den * zubCert_50.eDen)) zubCert_50.wQL = true := by decide
theorem zubBin_ok_50_0 : checkZubBinI zubCert_50 zubP_50 0 = true := by decide
theorem zubBin_ok_50_1 : checkZubBinI zubCert_50 zubP_50 1 = true := by decide
theorem zubBin_ok_50_2 : checkZubBinI zubCert_50 zubP_50 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData50High
