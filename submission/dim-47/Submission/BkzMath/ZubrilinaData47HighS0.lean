import Submission.BkzMath.ZubrilinaData47HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData47High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_47 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_47
    (zubCert_47.tau0Num * zubCert_47.eNums.getD zubCert_47.gamNums.length 0)
    (zubCert_47.tau0Den * zubCert_47.eDen) zubCert_47.scP)) zubCert_47.wP = true := by decide
theorem zubWQR_ok_47 : checkSosI (polyShiftScaleI zubQ_47
    (zubCert_47.tau0Num * zubCert_47.eNums.getD zubCert_47.gamNums.length 0)
    (zubCert_47.tau0Den * zubCert_47.eDen) zubCert_47.scQ) zubCert_47.wQR = true := by decide
theorem zubWQL_ok_47 : checkSosI (polyMobiusLeftI zubQ_47
    (zubCert_47.tau0Num * zubCert_47.eNums.getD zubCert_47.gamNums.length 0)
    (zubCert_47.tau0Den * zubCert_47.eDen)) zubCert_47.wQL = true := by decide
theorem zubBin_ok_47_0 : checkZubBinI zubCert_47 zubP_47 0 = true := by decide
theorem zubBin_ok_47_1 : checkZubBinI zubCert_47 zubP_47 1 = true := by decide
theorem zubBin_ok_47_2 : checkZubBinI zubCert_47 zubP_47 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData47High
