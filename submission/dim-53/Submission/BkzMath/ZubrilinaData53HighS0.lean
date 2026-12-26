import Submission.BkzMath.ZubrilinaData53HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData53High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_53 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_53
    (zubCert_53.tau0Num * zubCert_53.eNums.getD zubCert_53.gamNums.length 0)
    (zubCert_53.tau0Den * zubCert_53.eDen) zubCert_53.scP)) zubCert_53.wP = true := by decide
theorem zubWQR_ok_53 : checkSosI (polyShiftScaleI zubQ_53
    (zubCert_53.tau0Num * zubCert_53.eNums.getD zubCert_53.gamNums.length 0)
    (zubCert_53.tau0Den * zubCert_53.eDen) zubCert_53.scQ) zubCert_53.wQR = true := by decide
theorem zubWQL_ok_53 : checkSosI (polyMobiusLeftI zubQ_53
    (zubCert_53.tau0Num * zubCert_53.eNums.getD zubCert_53.gamNums.length 0)
    (zubCert_53.tau0Den * zubCert_53.eDen)) zubCert_53.wQL = true := by decide
theorem zubBin_ok_53_0 : checkZubBinI zubCert_53 zubP_53 0 = true := by decide
theorem zubBin_ok_53_1 : checkZubBinI zubCert_53 zubP_53 1 = true := by decide
theorem zubBin_ok_53_2 : checkZubBinI zubCert_53 zubP_53 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData53High
