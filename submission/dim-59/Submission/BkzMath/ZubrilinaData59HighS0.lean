import Submission.BkzMath.ZubrilinaData59HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData59High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_59 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_59
    (zubCert_59.tau0Num * zubCert_59.eNums.getD zubCert_59.gamNums.length 0)
    (zubCert_59.tau0Den * zubCert_59.eDen) zubCert_59.scP)) zubCert_59.wP = true := by decide
theorem zubWQR_ok_59 : checkSosI (polyShiftScaleI zubQ_59
    (zubCert_59.tau0Num * zubCert_59.eNums.getD zubCert_59.gamNums.length 0)
    (zubCert_59.tau0Den * zubCert_59.eDen) zubCert_59.scQ) zubCert_59.wQR = true := by decide
theorem zubWQL_ok_59 : checkSosI (polyMobiusLeftI zubQ_59
    (zubCert_59.tau0Num * zubCert_59.eNums.getD zubCert_59.gamNums.length 0)
    (zubCert_59.tau0Den * zubCert_59.eDen)) zubCert_59.wQL = true := by decide
theorem zubBin_ok_59_0 : checkZubBinI zubCert_59 zubP_59 0 = true := by decide
theorem zubBin_ok_59_1 : checkZubBinI zubCert_59 zubP_59 1 = true := by decide
theorem zubBin_ok_59_2 : checkZubBinI zubCert_59 zubP_59 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData59High
