import Submission.BkzMath.ZubrilinaData57HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData57High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_57 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_57
    (zubCert_57.tau0Num * zubCert_57.eNums.getD zubCert_57.gamNums.length 0)
    (zubCert_57.tau0Den * zubCert_57.eDen) zubCert_57.scP)) zubCert_57.wP = true := by decide
theorem zubWQR_ok_57 : checkSosI (polyShiftScaleI zubQ_57
    (zubCert_57.tau0Num * zubCert_57.eNums.getD zubCert_57.gamNums.length 0)
    (zubCert_57.tau0Den * zubCert_57.eDen) zubCert_57.scQ) zubCert_57.wQR = true := by decide
theorem zubWQL_ok_57 : checkSosI (polyMobiusLeftI zubQ_57
    (zubCert_57.tau0Num * zubCert_57.eNums.getD zubCert_57.gamNums.length 0)
    (zubCert_57.tau0Den * zubCert_57.eDen)) zubCert_57.wQL = true := by decide
theorem zubBin_ok_57_0 : checkZubBinI zubCert_57 zubP_57 0 = true := by decide
theorem zubBin_ok_57_1 : checkZubBinI zubCert_57 zubP_57 1 = true := by decide
theorem zubBin_ok_57_2 : checkZubBinI zubCert_57 zubP_57 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData57High
