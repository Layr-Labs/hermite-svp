import Submission.BkzMath.ZubrilinaData49HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData49High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_49 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_49
    (zubCert_49.tau0Num * zubCert_49.eNums.getD zubCert_49.gamNums.length 0)
    (zubCert_49.tau0Den * zubCert_49.eDen) zubCert_49.scP)) zubCert_49.wP = true := by decide
theorem zubWQR_ok_49 : checkSosI (polyShiftScaleI zubQ_49
    (zubCert_49.tau0Num * zubCert_49.eNums.getD zubCert_49.gamNums.length 0)
    (zubCert_49.tau0Den * zubCert_49.eDen) zubCert_49.scQ) zubCert_49.wQR = true := by decide
theorem zubWQL_ok_49 : checkSosI (polyMobiusLeftI zubQ_49
    (zubCert_49.tau0Num * zubCert_49.eNums.getD zubCert_49.gamNums.length 0)
    (zubCert_49.tau0Den * zubCert_49.eDen)) zubCert_49.wQL = true := by decide
theorem zubBin_ok_49_0 : checkZubBinI zubCert_49 zubP_49 0 = true := by decide
theorem zubBin_ok_49_1 : checkZubBinI zubCert_49 zubP_49 1 = true := by decide
theorem zubBin_ok_49_2 : checkZubBinI zubCert_49 zubP_49 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData49High
