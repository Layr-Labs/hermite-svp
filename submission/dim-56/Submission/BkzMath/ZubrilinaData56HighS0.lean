import Submission.BkzMath.ZubrilinaData56HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData56High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_56 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_56
    (zubCert_56.tau0Num * zubCert_56.eNums.getD zubCert_56.gamNums.length 0)
    (zubCert_56.tau0Den * zubCert_56.eDen) zubCert_56.scP)) zubCert_56.wP = true := by decide
theorem zubWQR_ok_56 : checkSosI (polyShiftScaleI zubQ_56
    (zubCert_56.tau0Num * zubCert_56.eNums.getD zubCert_56.gamNums.length 0)
    (zubCert_56.tau0Den * zubCert_56.eDen) zubCert_56.scQ) zubCert_56.wQR = true := by decide
theorem zubWQL_ok_56 : checkSosI (polyMobiusLeftI zubQ_56
    (zubCert_56.tau0Num * zubCert_56.eNums.getD zubCert_56.gamNums.length 0)
    (zubCert_56.tau0Den * zubCert_56.eDen)) zubCert_56.wQL = true := by decide
theorem zubBin_ok_56_0 : checkZubBinI zubCert_56 zubP_56 0 = true := by decide
theorem zubBin_ok_56_1 : checkZubBinI zubCert_56 zubP_56 1 = true := by decide
theorem zubBin_ok_56_2 : checkZubBinI zubCert_56 zubP_56 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData56High
