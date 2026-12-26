import Submission.BkzMath.ZubrilinaData39HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData39High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_39 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_39
    (zubCert_39.tau0Num * zubCert_39.eNums.getD zubCert_39.gamNums.length 0)
    (zubCert_39.tau0Den * zubCert_39.eDen) zubCert_39.scP)) zubCert_39.wP = true := by decide
theorem zubWQR_ok_39 : checkSosI (polyShiftScaleI zubQ_39
    (zubCert_39.tau0Num * zubCert_39.eNums.getD zubCert_39.gamNums.length 0)
    (zubCert_39.tau0Den * zubCert_39.eDen) zubCert_39.scQ) zubCert_39.wQR = true := by decide
theorem zubWQL_ok_39 : checkSosI (polyMobiusLeftI zubQ_39
    (zubCert_39.tau0Num * zubCert_39.eNums.getD zubCert_39.gamNums.length 0)
    (zubCert_39.tau0Den * zubCert_39.eDen)) zubCert_39.wQL = true := by decide
theorem zubBin_ok_39_0 : checkZubBinI zubCert_39 zubP_39 0 = true := by decide
theorem zubBin_ok_39_1 : checkZubBinI zubCert_39 zubP_39 1 = true := by decide
theorem zubBin_ok_39_2 : checkZubBinI zubCert_39 zubP_39 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData39High
