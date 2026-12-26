import Submission.BkzMath.ZubrilinaData37HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData37High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_37 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_37
    (zubCert_37.tau0Num * zubCert_37.eNums.getD zubCert_37.gamNums.length 0)
    (zubCert_37.tau0Den * zubCert_37.eDen) zubCert_37.scP)) zubCert_37.wP = true := by decide
theorem zubWQR_ok_37 : checkSosI (polyShiftScaleI zubQ_37
    (zubCert_37.tau0Num * zubCert_37.eNums.getD zubCert_37.gamNums.length 0)
    (zubCert_37.tau0Den * zubCert_37.eDen) zubCert_37.scQ) zubCert_37.wQR = true := by decide
theorem zubWQL_ok_37 : checkSosI (polyMobiusLeftI zubQ_37
    (zubCert_37.tau0Num * zubCert_37.eNums.getD zubCert_37.gamNums.length 0)
    (zubCert_37.tau0Den * zubCert_37.eDen)) zubCert_37.wQL = true := by decide
theorem zubBin_ok_37_0 : checkZubBinI zubCert_37 zubP_37 0 = true := by decide
theorem zubBin_ok_37_1 : checkZubBinI zubCert_37 zubP_37 1 = true := by decide
theorem zubBin_ok_37_2 : checkZubBinI zubCert_37 zubP_37 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData37High
