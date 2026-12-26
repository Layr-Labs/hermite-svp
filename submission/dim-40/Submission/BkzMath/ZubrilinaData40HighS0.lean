import Submission.BkzMath.ZubrilinaData40HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData40High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_40 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_40
    (zubCert_40.tau0Num * zubCert_40.eNums.getD zubCert_40.gamNums.length 0)
    (zubCert_40.tau0Den * zubCert_40.eDen) zubCert_40.scP)) zubCert_40.wP = true := by decide
theorem zubWQR_ok_40 : checkSosI (polyShiftScaleI zubQ_40
    (zubCert_40.tau0Num * zubCert_40.eNums.getD zubCert_40.gamNums.length 0)
    (zubCert_40.tau0Den * zubCert_40.eDen) zubCert_40.scQ) zubCert_40.wQR = true := by decide
theorem zubWQL_ok_40 : checkSosI (polyMobiusLeftI zubQ_40
    (zubCert_40.tau0Num * zubCert_40.eNums.getD zubCert_40.gamNums.length 0)
    (zubCert_40.tau0Den * zubCert_40.eDen)) zubCert_40.wQL = true := by decide
theorem zubBin_ok_40_0 : checkZubBinI zubCert_40 zubP_40 0 = true := by decide
theorem zubBin_ok_40_1 : checkZubBinI zubCert_40 zubP_40 1 = true := by decide
theorem zubBin_ok_40_2 : checkZubBinI zubCert_40 zubP_40 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData40High
