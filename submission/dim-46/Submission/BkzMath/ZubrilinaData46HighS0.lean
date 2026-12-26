import Submission.BkzMath.ZubrilinaData46HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData46High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_46 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_46
    (zubCert_46.tau0Num * zubCert_46.eNums.getD zubCert_46.gamNums.length 0)
    (zubCert_46.tau0Den * zubCert_46.eDen) zubCert_46.scP)) zubCert_46.wP = true := by decide
theorem zubWQR_ok_46 : checkSosI (polyShiftScaleI zubQ_46
    (zubCert_46.tau0Num * zubCert_46.eNums.getD zubCert_46.gamNums.length 0)
    (zubCert_46.tau0Den * zubCert_46.eDen) zubCert_46.scQ) zubCert_46.wQR = true := by decide
theorem zubWQL_ok_46 : checkSosI (polyMobiusLeftI zubQ_46
    (zubCert_46.tau0Num * zubCert_46.eNums.getD zubCert_46.gamNums.length 0)
    (zubCert_46.tau0Den * zubCert_46.eDen)) zubCert_46.wQL = true := by decide
theorem zubBin_ok_46_0 : checkZubBinI zubCert_46 zubP_46 0 = true := by decide
theorem zubBin_ok_46_1 : checkZubBinI zubCert_46 zubP_46 1 = true := by decide
theorem zubBin_ok_46_2 : checkZubBinI zubCert_46 zubP_46 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData46High
