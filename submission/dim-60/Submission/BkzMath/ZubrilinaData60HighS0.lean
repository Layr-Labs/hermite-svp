import Submission.BkzMath.ZubrilinaData60HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData60High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_60 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_60
    (zubCert_60.tau0Num * zubCert_60.eNums.getD zubCert_60.gamNums.length 0)
    (zubCert_60.tau0Den * zubCert_60.eDen) zubCert_60.scP)) zubCert_60.wP = true := by decide
theorem zubWQR_ok_60 : checkSosI (polyShiftScaleI zubQ_60
    (zubCert_60.tau0Num * zubCert_60.eNums.getD zubCert_60.gamNums.length 0)
    (zubCert_60.tau0Den * zubCert_60.eDen) zubCert_60.scQ) zubCert_60.wQR = true := by decide
theorem zubWQL_ok_60 : checkSosI (polyMobiusLeftI zubQ_60
    (zubCert_60.tau0Num * zubCert_60.eNums.getD zubCert_60.gamNums.length 0)
    (zubCert_60.tau0Den * zubCert_60.eDen)) zubCert_60.wQL = true := by decide
theorem zubBin_ok_60_0 : checkZubBinI zubCert_60 zubP_60 0 = true := by decide
theorem zubBin_ok_60_1 : checkZubBinI zubCert_60 zubP_60 1 = true := by decide
theorem zubBin_ok_60_2 : checkZubBinI zubCert_60 zubP_60 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData60High
