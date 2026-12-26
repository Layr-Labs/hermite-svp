import Submission.BkzMath.ZubrilinaData43HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData43High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_43 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_43
    (zubCert_43.tau0Num * zubCert_43.eNums.getD zubCert_43.gamNums.length 0)
    (zubCert_43.tau0Den * zubCert_43.eDen) zubCert_43.scP)) zubCert_43.wP = true := by decide
theorem zubWQR_ok_43 : checkSosI (polyShiftScaleI zubQ_43
    (zubCert_43.tau0Num * zubCert_43.eNums.getD zubCert_43.gamNums.length 0)
    (zubCert_43.tau0Den * zubCert_43.eDen) zubCert_43.scQ) zubCert_43.wQR = true := by decide
theorem zubWQL_ok_43 : checkSosI (polyMobiusLeftI zubQ_43
    (zubCert_43.tau0Num * zubCert_43.eNums.getD zubCert_43.gamNums.length 0)
    (zubCert_43.tau0Den * zubCert_43.eDen)) zubCert_43.wQL = true := by decide
theorem zubBin_ok_43_0 : checkZubBinI zubCert_43 zubP_43 0 = true := by decide
theorem zubBin_ok_43_1 : checkZubBinI zubCert_43 zubP_43 1 = true := by decide
theorem zubBin_ok_43_2 : checkZubBinI zubCert_43 zubP_43 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData43High
