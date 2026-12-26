import Submission.BkzMath.ZubrilinaData52HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData52High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_52 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_52
    (zubCert_52.tau0Num * zubCert_52.eNums.getD zubCert_52.gamNums.length 0)
    (zubCert_52.tau0Den * zubCert_52.eDen) zubCert_52.scP)) zubCert_52.wP = true := by decide
theorem zubWQR_ok_52 : checkSosI (polyShiftScaleI zubQ_52
    (zubCert_52.tau0Num * zubCert_52.eNums.getD zubCert_52.gamNums.length 0)
    (zubCert_52.tau0Den * zubCert_52.eDen) zubCert_52.scQ) zubCert_52.wQR = true := by decide
theorem zubWQL_ok_52 : checkSosI (polyMobiusLeftI zubQ_52
    (zubCert_52.tau0Num * zubCert_52.eNums.getD zubCert_52.gamNums.length 0)
    (zubCert_52.tau0Den * zubCert_52.eDen)) zubCert_52.wQL = true := by decide
theorem zubBin_ok_52_0 : checkZubBinI zubCert_52 zubP_52 0 = true := by decide
theorem zubBin_ok_52_1 : checkZubBinI zubCert_52 zubP_52 1 = true := by decide
theorem zubBin_ok_52_2 : checkZubBinI zubCert_52 zubP_52 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData52High
