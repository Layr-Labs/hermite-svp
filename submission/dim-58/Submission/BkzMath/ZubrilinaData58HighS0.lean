import Submission.BkzMath.ZubrilinaData58HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData58High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_58 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_58
    (zubCert_58.tau0Num * zubCert_58.eNums.getD zubCert_58.gamNums.length 0)
    (zubCert_58.tau0Den * zubCert_58.eDen) zubCert_58.scP)) zubCert_58.wP = true := by decide
theorem zubWQR_ok_58 : checkSosI (polyShiftScaleI zubQ_58
    (zubCert_58.tau0Num * zubCert_58.eNums.getD zubCert_58.gamNums.length 0)
    (zubCert_58.tau0Den * zubCert_58.eDen) zubCert_58.scQ) zubCert_58.wQR = true := by decide
theorem zubWQL_ok_58 : checkSosI (polyMobiusLeftI zubQ_58
    (zubCert_58.tau0Num * zubCert_58.eNums.getD zubCert_58.gamNums.length 0)
    (zubCert_58.tau0Den * zubCert_58.eDen)) zubCert_58.wQL = true := by decide
theorem zubBin_ok_58_0 : checkZubBinI zubCert_58 zubP_58 0 = true := by decide
theorem zubBin_ok_58_1 : checkZubBinI zubCert_58 zubP_58 1 = true := by decide
theorem zubBin_ok_58_2 : checkZubBinI zubCert_58 zubP_58 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData58High
