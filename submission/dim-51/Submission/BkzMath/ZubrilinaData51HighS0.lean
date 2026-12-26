import Submission.BkzMath.ZubrilinaData51HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData51High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_51 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_51
    (zubCert_51.tau0Num * zubCert_51.eNums.getD zubCert_51.gamNums.length 0)
    (zubCert_51.tau0Den * zubCert_51.eDen) zubCert_51.scP)) zubCert_51.wP = true := by decide
theorem zubWQR_ok_51 : checkSosI (polyShiftScaleI zubQ_51
    (zubCert_51.tau0Num * zubCert_51.eNums.getD zubCert_51.gamNums.length 0)
    (zubCert_51.tau0Den * zubCert_51.eDen) zubCert_51.scQ) zubCert_51.wQR = true := by decide
theorem zubWQL_ok_51 : checkSosI (polyMobiusLeftI zubQ_51
    (zubCert_51.tau0Num * zubCert_51.eNums.getD zubCert_51.gamNums.length 0)
    (zubCert_51.tau0Den * zubCert_51.eDen)) zubCert_51.wQL = true := by decide
theorem zubBin_ok_51_0 : checkZubBinI zubCert_51 zubP_51 0 = true := by decide
theorem zubBin_ok_51_1 : checkZubBinI zubCert_51 zubP_51 1 = true := by decide
theorem zubBin_ok_51_2 : checkZubBinI zubCert_51 zubP_51 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData51High
