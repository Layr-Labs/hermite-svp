import Submission.BkzMath.ZubrilinaData63HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData63High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_63 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_63
    (zubCert_63.tau0Num * zubCert_63.eNums.getD zubCert_63.gamNums.length 0)
    (zubCert_63.tau0Den * zubCert_63.eDen) zubCert_63.scP)) zubCert_63.wP = true := by decide
theorem zubWQR_ok_63 : checkSosI (polyShiftScaleI zubQ_63
    (zubCert_63.tau0Num * zubCert_63.eNums.getD zubCert_63.gamNums.length 0)
    (zubCert_63.tau0Den * zubCert_63.eDen) zubCert_63.scQ) zubCert_63.wQR = true := by decide
theorem zubWQL_ok_63 : checkSosI (polyMobiusLeftI zubQ_63
    (zubCert_63.tau0Num * zubCert_63.eNums.getD zubCert_63.gamNums.length 0)
    (zubCert_63.tau0Den * zubCert_63.eDen)) zubCert_63.wQL = true := by decide
theorem zubBin_ok_63_0 : checkZubBinI zubCert_63 zubP_63 0 = true := by decide
theorem zubBin_ok_63_1 : checkZubBinI zubCert_63 zubP_63 1 = true := by decide
theorem zubBin_ok_63_2 : checkZubBinI zubCert_63 zubP_63 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData63High
