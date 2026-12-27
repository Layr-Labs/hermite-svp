import Submission.BkzMath.ZubrilinaData62HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData62High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_62 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_62
    (zubCert_62.tau0Num * zubCert_62.eNums.getD zubCert_62.gamNums.length 0)
    (zubCert_62.tau0Den * zubCert_62.eDen) zubCert_62.scP)) zubCert_62.wP = true := by decide
theorem zubWQR_ok_62 : checkSosI (polyShiftScaleI zubQ_62
    (zubCert_62.tau0Num * zubCert_62.eNums.getD zubCert_62.gamNums.length 0)
    (zubCert_62.tau0Den * zubCert_62.eDen) zubCert_62.scQ) zubCert_62.wQR = true := by decide
theorem zubWQL_ok_62 : checkSosI (polyMobiusLeftI zubQ_62
    (zubCert_62.tau0Num * zubCert_62.eNums.getD zubCert_62.gamNums.length 0)
    (zubCert_62.tau0Den * zubCert_62.eDen)) zubCert_62.wQL = true := by decide
theorem zubBin_ok_62_0 : checkZubBinI zubCert_62 zubP_62 0 = true := by decide
theorem zubBin_ok_62_1 : checkZubBinI zubCert_62 zubP_62 1 = true := by decide
theorem zubBin_ok_62_2 : checkZubBinI zubCert_62 zubP_62 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData62High
