import Submission.BkzMath.ZubrilinaData55HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData55High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_55 : checkSosI (polyScaleI (-1) (polyShiftScaleI zubP_55
    (zubCert_55.tau0Num * zubCert_55.eNums.getD zubCert_55.gamNums.length 0)
    (zubCert_55.tau0Den * zubCert_55.eDen) zubCert_55.scP)) zubCert_55.wP = true := by decide
theorem zubWQR_ok_55 : checkSosI (polyShiftScaleI zubQ_55
    (zubCert_55.tau0Num * zubCert_55.eNums.getD zubCert_55.gamNums.length 0)
    (zubCert_55.tau0Den * zubCert_55.eDen) zubCert_55.scQ) zubCert_55.wQR = true := by decide
theorem zubWQL_ok_55 : checkSosI (polyMobiusLeftI zubQ_55
    (zubCert_55.tau0Num * zubCert_55.eNums.getD zubCert_55.gamNums.length 0)
    (zubCert_55.tau0Den * zubCert_55.eDen)) zubCert_55.wQL = true := by decide
theorem zubBin_ok_55_0 : checkZubBinI zubCert_55 zubP_55 0 = true := by decide
theorem zubBin_ok_55_1 : checkZubBinI zubCert_55 zubP_55 1 = true := by decide
theorem zubBin_ok_55_2 : checkZubBinI zubCert_55 zubP_55 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData55High
