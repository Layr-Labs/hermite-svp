import Submission.BkzMath.ZubrilinaData64HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData64High

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaCert

theorem zubWP_ok_64 : checkSosSlimI (polyScaleI (-1) (polyShiftScaleBin zubP_64
    (zubCert_64.tau0Num * zubCert_64.eNums.getD zubCert_64.gamNums.length 0)
    (zubCert_64.tau0Den * zubCert_64.eDen) zubCert_64.scP)) zubCert_64.wP = true := by decide
theorem zubWQR_ok_64 : checkSosSlimI (polyShiftScaleBin zubQ_64
    (zubCert_64.tau0Num * zubCert_64.eNums.getD zubCert_64.gamNums.length 0)
    (zubCert_64.tau0Den * zubCert_64.eDen) zubCert_64.scQ) zubCert_64.wQR = true := by decide
theorem zubWQL_ok_64 : checkSosSlimI (polyMobiusBin zubQ_64
    (zubCert_64.tau0Num * zubCert_64.eNums.getD zubCert_64.gamNums.length 0)
    (zubCert_64.tau0Den * zubCert_64.eDen)) zubCert_64.wQL = true := by decide
theorem zubBin_ok_64_0 : checkZubBinI zubCert_64 zubP_64 0 = true := by decide
theorem zubBin_ok_64_1 : checkZubBinI zubCert_64 zubP_64 1 = true := by decide
theorem zubBin_ok_64_2 : checkZubBinI zubCert_64 zubP_64 2 = true := by decide

end HermiteSVP.Bkz.ZubrilinaData64High
