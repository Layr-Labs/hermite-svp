import Submission.BkzMath.JointDZData35Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData35
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem radialWP_ok : checkSosSlimI (polyScaleI (-1) (polyShiftScaleBin radialP
    (radialCert.tau0Num * radialCert.eNums.getD radialCert.gamNums.length 0)
    (radialCert.tau0Den * radialCert.eDen) radialCert.scP)) radialCert.wP = true := by decide +kernel
theorem radialWQR_ok : checkSosSlimI (polyShiftScaleBin radialQ
    (radialCert.tau0Num * radialCert.eNums.getD radialCert.gamNums.length 0)
    (radialCert.tau0Den * radialCert.eDen) radialCert.scQ) radialCert.wQR = true := by decide +kernel
theorem radialWQL_ok : checkSosSlimI (polyMobiusBin radialQ
    (radialCert.tau0Num * radialCert.eNums.getD radialCert.gamNums.length 0)
    (radialCert.tau0Den * radialCert.eDen)) radialCert.wQL = true := by decide +kernel

end HermiteSVP.Bkz.JointDZData35
