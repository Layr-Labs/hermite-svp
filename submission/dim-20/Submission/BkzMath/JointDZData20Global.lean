import Submission.BkzMath.JointDZData20Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 64000000

namespace HermiteSVP.Bkz.JointDZData20
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert

theorem wp_ok : checkSosSlimI (polyScaleI (-1) (polyShiftScaleBin radialP
    (cert.tau0Num * cert.eNums.getD cert.gamNums.length 0) (cert.tau0Den * cert.eDen) cert.scP)) cert.wP = true := by decide +kernel
theorem wqr_ok : checkSosSlimI (polyShiftScaleBin radialQ
    (cert.tau0Num * cert.eNums.getD cert.gamNums.length 0) (cert.tau0Den * cert.eDen) cert.scQ) cert.wQR = true := by decide +kernel
theorem wql_ok : checkSosSlimI (polyMobiusBin radialQ
    (cert.tau0Num * cert.eNums.getD cert.gamNums.length 0) (cert.tau0Den * cert.eDen)) cert.wQL = true := by decide +kernel

end HermiteSVP.Bkz.JointDZData20
