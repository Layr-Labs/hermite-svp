import Submission.BkzMath.JointDZData48PackedBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointDZData48
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert
theorem radialWP_ok : checkSosSlimI (polyScaleI (-1) (polyShiftScaleBin radialP
    (radialCert.tau0Num * radialCert.eNums.getD radialCert.gamNums.length 0)
    (radialCert.tau0Den * radialCert.eDen) radialCert.scP)) radialCert.wP = true := by decide

end HermiteSVP.Bkz.JointDZData48
