import Submission.BkzMath.JointDZData48PackedBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointDZData48
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast HermiteSVP.Bkz.ZubrilinaJointCert
theorem radialWQR_ok : checkSosSlimI (polyShiftScaleBin radialQ
    (radialCert.tau0Num * radialCert.eNums.getD radialCert.gamNums.length 0)
    (radialCert.tau0Den * radialCert.eDen) radialCert.scQ) radialCert.wQR = true := by decide

end HermiteSVP.Bkz.JointDZData48
