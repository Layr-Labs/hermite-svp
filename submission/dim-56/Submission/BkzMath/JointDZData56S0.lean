import Submission.BkzMath.JointDZData56Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData56

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzWP_ok_56 : checkSosSlimI (CohnElkiesCertFast.polyScaleI (-1) (polyShiftScaleBin jdzP_56 115 1 jdzCert_56.scP)) jdzCert_56.wP = true := by decide
theorem jdzWQR_ok_56 : checkSosSlimI (polyShiftScaleBin jdzQ_56 115 1 jdzCert_56.scQ) jdzCert_56.wQR = true := by decide
theorem jdzWQL_ok_56 : checkSosSlimI (polyMobiusBin jdzQ_56 115 1) jdzCert_56.wQL = true := by decide

end HermiteSVP.Bkz.JointDZData56
