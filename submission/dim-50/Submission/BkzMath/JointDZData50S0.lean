import Submission.BkzMath.JointDZData50Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData50

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzWP_ok_50 : checkSosSlimI (CohnElkiesCertFast.polyScaleI (-1) (polyShiftScaleBin jdzP_50 93 1 jdzCert_50.scP)) jdzCert_50.wP = true := by decide
theorem jdzWQR_ok_50 : checkSosSlimI (polyShiftScaleBin jdzQ_50 93 1 jdzCert_50.scQ) jdzCert_50.wQR = true := by decide
theorem jdzWQL_ok_50 : checkSosSlimI (polyMobiusBin jdzQ_50 93 1) jdzCert_50.wQL = true := by decide

end HermiteSVP.Bkz.JointDZData50
