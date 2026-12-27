import Submission.BkzMath.JointDZData62Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData62

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzWP_ok_62 : checkSosSlimI (CohnElkiesCertFast.polyScaleI (-1) (polyShiftScaleBin jdzP_62 114 1 jdzCert_62.scP)) jdzCert_62.wP = true := by decide
theorem jdzWQR_ok_62 : checkSosSlimI (polyShiftScaleBin jdzQ_62 114 1 jdzCert_62.scQ) jdzCert_62.wQR = true := by decide
theorem jdzWQL_ok_62 : checkSosSlimI (polyMobiusBin jdzQ_62 114 1) jdzCert_62.wQL = true := by decide

end HermiteSVP.Bkz.JointDZData62
