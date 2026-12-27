import Submission.BkzMath.JointDZData63Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData63

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzWP_ok_63 : checkSosSlimI (CohnElkiesCertFast.polyScaleI (-1) (polyShiftScaleBin jdzP_63 114 1 jdzCert_63.scP)) jdzCert_63.wP = true := by decide
theorem jdzWQR_ok_63 : checkSosSlimI (polyShiftScaleBin jdzQ_63 114 1 jdzCert_63.scQ) jdzCert_63.wQR = true := by decide
theorem jdzWQL_ok_63 : checkSosSlimI (polyMobiusBin jdzQ_63 114 1) jdzCert_63.wQL = true := by decide

end HermiteSVP.Bkz.JointDZData63
