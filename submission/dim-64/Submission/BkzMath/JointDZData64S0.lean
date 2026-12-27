import Submission.BkzMath.JointDZData64Base

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.JointDZData64

open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical HermiteSVP.Bkz.JointDZCert HermiteSVP.Bkz.JointDZFast

theorem jdzWP_ok_64 : checkSosSlimI (CohnElkiesCertFast.polyScaleI (-1) (polyShiftScaleBin jdzP_64 114 1 jdzCert_64.scP)) jdzCert_64.wP = true := by decide
theorem jdzWQR_ok_64 : checkSosSlimI (polyShiftScaleBin jdzQ_64 114 1 jdzCert_64.scQ) jdzCert_64.wQR = true := by decide
theorem jdzWQL_ok_64 : checkSosSlimI (polyMobiusBin jdzQ_64 114 1) jdzCert_64.wQL = true := by decide

end HermiteSVP.Bkz.JointDZData64
