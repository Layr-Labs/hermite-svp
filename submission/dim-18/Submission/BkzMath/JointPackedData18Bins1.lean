import Submission.BkzMath.JointPackedData18Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData18
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_5 : checkZubBinI radialCert radialP 5 = true :=
  packedJointBinCheck_sound radialCert radialP 5 (by decide +kernel)
theorem radialBin_ok_6 : checkZubBinI radialCert radialP 6 = true :=
  packedJointBinCheck_sound radialCert radialP 6 (by decide +kernel)
theorem radialBin_ok_7 : checkZubBinI radialCert radialP 7 = true :=
  packedJointBinCheck_sound radialCert radialP 7 (by decide +kernel)
theorem radialBin_ok_8 : checkZubBinI radialCert radialP 8 = true :=
  packedJointBinCheck_sound radialCert radialP 8 (by decide +kernel)
theorem radialBin_ok_9 : checkZubBinI radialCert radialP 9 = true :=
  packedJointBinCheck_sound radialCert radialP 9 (by decide +kernel)

end HermiteSVP.Bkz.JointPackedData18
