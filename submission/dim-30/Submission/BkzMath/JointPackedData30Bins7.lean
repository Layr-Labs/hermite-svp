import Submission.BkzMath.JointPackedData30Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData30
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_35 : checkZubBinI radialCert radialP 35 = true :=
  packedJointBinCheck_sound radialCert radialP 35 (by decide +kernel)
theorem radialBin_ok_36 : checkZubBinI radialCert radialP 36 = true :=
  packedJointBinCheck_sound radialCert radialP 36 (by decide +kernel)
theorem radialBin_ok_37 : checkZubBinI radialCert radialP 37 = true :=
  packedJointBinCheck_sound radialCert radialP 37 (by decide +kernel)
theorem radialBin_ok_38 : checkZubBinI radialCert radialP 38 = true :=
  packedJointBinCheck_sound radialCert radialP 38 (by decide +kernel)
theorem radialBin_ok_39 : checkZubBinI radialCert radialP 39 = true :=
  packedJointBinCheck_sound radialCert radialP 39 (by decide +kernel)

end HermiteSVP.Bkz.JointPackedData30
