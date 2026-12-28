import Submission.BkzMath.JointPackedData31Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData31
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_40 : checkZubBinI radialCert radialP 40 = true :=
  packedJointBinCheck_sound radialCert radialP 40 (by decide +kernel)
theorem radialBin_ok_41 : checkZubBinI radialCert radialP 41 = true :=
  packedJointBinCheck_sound radialCert radialP 41 (by decide +kernel)
theorem radialBin_ok_42 : checkZubBinI radialCert radialP 42 = true :=
  packedJointBinCheck_sound radialCert radialP 42 (by decide +kernel)
theorem radialBin_ok_43 : checkZubBinI radialCert radialP 43 = true :=
  packedJointBinCheck_sound radialCert radialP 43 (by decide +kernel)
theorem radialBin_ok_44 : checkZubBinI radialCert radialP 44 = true :=
  packedJointBinCheck_sound radialCert radialP 44 (by decide +kernel)

end HermiteSVP.Bkz.JointPackedData31
