import Submission.BkzMath.JointPackedData31Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData31
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_30 : checkZubBinI radialCert radialP 30 = true :=
  packedJointBinCheck_sound radialCert radialP 30 (by decide +kernel)
theorem radialBin_ok_31 : checkZubBinI radialCert radialP 31 = true :=
  packedJointBinCheck_sound radialCert radialP 31 (by decide +kernel)
theorem radialBin_ok_32 : checkZubBinI radialCert radialP 32 = true :=
  packedJointBinCheck_sound radialCert radialP 32 (by decide +kernel)
theorem radialBin_ok_33 : checkZubBinI radialCert radialP 33 = true :=
  packedJointBinCheck_sound radialCert radialP 33 (by decide +kernel)
theorem radialBin_ok_34 : checkZubBinI radialCert radialP 34 = true :=
  packedJointBinCheck_sound radialCert radialP 34 (by decide +kernel)

end HermiteSVP.Bkz.JointPackedData31
