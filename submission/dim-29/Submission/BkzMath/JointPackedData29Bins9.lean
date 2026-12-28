import Submission.BkzMath.JointPackedData29Base
import Submission.BkzMath.PackedJointInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000
namespace HermiteSVP.Bkz.JointPackedData29
open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaJointCert
open HermiteSVP.Bkz.PackedJointInterval
theorem radialBin_ok_45 : checkZubBinI radialCert radialP 45 = true :=
  packedJointBinCheck_sound radialCert radialP 45 (by decide +kernel)
theorem radialBin_ok_46 : checkZubBinI radialCert radialP 46 = true :=
  packedJointBinCheck_sound radialCert radialP 46 (by decide +kernel)
theorem radialBin_ok_47 : checkZubBinI radialCert radialP 47 = true :=
  packedJointBinCheck_sound radialCert radialP 47 (by decide +kernel)
theorem radialBin_ok_48 : checkZubBinI radialCert radialP 48 = true :=
  packedJointBinCheck_sound radialCert radialP 48 (by decide +kernel)
theorem radialBin_ok_49 : checkZubBinI radialCert radialP 49 = true :=
  packedJointBinCheck_sound radialCert radialP 49 (by decide +kernel)

end HermiteSVP.Bkz.JointPackedData29
