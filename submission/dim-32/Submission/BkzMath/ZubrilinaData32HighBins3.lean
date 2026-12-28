import Submission.BkzMath.ZubrilinaData32HighBase
import Submission.BkzMath.PackedInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData32High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert HermiteSVP.Bkz.PackedInterval

theorem radialBin_ok_12 : checkZubBinI radialCert radialP 12 = true :=
  packedBinCheck_sound radialCert radialP 12 (by decide +kernel)

theorem radialBin_ok_13 : checkZubBinI radialCert radialP 13 = true :=
  packedBinCheck_sound radialCert radialP 13 (by decide +kernel)

theorem radialBin_ok_14 : checkZubBinI radialCert radialP 14 = true :=
  packedBinCheck_sound radialCert radialP 14 (by decide +kernel)

theorem radialBin_ok_15 : checkZubBinI radialCert radialP 15 = true :=
  packedBinCheck_sound radialCert radialP 15 (by decide +kernel)


end HermiteSVP.Bkz.ZubrilinaData32High
