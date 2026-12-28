import Submission.BkzMath.ZubrilinaData32HighBase
import Submission.BkzMath.PackedInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData32High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert HermiteSVP.Bkz.PackedInterval

theorem radialBin_ok_16 : checkZubBinI radialCert radialP 16 = true :=
  packedBinCheck_sound radialCert radialP 16 (by decide +kernel)

theorem radialBin_ok_17 : checkZubBinI radialCert radialP 17 = true :=
  packedBinCheck_sound radialCert radialP 17 (by decide +kernel)

theorem radialBin_ok_18 : checkZubBinI radialCert radialP 18 = true :=
  packedBinCheck_sound radialCert radialP 18 (by decide +kernel)

theorem radialBin_ok_19 : checkZubBinI radialCert radialP 19 = true :=
  packedBinCheck_sound radialCert radialP 19 (by decide +kernel)


end HermiteSVP.Bkz.ZubrilinaData32High
