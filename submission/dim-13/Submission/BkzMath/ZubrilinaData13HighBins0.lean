import Submission.BkzMath.ZubrilinaData13HighBase
import Submission.BkzMath.PackedInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData13High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

open HermiteSVP.Bkz.PackedInterval

theorem radialBin_ok_0 : checkZubBinI radialCert radialP 0 = true :=
  packedBinCheck_sound radialCert radialP 0 (by decide +kernel)

theorem radialBin_ok_1 : checkZubBinI radialCert radialP 1 = true :=
  packedBinCheck_sound radialCert radialP 1 (by decide +kernel)

theorem radialBin_ok_2 : checkZubBinI radialCert radialP 2 = true :=
  packedBinCheck_sound radialCert radialP 2 (by decide +kernel)

theorem radialBin_ok_3 : checkZubBinI radialCert radialP 3 = true :=
  packedBinCheck_sound radialCert radialP 3 (by decide +kernel)


end HermiteSVP.Bkz.ZubrilinaData13High
