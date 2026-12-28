import Submission.BkzMath.ZubrilinaData13HighBase
import Submission.BkzMath.PackedInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData13High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

open HermiteSVP.Bkz.PackedInterval

theorem radialBin_ok_8 : checkZubBinI radialCert radialP 8 = true :=
  packedBinCheck_sound radialCert radialP 8 (by decide +kernel)

theorem radialBin_ok_9 : checkZubBinI radialCert radialP 9 = true :=
  packedBinCheck_sound radialCert radialP 9 (by decide +kernel)

theorem radialBin_ok_10 : checkZubBinI radialCert radialP 10 = true :=
  packedBinCheck_sound radialCert radialP 10 (by decide +kernel)

theorem radialBin_ok_11 : checkZubBinI radialCert radialP 11 = true :=
  packedBinCheck_sound radialCert radialP 11 (by decide +kernel)


end HermiteSVP.Bkz.ZubrilinaData13High
