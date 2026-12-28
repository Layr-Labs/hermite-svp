import Submission.BkzMath.ZubrilinaData16HighBase
import Submission.BkzMath.PackedInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData16High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

open HermiteSVP.Bkz.PackedInterval

theorem radialBin_ok_12 : checkZubBinI radialCert radialP 12 = true :=
  packedBinCheck_sound radialCert radialP 12 (by decide +kernel)


end HermiteSVP.Bkz.ZubrilinaData16High
