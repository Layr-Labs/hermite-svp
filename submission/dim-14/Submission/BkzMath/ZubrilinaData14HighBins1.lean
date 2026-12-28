import Submission.BkzMath.ZubrilinaData14HighBase
import Submission.BkzMath.PackedInterval

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData14High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert

open HermiteSVP.Bkz.PackedInterval

theorem radialBin_ok_4 : checkZubBinI radialCert radialP 4 = true :=
  packedBinCheck_sound radialCert radialP 4 (by decide +kernel)

theorem radialBin_ok_5 : checkZubBinI radialCert radialP 5 = true :=
  packedBinCheck_sound radialCert radialP 5 (by decide +kernel)

theorem radialBin_ok_6 : checkZubBinI radialCert radialP 6 = true :=
  packedBinCheck_sound radialCert radialP 6 (by decide +kernel)

theorem radialBin_ok_7 : checkZubBinI radialCert radialP 7 = true :=
  packedBinCheck_sound radialCert radialP 7 (by decide +kernel)


end HermiteSVP.Bkz.ZubrilinaData14High
