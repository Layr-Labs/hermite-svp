import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_128 : binOK 128 := by decide +kernel

theorem checkBin_129 : binOK 129 := by decide +kernel

theorem checkBin_130 : binOK 130 := by decide +kernel

theorem checkBin_131 : binOK 131 := by decide +kernel

theorem checkBin_132 : binOK 132 := by decide +kernel

theorem checkBin_133 : binOK 133 := by decide +kernel

theorem checkBin_134 : binOK 134 := by decide +kernel

theorem checkBin_135 : binOK 135 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
