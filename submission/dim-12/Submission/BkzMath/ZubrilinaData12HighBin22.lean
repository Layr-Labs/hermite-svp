import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_176 : binOK 176 := by decide +kernel

theorem checkBin_177 : binOK 177 := by decide +kernel

theorem checkBin_178 : binOK 178 := by decide +kernel

theorem checkBin_179 : binOK 179 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
