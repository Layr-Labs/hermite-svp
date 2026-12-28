import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_16 : binOK 16 := by decide +kernel

theorem checkBin_17 : binOK 17 := by decide +kernel

theorem checkBin_18 : binOK 18 := by decide +kernel

theorem checkBin_19 : binOK 19 := by decide +kernel

theorem checkBin_20 : binOK 20 := by decide +kernel

theorem checkBin_21 : binOK 21 := by decide +kernel

theorem checkBin_22 : binOK 22 := by decide +kernel

theorem checkBin_23 : binOK 23 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
