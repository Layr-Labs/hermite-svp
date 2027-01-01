import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_24 : binOK 24 := by decide +kernel

theorem checkBin_25 : binOK 25 := by decide +kernel

theorem checkBin_26 : binOK 26 := by decide +kernel

theorem checkBin_27 : binOK 27 := by decide +kernel

theorem checkBin_28 : binOK 28 := by decide +kernel

theorem checkBin_29 : binOK 29 := by decide +kernel

theorem checkBin_30 : binOK 30 := by decide +kernel

theorem checkBin_31 : binOK 31 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
