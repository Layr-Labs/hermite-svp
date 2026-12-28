import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_32 : binOK 32 := by decide +kernel

theorem checkBin_33 : binOK 33 := by decide +kernel

theorem checkBin_34 : binOK 34 := by decide +kernel

theorem checkBin_35 : binOK 35 := by decide +kernel

theorem checkBin_36 : binOK 36 := by decide +kernel

theorem checkBin_37 : binOK 37 := by decide +kernel

theorem checkBin_38 : binOK 38 := by decide +kernel

theorem checkBin_39 : binOK 39 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
