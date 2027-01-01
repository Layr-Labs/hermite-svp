import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_8 : binOK 8 := by decide +kernel

theorem checkBin_9 : binOK 9 := by decide +kernel

theorem checkBin_10 : binOK 10 := by decide +kernel

theorem checkBin_11 : binOK 11 := by decide +kernel

theorem checkBin_12 : binOK 12 := by decide +kernel

theorem checkBin_13 : binOK 13 := by decide +kernel

theorem checkBin_14 : binOK 14 := by decide +kernel

theorem checkBin_15 : binOK 15 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
