import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_0 : binOK 0 := by decide +kernel

theorem checkBin_1 : binOK 1 := by decide +kernel

theorem checkBin_2 : binOK 2 := by decide +kernel

theorem checkBin_3 : binOK 3 := by decide +kernel

theorem checkBin_4 : binOK 4 := by decide +kernel

theorem checkBin_5 : binOK 5 := by decide +kernel

theorem checkBin_6 : binOK 6 := by decide +kernel

theorem checkBin_7 : binOK 7 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
