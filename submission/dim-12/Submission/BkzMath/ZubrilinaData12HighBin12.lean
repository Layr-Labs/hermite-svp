import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_96 : binOK 96 := by decide +kernel

theorem checkBin_97 : binOK 97 := by decide +kernel

theorem checkBin_98 : binOK 98 := by decide +kernel

theorem checkBin_99 : binOK 99 := by decide +kernel

theorem checkBin_100 : binOK 100 := by decide +kernel

theorem checkBin_101 : binOK 101 := by decide +kernel

theorem checkBin_102 : binOK 102 := by decide +kernel

theorem checkBin_103 : binOK 103 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
