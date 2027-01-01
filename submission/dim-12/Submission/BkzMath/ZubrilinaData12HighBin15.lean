import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_120 : binOK 120 := by decide +kernel

theorem checkBin_121 : binOK 121 := by decide +kernel

theorem checkBin_122 : binOK 122 := by decide +kernel

theorem checkBin_123 : binOK 123 := by decide +kernel

theorem checkBin_124 : binOK 124 := by decide +kernel

theorem checkBin_125 : binOK 125 := by decide +kernel

theorem checkBin_126 : binOK 126 := by decide +kernel

theorem checkBin_127 : binOK 127 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
