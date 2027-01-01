import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_80 : binOK 80 := by decide +kernel

theorem checkBin_81 : binOK 81 := by decide +kernel

theorem checkBin_82 : binOK 82 := by decide +kernel

theorem checkBin_83 : binOK 83 := by decide +kernel

theorem checkBin_84 : binOK 84 := by decide +kernel

theorem checkBin_85 : binOK 85 := by decide +kernel

theorem checkBin_86 : binOK 86 := by decide +kernel

theorem checkBin_87 : binOK 87 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
