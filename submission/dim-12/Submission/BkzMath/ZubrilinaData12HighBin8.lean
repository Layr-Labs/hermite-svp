import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_64 : binOK 64 := by decide +kernel

theorem checkBin_65 : binOK 65 := by decide +kernel

theorem checkBin_66 : binOK 66 := by decide +kernel

theorem checkBin_67 : binOK 67 := by decide +kernel

theorem checkBin_68 : binOK 68 := by decide +kernel

theorem checkBin_69 : binOK 69 := by decide +kernel

theorem checkBin_70 : binOK 70 := by decide +kernel

theorem checkBin_71 : binOK 71 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
