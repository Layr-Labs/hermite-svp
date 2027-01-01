import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkBin_160 : binOK 160 := by decide +kernel

theorem checkBin_161 : binOK 161 := by decide +kernel

theorem checkBin_162 : binOK 162 := by decide +kernel

theorem checkBin_163 : binOK 163 := by decide +kernel

theorem checkBin_164 : binOK 164 := by decide +kernel

theorem checkBin_165 : binOK 165 := by decide +kernel

theorem checkBin_166 : binOK 166 := by decide +kernel

theorem checkBin_167 : binOK 167 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
