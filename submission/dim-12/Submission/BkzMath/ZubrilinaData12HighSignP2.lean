import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkSignP_16 : signOK (polyScaleI (-1) radialP) pEdges 16 := by decide +kernel

theorem checkSignP_17 : signOK (polyScaleI (-1) radialP) pEdges 17 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
