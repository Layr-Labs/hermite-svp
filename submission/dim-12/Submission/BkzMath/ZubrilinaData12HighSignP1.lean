import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkSignP_8 : signOK (polyScaleI (-1) radialP) pEdges 8 := by decide +kernel

theorem checkSignP_9 : signOK (polyScaleI (-1) radialP) pEdges 9 := by decide +kernel

theorem checkSignP_10 : signOK (polyScaleI (-1) radialP) pEdges 10 := by decide +kernel

theorem checkSignP_11 : signOK (polyScaleI (-1) radialP) pEdges 11 := by decide +kernel

theorem checkSignP_12 : signOK (polyScaleI (-1) radialP) pEdges 12 := by decide +kernel

theorem checkSignP_13 : signOK (polyScaleI (-1) radialP) pEdges 13 := by decide +kernel

theorem checkSignP_14 : signOK (polyScaleI (-1) radialP) pEdges 14 := by decide +kernel

theorem checkSignP_15 : signOK (polyScaleI (-1) radialP) pEdges 15 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
