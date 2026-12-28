import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkSignQ_16 : signOK radialQ qEdges 16 := by decide +kernel

theorem checkSignQ_17 : signOK radialQ qEdges 17 := by decide +kernel

theorem checkSignQ_18 : signOK radialQ qEdges 18 := by decide +kernel

theorem checkSignQ_19 : signOK radialQ qEdges 19 := by decide +kernel

theorem checkSignQ_20 : signOK radialQ qEdges 20 := by decide +kernel

theorem checkSignQ_21 : signOK radialQ qEdges 21 := by decide +kernel

theorem checkSignQ_22 : signOK radialQ qEdges 22 := by decide +kernel

theorem checkSignQ_23 : signOK radialQ qEdges 23 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
