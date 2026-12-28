import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkSignQ_32 : signOK radialQ qEdges 32 := by decide +kernel

theorem checkSignQ_33 : signOK radialQ qEdges 33 := by decide +kernel

theorem checkSignQ_34 : signOK radialQ qEdges 34 := by decide +kernel

theorem checkSignQ_35 : signOK radialQ qEdges 35 := by decide +kernel

theorem checkSignQ_36 : signOK radialQ qEdges 36 := by decide +kernel

theorem checkSignQ_37 : signOK radialQ qEdges 37 := by decide +kernel

theorem checkSignQ_38 : signOK radialQ qEdges 38 := by decide +kernel

theorem checkSignQ_39 : signOK radialQ qEdges 39 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
