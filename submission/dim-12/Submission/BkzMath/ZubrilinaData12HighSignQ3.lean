import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkSignQ_24 : signOK radialQ qEdges 24 := by decide +kernel

theorem checkSignQ_25 : signOK radialQ qEdges 25 := by decide +kernel

theorem checkSignQ_26 : signOK radialQ qEdges 26 := by decide +kernel

theorem checkSignQ_27 : signOK radialQ qEdges 27 := by decide +kernel

theorem checkSignQ_28 : signOK radialQ qEdges 28 := by decide +kernel

theorem checkSignQ_29 : signOK radialQ qEdges 29 := by decide +kernel

theorem checkSignQ_30 : signOK radialQ qEdges 30 := by decide +kernel

theorem checkSignQ_31 : signOK radialQ qEdges 31 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
