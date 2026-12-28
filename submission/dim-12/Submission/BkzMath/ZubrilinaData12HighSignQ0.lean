import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkSignQ_0 : signOK radialQ qEdges 0 := by decide +kernel

theorem checkSignQ_1 : signOK radialQ qEdges 1 := by decide +kernel

theorem checkSignQ_2 : signOK radialQ qEdges 2 := by decide +kernel

theorem checkSignQ_3 : signOK radialQ qEdges 3 := by decide +kernel

theorem checkSignQ_4 : signOK radialQ qEdges 4 := by decide +kernel

theorem checkSignQ_5 : signOK radialQ qEdges 5 := by decide +kernel

theorem checkSignQ_6 : signOK radialQ qEdges 6 := by decide +kernel

theorem checkSignQ_7 : signOK radialQ qEdges 7 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
