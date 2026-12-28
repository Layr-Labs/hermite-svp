import Submission.BkzMath.ZubrilinaData12HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData12High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkSignQ_8 : signOK radialQ qEdges 8 := by decide +kernel

theorem checkSignQ_9 : signOK radialQ qEdges 9 := by decide +kernel

theorem checkSignQ_10 : signOK radialQ qEdges 10 := by decide +kernel

theorem checkSignQ_11 : signOK radialQ qEdges 11 := by decide +kernel

theorem checkSignQ_12 : signOK radialQ qEdges 12 := by decide +kernel

theorem checkSignQ_13 : signOK radialQ qEdges 13 := by decide +kernel

theorem checkSignQ_14 : signOK radialQ qEdges 14 := by decide +kernel

theorem checkSignQ_15 : signOK radialQ qEdges 15 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData12High
