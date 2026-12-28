import Submission.BkzMath.ZubrilinaData9HighBase

set_option autoImplicit false
set_option maxRecDepth 131072
set_option maxHeartbeats 32000000

namespace HermiteSVP.Bkz.ZubrilinaData9High

open scoped BigOperators
open HermiteSVP.Bkz.CohnElkiesCert HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.PackedInterval HermiteSVP.Bkz.PackedIntervalCert

theorem checkSignQ_64 : signOK radialQ qEdges 64 := by decide +kernel

theorem checkSignQ_65 : signOK radialQ qEdges 65 := by decide +kernel

theorem checkSignQ_66 : signOK radialQ qEdges 66 := by decide +kernel


end HermiteSVP.Bkz.ZubrilinaData9High
