import Submission.CohnElkiesCertsBase
import Submission.CohnElkiesCertsC

/-! Parallel segment B for `dim16_1761_1000` (`primal_seg_2`, `primal_seg_3`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace HermiteSVP.CohnElkies.Certs

open HermiteSVP.CohnElkies HermiteSVP.CohnElkies.Enclosure

theorem primal_dim16_1761_1000_seg_2 :
    checkFactoredCoverInt 44 6 primalApprox_dim16_1761_1000 ((1667 : Int), (200 : Int)) ((2441 : Int), (200 : Int))
      [((1735 : Int), (68 : Int), (200 : Int)), ((1871 : Int), (68 : Int), (200 : Int)), ((2007 : Int), (68 : Int), (200 : Int)), ((84 : Int), (1 : Int), (8 : Int)), ((86 : Int), (1 : Int), (8 : Int)), ((88 : Int), (1 : Int), (8 : Int)), ((453 : Int), (8 : Int), (40 : Int)), ((2373 : Int), (68 : Int), (200 : Int))] = true := by
  decide +kernel

theorem primal_dim16_1761_1000_seg_3 :
    checkFactoredCoverInt 30 4 primalApprox_dim16_1761_1000 ((2441 : Int), (200 : Int)) ((3121 : Int), (200 : Int))
      [((2509 : Int), (68 : Int), (200 : Int)), ((2645 : Int), (68 : Int), (200 : Int)), ((2781 : Int), (68 : Int), (200 : Int)), ((2917 : Int), (68 : Int), (200 : Int)), ((3053 : Int), (68 : Int), (200 : Int))] = true := by
  decide +kernel

end HermiteSVP.CohnElkies.Certs
