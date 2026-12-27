import Submission.CohnElkiesCertsBase
import Submission.CohnElkiesCertsF

/-! Parallel segment E for `dim16_1761_1000` (`dual_seg_2`, `dual_seg_3`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace HermiteSVP.CohnElkies.Certs

open HermiteSVP.CohnElkies HermiteSVP.CohnElkies.Enclosure

theorem dual_dim16_1761_1000_seg_2 :
    checkFactoredCoverInt 44 6 dualApprox_dim16_1761_1000 ((166 : Int), (25 : Int)) ((5777 : Int), (600 : Int))
      [((174 : Int), (8 : Int), (25 : Int)), ((190 : Int), (8 : Int), (25 : Int)), ((203 : Int), (5 : Int), (25 : Int)), ((2521 : Int), (25 : Int), (300 : Int)), ((10259 : Int), (75 : Int), (1200 : Int)), ((5197 : Int), (30 : Int), (600 : Int)), ((5277 : Int), (50 : Int), (600 : Int)), ((5402 : Int), (75 : Int), (600 : Int)), ((5627 : Int), (150 : Int), (600 : Int))] = true := by
  decide +kernel

theorem dual_dim16_1761_1000_seg_3 :
    checkFactoredCoverInt 30 4 dualApprox_dim16_1761_1000 ((5777 : Int), (600 : Int)) ((7613 : Int), (600 : Int))
      [((5927 : Int), (150 : Int), (600 : Int)), ((6269 : Int), (192 : Int), (600 : Int)), ((6653 : Int), (192 : Int), (600 : Int)), ((7037 : Int), (192 : Int), (600 : Int)), ((7421 : Int), (192 : Int), (600 : Int))] = true := by
  decide +kernel

end HermiteSVP.CohnElkies.Certs
