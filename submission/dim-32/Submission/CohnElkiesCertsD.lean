import Submission.CohnElkiesCertsBase
import Submission.CohnElkiesCertsF

/-! Parallel segment D for `dim16_1761_1000` (`dual_seg_0`, `dual_seg_1`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace HermiteSVP.CohnElkies.Certs

open HermiteSVP.CohnElkies HermiteSVP.CohnElkies.Enclosure

theorem dual_dim16_1761_1000_seg_0 :
    checkFactoredCoverInt 48 8 dualApprox_dim16_1761_1000 ((0 : Int), (1 : Int)) ((213 : Int), (50 : Int))
      [((5 : Int), (5 : Int), (16 : Int)), ((189 : Int), (64 : Int), (200 : Int)), ((317 : Int), (64 : Int), (200 : Int)), ((445 : Int), (64 : Int), (200 : Int)), ((1093 : Int), (75 : Int), (400 : Int)), ((151 : Int), (5 : Int), (50 : Int)), ((1273 : Int), (25 : Int), (400 : Int)), ((1323 : Int), (25 : Int), (400 : Int)), ((699 : Int), (25 : Int), (200 : Int)), ((197 : Int), (16 : Int), (50 : Int))] = true := by
  decide +kernel

theorem dual_dim16_1761_1000_seg_1 :
    checkFactoredCoverInt 48 7 dualApprox_dim16_1761_1000 ((213 : Int), (50 : Int)) ((166 : Int), (25 : Int))
      [((229 : Int), (16 : Int), (50 : Int)), ((51 : Int), (2 : Int), (10 : Int)), ((217 : Int), (5 : Int), (40 : Int)), ((113 : Int), (2 : Int), (20 : Int)), ((47 : Int), (1 : Int), (8 : Int)), ((158 : Int), (8 : Int), (25 : Int))] = true := by
  decide +kernel

end HermiteSVP.CohnElkies.Certs
