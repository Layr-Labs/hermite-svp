import Submission.CohnElkiesCertsBase
import Submission.CohnElkiesCertsC

/-! Parallel segment A for `dim16_1761_1000` (`alg_ok`, `primal_seg_0`, `primal_seg_1`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace HermiteSVP.CohnElkies.Certs

open HermiteSVP.CohnElkies HermiteSVP.CohnElkies.Enclosure

theorem alg_ok_dim16_1761_1000 :
    checkCertAlgebraInt 16 1761 1000
      ((72 : Int), (25 : Int)) ((182059119829942534144 : Int), (297558232675799463481 : Int)) ((232218265089212416 : Int), (353814783205469041 : Int)) (148209933688174076663683640189647005993133366993466905387146713540333374961290821383942307749427692685088865705405056215180290352710182498657506942058215795136377989354585759848670744584833171067934255731649216676727311260477853515175974671074644662356040498700752608999685128627291060374695627527815168 : Int)
      rawTerms_dim16_1761_1000 primalFactoredInt_dim16_1761_1000 dualFactoredInt_dim16_1761_1000 = true := by
  decide +kernel

theorem primal_dim16_1761_1000_seg_0 :
    checkFactoredCoverInt 48 9 primalApprox_dim16_1761_1000 ((72 : Int), (25 : Int)) ((1139 : Int), (200 : Int))
      [((161 : Int), (17 : Int), (50 : Int)), ((195 : Int), (17 : Int), (50 : Int)), ((111 : Int), (5 : Int), (25 : Int)), ((1931 : Int), (75 : Int), (400 : Int)), ((1071 : Int), (68 : Int), (200 : Int))] = true := by
  decide +kernel

theorem primal_dim16_1761_1000_seg_1 :
    checkFactoredCoverInt 44 8 primalApprox_dim16_1761_1000 ((1139 : Int), (200 : Int)) ((1667 : Int), (200 : Int))
      [((1207 : Int), (68 : Int), (200 : Int)), ((1343 : Int), (68 : Int), (200 : Int)), ((1471 : Int), (60 : Int), (200 : Int)), ((1599 : Int), (68 : Int), (200 : Int))] = true := by
  decide +kernel

end HermiteSVP.CohnElkies.Certs
