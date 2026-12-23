import Submission.CohnElkiesCertsBase

/-! Parallel segment C for `dim16_1761_1000` (`primalApprox`, `primal_seg_4`, `primal_seg_5`, `primal_tail`). -/

set_option autoImplicit false
set_option maxHeartbeats 8000000
set_option maxRecDepth 65536

namespace HermiteSVP.CohnElkies.Certs

open HermiteSVP.CohnElkies HermiteSVP.CohnElkies.Enclosure

/-- Scale factor `2^30` reducing primal coefficients to 55-bit integers (`S * b ≤ a`). -/
def primalScale_dim16_1761_1000 : Int := 1073741824

def primalApprox_dim16_1761_1000 : List (Frac × Int) := [
    (((0 : Int), (1 : Int)), (1063017933130 : Int)),
    (((13236441110085107712 : Int), (297558232675799463481 : Int)), (-19874562000597 : Int)),
    (((27435225515163648000 : Int), (297558232675799463481 : Int)), (173776510399849 : Int)),
    (((42666319500713459712 : Int), (297558232675799463481 : Int)), (-937656017444752 : Int)),
    (((59004776186743296000 : Int), (297558232675799463481 : Int)), (3471371548547928 : Int)),
    (((76531105361425811712 : Int), (297558232675799463481 : Int)), (-9279598703065773 : Int)),
    (((95331670203145194000 : Int), (297558232675799463481 : Int)), (18368164188087387 : Int)),
    (((115499112845856929337 : Int), (297558232675799463481 : Int)), (-27187809316533352 : Int)),
    (((107512123733672402018625 : Int), (233285654417826779369104 : Int)), (30045398344372905 : Int)),
    (((98553554006978962063490697 : Int), (182895953063576195025377536 : Int)), (-24478444002078198 : Int)),
    (((89262051550286317116604100625 : Int), (143390427201843736899895988224 : Int)), (14305539112975479 : Int)),
    (((80070139256037728551691453392857 : Int), (112418094926245489729518454767616 : Int)), (-5690255517541330 : Int)),
    (((71259578173689327423568397640902625 : Int), (88135786422176463947942468537810944 : Int)), (1384308504128394 : Int)),
    (((63003048634612216969112196520606859817 : Int), (69098456554986347735186895333643780096 : Int)), (-156013889883595 : Int))]

theorem primal_dim16_1761_1000_seg_4 :
    checkFactoredCoverInt 28 2 primalApprox_dim16_1761_1000 ((3121 : Int), (200 : Int)) ((3937 : Int), (200 : Int))
      [((3189 : Int), (68 : Int), (200 : Int)), ((3325 : Int), (68 : Int), (200 : Int)), ((3461 : Int), (68 : Int), (200 : Int)), ((3597 : Int), (68 : Int), (200 : Int)), ((3733 : Int), (68 : Int), (200 : Int)), ((3869 : Int), (68 : Int), (200 : Int))] = true := by
  decide +kernel

theorem primal_dim16_1761_1000_seg_5 :
    checkFactoredCoverInt 28 1 primalApprox_dim16_1761_1000 ((3937 : Int), (200 : Int)) ((43 : Int), (2 : Int))
      [((4005 : Int), (68 : Int), (200 : Int)), ((4141 : Int), (68 : Int), (200 : Int)), ((4277 : Int), (68 : Int), (200 : Int))] = true := by
  decide +kernel

theorem primal_dim16_1761_1000_tail :
    checkFactoredTailInt 24 primalApprox_dim16_1761_1000 ((43 : Int), (2 : Int)) = true := by
  decide +kernel

end HermiteSVP.CohnElkies.Certs
