import Submission.W6.W6PolyFast

/-!
# Wave-6 Pure-`Nat` `Dm-2HKZ` Polytope Constraint Builder & Soundness (`W6PolyConstrs`)

100% pure-`Nat` O(1)-literal decision trees (`pow64Lit`, `prefSumLit`, `lnGbHiLit`, `lnGbLoLit`, `fastRange'`):
1. `lnGbCENat160Lo_spec`: exact verified lower bound on `Real.log (gammaBarRatCE160 d)` for `1 ≤ d ≤ 160`.
2. `lnGbHiLit_eq_all`: O(1) `match Nat.blt` replacement for `lnGbCENat160` (`18×` faster `gsIterUQ24`!).
3. `mkDm2HkzPolyConstrs_valid`: EVERY constraint emitted by `mkDm2HkzPolyConstrs` satisfies
   `PolyConstrsValid s constrs z` for any normalized Gram-Schmidt log-vector `z` satisfying `W6BlockHyp`.
4. `mkStepFn_valid`: `∀ i < s - 1, z i - z (i + 1) ≤ (mkStepFn b_prev m_split i : ℝ) / (D24 : ℝ)`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 3200000

namespace HermiteSVP.W6.PolyConstrs

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem
open HermiteSVP.W6.PolyFast

/-! ## Section 1: O(1) Verified Tables for `ln(gammaBarRatCE160 d)` (`d = 0..160`) -/

def lnGbLoLit (i : Nat) : Nat :=
  match Nat.blt i 161 with
  | true => (match Nat.blt i 80 with | true => (match Nat.blt i 40 with | true => (match Nat.blt i 20 with | true => (match Nat.blt i 10 with | true => (match Nat.blt i 5 with | true => (match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => 0 | false => 0) | false => (match Nat.blt i 3 with | true => 2455037 | false => (match Nat.blt i 4 with | true => 4479638 | false => 6242820))) | false => (match Nat.blt i 7 with | true => (match Nat.blt i 6 with | true => 7804187 | false => 9204136) | false => (match Nat.blt i 8 with | true => 10476327 | false => (match Nat.blt i 9 with | true => 11641831 | false => 12718481)))) | false => (match Nat.blt i 15 with | true => (match Nat.blt i 12 with | true => (match Nat.blt i 11 with | true => 13719505 | false => 14648845) | false => (match Nat.blt i 13 with | true => 15525948 | false => (match Nat.blt i 14 with | true => 16353062 | false => 17138785))) | false => (match Nat.blt i 17 with | true => (match Nat.blt i 16 with | true => 17882887 | false => 18591394) | false => (match Nat.blt i 18 with | true => 19268051 | false => (match Nat.blt i 19 with | true => 19915657 | false => 20522758))))) | false => (match Nat.blt i 30 with | true => (match Nat.blt i 25 with | true => (match Nat.blt i 22 with | true => (match Nat.blt i 21 with | true => 21117141 | false => 21689157) | false => (match Nat.blt i 23 with | true => 22241108 | false => (match Nat.blt i 24 with | true => 22773448 | false => 23288619))) | false => (match Nat.blt i 27 with | true => (match Nat.blt i 26 with | true => 23787016 | false => 24270006) | false => (match Nat.blt i 28 with | true => 24738748 | false => (match Nat.blt i 29 with | true => 25194035 | false => 25612377)))) | false => (match Nat.blt i 35 with | true => (match Nat.blt i 32 with | true => (match Nat.blt i 31 with | true => 26043360 | false => 26458138) | false => (match Nat.blt i 33 with | true => 26864527 | false => (match Nat.blt i 34 with | true => 27261101 | false => 27648123))) | false => (match Nat.blt i 37 with | true => (match Nat.blt i 36 with | true => 28029661 | false => 28398726) | false => (match Nat.blt i 38 with | true => 28756121 | false => (match Nat.blt i 39 with | true => 29109633 | false => 29453956)))))) | false => (match Nat.blt i 60 with | true => (match Nat.blt i 50 with | true => (match Nat.blt i 45 with | true => (match Nat.blt i 42 with | true => (match Nat.blt i 41 with | true => 29780972 | false => 30139300) | false => (match Nat.blt i 43 with | true => 30434418 | false => (match Nat.blt i 44 with | true => 30774511 | false => 31064737))) | false => (match Nat.blt i 47 with | true => (match Nat.blt i 46 with | true => 31389826 | false => 31687045) | false => (match Nat.blt i 48 with | true => 31967007 | false => (match Nat.blt i 49 with | true => 32295276 | false => 32566834)))) | false => (match Nat.blt i 55 with | true => (match Nat.blt i 52 with | true => (match Nat.blt i 51 with | true => 32817962 | false => 33098578) | false => (match Nat.blt i 53 with | true => 33374558 | false => (match Nat.blt i 54 with | true => 33648382 | false => 33893637))) | false => (match Nat.blt i 57 with | true => (match Nat.blt i 56 with | true => 34157167 | false => 34416600) | false => (match Nat.blt i 58 with | true => 34672103 | false => (match Nat.blt i 59 with | true => 34923774 | false => 35151176))))) | false => (match Nat.blt i 70 with | true => (match Nat.blt i 65 with | true => (match Nat.blt i 62 with | true => (match Nat.blt i 61 with | true => 35395813 | false => 35636935) | false => (match Nat.blt i 63 with | true => 35874620 | false => (match Nat.blt i 64 with | true => 36109004 | false => 36321013))) | false => (match Nat.blt i 67 with | true => (match Nat.blt i 66 with | true => 36492493 | false => 36718459) | false => (match Nat.blt i 68 with | true => 36922950 | false => (match Nat.blt i 69 with | true => 37143212 | false => 37360637)))) | false => (match Nat.blt i 75 with | true => (match Nat.blt i 72 with | true => (match Nat.blt i 71 with | true => 37557493 | false => 37769649) | false => (match Nat.blt i 73 with | true => 37979137 | false => (match Nat.blt i 74 with | true => 38186059 | false => 38373517))) | false => (match Nat.blt i 77 with | true => (match Nat.blt i 76 with | true => 38575644 | false => 38775381) | false => (match Nat.blt i 78 with | true => 38972768 | false => (match Nat.blt i 79 with | true => 39167844 | false => 39360693))))))) | false => (match Nat.blt i 120 with | true => (match Nat.blt i 100 with | true => (match Nat.blt i 90 with | true => (match Nat.blt i 85 with | true => (match Nat.blt i 82 with | true => (match Nat.blt i 81 with | true => 39551334 | false => 39645865) | false => (match Nat.blt i 83 with | true => 39833311 | false => (match Nat.blt i 84 with | true => 40018701 | false => 40186857))) | false => (match Nat.blt i 87 with | true => (match Nat.blt i 86 with | true => 40368402 | false => 40547989) | false => (match Nat.blt i 88 with | true => 40710947 | false => (match Nat.blt i 89 with | true => 40886937 | false => 41075522)))) | false => (match Nat.blt i 95 with | true => (match Nat.blt i 92 with | true => (match Nat.blt i 91 with | true => 41247747 | false => 41432340) | false => (match Nat.blt i 93 with | true => 41572967 | false => (match Nat.blt i 94 with | true => 41740185 | false => 41905738))) | false => (match Nat.blt i 97 with | true => (match Nat.blt i 96 with | true => 42083281 | false => 42218576) | false => (match Nat.blt i 98 with | true => 42485935 | false => (match Nat.blt i 99 with | true => 42644335 | false => 42801254))))) | false => (match Nat.blt i 110 with | true => (match Nat.blt i 105 with | true => (match Nat.blt i 102 with | true => (match Nat.blt i 101 with | true => 42956705 | false => 43110741) | false => (match Nat.blt i 103 with | true => 43263363 | false => (match Nat.blt i 104 with | true => 43414620 | false => 43564525))) | false => (match Nat.blt i 107 with | true => (match Nat.blt i 106 with | true => 43713090 | false => 43860361) | false => (match Nat.blt i 108 with | true => 44006339 | false => (match Nat.blt i 109 with | true => 44151068 | false => 44294559)))) | false => (match Nat.blt i 115 with | true => (match Nat.blt i 112 with | true => (match Nat.blt i 111 with | true => 44436819 | false => 44577895) | false => (match Nat.blt i 113 with | true => 44717793 | false => (match Nat.blt i 114 with | true => 44752583 | false => 44891025))) | false => (match Nat.blt i 117 with | true => (match Nat.blt i 116 with | true => 45028344 | false => 45164548) | false => (match Nat.blt i 118 with | true => 45299642 | false => (match Nat.blt i 119 with | true => 45433667 | false => 45566617)))))) | false => (match Nat.blt i 140 with | true => (match Nat.blt i 130 with | true => (match Nat.blt i 125 with | true => (match Nat.blt i 122 with | true => (match Nat.blt i 121 with | true => 45698532 | false => 45829416) | false => (match Nat.blt i 123 with | true => 45948499 | false => (match Nat.blt i 124 with | true => 46077442 | false => 46205410))) | false => (match Nat.blt i 127 with | true => (match Nat.blt i 126 with | true => 46332398 | false => 46458441) | false => (match Nat.blt i 128 with | true => 46583542 | false => (match Nat.blt i 129 with | true => 46707705 | false => 46830965)))) | false => (match Nat.blt i 135 with | true => (match Nat.blt i 132 with | true => (match Nat.blt i 131 with | true => 46953324 | false => 47074786) | false => (match Nat.blt i 133 with | true => 47205396 | false => (match Nat.blt i 134 with | true => 47325049 | false => 47443862))) | false => (match Nat.blt i 137 with | true => (match Nat.blt i 136 with | true => 47561829 | false => 47698420) | false => (match Nat.blt i 138 with | true => 47698420 | false => (match Nat.blt i 139 with | true => 47785650 | false => 47901249))))) | false => (match Nat.blt i 150 with | true => (match Nat.blt i 145 with | true => (match Nat.blt i 142 with | true => (match Nat.blt i 141 with | true => 48016047 | false => 48130071) | false => (match Nat.blt i 143 with | true => 48243314 | false => (match Nat.blt i 144 with | true => 48355805 | false => 48467545))) | false => (match Nat.blt i 147 with | true => (match Nat.blt i 146 with | true => 48578535 | false => 48688801) | false => (match Nat.blt i 148 with | true => 48798346 | false => (match Nat.blt i 149 with | true => 48907168 | false => 49015296)))) | false => (match Nat.blt i 155 with | true => (match Nat.blt i 152 with | true => (match Nat.blt i 151 with | true => 49122721 | false => 49229468) | false => (match Nat.blt i 153 with | true => 49335538 | false => (match Nat.blt i 154 with | true => 49440930 | false => 49545671))) | false => (match Nat.blt i 158 with | true => (match Nat.blt i 156 with | true => 49649760 | false => (match Nat.blt i 157 with | true => 49753195 | false => 49890132)) | false => (match Nat.blt i 159 with | true => 49992095 | false => (match Nat.blt i 160 with | true => 50093447 | false => 50194180))))))))
  | false => 0

def lnGbHiLit (i : Nat) : Nat :=
  match Nat.blt i 161 with
  | true => (match Nat.blt i 80 with | true => (match Nat.blt i 40 with | true => (match Nat.blt i 20 with | true => (match Nat.blt i 10 with | true => (match Nat.blt i 5 with | true => (match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => 0 | false => 0) | false => (match Nat.blt i 3 with | true => 2455038 | false => (match Nat.blt i 4 with | true => 4479640 | false => 6242825))) | false => (match Nat.blt i 7 with | true => (match Nat.blt i 6 with | true => 7804207 | false => 9204193) | false => (match Nat.blt i 8 with | true => 10476455 | false => (match Nat.blt i 9 with | true => 11642078 | false => 12718907)))) | false => (match Nat.blt i 15 with | true => (match Nat.blt i 12 with | true => (match Nat.blt i 11 with | true => 13720184 | false => 14649857) | false => (match Nat.blt i 13 with | true => 15527384 | false => (match Nat.blt i 14 with | true => 16355020 | false => 17138787))) | false => (match Nat.blt i 17 with | true => (match Nat.blt i 16 with | true => 17882889 | false => 18591397) | false => (match Nat.blt i 18 with | true => 19268054 | false => (match Nat.blt i 19 with | true => 19915660 | false => 20522762))))) | false => (match Nat.blt i 30 with | true => (match Nat.blt i 25 with | true => (match Nat.blt i 22 with | true => (match Nat.blt i 21 with | true => 21117145 | false => 21689163) | false => (match Nat.blt i 23 with | true => 22241115 | false => (match Nat.blt i 24 with | true => 22773458 | false => 23288631))) | false => (match Nat.blt i 27 with | true => (match Nat.blt i 26 with | true => 23787034 | false => 24270030) | false => (match Nat.blt i 28 with | true => 24738779 | false => (match Nat.blt i 29 with | true => 25194078 | false => 25612432)))) | false => (match Nat.blt i 35 with | true => (match Nat.blt i 32 with | true => (match Nat.blt i 31 with | true => 26043431 | false => 26458229) | false => (match Nat.blt i 33 with | true => 26864643 | false => (match Nat.blt i 34 with | true => 27261246 | false => 27648302))) | false => (match Nat.blt i 37 with | true => (match Nat.blt i 36 with | true => 28029881 | false => 28398992) | false => (match Nat.blt i 38 with | true => 28756440 | false => (match Nat.blt i 39 with | true => 29110012 | false => 29454403)))))) | false => (match Nat.blt i 60 with | true => (match Nat.blt i 50 with | true => (match Nat.blt i 45 with | true => (match Nat.blt i 42 with | true => (match Nat.blt i 41 with | true => 29781491 | false => 30139911) | false => (match Nat.blt i 43 with | true => 30435114 | false => (match Nat.blt i 44 with | true => 30775316 | false => 31065647))) | false => (match Nat.blt i 47 with | true => (match Nat.blt i 46 with | true => 31390866 | false => 31688217) | false => (match Nat.blt i 48 with | true => 31968315 | false => (match Nat.blt i 49 with | true => 32296760 | false => 32568478)))) | false => (match Nat.blt i 55 with | true => (match Nat.blt i 52 with | true => (match Nat.blt i 51 with | true => 32819765 | false => 33100574) | false => (match Nat.blt i 53 with | true => 33376760 | false => (match Nat.blt i 54 with | true => 33648451 | false => 33893710))) | false => (match Nat.blt i 57 with | true => (match Nat.blt i 56 with | true => 34157243 | false => 34416680) | false => (match Nat.blt i 58 with | true => 34672188 | false => (match Nat.blt i 59 with | true => 34923862 | false => 35151268))))) | false => (match Nat.blt i 70 with | true => (match Nat.blt i 65 with | true => (match Nat.blt i 62 with | true => (match Nat.blt i 61 with | true => 35395910 | false => 35637036) | false => (match Nat.blt i 63 with | true => 35874725 | false => (match Nat.blt i 64 with | true => 36109114 | false => 36321127))) | false => (match Nat.blt i 67 with | true => (match Nat.blt i 66 with | true => 36492610 | false => 36718582) | false => (match Nat.blt i 68 with | true => 36923077 | false => (match Nat.blt i 69 with | true => 37143343 | false => 37360774)))) | false => (match Nat.blt i 75 with | true => (match Nat.blt i 72 with | true => (match Nat.blt i 71 with | true => 37557635 | false => 37769796) | false => (match Nat.blt i 73 with | true => 37979290 | false => (match Nat.blt i 74 with | true => 38186218 | false => 38373681))) | false => (match Nat.blt i 77 with | true => (match Nat.blt i 76 with | true => 38575814 | false => 38775557) | false => (match Nat.blt i 78 with | true => 38972950 | false => (match Nat.blt i 79 with | true => 39168032 | false => 39360887))))))) | false => (match Nat.blt i 120 with | true => (match Nat.blt i 100 with | true => (match Nat.blt i 90 with | true => (match Nat.blt i 85 with | true => (match Nat.blt i 82 with | true => (match Nat.blt i 81 with | true => 39551536 | false => 39646069) | false => (match Nat.blt i 83 with | true => 39833523 | false => (match Nat.blt i 84 with | true => 40018920 | false => 40187083))) | false => (match Nat.blt i 87 with | true => (match Nat.blt i 86 with | true => 40368636 | false => 40548230) | false => (match Nat.blt i 88 with | true => 40711197 | false => (match Nat.blt i 89 with | true => 40887195 | false => 41075789)))) | false => (match Nat.blt i 95 with | true => (match Nat.blt i 92 with | true => (match Nat.blt i 91 with | true => 41248024 | false => 41432628) | false => (match Nat.blt i 93 with | true => 41573262 | false => (match Nat.blt i 94 with | true => 41740491 | false => 41906055))) | false => (match Nat.blt i 97 with | true => (match Nat.blt i 96 with | true => 42083611 | false => 42218915) | false => (match Nat.blt i 98 with | true => 42486294 | false => (match Nat.blt i 99 with | true => 42644708 | false => 42801640))))) | false => (match Nat.blt i 110 with | true => (match Nat.blt i 105 with | true => (match Nat.blt i 102 with | true => (match Nat.blt i 101 with | true => 42957106 | false => 43111156) | false => (match Nat.blt i 103 with | true => 43263793 | false => (match Nat.blt i 104 with | true => 43415067 | false => 43564989))) | false => (match Nat.blt i 107 with | true => (match Nat.blt i 106 with | true => 43713570 | false => 43860860) | false => (match Nat.blt i 108 with | true => 44006857 | false => (match Nat.blt i 109 with | true => 44151606 | false => 44295117)))) | false => (match Nat.blt i 115 with | true => (match Nat.blt i 112 with | true => (match Nat.blt i 111 with | true => 44437399 | false => 44578496) | false => (match Nat.blt i 113 with | true => 44718418 | false => (match Nat.blt i 114 with | true => 44753213 | false => 44891680))) | false => (match Nat.blt i 117 with | true => (match Nat.blt i 116 with | true => 45029024 | false => 45165254) | false => (match Nat.blt i 118 with | true => 45300375 | false => (match Nat.blt i 119 with | true => 45434428 | false => 45567407)))))) | false => (match Nat.blt i 140 with | true => (match Nat.blt i 130 with | true => (match Nat.blt i 125 with | true => (match Nat.blt i 122 with | true => (match Nat.blt i 121 with | true => 45699352 | false => 45830268) | false => (match Nat.blt i 123 with | true => 45949380 | false => (match Nat.blt i 124 with | true => 46078356 | false => 46206359))) | false => (match Nat.blt i 127 with | true => (match Nat.blt i 126 with | true => 46333383 | false => 46459463) | false => (match Nat.blt i 128 with | true => 46584602 | false => (match Nat.blt i 129 with | true => 46708805 | false => 46832105)))) | false => (match Nat.blt i 135 with | true => (match Nat.blt i 132 with | true => (match Nat.blt i 131 with | true => 46954507 | false => 47076011) | false => (match Nat.blt i 133 with | true => 47206670 | false => (match Nat.blt i 134 with | true => 47326369 | false => 47445230))) | false => (match Nat.blt i 137 with | true => (match Nat.blt i 136 with | true => 47563245 | false => 47699895) | false => (match Nat.blt i 138 with | true => 47699895 | false => (match Nat.blt i 139 with | true => 47787164 | false => 47902817))))) | false => (match Nat.blt i 150 with | true => (match Nat.blt i 145 with | true => (match Nat.blt i 142 with | true => (match Nat.blt i 141 with | true => 48017668 | false => 48131749) | false => (match Nat.blt i 143 with | true => 48245050 | false => (match Nat.blt i 144 with | true => 48357600 | false => 48469401))) | false => (match Nat.blt i 147 with | true => (match Nat.blt i 146 with | true => 48580452 | false => 48690783) | false => (match Nat.blt i 148 with | true => 48800392 | false => (match Nat.blt i 149 with | true => 48909282 | false => 49017479)))) | false => (match Nat.blt i 155 with | true => (match Nat.blt i 152 with | true => (match Nat.blt i 151 with | true => 49124973 | false => 49231793) | false => (match Nat.blt i 153 with | true => 49337936 | false => (match Nat.blt i 154 with | true => 49443404 | false => 49548222))) | false => (match Nat.blt i 158 with | true => (match Nat.blt i 156 with | true => 49652389 | false => (match Nat.blt i 157 with | true => 49755905 | false => 49892952)) | false => (match Nat.blt i 159 with | true => 49995000 | false => (match Nat.blt i 160 with | true => 50096439 | false => 50197260))))))))
  | false => 0

def lnGbCENat160Lo (d : Nat) : Nat := lnGbLoLit d

private def checkLnGbLoAll : Bool :=
  (List.range' 1 160).all fun d =>
    expMulCheckNat 1 (lnGbLoLit d) D24 (gammaBarCENum160 d) 100000

private theorem checkLnGbLoAll_true : checkLnGbLoAll = true := by decide

theorem lnGbCENat160Lo_spec {d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ 160) :
    (lnGbCENat160Lo d : ℝ) / (D24 : ℝ) ≤ Real.log ((gammaBarRatCE160 d : Rat) : ℝ) := by
  have hmem : d ∈ List.range' 1 160 := by
    rw [List.mem_range']; exact ⟨d - 1, by omega, by omega⟩
  have hchk := List.all_eq_true.mp checkLnGbLoAll_true d hmem
  have hexp := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul] at hexp
  have hrat : ((gammaBarRatCE160 d : Rat) : ℝ) = (gammaBarCENum160 d : ℝ) / (100000 : ℝ) := by
    unfold gammaBarRatCE160; push_cast; rfl
  rw [hrat]
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private def checkLnGbHiLitAll : Bool :=
  (List.range 161).all fun d => Nat.beq (lnGbHiLit d) (lnGbCENat160 d)

private theorem checkLnGbHiLitAll_true : checkLnGbHiLitAll = true := by decide

theorem lnGbHiLit_eq {d : Nat} (hd : d ≤ 160) : lnGbHiLit d = lnGbCENat160 d :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp checkLnGbHiLitAll_true d (List.mem_range.mpr (by omega)))

theorem lnGbHiLit_eq_all (d : Nat) : lnGbHiLit d = lnGbCENat160 d := by
  by_cases hd : d ≤ 160
  · exact lnGbHiLit_eq hd
  · have h1 : lnGbHiLit d = 0 := by
      unfold lnGbHiLit
      have hb : Nat.blt d 161 = false := by
        cases h : Nat.blt d 161
        · rfl
        · have := Nat.le_of_ble_eq_true h; omega
      simp [hb]
    have h2 : lnGbCENat160 d = 0 := by
      unfold lnGbCENat160
      have hgt96 : ¬ d ≤ 96 := by omega
      simp only [hgt96, ↓reduceIte]
      rcases d with _ | _ | d' <;> first | omega | (
        have hgt : 160 < d' + 2 := by omega
        -- For d > 160, every branch 97..160 is skipped
        split <;> omega)
    rw [h1, h2]

/-! ## Section 2: Fixed Pure-`Nat` Q24 Constants & `O(T * s)` `gsIterUQ24` Recursion -/

def LN_LLL_NAT     : Nat := 5051776   -- >= ln(50/37)
def LN_LOVASZ_NAT  : Nat := 4830000   -- >= ln(4/3) + 2^-12
def EPS_TOP_NAT    : Nat := 131072    -- >= 2 * ln(1 + 1/256)
def EPS_TOP_LO_NAT : Nat := 130815    -- <= 2 * ln(1 + 1/256)
def EPS_FP_NAT     : Nat := 4096      -- >= 2 * ln(1 + 2^-14)

def LN_LLL_Q24     : Int := LN_LLL_NAT
def LN_LOVASZ_Q24  : Int := LN_LOVASZ_NAT
def EPS_TOP_Q24    : Int := EPS_TOP_NAT
def EPS_TOP_LO_Q24 : Int := EPS_TOP_LO_NAT
def EPS_FP_Q24     : Int := EPS_FP_NAT

def SPARSE_K : List Nat := [2, 3, 4, 6, 8, 12, 16, 24, 32, 48, 64, 96, 128]

/-- Convert a signed `Int` RHS into split `(rhsPos, rhsNeg) : Nat × Nat`. -/
def mkPolyInt (p n : Nat) (r : Int) : PolyConstraint :=
  match r with
  | .ofNat k => ⟨p, n, k, 0⟩
  | .negSucc k => ⟨p, n, 0, k + 1⟩

private theorem mkPolyInt_rhsInt (p n : Nat) (r : Int) :
    (mkPolyInt p n r).rhsInt = r := by
  cases r with
  | ofNat k => simp [mkPolyInt, PolyConstraint.rhsInt]
  | negSucc k => unfold mkPolyInt PolyConstraint.rhsInt; dsimp only; omega

/-- Pure-`Nat` `Bool.casesOn` minimum (eliminates `Min.min` typeclass dispatch in `gsTourFastAux`!). -/
def fastMin (a b : Nat) : Nat :=
  match Nat.ble a b with | true => a | false => b

theorem fastMin_eq (a b : Nat) : fastMin a b = min a b := by
  unfold fastMin
  cases h : Nat.ble a b with
  | true => dsimp only; have := Nat.le_of_ble_eq_true h; omega
  | false =>
    dsimp only
    have : b < a := by
      by_contra h1; exact absurd (Nat.ble_eq_true_of_le (show a ≤ b by omega)) (by rw [h]; decide)
    omega

/-- `O(s)` pure-`Nat` tail-recursive single Gauss–Seidel tour using O(1) `lnGbHiLit` and `fastMin`! -/
def gsTourFastAux (s b_prev : Nat) : Nat → Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, acc => (0 :: acc).reverse
  | rem + 1, i, prev, tail, acc =>
    let L := fastMin b_prev (s - i)
    let sTail := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val : Nat := ((L - 1) * prev + sTail + L - 1) / L + lnGbHiLit L + EPS_TOP_NAT
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    gsTourFastAux s b_prev rem (i + 1) val tail' (val :: acc)

def gsIterUQ24Aux (s b_prev : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => gsIterUQ24Aux s b_prev t (gsTourFastAux s b_prev (s - 1) 0 0 (S.drop b_prev) [0])

/-- Pure-`Nat` Q24 upper-bound recursion for `T_inner` tours of `b_prev`-BKZ on dimension `s` (`O(T_inner * s)`!). -/
def gsIterUQ24 (s b_prev T_inner : Nat) : List Nat :=
  let init : List Nat := (List.range (s + 1)).map fun (r : Nat) =>
    (r * (s - r) * LN_LLL_NAT + 1) / 2
  gsIterUQ24Aux s b_prev T_inner init

/-- Construct the pure-`Nat` `PolyConstraint` array for `(s, b_prev, m_split, isTop, t0Q24, t1Opt)`
using O(1) literal `pow64Lit`/`prefSumLit`/`lnGbHiLit`/`lnGbLoLit`/`fastRange'`! -/
def mkDm2HkzPolyConstrs (s b_prev m_split : Nat) (isTop : Bool)
    (t0Q24 : Int) (t1Opt : Option Int) (T_inner : Nat := 25) : Array PolyConstraint :=
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let lgsHiNat : Nat := lnGbHiLit s + EPS_TOP_NAT
  -- 1. Prefix constraints r = 1..s-1
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  -- 2. Base LLL or Dm-2HKZ constraints
  let acc2 : List PolyConstraint :=
    match Nat.beq b_prev 2 with
    | true =>
      (fastRange' 0 (s - 1)).foldl (fun acc i =>
        { posPoly := pow64Lit i, negPoly := pow64Lit (i + 1),
          rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: acc) acc1
    | false =>
      let U := gsIterUQ24 s b_prev T_inner
      let cSplit : PolyConstraint := {
        posPoly := (s - m_split) * prefSumLit m_split,
        negPoly := m_split * (prefSumLit s - prefSumLit m_split),
        rhsPos  := s * U.getD m_split 0,
        rhsNeg  := 0
      }
      let addHalf (acc0 : List PolyConstraint) (a0 b0 : Nat) : List PolyConstraint :=
        (fastRange' a0 (b0 - 1 - a0)).foldl (fun acc i =>
          let Lmax := b0 - i
          let pi := pow64Lit i
          let pi1 := pow64Lit (i + 1)
          let pfi1 := prefSumLit (i + 1)
          let accL := { posPoly := pi, negPoly := pi1,
                        rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
          let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
          ks.foldl (fun a k =>
            { posPoly := (k - 1) * pi,
              negPoly := prefSumLit (i + k) - pfi1,
              rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT),
              rhsNeg  := 0 } :: a) accL) acc0
      let aH1 := addHalf (cSplit :: acc1) 0 m_split
      let aH2 := addHalf aH1 m_split s
      { posPoly := pow64Lit (m_split - 1), negPoly := pow64Lit m_split,
        rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: aH2
  -- 3. Top vs Inner tail/t-bucket constraints
  let acc3 : List PolyConstraint :=
    match isTop with
    | true =>
      { posPoly := 0, negPoly := prefSumLit s, rhsPos := 0, rhsNeg := 0 } ::
      { posPoly := prefSumLit s, negPoly := 0, rhsPos := 0, rhsNeg := 0 } :: acc2
    | false =>
      let cTail : PolyConstraint := { posPoly := pow64Lit (s - 1), negPoly := 0, rhsPos := lgsHiNat, rhsNeg := 0 }
      let cT0   : PolyConstraint := mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)
      match t1Opt with
      | none    => cT0 :: cTail :: acc2
      | some t1 => mkPolyInt (prefSumLit s) 0 ((s : Int) * t1) :: cT0 :: cTail :: acc2
  acc3.reverse.toArray

/-- Pure-`Nat` step-bound function matching `mkDm2HkzPolyConstrs`. -/
def mkStepFn (b_prev m_split i : Nat) : Nat :=
  match Nat.beq b_prev 2 || Nat.beq i (m_split - 1) with
  | true => LN_LLL_NAT
  | false => LN_LOVASZ_NAT

/-! ## Section 3: Exact Soundness Proofs for `mkDm2HkzPolyConstrs` -/

private theorem sum_base64_lt {s : Nat} {a : Nat → Nat} (hb : ∀ j < s, a j < BASE64) :
    ∑ j ∈ Finset.range s, a j * BASE64 ^ j < BASE64 ^ s := by
  induction s with
  | zero => simp
  | succ k ih =>
    rw [Finset.sum_range_succ, pow_succ]
    have h1 := ih (fun j hj => hb j (by omega))
    have h2 : a k ≤ BASE64 - 1 := by have := hb k (by omega); omega
    have h3 : a k * BASE64 ^ k ≤ (BASE64 - 1) * BASE64 ^ k := Nat.mul_le_mul_right _ h2
    have h4 : BASE64 ^ k + (BASE64 - 1) * BASE64 ^ k = BASE64 ^ k * BASE64 := by
      have hB : 1 ≤ BASE64 := by unfold BASE64; omega
      zify [hB]; ring
    omega

private theorem prefSum_sub_eq_sum {s a b : Nat} (hab : a ≤ b) (hbs : b ≤ s) :
    (∑ j ∈ Finset.range b, BASE64 ^ j) - (∑ j ∈ Finset.range a, BASE64 ^ j) =
      ∑ j ∈ Finset.range s, (if a ≤ j ∧ j < b then 1 else 0) * BASE64 ^ j := by
  have hsub : ∑ j ∈ Finset.range b, BASE64 ^ j =
      (∑ j ∈ Finset.range a, BASE64 ^ j) + ∑ j ∈ Finset.range s, (if a ≤ j ∧ j < b then 1 else 0) * BASE64 ^ j := by
    have h1 : ∑ j ∈ Finset.range s, (if a ≤ j ∧ j < b then 1 else 0) * BASE64 ^ j =
        ∑ j ∈ Finset.range b, (if a ≤ j then BASE64 ^ j else 0) := by
      rw [← Finset.sum_subset (Finset.range_mono hbs)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hjb : j < b := Finset.mem_range.mp hj
        by_cases hja : a ≤ j <;> simp [hja, hjb]
      · intro j _ hnb
        have hge : ¬ j < b := fun h => hnb (Finset.mem_range.mpr h)
        simp [hge]
    have h2 : ∑ j ∈ Finset.range a, BASE64 ^ j =
        ∑ j ∈ Finset.range b, (if a ≤ j then 0 else BASE64 ^ j) := by
      rw [← Finset.sum_subset (Finset.range_mono hab)]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have hja : j < a := Finset.mem_range.mp hj
        simp [show ¬ a ≤ j by omega]
      · intro j _ hna
        have hge : a ≤ j := by by_contra h; exact hna (Finset.mem_range.mpr (by omega))
        simp [hge]
    rw [h1, h2, ← Finset.sum_add_distrib]
    refine Finset.sum_congr rfl fun j _ => ?_
    by_cases hja : a ≤ j <;> simp [hja]
  omega

theorem polyConstr_of_ranges {s c1 a1 b1 c2 a2 b2 : Nat} {rhsQ24 : Int} {z : Nat → ℝ}
    (hc1 : c1 ≤ MAX_COEFF_VAL) (hc2 : c2 ≤ MAX_COEFF_VAL)
    (ha1 : a1 ≤ b1) (hb1 : b1 ≤ s) (ha2 : a2 ≤ b2) (hb2 : b2 ≤ s)
    (hineq : (c1 : ℝ) * (∑ j ∈ Finset.Ico a1 b1, z j) -
             (c2 : ℝ) * (∑ j ∈ Finset.Ico a2 b2, z j) ≤ (rhsQ24 : ℝ) / (D24 : ℝ)) :
    let posP := c1 * ((∑ j ∈ Finset.range b1, BASE64 ^ j) - (∑ j ∈ Finset.range a1, BASE64 ^ j))
    let negP := c2 * ((∑ j ∈ Finset.range b2, BASE64 ^ j) - (∑ j ∈ Finset.range a2, BASE64 ^ j))
    posP < BASE64 ^ s ∧ negP < BASE64 ^ s ∧
    (∀ j < s, polyDigit posP j ≤ MAX_COEFF_VAL ∧ polyDigit negP j ≤ MAX_COEFF_VAL) ∧
    evalPoly s posP negP z ≤ (rhsQ24 : ℝ) / (D24 : ℝ) := by
  have hmax_lt : MAX_COEFF_VAL < BASE64 := by unfold MAX_COEFF_VAL BASE64; omega
  let pFn : Nat → Nat := fun j => if a1 ≤ j ∧ j < b1 then c1 else 0
  let nFn : Nat → Nat := fun j => if a2 ≤ j ∧ j < b2 then c2 else 0
  have hp_eq : c1 * ((∑ j ∈ Finset.range b1, BASE64 ^ j) - (∑ j ∈ Finset.range a1, BASE64 ^ j)) =
      ∑ j ∈ Finset.range s, pFn j * BASE64 ^ j := by
    rw [prefSum_sub_eq_sum ha1 hb1, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [pFn]; by_cases h : a1 ≤ j ∧ j < b1 <;> simp [h]
  have hn_eq : c2 * ((∑ j ∈ Finset.range b2, BASE64 ^ j) - (∑ j ∈ Finset.range a2, BASE64 ^ j)) =
      ∑ j ∈ Finset.range s, nFn j * BASE64 ^ j := by
    rw [prefSum_sub_eq_sum ha2 hb2, Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    dsimp only [nFn]; by_cases h : a2 ≤ j ∧ j < b2 <;> simp [h]
  have hp_le : ∀ j < s, pFn j ≤ MAX_COEFF_VAL := fun j _ => by dsimp only [pFn]; split <;> omega
  have hn_le : ∀ j < s, nFn j ≤ MAX_COEFF_VAL := fun j _ => by dsimp only [nFn]; split <;> omega
  have hp_lt : ∀ j < s, pFn j < BASE64 := fun j hj => lt_of_le_of_lt (hp_le j hj) hmax_lt
  have hn_lt : ∀ j < s, nFn j < BASE64 := fun j hj => lt_of_le_of_lt (hn_le j hj) hmax_lt
  dsimp only
  rw [hp_eq, hn_eq]
  refine ⟨sum_base64_lt hp_lt, sum_base64_lt hn_lt, ?_, ?_⟩
  · intro j hj
    rw [polyDigit_sum_base hp_lt j hj, polyDigit_sum_base hn_lt j hj]
    exact ⟨hp_le j hj, hn_le j hj⟩
  · unfold evalPoly
    have hterm : ∀ j ∈ Finset.range s,
        (((polyDigit (∑ i ∈ Finset.range s, pFn i * BASE64 ^ i) j : Int) -
          (polyDigit (∑ i ∈ Finset.range s, nFn i * BASE64 ^ i) j : Int) : Int) : ℝ) * z j =
        (pFn j : ℝ) * z j - (nFn j : ℝ) * z j := by
      intro j hj
      have hj_lt : j < s := Finset.mem_range.mp hj
      rw [polyDigit_sum_base hp_lt j hj_lt, polyDigit_sum_base hn_lt j hj_lt]
      push_cast; ring
    rw [Finset.sum_congr rfl hterm, Finset.sum_sub_distrib]
    have hico : ∀ (c a b : Nat), a ≤ b → b ≤ s →
        ∑ j ∈ Finset.range s, ((if a ≤ j ∧ j < b then c else 0 : Nat) : ℝ) * z j =
        (c : ℝ) * ∑ j ∈ Finset.Ico a b, z j := by
      intro c a b hab hbs
      rw [Finset.mul_sum]
      have hsub : Finset.Ico a b ⊆ Finset.range s := fun j hj =>
        Finset.mem_range.mpr (lt_of_lt_of_le (Finset.mem_Ico.mp hj).2 hbs)
      rw [← Finset.sum_subset hsub]
      · refine Finset.sum_congr rfl fun j hj => ?_
        have h := Finset.mem_Ico.mp hj; simp [h.1, h.2]
      · intro j _ hni
        have h : ¬ (a ≤ j ∧ j < b) := fun hh => hni (Finset.mem_Ico.mpr hh)
        simp [h]
    rw [hico c1 a1 b1 ha1 hb1, hico c2 a2 b2 ha2 hb2]
    exact hineq

/-- Exact hypotheses satisfied by normalized Gram-Schmidt log-vector `z` of a `Dm-2HKZ` block. -/
structure W6BlockHyp (s b_prev m_split : Nat) (isTop : Bool)
    (t0Q24 : Int) (t1Opt : Option Int) (T_inner : Nat) (z : Nat → ℝ) : Prop where
  hs_pos : 2 ≤ s
  hs_le  : s ≤ 160
  hm_bounds : b_prev ≠ 2 → 1 ≤ m_split ∧ m_split < s
  hprefix : ∀ r, 1 ≤ r → r < s →
    - (∑ j ∈ Finset.Ico 0 r, z j) ≤
      ((r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ)
  hlll_base : b_prev = 2 → ∀ i < s - 1, z i - z (i + 1) ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)
  hsplit_U : b_prev ≠ 2 →
    ((s - m_split : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 m_split, z j) -
    (m_split : ℝ) * (∑ j ∈ Finset.Ico m_split s, z j) ≤
      ((s : Int) * ((gsIterUQ24 s b_prev T_inner).getD m_split 0 : Int) : ℝ) / (D24 : ℝ)
  hlovasz_lo : b_prev ≠ 2 → ∀ i < m_split - 1, z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)
  hlovasz_hi : b_prev ≠ 2 → ∀ i, m_split ≤ i → i < s - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)
  hce_lo : b_prev ≠ 2 → ∀ i < m_split - 1, ∀ k, 2 ≤ k → i + k ≤ m_split →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hce_hi : b_prev ≠ 2 → ∀ i, m_split ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hbdry_lll : b_prev ≠ 2 → z (m_split - 1) - z m_split ≤ (LN_LLL_Q24 : ℝ) / (D24 : ℝ)
  htop_sum : isTop = true → ∑ j ∈ Finset.Ico 0 s, z j = 0
  hinner_tail : isTop = false → z (s - 1) ≤ (((lnGbCENat160 s : Int) + EPS_TOP_Q24 : Int) : ℝ) / (D24 : ℝ)
  hinner_t0 : isTop = false → -(∑ j ∈ Finset.Ico 0 s, z j) ≤ ((-(s : Int) * t0Q24 : Int) : ℝ) / (D24 : ℝ)
  hinner_t1 : isTop = false → ∀ t1, t1Opt = some t1 →
    (∑ j ∈ Finset.Ico 0 s, z j) ≤ (((s : Int) * t1 : Int) : ℝ) / (D24 : ℝ)

private theorem ico_succ_self (i : Nat) : Finset.Ico i (i + 1) = {i} := by
  ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega

private theorem pow_eq_range_diff (i : Nat) :
    BASE64 ^ i = (∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - (∑ j ∈ Finset.range i, BASE64 ^ j) := by
  rw [Finset.sum_range_succ]; omega

/-- Master Soundness: EVERY constraint in `mkDm2HkzPolyConstrs` is `PolyConstrsValid`! -/
theorem mkDm2HkzPolyConstrs_valid {s b_prev m_split : Nat} {isTop : Bool}
    {t0Q24 : Int} {t1Opt : Option Int} {T_inner : Nat} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m_split isTop t0Q24 t1Opt T_inner z) :
    PolyConstrsValid s (mkDm2HkzPolyConstrs s b_prev m_split isTop t0Q24 t1Opt T_inner) z := by
  have hs160 := hyp.hs_le
  have hpow : ∀ i ≤ s, pow64Lit i = BASE64 ^ i := fun i hi => pow64Lit_eq (by omega)
  have hpref : ∀ i ≤ s, prefSumLit i = ∑ j ∈ Finset.range i, BASE64 ^ j := fun i hi => prefSumLit_eq (by omega)
  let hP : PolyConstraint → Prop := fun c =>
    c.posPoly < BASE64 ^ s ∧ c.negPoly < BASE64 ^ s ∧
    (∀ j < s, polyDigit c.posPoly j ≤ MAX_COEFF_VAL ∧ polyDigit c.negPoly j ≤ MAX_COEFF_VAL) ∧
    evalPoly s c.posPoly c.negPoly z ≤ (c.rhsInt : ℝ) / (D24 : ℝ)
  have hfold_cons : ∀ {α : Type} (ls : List α) (f : α → PolyConstraint) (init : List PolyConstraint),
      (∀ c ∈ init, hP c) → (∀ x ∈ ls, hP (f x)) →
      ∀ c ∈ ls.foldl (fun acc x => f x :: acc) init, hP c := by
    intro α ls f
    induction ls with
    | nil => intro init hi _; exact hi
    | cons x xs ih =>
      intro init hi hf
      simp only [List.foldl_cons]
      apply ih (f x :: init)
      · intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact hf x (List.mem_cons_self ..)
        · exact hi c hc'
      · intro y hy; exact hf y (List.mem_cons_of_mem x hy)
  have hpair : ∀ (i rhs : Nat), i < s - 1 → z i - z (i + 1) ≤ ((rhs : Int) : ℝ) / (D24 : ℝ) →
      hP { posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := rhs, rhsNeg := 0 } := by
    intro i rhs hi hle
    have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := i) (b1 := i + 1)
      (c2 := 1) (a2 := i + 1) (b2 := i + 2) (rhsQ24 := (rhs : Int)) (z := z)
      (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (by omega) (by omega) (by omega) (by omega)
      (by simpa [ico_succ_self] using hle)
    have hp1 : pow64Lit i = 1 * ((∑ j ∈ Finset.range (i + 1), BASE64 ^ j) - ∑ j ∈ Finset.range i, BASE64 ^ j) := by
      rw [hpow i (by omega), one_mul, pow_eq_range_diff]
    have hp2 : pow64Lit (i + 1) = 1 * ((∑ j ∈ Finset.range (i + 2), BASE64 ^ j) - ∑ j ∈ Finset.range (i + 1), BASE64 ^ j) := by
      rw [hpow (i + 1) (by omega), one_mul, pow_eq_range_diff]
    dsimp only [hP, PolyConstraint.rhsInt]; rw [hp1, hp2]; simpa using h1
  -- 1. Prefix constraints
  let lgsLoNat : Nat := lnGbLoLit s + EPS_TOP_LO_NAT
  let acc1 : List PolyConstraint := (fastRange' 1 (s - 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := r * (lnGbHiLit r + EPS_TOP_NAT),
      rhsNeg := r * lgsLoNat } :: acc) []
  have hacc1 : ∀ c ∈ acc1, hP c := by
    apply hfold_cons _ _ [] (fun _ h => by cases h)
    intro r hr
    have ⟨hr1, hrs⟩ := mem_fastRange' hr
    have hrs' : r < s := by have := hyp.hs_pos; omega
    have hrhs_eq : ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * lgsLoNat : Nat) : Int) =
        (r : Int) * ((lnGbCENat160 r : Int) + EPS_TOP_Q24 - ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) := by
      dsimp only [lgsLoNat, EPS_TOP_Q24, EPS_TOP_LO_Q24, lnGbCENat160Lo]
      rw [lnGbHiLit_eq (by omega)]; push_cast; ring
    have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
      (c2 := 1) (a2 := 0) (b2 := r)
      (rhsQ24 := ((r * (lnGbHiLit r + EPS_TOP_NAT) : Nat) : Int) - ((r * lgsLoNat : Nat) : Int))
      (z := z) (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
      (le_refl 0) (Nat.zero_le s) (Nat.zero_le r) (by omega)
      (by rw [hrhs_eq]; simpa using hyp.hprefix r hr1 hrs')
    dsimp only [hP, PolyConstraint.rhsInt]
    rw [hpref r (by omega)]; simpa using h1
  -- 2. Base LLL or Dm-2HKZ constraints
  have hacc2 : ∀ c ∈ ((match Nat.beq b_prev 2 with
    | true =>
      (fastRange' 0 (s - 1)).foldl (fun (acc : List PolyConstraint) i =>
        { posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: acc) acc1
    | false =>
      let U := gsIterUQ24 s b_prev T_inner
      let cSplit : PolyConstraint := {
        posPoly := (s - m_split) * prefSumLit m_split,
        negPoly := m_split * (prefSumLit s - prefSumLit m_split),
        rhsPos  := s * U.getD m_split 0, rhsNeg := 0
      }
      let addHalf (acc0 : List PolyConstraint) (a0 b0 : Nat) : List PolyConstraint :=
        (fastRange' a0 (b0 - 1 - a0)).foldl (fun (acc : List PolyConstraint) i =>
          let Lmax := b0 - i
          let pi := pow64Lit i
          let pi1 := pow64Lit (i + 1)
          let pfi1 := prefSumLit (i + 1)
          let accL : List PolyConstraint := { posPoly := pi, negPoly := pi1, rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
          let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
          ks.foldl (fun (a : List PolyConstraint) k =>
            { posPoly := (k - 1) * pi,
              negPoly := prefSumLit (i + k) - pfi1,
              rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT), rhsNeg := 0 } :: a) accL) acc0
      let aH1 := addHalf (cSplit :: acc1) 0 m_split
      let aH2 := addHalf aH1 m_split s
      { posPoly := pow64Lit (m_split - 1), negPoly := pow64Lit m_split, rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: aH2) : List PolyConstraint), hP c := by
    by_cases hbp : b_prev = 2
    · have hbeq : Nat.beq b_prev 2 = true := by rw [hbp]; rfl
      rw [hbeq]; dsimp only
      apply hfold_cons _ _ acc1 hacc1
      intro i hi
      have ⟨_, hi2⟩ := mem_fastRange' hi
      exact hpair i LN_LLL_NAT (by omega) (by simpa [LN_LLL_Q24] using hyp.hlll_base hbp i (by omega))
    · have hbeq : Nat.beq b_prev 2 = false := by
        cases h : Nat.beq b_prev 2
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hbp
      rw [hbeq]; dsimp only
      have ⟨hm1, hms⟩ := hyp.hm_bounds hbp
      have hcsplit : hP {
          posPoly := (s - m_split) * prefSumLit m_split,
          negPoly := m_split * (prefSumLit s - prefSumLit m_split),
          rhsPos  := s * (gsIterUQ24 s b_prev T_inner).getD m_split 0, rhsNeg := 0 } := by
        have h1 := polyConstr_of_ranges (s := s) (c1 := s - m_split) (a1 := 0) (b1 := m_split)
          (c2 := m_split) (a2 := m_split) (b2 := s)
          (rhsQ24 := ((s * (gsIterUQ24 s b_prev T_inner).getD m_split 0 : Nat) : Int)) (z := z)
          (by unfold MAX_COEFF_VAL; omega)
          (by unfold MAX_COEFF_VAL; omega)
          (Nat.zero_le _) (by omega) (by omega) (le_refl _) (by simpa [Nat.cast_mul] using hyp.hsplit_U hbp)
        dsimp only [hP, PolyConstraint.rhsInt]
        rw [hpref m_split (by omega), hpref s (le_refl _)]; simpa using h1
      have hhalf_ok : ∀ (a0 b0 : Nat) (acc0 : List PolyConstraint),
          b0 ≤ s → (∀ c ∈ acc0, hP c) →
          (∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
          (∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
            ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
              ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
          ∀ c ∈ (fastRange' a0 (b0 - 1 - a0)).foldl (fun acc i =>
            let Lmax := b0 - i
            let pi := pow64Lit i
            let pi1 := pow64Lit (i + 1)
            let pfi1 := prefSumLit (i + 1)
            let accL := { posPoly := pi, negPoly := pi1, rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
            let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
            ks.foldl (fun a k =>
              { posPoly := (k - 1) * pi,
                negPoly := prefSumLit (i + k) - pfi1,
                rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT), rhsNeg := 0 } :: a) accL) acc0, hP c := by
        intro a0 b0 acc0 hb0 hinit hlov hce
        have hstep_fold : ∀ (ls : List Nat) (acc : List PolyConstraint),
            (∀ c ∈ acc, hP c) → (∀ i ∈ ls, a0 ≤ i ∧ i < b0 - 1) →
            ∀ c ∈ ls.foldl (fun acc i =>
              let Lmax := b0 - i
              let pi := pow64Lit i
              let pi1 := pow64Lit (i + 1)
              let pfi1 := prefSumLit (i + 1)
              let accL := { posPoly := pi, negPoly := pi1, rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
              let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
              ks.foldl (fun a k =>
                { posPoly := (k - 1) * pi,
                  negPoly := prefSumLit (i + k) - pfi1,
                  rhsPos  := k * (lnGbHiLit k + EPS_FP_NAT), rhsNeg := 0 } :: a) accL) acc, hP c := by
          intro ls
          induction ls with
          | nil => intro acc ha _; exact ha
          | cons i is ih =>
            intro acc ha his
            simp only [List.foldl_cons]
            apply ih
            · have ⟨hi1, hi2⟩ := his i (List.mem_cons_self ..)
              have haccL : ∀ c ∈ ({ posPoly := pow64Lit i, negPoly := pow64Lit (i + 1), rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc), hP c := by
                intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
                · exact hpair i LN_LOVASZ_NAT (by omega) (by simpa [LN_LOVASZ_Q24] using hlov i hi1 hi2)
                · exact ha c hc'
              apply hfold_cons _ _ _ haccL
              intro k hk
              have hk_bounds : 2 ≤ k ∧ i + k ≤ b0 := by
                rcases List.mem_append.mp hk with h1 | h2
                · rw [List.mem_filter] at h1
                  have hk2 : 2 ≤ k := by
                    have hmem := h1.1; unfold SPARSE_K at hmem
                    simp only [List.mem_cons, List.not_mem_nil, or_false] at hmem; omega
                  have hklt : k < b0 - i := Nat.le_of_ble_eq_true h1.2
                  omega
                · simp only [List.mem_singleton] at h2; omega
              have h1 := polyConstr_of_ranges (s := s) (c1 := k - 1) (a1 := i) (b1 := i + 1)
                (c2 := 1) (a2 := i + 1) (b2 := i + k)
                (rhsQ24 := ((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int)) (z := z)
                (by unfold MAX_COEFF_VAL; omega)
                (by unfold MAX_COEFF_VAL; omega)
                (by omega) (by omega) (by omega) (by omega)
                (by
                  have hrew : (((k * (lnGbHiLit k + EPS_FP_NAT) : Nat) : Int) : ℝ) =
                      ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) := by
                    unfold EPS_FP_Q24; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
                  rw [hrew]; simpa [ico_succ_self] using hce i hi1 hi2 k hk_bounds.1 hk_bounds.2)
              dsimp only [hP, PolyConstraint.rhsInt]
              rw [hpow i (by omega), pow_eq_range_diff i,
                hpref (i + k) (by omega), hpref (i + 1) (by omega)]
              simpa using h1
            · intro j hj; exact his j (List.mem_cons_of_mem i hj)
        apply hstep_fold _ acc0 hinit
        intro i hi; have ⟨h1, h2⟩ := mem_fastRange' hi; omega
      let cSplitVal : PolyConstraint := {
        posPoly := (s - m_split) * prefSumLit m_split,
        negPoly := m_split * (prefSumLit s - prefSumLit m_split),
        rhsPos  := s * (gsIterUQ24 s b_prev T_inner).getD m_split 0, rhsNeg := 0
      }
      have h1_init : ∀ c ∈ (cSplitVal :: acc1), hP c := by
        intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
        · exact hcsplit
        · exact hacc1 c hc'
      have haH1 := hhalf_ok 0 m_split _ (by omega) h1_init
        (fun i _ hi => hyp.hlovasz_lo hbp i hi)
        (fun i _ hi k hk1 hk2 => hyp.hce_lo hbp i hi k hk1 hk2)
      have haH2 := hhalf_ok m_split s _ (le_refl _) haH1
        (fun i hi1 hi2 => hyp.hlovasz_hi hbp i hi1 hi2)
        (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi hbp i hi1 hi2 k hk1 hk2)
      intro c hc
      rcases List.mem_cons.mp hc with rfl | hc'
      · have hbm := hpair (m_split - 1) LN_LLL_NAT (by omega) (by
          rw [Nat.sub_add_cancel hm1]; simpa [LN_LLL_Q24] using hyp.hbdry_lll hbp)
        simpa [Nat.sub_add_cancel hm1] using hbm
      · exact haH2 c hc'
  -- 3. Top vs Inner constraints
  unfold PolyConstrsValid mkDm2HkzPolyConstrs
  dsimp only
  intro c hc
  rw [List.mem_reverse] at hc
  cases htop : isTop with
  | true =>
    rw [htop] at hc; dsimp only at hc
    rcases List.mem_cons.mp hc with rfl | hc1
    · have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
        (c2 := 1) (a2 := 0) (b2 := s) (rhsQ24 := 0) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
        (by rw [hyp.htop_sum htop]; norm_num)
      dsimp only [PolyConstraint.rhsInt]; rw [hpref s (le_refl _)]; simpa using h1
    · rcases List.mem_cons.mp hc1 with rfl | hc2
      · have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := s)
          (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := 0) (z := z)
          (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
          (Nat.zero_le _) (le_refl _) (le_refl 0) (Nat.zero_le _)
          (by rw [hyp.htop_sum htop]; norm_num)
        dsimp only [PolyConstraint.rhsInt]; rw [hpref s (le_refl _)]; simpa using h1
      · exact hacc2 c hc2
  | false =>
    rw [htop] at hc; dsimp only at hc
    have hctail : hP ⟨pow64Lit (s - 1), 0, lnGbHiLit s + EPS_TOP_NAT, 0⟩ := by
      have hs2 := hyp.hs_pos
      have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := s - 1) (b1 := s)
        (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := ((lnGbHiLit s + EPS_TOP_NAT : Nat) : Int)) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (by omega) (le_refl _) (le_refl 0) (Nat.zero_le _)
        (by
          have heq : Finset.Ico (s - 1) s = {s - 1} := by
            rw [show s = (s - 1) + 1 by omega]; exact ico_succ_self (s - 1)
          rw [heq, lnGbHiLit_eq hs160]; simpa [EPS_TOP_Q24] using hyp.hinner_tail htop)
      dsimp only [hP, PolyConstraint.rhsInt]
      rw [hpow (s - 1) (by omega), pow_eq_range_diff (s - 1), show (s - 1) + 1 = s by omega]
      simpa using h1
    have hct0 : hP (mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)) := by
      have h1 := polyConstr_of_ranges (s := s) (c1 := 0) (a1 := 0) (b1 := 0)
        (c2 := 1) (a2 := 0) (b2 := s) (rhsQ24 := -(s : Int) * t0Q24) (z := z)
        (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
        (le_refl 0) (Nat.zero_le _) (Nat.zero_le _) (le_refl _)
        (by simpa using hyp.hinner_t0 htop)
      dsimp only [hP]; rw [mkPolyInt_rhsInt]
      have hp0 : (mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)).posPoly = 0 := by
        cases (-(s : Int) * t0Q24) <;> rfl
      have hn0 : (mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)).negPoly = prefSumLit s := by
        cases (-(s : Int) * t0Q24) <;> rfl
      rw [hp0, hn0, hpref s (le_refl _)]; simpa using h1
    cases ht1 : t1Opt with
    | none =>
      rw [ht1] at hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · exact hct0
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact hctail
        · exact hacc2 c hc2
    | some t1 =>
      rw [ht1] at hc
      rcases List.mem_cons.mp hc with rfl | hc1
      · have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := 0) (b1 := s)
          (c2 := 0) (a2 := 0) (b2 := 0) (rhsQ24 := (s : Int) * t1) (z := z)
          (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
          (Nat.zero_le _) (le_refl _) (le_refl 0) (Nat.zero_le _)
          (by simpa using hyp.hinner_t1 htop t1 ht1)
        have hp1 : (mkPolyInt (prefSumLit s) 0 ((s : Int) * t1)).posPoly = prefSumLit s := by
          cases ((s : Int) * t1) <;> rfl
        have hn1 : (mkPolyInt (prefSumLit s) 0 ((s : Int) * t1)).negPoly = 0 := by
          cases ((s : Int) * t1) <;> rfl
        rw [mkPolyInt_rhsInt, hp1, hn1, hpref s (le_refl _)]; simpa using h1
      · rcases List.mem_cons.mp hc1 with rfl | hc2
        · exact hct0
        · rcases List.mem_cons.mp hc2 with rfl | hc3
          · exact hctail
          · exact hacc2 c hc3

theorem mkStepFn_valid {s b_prev m_split : Nat} {isTop : Bool}
    {t0Q24 : Int} {t1Opt : Option Int} {T_inner : Nat} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m_split isTop t0Q24 t1Opt T_inner z) :
    ∀ i < s - 1, z i - z (i + 1) ≤ (mkStepFn b_prev m_split i : ℝ) / (D24 : ℝ) := by
  intro i hi
  unfold mkStepFn
  by_cases hbp : b_prev = 2
  · have hb : Nat.beq b_prev 2 = true := by rw [hbp]; rfl
    simp only [hb, Bool.true_or]
    simpa [LN_LLL_Q24] using hyp.hlll_base hbp i hi
  · have ⟨hm1, hms⟩ := hyp.hm_bounds hbp
    by_cases him : i = m_split - 1
    · subst him
      have hb : Nat.beq (m_split - 1) (m_split - 1) = true := Nat.beq_refl _
      simp only [hb, Bool.or_true]
      rw [Nat.sub_add_cancel hm1]
      simpa [LN_LLL_Q24] using hyp.hbdry_lll hbp
    · have hb1 : Nat.beq b_prev 2 = false := by
        cases h : Nat.beq b_prev 2
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hbp
      have hb2 : Nat.beq i (m_split - 1) = false := by
        cases h : Nat.beq i (m_split - 1)
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) him
      simp only [hb1, hb2, Bool.or_false]
      by_cases hlt_m : i < m_split - 1
      · simpa [LN_LOVASZ_Q24] using hyp.hlovasz_lo hbp i hlt_m
      · simpa [LN_LOVASZ_Q24] using hyp.hlovasz_hi hbp i (by omega) hi

#print axioms lnGbCENat160Lo_spec
#print axioms lnGbHiLit_eq_all
#print axioms mkDm2HkzPolyConstrs_valid
#print axioms mkStepFn_valid

end HermiteSVP.W6.PolyConstrs
