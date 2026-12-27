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

private theorem nat_add_eq (a b : Nat) : Nat.add a b = a + b := rfl
private theorem nat_sub_eq (a b : Nat) : Nat.sub a b = a - b := rfl
private theorem nat_mul_eq (a b : Nat) : Nat.mul a b = a * b := rfl
private theorem nat_div_eq (a b : Nat) : Nat.div a b = a / b := rfl

/-! ## Section 1: O(1) Verified Tables for `ln(gammaBarRatCE160 d)` (`d = 0..160`) -/

def lnGbLoLit (i : Nat) : Nat :=
  match Nat.blt i 161 with
  | true => (match Nat.blt i 80 with | true => (match Nat.blt i 40 with | true => (match Nat.blt i 20 with | true => (match Nat.blt i 10 with | true => (match Nat.blt i 5 with | true => (match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => 0 | false => 0) | false => (match Nat.blt i 3 with | true => 2455037 | false => (match Nat.blt i 4 with | true => 4479639 | false => 6242822))) | false => (match Nat.blt i 7 with | true => (match Nat.blt i 6 with | true => 7804197 | false => 9204165) | false => (match Nat.blt i 8 with | true => 10476393 | false => (match Nat.blt i 9 with | true => 11641960 | false => 12718705)))) | false => (match Nat.blt i 15 with | true => (match Nat.blt i 12 with | true => (match Nat.blt i 11 with | true => 13719864 | false => 14649383) | false => (match Nat.blt i 13 with | true => 15526714 | false => (match Nat.blt i 14 with | true => 16354111 | false => 17138785))) | false => (match Nat.blt i 17 with | true => (match Nat.blt i 16 with | true => 17882887 | false => 18591394) | false => (match Nat.blt i 18 with | true => 19268051 | false => (match Nat.blt i 19 with | true => 19915657 | false => 20522759))))) | false => (match Nat.blt i 30 with | true => (match Nat.blt i 25 with | true => (match Nat.blt i 22 with | true => (match Nat.blt i 21 with | true => 21117141 | false => 21689157) | false => (match Nat.blt i 23 with | true => 22241109 | false => (match Nat.blt i 24 with | true => 22773450 | false => 23288622))) | false => (match Nat.blt i 27 with | true => (match Nat.blt i 26 with | true => 23787021 | false => 24270014) | false => (match Nat.blt i 28 with | true => 24738759 | false => (match Nat.blt i 29 with | true => 25194052 | false => 25612399)))) | false => (match Nat.blt i 35 with | true => (match Nat.blt i 32 with | true => (match Nat.blt i 31 with | true => 26043390 | false => 26458177) | false => (match Nat.blt i 33 with | true => 26864579 | false => (match Nat.blt i 34 with | true => 27261167 | false => 27648206))) | false => (match Nat.blt i 37 with | true => (match Nat.blt i 36 with | true => 28029765 | false => 28398853) | false => (match Nat.blt i 38 with | true => 28756276 | false => (match Nat.blt i 39 with | true => 29109818 | false => 29454176)))))) | false => (match Nat.blt i 60 with | true => (match Nat.blt i 50 with | true => (match Nat.blt i 45 with | true => (match Nat.blt i 42 with | true => (match Nat.blt i 41 with | true => 29781229 | false => 30139605) | false => (match Nat.blt i 43 with | true => 30434767 | false => (match Nat.blt i 44 with | true => 30774917 | false => 31065198))) | false => (match Nat.blt i 47 with | true => (match Nat.blt i 46 with | true => 31390356 | false => 31687645) | false => (match Nat.blt i 48 with | true => 31967678 | false => (match Nat.blt i 49 with | true => 32296040 | false => 32567683)))) | false => (match Nat.blt i 55 with | true => (match Nat.blt i 52 with | true => (match Nat.blt i 51 with | true => 32818896 | false => 33099615) | false => (match Nat.blt i 53 with | true => 33375706 | false => (match Nat.blt i 54 with | true => 33648382 | false => 33893637))) | false => (match Nat.blt i 57 with | true => (match Nat.blt i 56 with | true => 34157167 | false => 34416600) | false => (match Nat.blt i 58 with | true => 34672103 | false => (match Nat.blt i 59 with | true => 34923774 | false => 35151176))))) | false => (match Nat.blt i 70 with | true => (match Nat.blt i 65 with | true => (match Nat.blt i 62 with | true => (match Nat.blt i 61 with | true => 35395813 | false => 35636935) | false => (match Nat.blt i 63 with | true => 35874620 | false => (match Nat.blt i 64 with | true => 36109004 | false => 36321013))) | false => (match Nat.blt i 67 with | true => (match Nat.blt i 66 with | true => 36492493 | false => 36718459) | false => (match Nat.blt i 68 with | true => 36922950 | false => (match Nat.blt i 69 with | true => 37143212 | false => 37360637)))) | false => (match Nat.blt i 75 with | true => (match Nat.blt i 72 with | true => (match Nat.blt i 71 with | true => 37557493 | false => 37769649) | false => (match Nat.blt i 73 with | true => 37979137 | false => (match Nat.blt i 74 with | true => 38186060 | false => 38373518))) | false => (match Nat.blt i 77 with | true => (match Nat.blt i 76 with | true => 38575645 | false => 38775382) | false => (match Nat.blt i 78 with | true => 38972769 | false => (match Nat.blt i 79 with | true => 39167845 | false => 39360694))))))) | false => (match Nat.blt i 120 with | true => (match Nat.blt i 100 with | true => (match Nat.blt i 90 with | true => (match Nat.blt i 85 with | true => (match Nat.blt i 82 with | true => (match Nat.blt i 81 with | true => 39551336 | false => 39645867) | false => (match Nat.blt i 83 with | true => 39833313 | false => (match Nat.blt i 84 with | true => 40018704 | false => 40186861))) | false => (match Nat.blt i 87 with | true => (match Nat.blt i 86 with | true => 40368407 | false => 40547994) | false => (match Nat.blt i 88 with | true => 40710953 | false => (match Nat.blt i 89 with | true => 40886944 | false => 40886944)))) | false => (match Nat.blt i 95 with | true => (match Nat.blt i 92 with | true => (match Nat.blt i 91 with | true => 40959721 | false => 41118749) | false => (match Nat.blt i 93 with | true => 41276283 | false => (match Nat.blt i 94 with | true => 41432351 | false => 41586981))) | false => (match Nat.blt i 97 with | true => (match Nat.blt i 96 with | true => 41740198 | false => 41898893) | false => (match Nat.blt i 98 with | true => 42049300 | false => (match Nat.blt i 99 with | true => 42198371 | false => 42346129))))) | false => (match Nat.blt i 110 with | true => (match Nat.blt i 105 with | true => (match Nat.blt i 102 with | true => (match Nat.blt i 101 with | true => 42492597 | false => 42637797) | false => (match Nat.blt i 103 with | true => 42781737 | false => (match Nat.blt i 104 with | true => 42924466 | false => 43072404))) | false => (match Nat.blt i 107 with | true => (match Nat.blt i 106 with | true => 43212691 | false => 43351802) | false => (match Nat.blt i 108 with | true => 43489781 | false => (match Nat.blt i 109 with | true => 43626634 | false => 43768520)))) | false => (match Nat.blt i 115 with | true => (match Nat.blt i 112 with | true => (match Nat.blt i 111 with | true => 43903127 | false => 44036662) | false => (match Nat.blt i 113 with | true => 44169142 | false => (match Nat.blt i 114 with | true => 44300584 | false => 44431004))) | false => (match Nat.blt i 117 with | true => (match Nat.blt i 116 with | true => 44566272 | false => 44694649) | false => (match Nat.blt i 118 with | true => 44822052 | false => (match Nat.blt i 119 with | true => 44948494 | false => 45073989)))))) | false => (match Nat.blt i 140 with | true => (match Nat.blt i 130 with | true => (match Nat.blt i 125 with | true => (match Nat.blt i 122 with | true => (match Nat.blt i 121 with | true => 45198553 | false => 45322197) | false => (match Nat.blt i 123 with | true => 45444937 | false => (match Nat.blt i 124 with | true => 45649353 | false => 45682267))) | false => (match Nat.blt i 127 with | true => (match Nat.blt i 126 with | true => 45807845 | false => 45932501) | false => (match Nat.blt i 128 with | true => 46066944 | false => (match Nat.blt i 129 with | true => 46184359 | false => 46290409)))) | false => (match Nat.blt i 135 with | true => (match Nat.blt i 132 with | true => (match Nat.blt i 131 with | true => 46406285 | false => 46521356) | false => (match Nat.blt i 133 with | true => 46640836 | false => (match Nat.blt i 134 with | true => 46759460 | false => 46872150))) | false => (match Nat.blt i 137 with | true => (match Nat.blt i 136 with | true => 46984087 | false => 47100315) | false => (match Nat.blt i 138 with | true => 47215743 | false => (match Nat.blt i 139 with | true => 47330391 | false => 47444250))))) | false => (match Nat.blt i 150 with | true => (match Nat.blt i 145 with | true => (match Nat.blt i 142 with | true => (match Nat.blt i 141 with | true => 47557341 | false => 47659942) | false => (match Nat.blt i 143 with | true => 47771592 | false => (match Nat.blt i 144 with | true => 47887305 | false => 47997464))) | false => (match Nat.blt i 147 with | true => (match Nat.blt i 146 with | true => 48073660 | false => 48173158) | false => (match Nat.blt i 148 with | true => 48276760 | false => (match Nat.blt i 149 with | true => 48375053 | false => 48491328)))) | false => (match Nat.blt i 155 with | true => (match Nat.blt i 152 with | true => (match Nat.blt i 151 with | true => 48602202 | false => 48694034) | false => (match Nat.blt i 153 with | true => 48794475 | false => (match Nat.blt i 154 with | true => 48903366 | false => 49007055))) | false => (match Nat.blt i 158 with | true => (match Nat.blt i 156 with | true => 49105641 | false => (match Nat.blt i 157 with | true => 49203651 | false => 49301091)) | false => (match Nat.blt i 159 with | true => 49397967 | false => (match Nat.blt i 160 with | true => 49498648 | false => 49594391))))))))
  | false => 0

def lnGbHiLit (i : Nat) : Nat :=
  match Nat.blt i 161 with
  | true => (match Nat.blt i 80 with | true => (match Nat.blt i 40 with | true => (match Nat.blt i 20 with | true => (match Nat.blt i 10 with | true => (match Nat.blt i 5 with | true => (match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => 0 | false => 0) | false => (match Nat.blt i 3 with | true => 2455038 | false => (match Nat.blt i 4 with | true => 4479640 | false => 6242825))) | false => (match Nat.blt i 7 with | true => (match Nat.blt i 6 with | true => 7804207 | false => 9204193) | false => (match Nat.blt i 8 with | true => 10476455 | false => (match Nat.blt i 9 with | true => 11642078 | false => 12718907)))) | false => (match Nat.blt i 15 with | true => (match Nat.blt i 12 with | true => (match Nat.blt i 11 with | true => 13720184 | false => 14649857) | false => (match Nat.blt i 13 with | true => 15527384 | false => (match Nat.blt i 14 with | true => 16355020 | false => 17138787))) | false => (match Nat.blt i 17 with | true => (match Nat.blt i 16 with | true => 17882889 | false => 18591397) | false => (match Nat.blt i 18 with | true => 19268054 | false => (match Nat.blt i 19 with | true => 19915660 | false => 20522762))))) | false => (match Nat.blt i 30 with | true => (match Nat.blt i 25 with | true => (match Nat.blt i 22 with | true => (match Nat.blt i 21 with | true => 21117145 | false => 21689163) | false => (match Nat.blt i 23 with | true => 22241115 | false => (match Nat.blt i 24 with | true => 22773458 | false => 23288631))) | false => (match Nat.blt i 27 with | true => (match Nat.blt i 26 with | true => 23787034 | false => 24270030) | false => (match Nat.blt i 28 with | true => 24738779 | false => (match Nat.blt i 29 with | true => 25194078 | false => 25612432)))) | false => (match Nat.blt i 35 with | true => (match Nat.blt i 32 with | true => (match Nat.blt i 31 with | true => 26043431 | false => 26458229) | false => (match Nat.blt i 33 with | true => 26864643 | false => (match Nat.blt i 34 with | true => 27261246 | false => 27648302))) | false => (match Nat.blt i 37 with | true => (match Nat.blt i 36 with | true => 28029881 | false => 28398992) | false => (match Nat.blt i 38 with | true => 28756440 | false => (match Nat.blt i 39 with | true => 29110012 | false => 29454403)))))) | false => (match Nat.blt i 60 with | true => (match Nat.blt i 50 with | true => (match Nat.blt i 45 with | true => (match Nat.blt i 42 with | true => (match Nat.blt i 41 with | true => 29781491 | false => 30139911) | false => (match Nat.blt i 43 with | true => 30435114 | false => (match Nat.blt i 44 with | true => 30775316 | false => 31065647))) | false => (match Nat.blt i 47 with | true => (match Nat.blt i 46 with | true => 31390866 | false => 31688217) | false => (match Nat.blt i 48 with | true => 31968315 | false => (match Nat.blt i 49 with | true => 32296760 | false => 32568478)))) | false => (match Nat.blt i 55 with | true => (match Nat.blt i 52 with | true => (match Nat.blt i 51 with | true => 32819765 | false => 33100574) | false => (match Nat.blt i 53 with | true => 33376760 | false => (match Nat.blt i 54 with | true => 33648451 | false => 33893710))) | false => (match Nat.blt i 57 with | true => (match Nat.blt i 56 with | true => 34157243 | false => 34416680) | false => (match Nat.blt i 58 with | true => 34672188 | false => (match Nat.blt i 59 with | true => 34923862 | false => 35151268))))) | false => (match Nat.blt i 70 with | true => (match Nat.blt i 65 with | true => (match Nat.blt i 62 with | true => (match Nat.blt i 61 with | true => 35395910 | false => 35637036) | false => (match Nat.blt i 63 with | true => 35874725 | false => (match Nat.blt i 64 with | true => 36109114 | false => 36321127))) | false => (match Nat.blt i 67 with | true => (match Nat.blt i 66 with | true => 36492610 | false => 36718582) | false => (match Nat.blt i 68 with | true => 36923077 | false => (match Nat.blt i 69 with | true => 37143343 | false => 37360774)))) | false => (match Nat.blt i 75 with | true => (match Nat.blt i 72 with | true => (match Nat.blt i 71 with | true => 37557635 | false => 37769796) | false => (match Nat.blt i 73 with | true => 37979290 | false => (match Nat.blt i 74 with | true => 38186218 | false => 38373681))) | false => (match Nat.blt i 77 with | true => (match Nat.blt i 76 with | true => 38575814 | false => 38775557) | false => (match Nat.blt i 78 with | true => 38972950 | false => (match Nat.blt i 79 with | true => 39168032 | false => 39360887))))))) | false => (match Nat.blt i 120 with | true => (match Nat.blt i 100 with | true => (match Nat.blt i 90 with | true => (match Nat.blt i 85 with | true => (match Nat.blt i 82 with | true => (match Nat.blt i 81 with | true => 39551536 | false => 39646069) | false => (match Nat.blt i 83 with | true => 39833523 | false => (match Nat.blt i 84 with | true => 40018920 | false => 40187083))) | false => (match Nat.blt i 87 with | true => (match Nat.blt i 86 with | true => 40368636 | false => 40548230) | false => (match Nat.blt i 88 with | true => 40711197 | false => (match Nat.blt i 89 with | true => 40887195 | false => 40887195)))) | false => (match Nat.blt i 95 with | true => (match Nat.blt i 92 with | true => (match Nat.blt i 91 with | true => 40959976 | false => 41119010) | false => (match Nat.blt i 93 with | true => 41276552 | false => (match Nat.blt i 94 with | true => 41432628 | false => 41587265))) | false => (match Nat.blt i 97 with | true => (match Nat.blt i 96 with | true => 41740491 | false => 41899194) | false => (match Nat.blt i 98 with | true => 42049610 | false => (match Nat.blt i 99 with | true => 42198689 | false => 42346456))))) | false => (match Nat.blt i 110 with | true => (match Nat.blt i 105 with | true => (match Nat.blt i 102 with | true => (match Nat.blt i 101 with | true => 42492933 | false => 42638142) | false => (match Nat.blt i 103 with | true => 42782092 | false => (match Nat.blt i 104 with | true => 42924831 | false => 43072779))) | false => (match Nat.blt i 107 with | true => (match Nat.blt i 106 with | true => 43213077 | false => 43352199) | false => (match Nat.blt i 108 with | true => 43490189 | false => (match Nat.blt i 109 with | true => 43627053 | false => 43768951)))) | false => (match Nat.blt i 115 with | true => (match Nat.blt i 112 with | true => (match Nat.blt i 111 with | true => 43903570 | false => 44037117) | false => (match Nat.blt i 113 with | true => 44169610 | false => (match Nat.blt i 114 with | true => 44301065 | false => 44431498))) | false => (match Nat.blt i 117 with | true => (match Nat.blt i 116 with | true => 44566781 | false => 44695172) | false => (match Nat.blt i 118 with | true => 44822589 | false => (match Nat.blt i 119 with | true => 44949046 | false => 45074557)))))) | false => (match Nat.blt i 140 with | true => (match Nat.blt i 130 with | true => (match Nat.blt i 125 with | true => (match Nat.blt i 122 with | true => (match Nat.blt i 121 with | true => 45199136 | false => 45322797) | false => (match Nat.blt i 123 with | true => 45445553 | false => (match Nat.blt i 124 with | true => 45649998 | false => 45682917))) | false => (match Nat.blt i 127 with | true => (match Nat.blt i 126 with | true => 45808514 | false => 45933188) | false => (match Nat.blt i 128 with | true => 46067653 | false => (match Nat.blt i 129 with | true => 46185088 | false => 46291156)))) | false => (match Nat.blt i 135 with | true => (match Nat.blt i 132 with | true => (match Nat.blt i 131 with | true => 46407052 | false => 46522144) | false => (match Nat.blt i 133 with | true => 46641646 | false => (match Nat.blt i 134 with | true => 46760293 | false => 46873005))) | false => (match Nat.blt i 137 with | true => (match Nat.blt i 136 with | true => 46984965 | false => 47101218) | false => (match Nat.blt i 138 with | true => 47216670 | false => (match Nat.blt i 139 with | true => 47331344 | false => 47445230))))) | false => (match Nat.blt i 150 with | true => (match Nat.blt i 145 with | true => (match Nat.blt i 142 with | true => (match Nat.blt i 141 with | true => 47558348 | false => 47660974) | false => (match Nat.blt i 143 with | true => 47772652 | false => (match Nat.blt i 144 with | true => 47888395 | false => 47998584))) | false => (match Nat.blt i 147 with | true => (match Nat.blt i 146 with | true => 48074801 | false => 48174326) | false => (match Nat.blt i 148 with | true => 48277958 | false => (match Nat.blt i 149 with | true => 48376281 | false => 48492591)))) | false => (match Nat.blt i 155 with | true => (match Nat.blt i 152 with | true => (match Nat.blt i 151 with | true => 48603499 | false => 48695360) | false => (match Nat.blt i 153 with | true => 48795834 | false => (match Nat.blt i 154 with | true => 48904762 | false => 49008487))) | false => (match Nat.blt i 158 with | true => (match Nat.blt i 156 with | true => 49107108 | false => (match Nat.blt i 157 with | true => 49205154 | false => 49302630)) | false => (match Nat.blt i 159 with | true => 49399543 | false => (match Nat.blt i 160 with | true => 49500263 | false => 49596045))))))))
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
def EPS_TOP_NAT    : Nat := 8400    -- >= 2 * ln(1 + 1/256)
def EPS_TOP_LO_NAT : Nat := 8184    -- <= 2 * ln(1 + 1/256)
def EPS_FP_NAT     : Nat := 4096      -- >= 2 * ln(1 + 2^-14)

def LN_LLL_Q24     : Int := LN_LLL_NAT
def LN_LOVASZ_Q24  : Int := LN_LOVASZ_NAT
def EPS_TOP_Q24    : Int := EPS_TOP_NAT
def EPS_TOP_LO_Q24 : Int := EPS_TOP_LO_NAT
def EPS_FP_Q24     : Int := EPS_FP_NAT

def SPARSE_K : List Nat := [2, 3, 4, 5, 6, 7, 8, 10, 12, 14, 16, 20, 24, 28, 32, 40, 48, 56, 64, 72, 80, 96, 112, 128]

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

/-- Exact Lovász–HKZ telescoping step term (`r = 2` uses tight `LN_LOVASZ_NAT / 2`; `r ≥ 3` uses `lnGbHiLit r + EPS_FP_NAT`). -/
def hkzStepTerm (r : Nat) : Nat :=
  match Nat.beq r 2 with
  | true  => LN_LOVASZ_NAT / 2
  | false => lnGbHiLit r + EPS_FP_NAT

/-- Exact ceiling Q24 RHS for HKZ-tail `∑_{j=a0}^{u-1} z_j - (u - a0) * z_u` (`L = u + 1 - a0 ≥ 2`). -/
def hkzTailRhsNat (L : Nat) : Nat :=
  (fastRange' 2 (Nat.sub L 1)).foldl (fun acc r => Nat.add acc (Nat.div (Nat.add (Nat.mul L (hkzStepTerm r)) (Nat.sub r 2)) (Nat.sub r 1))) 0

/-- Exact ceiling Q24 RHS for pairwise HKZ-drop `z_{a0} - z_u` (`L = u + 1 - a0 ≥ 2`). -/
def hkzDropRhsNat (L : Nat) : Nat :=
  match Nat.beq L 2 with
  | true  => LN_LOVASZ_NAT
  | false =>
    Nat.add (Nat.add (lnGbHiLit L) EPS_FP_NAT)
      ((fastRange' 2 (Nat.sub L 1)).foldl (fun acc r => Nat.add acc (Nat.div (Nat.add (hkzStepTerm r) (Nat.sub r 2)) (Nat.sub r 1))) 0)

/-- Append telescoped HKZ-tail & pairwise HKZ-drop rows for `[a0, b0)` (gives `10×–15×` sparser `dualLoPack` AND tighter LP!). -/
def addHkzTailDrop (a0 b0 : Nat) (addEndDrop : Bool) (acc0 : List PolyConstraint) : List PolyConstraint :=
  (fastRange' (Nat.add a0 1) (Nat.sub (Nat.sub b0 1) a0)).foldl (fun acc u =>
    let L := Nat.sub (Nat.add u 1) a0
    let cTail : PolyConstraint := {
      posPoly := Nat.sub (prefSumLit u) (prefSumLit a0),
      negPoly := Nat.mul (Nat.sub u a0) (pow64Lit u),
      rhsPos  := hkzTailRhsNat L, rhsNeg := 0
    }
    let cDrop1 : PolyConstraint := {
      posPoly := pow64Lit a0,
      negPoly := pow64Lit u,
      rhsPos  := hkzDropRhsNat L, rhsNeg := 0
    }
    let acc1 := cDrop1 :: cTail :: acc
    match addEndDrop && Nat.blt u (Nat.sub b0 1) with
    | true =>
      { posPoly := pow64Lit u, negPoly := pow64Lit (Nat.sub b0 1),
        rhsPos := hkzDropRhsNat (Nat.sub b0 u), rhsNeg := 0 } :: acc1
    | false => acc1) acc0

/-- Construct the pure-`Nat` `PolyConstraint` array for `(s, b_prev, m_split, isTop, t0Q24, t1Opt)`
using O(1) literal `pow64Lit`/`prefSumLit`/`lnGbHiLit`/`lnGbLoLit`/`fastRange'`! -/
def mkDm2HkzPolyConstrs (s b_prev m_split : Nat) (isTop : Bool)
    (t0Q24 : Int) (t1Opt : Option Int) (T_inner : Nat := 25) : Array PolyConstraint :=
  let lgsLoNat : Nat := Nat.add (lnGbLoLit s) EPS_TOP_LO_NAT
  let lgsHiNat : Nat := Nat.add (lnGbHiLit s) EPS_TOP_NAT
  -- 1. Prefix constraints r = 1..s-1
  let acc1 : List PolyConstraint := (fastRange' 1 (Nat.sub s 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := Nat.mul r (Nat.add (lnGbHiLit r) EPS_TOP_NAT),
      rhsNeg := Nat.mul r lgsLoNat } :: acc) []
  -- 2. Base LLL or Dm-2HKZ constraints
  let acc2 : List PolyConstraint :=
    match Nat.beq b_prev 2 with
    | true =>
      (fastRange' 0 (Nat.sub s 1)).foldl (fun acc i =>
        { posPoly := pow64Lit i, negPoly := pow64Lit (Nat.add i 1),
          rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: acc) acc1
    | false =>
      let U := gsIterUQ24 s b_prev T_inner
      let cSplit : PolyConstraint := {
        posPoly := Nat.mul (Nat.sub s m_split) (prefSumLit m_split),
        negPoly := Nat.mul m_split (Nat.sub (prefSumLit s) (prefSumLit m_split)),
        rhsPos  := Nat.mul s (U.getD m_split 0),
        rhsNeg  := 0
      }
      let addHalf (acc0 : List PolyConstraint) (a0 b0 : Nat) : List PolyConstraint :=
        (fastRange' a0 (Nat.sub (Nat.sub b0 1) a0)).foldl (fun acc i =>
          let Lmax := Nat.sub b0 i
          let pi := pow64Lit i
          let pi1 := pow64Lit (Nat.add i 1)
          let pfi1 := prefSumLit (Nat.add i 1)
          let accL := { posPoly := pi, negPoly := pi1,
                        rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
          let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
          ks.foldl (fun a k =>
            { posPoly := Nat.mul (Nat.sub k 1) pi,
              negPoly := Nat.sub (prefSumLit (Nat.add i k)) pfi1,
              rhsPos  := Nat.mul k (Nat.add (lnGbHiLit k) EPS_FP_NAT),
              rhsNeg  := 0 } :: a) accL) acc0
      let aH1 := addHalf (cSplit :: acc1) 0 m_split
      let aH2 := addHalf aH1 m_split s
      { posPoly := pow64Lit (Nat.sub m_split 1), negPoly := pow64Lit m_split,
        rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: aH2
  -- 3. Top vs Inner tail/t-bucket constraints
  let acc3 : List PolyConstraint :=
    match isTop with
    | true =>
      { posPoly := 0, negPoly := prefSumLit s, rhsPos := 0, rhsNeg := 0 } ::
      { posPoly := prefSumLit s, negPoly := 0, rhsPos := 0, rhsNeg := 0 } :: acc2
    | false =>
      let cTail : PolyConstraint := { posPoly := pow64Lit (Nat.sub s 1), negPoly := 0, rhsPos := lgsHiNat, rhsNeg := 0 }
      let cT0   : PolyConstraint := mkPolyInt 0 (prefSumLit s) (-(s : Int) * t0Q24)
      match t1Opt with
      | none    => cT0 :: cTail :: acc2
      | some t1 => mkPolyInt (prefSumLit s) 0 ((s : Int) * t1) :: cT0 :: cTail :: acc2
  -- 4. Append telescoped HKZ-tail & pairwise HKZ-drop rows for b_prev ≠ 2 (preserves all base indices 0..n_base-1!)
  let extra : List PolyConstraint :=
    match Nat.beq b_prev 2 with
    | true  => []
    | false => (addHkzTailDrop m_split s true (addHkzTailDrop 0 m_split false [])).reverse
  (acc3.reverse ++ extra).toArray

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

private theorem foldl_add_eq_sum (f : Nat → Nat) (ls : List Nat) (init : Nat) :
    ls.foldl (fun acc r => acc + f r) init = init + (ls.map f).sum := by
  induction ls generalizing init with
  | nil => simp
  | cons x xs ih =>
    simp only [List.foldl_cons, List.map_cons, List.sum_cons, ih]
    omega

private theorem fastRange'_2_eq_range' {L : Nat} (hL : L ≤ 160) :
    fastRange' 2 (L - 1) = List.range' 2 (L - 1) := by
  have hall : (List.range 161).all (fun n => decide (fastRange' 2 (n - 1) = List.range' 2 (n - 1))) = true := by decide
  exact of_decide_eq_true (List.all_eq_true.mp hall L (List.mem_range.mpr (by omega)))

private theorem list_sum_range'_eq_finset_ico (f : Nat → Nat) (a n : Nat) :
    ((List.range' a n).map f).sum = ∑ r ∈ Finset.Ico a (a + n), f r := by
  induction n generalizing a with
  | zero => simp
  | succ k ih =>
    rw [List.range'_succ, List.map_cons, List.sum_cons, ih (a + 1)]
    have hsplit : Finset.Ico a (a + (k + 1)) = insert a (Finset.Ico (a + 1) (a + 1 + k)) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hsplit, Finset.sum_insert (by simp)]

private theorem real_div_le_ceil_div (a d : Nat) (hd : 1 ≤ d) :
    (a : ℝ) / (d : ℝ) ≤ (((a + (d - 1)) / d : Nat) : ℝ) := by
  have hd_pos : (0 : ℝ) < (d : ℝ) := Nat.cast_pos.mpr (by omega)
  rw [div_le_iff₀ hd_pos]
  have hnat : a ≤ ((a + (d - 1)) / d) * d := by
    have h1 := Nat.div_add_mod (a + (d - 1)) d
    have h2 : (a + (d - 1)) % d < d := Nat.mod_lt _ (by omega)
    have h3 : ((a + (d - 1)) / d) * d = d * ((a + (d - 1)) / d) := Nat.mul_comm _ _
    omega
  exact_mod_cast hnat

/-- Telescoping HKZ average-to-endpoint bound inside any HKZ-reduced segment `[a0, b0)`. -/
private theorem hkz_telescope_div {s a0 b0 u : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (ha0 : a0 < u) (hu : u < b0)
    (hlov : ∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    ∀ k, 1 ≤ k → k ≤ u + 1 - a0 →
      (∑ j ∈ Finset.Ico (u + 1 - k) (u + 1), z j) / (k : ℝ) - z u ≤
        (∑ r ∈ Finset.Ico 2 (k + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ) := by
  have hD : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  intro k hk1 hk2
  induction k with
  | zero => omega
  | succ k' ih =>
    cases k' with
    | zero =>
      have hico : Finset.Ico (u + 1 - 1) (u + 1) = {u} := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_singleton]; omega
      simp [hico]
    | succ m =>
      -- k = m + 2 >= 2, prev = m + 1 >= 1
      have hprev := ih (by omega) (by omega)
      set i := u - (m + 1)
      have hi_eq : u + 1 - (m + 2) = i := by omega
      have hi1_eq : u + 1 - (m + 1) = i + 1 := by omega
      have hP_split : ∑ j ∈ Finset.Ico i (u + 1), z j = z i + ∑ j ∈ Finset.Ico (i + 1) (u + 1), z j := by
        have hs : Finset.Ico i (u + 1) = insert i (Finset.Ico (i + 1) (u + 1)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp)]
      have hsum_step : ∑ r ∈ Finset.Ico 2 (m + 3), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ) =
          (∑ r ∈ Finset.Ico 2 (m + 2), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) +
          (hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ) := by
        have hs : Finset.Ico 2 (m + 3) = insert (m + 2) (Finset.Ico 2 (m + 2)) := by
          ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
        rw [hs, Finset.sum_insert (by simp), add_comm]
      have hstep_div :
          (∑ j ∈ Finset.Ico i (u + 1), z j) / ((m + 2 : Nat) : ℝ) -
          (∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((m + 1 : Nat) : ℝ) ≤
          ((hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ)) / (D24 : ℝ) := by
        cases m with
        | zero =>
          have hu_eq : i + 1 = u := by omega
          have hico1 : Finset.Ico (i + 1) (u + 1) = {u} := by
            rw [hu_eq]; exact ico_succ_self u
          rw [hP_split, hico1, Finset.sum_singleton]
          have hlov_i := hlov i (by omega) (by omega)
          rw [hu_eq] at hlov_i
          have ht2 : hkzStepTerm 2 = LN_LOVASZ_NAT / 2 := rfl
          rw [ht2]
          unfold LN_LOVASZ_Q24 LN_LOVASZ_NAT D24 at hlov_i
          unfold LN_LOVASZ_NAT D24
          norm_num at hlov_i ⊢
          linarith
        | succ m' =>
          set r := m' + 3
          have hr_eq : i + r = u + 1 := by omega
          have hce_i := hce i (by omega) (by omega) r (by omega) (by omega)
          rw [hr_eq] at hce_i
          have hr_pos : (0 : ℝ) < (r : ℝ) := by positivity
          have hr1_pos : (0 : ℝ) < ((r - 1 : Nat) : ℝ) := Nat.cast_pos.mpr (by omega)
          have hne2 : Nat.beq r 2 = false := by
            cases h : Nat.beq r 2
            · rfl
            · have := Nat.eq_of_beq_eq_true h; omega
          have ht_eq : (hkzStepTerm r : ℝ) = (lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ) := by
            unfold hkzStepTerm; rw [hne2]; dsimp only
            rw [lnGbHiLit_eq (by omega)]; push_cast; rfl
          have halg : (∑ j ∈ Finset.Ico i (u + 1), z j) / (r : ℝ) -
              (∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((r - 1 : Nat) : ℝ) =
              (((r - 1 : Nat) : ℝ) * z i - ∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((r : ℝ) * ((r - 1 : Nat) : ℝ)) := by
            rw [hP_split]
            have hcast : (r : ℝ) = ((r - 1 : Nat) : ℝ) + 1 := by
              have : r = (r - 1) + 1 := by omega
              exact_mod_cast this
            field_simp; rw [hcast]; ring
          have hcast_ce : ((r : Int) * ((lnGbCENat160 r : Int) + EPS_FP_Q24) : ℝ) =
              (r : ℝ) * ((lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ)) := by
            unfold EPS_FP_Q24; push_cast; ring
          rw [show m' + 1 + 1 = r - 1 by omega]
          rw [halg, ht_eq]
          rw [hcast_ce] at hce_i
          have hdiv := div_le_div_of_nonneg_right hce_i (mul_pos hr_pos hr1_pos).le
          calc (((r - 1 : Nat) : ℝ) * z i - ∑ j ∈ Finset.Ico (i + 1) (u + 1), z j) / ((r : ℝ) * ((r - 1 : Nat) : ℝ))
              ≤ ((r : ℝ) * ((lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ)) / ((r : ℝ) * ((r - 1 : Nat) : ℝ)) := hdiv
            _ = (((lnGbCENat160 r : ℝ) + (EPS_FP_NAT : ℝ)) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ) := by
                field_simp
      rw [hi_eq, hsum_step]
      rw [hi1_eq] at hprev
      have hadd_div : ((∑ r ∈ Finset.Ico 2 (m + 2), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) +
          (hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ)) / (D24 : ℝ) =
          (∑ r ∈ Finset.Ico 2 (m + 2), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ) +
          ((hkzStepTerm (m + 2) : ℝ) / (((m + 2) - 1 : Nat) : ℝ)) / (D24 : ℝ) := add_div _ _ _
      rw [hadd_div]
      linarith

private theorem hkz_tail_ineq {s a0 b0 u : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (ha0 : a0 < u) (hu : u < b0)
    (hlov : ∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    (∑ j ∈ Finset.Ico a0 u, z j) - ((u - a0 : Nat) : ℝ) * z u ≤
      ((hkzTailRhsNat (u + 1 - a0) : Int) : ℝ) / (D24 : ℝ) := by
  set L := u + 1 - a0
  have hL2 : 2 ≤ L := by omega
  have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
  have hD_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  have htele := hkz_telescope_div hs160 hb0 ha0 hu hlov hce L (by omega) (le_refl _)
  have hidx_eq : u + 1 - L = a0 := by omega
  rw [hidx_eq] at htele
  have hmul := mul_le_mul_of_nonneg_left htele hL_pos.le
  have hP_split : ∑ j ∈ Finset.Ico a0 (u + 1), z j = (∑ j ∈ Finset.Ico a0 u, z j) + z u := by
    have hs : Finset.Ico a0 (u + 1) = insert u (Finset.Ico a0 u) := by
      ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
    rw [hs, Finset.sum_insert (by simp), add_comm]
  have hL_sub : (L : ℝ) = ((u - a0 : Nat) : ℝ) + 1 := by
    have : L = (u - a0) + 1 := by omega
    exact_mod_cast this
  have hlhs : (L : ℝ) * ((∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ) - z u) =
      (∑ j ∈ Finset.Ico a0 u, z j) - ((u - a0 : Nat) : ℝ) * z u := by
    rw [hP_split]; field_simp; rw [hL_sub]; ring
  rw [hlhs] at hmul
  have hrhs_eq : (hkzTailRhsNat L : Nat) = ∑ r ∈ Finset.Ico 2 (L + 1), (L * hkzStepTerm r + (r - 2)) / (r - 1) := by
    unfold hkzTailRhsNat
    simp only [nat_add_eq, nat_sub_eq, nat_mul_eq, nat_div_eq]
    rw [foldl_add_eq_sum, Nat.zero_add, fastRange'_2_eq_range' (by omega), list_sum_range'_eq_finset_ico,
      show 2 + (L - 1) = L + 1 by omega]
  have hsum_le : (L : ℝ) * ∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ) ≤
      (hkzTailRhsNat L : ℝ) := by
    rw [hrhs_eq, Nat.cast_sum, Finset.mul_sum]
    refine Finset.sum_le_sum fun r hr => ?_
    have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
    have h1 := real_div_le_ceil_div (L * hkzStepTerm r) (r - 1) (by omega)
    have hr_sub : r - 1 - 1 = r - 2 := by omega
    rw [hr_sub, Nat.cast_mul] at h1
    simpa [mul_div_assoc] using h1
  have hrhs_div : (L : ℝ) * ((∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ)) / (D24 : ℝ)) ≤
      (hkzTailRhsNat L : ℝ) / (D24 : ℝ) := by
    rw [← mul_div_assoc]
    exact div_le_div_of_nonneg_right hsum_le hD_pos.le
  exact hmul.trans (by simpa using hrhs_div)

private theorem hkz_drop_ineq {s a0 b0 u : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hb0 : b0 ≤ s) (ha0 : a0 < u) (hu : u < b0)
    (hlov : ∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ))
    (hce : ∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
      ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
        ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) :
    z a0 - z u ≤ ((hkzDropRhsNat (u + 1 - a0) : Int) : ℝ) / (D24 : ℝ) := by
  set L := u + 1 - a0
  have hD_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; positivity
  by_cases hL2 : L = 2
  · have hu_eq : u = a0 + 1 := by omega
    have hbeq : Nat.beq L 2 = true := by rw [hL2]; rfl
    unfold hkzDropRhsNat; rw [hbeq]; dsimp only
    rw [hu_eq]; simpa [LN_LOVASZ_Q24] using hlov a0 (le_refl _) (by omega)
  · have hL3 : 3 ≤ L := by omega
    have hbeq : Nat.beq L 2 = false := by
      cases h : Nat.beq L 2
      · rfl
      · exact absurd (Nat.eq_of_beq_eq_true h) hL2
    have hL_pos : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr (by omega)
    have hce0 := hce a0 (le_refl _) (by omega) L (by omega) (by omega)
    have ha0L : a0 + L = u + 1 := by omega
    rw [ha0L] at hce0
    have hP_split : ∑ j ∈ Finset.Ico a0 (u + 1), z j = z a0 + ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j := by
      have hs : Finset.Ico a0 (u + 1) = insert a0 (Finset.Ico (a0 + 1) (u + 1)) := by
        ext x; simp only [Finset.mem_Ico, Finset.mem_insert]; omega
      rw [hs, Finset.sum_insert (by simp)]
    have hcast_ce : ((L : Int) * ((lnGbCENat160 L : Int) + EPS_FP_Q24) : ℝ) =
        (L : ℝ) * ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) := by
      unfold EPS_FP_Q24; rw [lnGbHiLit_eq (by omega)]; push_cast; ring
    have htop : z a0 - (∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ) ≤
        ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ) := by
      have hL1 : ((L - 1 : Nat) : ℝ) + 1 = (L : ℝ) := by
        have : (L - 1) + 1 = L := by omega
        exact_mod_cast this
      have h1 : (L : ℝ) * z a0 - ∑ j ∈ Finset.Ico a0 (u + 1), z j ≤
          (L : ℝ) * ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ) := by
        have hlhs : (L : ℝ) * z a0 - (z a0 + ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j) =
            ((L - 1 : Nat) : ℝ) * z a0 - ∑ j ∈ Finset.Ico (a0 + 1) (u + 1), z j := by
          rw [← hL1]; ring
        rw [hP_split, hlhs]; rw [hcast_ce] at hce0; exact hce0
      have hdiv := div_le_div_of_nonneg_right h1 hL_pos.le
      calc z a0 - (∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ)
          = ((L : ℝ) * z a0 - ∑ j ∈ Finset.Ico a0 (u + 1), z j) / (L : ℝ) := by field_simp
        _ ≤ ((L : ℝ) * ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ)) / (L : ℝ) := hdiv
        _ = ((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) / (D24 : ℝ) := by field_simp
    have htele := hkz_telescope_div hs160 hb0 ha0 hu hlov hce L (by omega) (le_refl _)
    rw [show u + 1 - L = a0 by omega] at htele
    have hrhs_eq : (hkzDropRhsNat L : Nat) =
        (lnGbHiLit L + EPS_FP_NAT) + ∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r + (r - 2)) / (r - 1) := by
      unfold hkzDropRhsNat; rw [hbeq]; dsimp only
      simp only [nat_add_eq, nat_sub_eq, nat_div_eq]
      rw [foldl_add_eq_sum, Nat.zero_add, fastRange'_2_eq_range' (by omega), list_sum_range'_eq_finset_ico,
        show 2 + (L - 1) = L + 1 by omega]
    have hsum_le : ∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r : ℝ) / ((r - 1 : Nat) : ℝ) ≤
        ((∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r + (r - 2)) / (r - 1) : Nat) : ℝ) := by
      rw [Nat.cast_sum]
      refine Finset.sum_le_sum fun r hr => ?_
      have hr2 : 2 ≤ r := (Finset.mem_Ico.mp hr).1
      have h1 := real_div_le_ceil_div (hkzStepTerm r) (r - 1) (by omega)
      have hr_sub : r - 1 - 1 = r - 2 := by omega
      rwa [hr_sub] at h1
    have hsum_div := div_le_div_of_nonneg_right hsum_le hD_pos.le
    have hcomb : z a0 - z u ≤ (((lnGbHiLit L : ℝ) + (EPS_FP_NAT : ℝ)) +
        ((∑ r ∈ Finset.Ico 2 (L + 1), (hkzStepTerm r + (r - 2)) / (r - 1) : Nat) : ℝ)) / (D24 : ℝ) := by
      rw [add_div]; linarith
    rw [Int.cast_natCast, hrhs_eq]
    simpa [Nat.cast_add] using hcomb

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
  -- 4. Telescoped HKZ-tail & pairwise HKZ-drop constraints for b_prev ≠ 2
  have hextra : ∀ c ∈ ((match Nat.beq b_prev 2 with
      | true  => ([] : List PolyConstraint)
      | false => (addHkzTailDrop m_split s true (addHkzTailDrop 0 m_split false [])).reverse) : List PolyConstraint), hP c := by
    by_cases hbp : b_prev = 2
    · have hbeq : Nat.beq b_prev 2 = true := by rw [hbp]; rfl
      rw [hbeq]; intro c hc; cases hc
    · have hbeq : Nat.beq b_prev 2 = false := by
        cases h : Nat.beq b_prev 2
        · rfl
        · exact absurd (Nat.eq_of_beq_eq_true h) hbp
      rw [hbeq]; dsimp only
      have ⟨hm1, hms⟩ := hyp.hm_bounds hbp
      have htd_ok : ∀ (a0 b0 : Nat) (addEnd : Bool) (acc0 : List PolyConstraint),
          b0 ≤ s → (∀ c ∈ acc0, hP c) →
          (∀ i, a0 ≤ i → i < b0 - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)) →
          (∀ i, a0 ≤ i → i < b0 - 1 → ∀ k, 2 ≤ k → i + k ≤ b0 →
            ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
              ((k : Int) * ((lnGbCENat160 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)) →
          ∀ c ∈ addHkzTailDrop a0 b0 addEnd acc0, hP c := by
        intro a0 b0 addEnd acc0 hb0 hinit hlov hce
        unfold addHkzTailDrop
        suffices ∀ (ls : List Nat) (acc : List PolyConstraint),
            (∀ c ∈ acc, hP c) → (∀ u ∈ ls, a0 < u ∧ u < b0) →
            ∀ c ∈ ls.foldl (fun acc u =>
              let L := u + 1 - a0
              let cTail : PolyConstraint := {
                posPoly := prefSumLit u - prefSumLit a0,
                negPoly := (u - a0) * pow64Lit u,
                rhsPos  := hkzTailRhsNat L, rhsNeg := 0
              }
              let cDrop1 : PolyConstraint := {
                posPoly := pow64Lit a0,
                negPoly := pow64Lit u,
                rhsPos  := hkzDropRhsNat L, rhsNeg := 0
              }
              let acc1 := cDrop1 :: cTail :: acc
              match addEnd && Nat.blt u (b0 - 1) with
              | true =>
                { posPoly := pow64Lit u, negPoly := pow64Lit (b0 - 1),
                  rhsPos := hkzDropRhsNat (b0 - u), rhsNeg := 0 } :: acc1
              | false => acc1) acc, hP c by
          apply this _ acc0 hinit
          intro u hu; have ⟨h1, h2⟩ := mem_fastRange' hu; simp only [nat_add_eq, nat_sub_eq] at h1 h2; omega
        intro ls
        induction ls with
        | nil => intro acc ha _; exact ha
        | cons u us ih =>
          intro acc ha hus
          simp only [List.foldl_cons]
          apply ih
          · have ⟨hu1, hu2⟩ := hus u (List.mem_cons_self ..)
            have hcTail : hP ⟨prefSumLit u - prefSumLit a0, (u - a0) * pow64Lit u, hkzTailRhsNat (u + 1 - a0), 0⟩ := by
              have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := a0) (b1 := u)
                (c2 := u - a0) (a2 := u) (b2 := u + 1) (rhsQ24 := (hkzTailRhsNat (u + 1 - a0) : Int)) (z := z)
                (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
                (by omega) (by omega) (by omega) (by omega)
                (by simpa [ico_succ_self] using hkz_tail_ineq hs160 hb0 hu1 hu2 hlov hce)
              dsimp only [hP, PolyConstraint.rhsInt]
              rw [hpref u (by omega), hpref a0 (by omega), hpow u (by omega), pow_eq_range_diff u]
              simpa using h1
            have hcDrop1 : hP ⟨pow64Lit a0, pow64Lit u, hkzDropRhsNat (u + 1 - a0), 0⟩ := by
              have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := a0) (b1 := a0 + 1)
                (c2 := 1) (a2 := u) (b2 := u + 1) (rhsQ24 := (hkzDropRhsNat (u + 1 - a0) : Int)) (z := z)
                (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
                (by omega) (by omega) (by omega) (by omega)
                (by simpa [ico_succ_self] using hkz_drop_ineq hs160 hb0 hu1 hu2 hlov hce)
              dsimp only [hP, PolyConstraint.rhsInt]
              rw [hpow a0 (by omega), pow_eq_range_diff a0, hpow u (by omega), pow_eq_range_diff u]
              simpa using h1
            have hacc1 : ∀ c ∈ (⟨pow64Lit a0, pow64Lit u, hkzDropRhsNat (u + 1 - a0), 0⟩ ::
                ⟨prefSumLit u - prefSumLit a0, (u - a0) * pow64Lit u, hkzTailRhsNat (u + 1 - a0), 0⟩ :: acc), hP c := by
              intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
              · exact hcDrop1
              · rcases List.mem_cons.mp hc' with rfl | hc''
                · exact hcTail
                · exact ha c hc''
            cases hcond : addEnd && Nat.blt u (b0 - 1) with
            | false => exact hacc1
            | true =>
              intro c hc; rcases List.mem_cons.mp hc with rfl | hc'
              · have hblt : Nat.blt u (b0 - 1) = true := (Bool.and_eq_true_iff.mp hcond).2
                have hult : u < b0 - 1 := Nat.le_of_ble_eq_true hblt
                have hdrop2 := hkz_drop_ineq (a0 := u) (b0 := b0) (u := b0 - 1) hs160 hb0 hult (by omega)
                  (fun i hi1 hi2 => hlov i (by omega) hi2)
                  (fun i hi1 hi2 k hk1 hk2 => hce i (by omega) hi2 k hk1 hk2)
                have hL_eq : b0 - 1 + 1 - u = b0 - u := by omega
                rw [hL_eq] at hdrop2
                have h1 := polyConstr_of_ranges (s := s) (c1 := 1) (a1 := u) (b1 := u + 1)
                  (c2 := 1) (a2 := b0 - 1) (b2 := b0) (rhsQ24 := (hkzDropRhsNat (b0 - u) : Int)) (z := z)
                  (by unfold MAX_COEFF_VAL; omega) (by unfold MAX_COEFF_VAL; omega)
                  (by omega) (by omega) (by omega) (by omega)
                  (by
                    have hico_b : Finset.Ico (b0 - 1) b0 = {b0 - 1} := by
                      rw [show b0 = (b0 - 1) + 1 by omega]; exact ico_succ_self (b0 - 1)
                    simpa [ico_succ_self, hico_b] using hdrop2)
                dsimp only [hP, PolyConstraint.rhsInt]
                rw [hpow u (by omega), pow_eq_range_diff u, hpow (b0 - 1) (by omega), pow_eq_range_diff (b0 - 1),
                  show b0 - 1 + 1 = b0 by omega]
                simpa using h1
              · exact hacc1 c hc'
          · intro v hv; exact hus v (List.mem_cons_of_mem u hv)
      have ht1 := htd_ok 0 m_split false [] (by omega) (fun _ h => by cases h)
        (fun i _ hi => hyp.hlovasz_lo hbp i hi)
        (fun i _ hi k hk1 hk2 => hyp.hce_lo hbp i hi k hk1 hk2)
      have ht2 := htd_ok m_split s true _ (le_refl _) ht1
        (fun i hi1 hi2 => hyp.hlovasz_hi hbp i hi1 hi2)
        (fun i hi1 hi2 k hk1 hk2 => hyp.hce_hi hbp i hi1 hi2 k hk1 hk2)
      intro c hc; rw [List.mem_reverse] at hc; exact ht2 c hc
  -- 3. Top vs Inner constraints
  unfold PolyConstrsValid mkDm2HkzPolyConstrs
  dsimp only
  intro c hc
  rw [List.mem_append] at hc
  rcases hc with hc | hc_ex
  swap
  · exact hextra c hc_ex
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


/-! ## Section 4: Shared-Base Polytope Builder (`mkDm2HkzBasePair`) for `overrideBucket` Batching -/

def mkDm2HkzBasePair (s b_prev m_split : Nat) (T_inner : Nat := 25) : Nat × List PolyConstraint :=
  let lgsLoNat : Nat := Nat.add (lnGbLoLit s) EPS_TOP_LO_NAT
  let lgsHiNat : Nat := Nat.add (lnGbHiLit s) EPS_TOP_NAT
  let acc1 : List PolyConstraint := (fastRange' 1 (Nat.sub s 1)).foldl (fun acc (r : Nat) =>
    { posPoly := 0, negPoly := prefSumLit r,
      rhsPos := Nat.mul r (Nat.add (lnGbHiLit r) EPS_TOP_NAT),
      rhsNeg := Nat.mul r lgsLoNat } :: acc) []
  let acc2 : List PolyConstraint :=
    match Nat.beq b_prev 2 with
    | true =>
      (fastRange' 0 (Nat.sub s 1)).foldl (fun acc i =>
        { posPoly := pow64Lit i, negPoly := pow64Lit (Nat.add i 1),
          rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: acc) acc1
    | false =>
      let U := gsIterUQ24 s b_prev T_inner
      let cSplit : PolyConstraint := {
        posPoly := Nat.mul (Nat.sub s m_split) (prefSumLit m_split),
        negPoly := Nat.mul m_split (Nat.sub (prefSumLit s) (prefSumLit m_split)),
        rhsPos  := Nat.mul s (U.getD m_split 0),
        rhsNeg  := 0
      }
      let addHalf (acc0 : List PolyConstraint) (a0 b0 : Nat) : List PolyConstraint :=
        (fastRange' a0 (Nat.sub (Nat.sub b0 1) a0)).foldl (fun acc i =>
          let Lmax := Nat.sub b0 i
          let pi := pow64Lit i
          let pi1 := pow64Lit (Nat.add i 1)
          let pfi1 := prefSumLit (Nat.add i 1)
          let accL := { posPoly := pi, negPoly := pi1,
                        rhsPos := LN_LOVASZ_NAT, rhsNeg := 0 } :: acc
          let ks := (SPARSE_K.filter (fun k => Nat.blt k Lmax)) ++ [Lmax]
          ks.foldl (fun a k =>
            { posPoly := Nat.mul (Nat.sub k 1) pi,
              negPoly := Nat.sub (prefSumLit (Nat.add i k)) pfi1,
              rhsPos  := Nat.mul k (Nat.add (lnGbHiLit k) EPS_FP_NAT),
              rhsNeg  := 0 } :: a) accL) acc0
      let aH1 := addHalf (cSplit :: acc1) 0 m_split
      let aH2 := addHalf aH1 m_split s
      { posPoly := pow64Lit (Nat.sub m_split 1), negPoly := pow64Lit m_split,
        rhsPos := LN_LLL_NAT, rhsNeg := 0 } :: aH2
  let cTail : PolyConstraint := { posPoly := pow64Lit (Nat.sub s 1), negPoly := 0, rhsPos := lgsHiNat, rhsNeg := 0 }
  let accBase : List PolyConstraint := cTail :: acc2
  let extra : List PolyConstraint :=
    match Nat.beq b_prev 2 with
    | true  => []
    | false => (addHkzTailDrop m_split s true (addHkzTailDrop 0 m_split false [])).reverse
  (accBase.length, accBase.reverse ++ ({ posPoly := 0, negPoly := 0, rhsPos := 0, rhsNeg := 0 } ::
    { posPoly := 0, negPoly := 0, rhsPos := 0, rhsNeg := 0 } :: extra))

private theorem zero_polyConstr_valid {s : Nat} {z : Nat → ℝ} :
    (0 : Nat) < BASE64 ^ s ∧ (0 : Nat) < BASE64 ^ s ∧
    (∀ j < s, polyDigit 0 j ≤ MAX_COEFF_VAL ∧ polyDigit 0 j ≤ MAX_COEFF_VAL) ∧
    evalPoly s 0 0 z ≤ (({ posPoly := 0, negPoly := 0, rhsPos := 0, rhsNeg := 0 } : PolyConstraint).rhsInt : ℝ) / (D24 : ℝ) := by
  have hb : 0 < BASE64 ^ s := pow_pos (by unfold BASE64; omega) s
  refine ⟨hb, hb, fun j _ => by simp [polyDigit], ?_⟩
  simp [evalPoly, polyDigit, PolyConstraint.rhsInt]

theorem bucketConstrs_valid_of_hyp {s b_prev m_split T_inner : Nat}
    {t0Q24 : Int} {t1Opt : Option Int} {z : Nat → ℝ}
    (hyp : W6BlockHyp s b_prev m_split false t0Q24 t1Opt T_inner z) :
    PolyConstrsValid s (bucketConstrs s t0Q24 t1Opt (mkDm2HkzBasePair s b_prev m_split T_inner).2).toArray z := by
  have hfull := mkDm2HkzPolyConstrs_valid hyp
  unfold PolyConstrsValid at hfull ⊢
  intro c hc
  change c ∈ bucketConstrs s t0Q24 t1Opt (mkDm2HkzBasePair s b_prev m_split T_inner).2 at hc
  have hsub : c = { posPoly := 0, negPoly := 0, rhsPos := 0, rhsNeg := 0 } ∨
      c ∈ (mkDm2HkzPolyConstrs s b_prev m_split false t0Q24 t1Opt T_inner).toList := by
    unfold mkDm2HkzPolyConstrs
    dsimp only
    rw [List.mem_append, List.mem_reverse]
    cases t1Opt with
    | none =>
      unfold bucketConstrs mkDm2HkzBasePair at hc
      dsimp only at hc
      rcases List.mem_cons.mp hc with rfl | hrest
      · exact Or.inr (Or.inl (List.mem_cons_self ..))
      · rw [List.mem_append] at hrest
        rcases hrest with hbase | htail
        · rw [List.mem_reverse] at hbase
          exact Or.inr (Or.inl (List.mem_cons_of_mem _ hbase))
        · rcases List.mem_cons.mp htail with rfl | htail1
          · exact Or.inl rfl
          · rcases List.mem_cons.mp htail1 with rfl | hex
            · exact Or.inl rfl
            · exact Or.inr (Or.inr hex)
    | some t1 =>
      unfold bucketConstrs mkDm2HkzBasePair at hc
      dsimp only at hc
      rcases List.mem_cons.mp hc with rfl | hrest0
      · exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_self ..)))
      · rcases List.mem_cons.mp hrest0 with rfl | hrest
        · exact Or.inr (Or.inl (List.mem_cons_self ..))
        · rw [List.mem_append] at hrest
          rcases hrest with hbase | htail
          · rw [List.mem_reverse] at hbase
            exact Or.inr (Or.inl (List.mem_cons_of_mem _ (List.mem_cons_of_mem _ hbase)))
          · rcases List.mem_cons.mp htail with rfl | htail1
            · exact Or.inl rfl
            · rcases List.mem_cons.mp htail1 with rfl | hex
              · exact Or.inl rfl
              · exact Or.inr (Or.inr hex)
  rcases hsub with rfl | hmem
  · exact zero_polyConstr_valid
  · exact hfull c hmem

#print axioms bucketConstrs_valid_of_hyp

#print axioms lnGbCENat160Lo_spec
#print axioms lnGbHiLit_eq_all
#print axioms mkDm2HkzPolyConstrs_valid
#print axioms mkStepFn_valid

end HermiteSVP.W6.PolyConstrs
