import Submission.BkzMath.CohnElkiesBounds180
import Submission.W6.W8BellmanFast

/-!
# Wave-8 `CE180` Pure-`Nat` Lookup Trees, `gsIterUQ24_180`, & `W8Top34BlockHyp180` (`W8Poly180`)

Extends the Wave-7 `CE160` tables to `d = 1..180` as a standalone downstream module of
`CohnElkiesBounds180` + `W8BellmanFast` — requiring ZERO edits/rebuilds of `W6PolyConstrs`,
`W6MathBase`, `W6CertsBase`, `W6FarkasData*`, `W8BellmanCert`, or `W8BellmanFast`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 262144
set_option maxHeartbeats 4800000

namespace HermiteSVP.W8.Poly180

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs
open HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast

/-! ## Section 1: O(1) Verified Tables for `ln(gammaBarRatCE180 d)` (`d = 0..180`) -/

def lnGbLoLit180 (i : Nat) : Nat :=
  match Nat.blt i 181 with
  | true => (match Nat.blt i 90 with | true => (match Nat.blt i 45 with | true => (match Nat.blt i 22 with | true => (match Nat.blt i 11 with | true => (match Nat.blt i 5 with | true => (match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => 0 | false => 0) | false => (match Nat.blt i 3 with | true => 2455037 | false => (match Nat.blt i 4 with | true => 4479639 | false => 6242822))) | false => (match Nat.blt i 8 with | true => (match Nat.blt i 6 with | true => 7804197 | false => (match Nat.blt i 7 with | true => 9204165 | false => 10476393)) | false => (match Nat.blt i 9 with | true => 11641960 | false => (match Nat.blt i 10 with | true => 12718705 | false => 13719864)))) | false => (match Nat.blt i 16 with | true => (match Nat.blt i 13 with | true => (match Nat.blt i 12 with | true => 14649383 | false => 15526714) | false => (match Nat.blt i 14 with | true => 16354111 | false => (match Nat.blt i 15 with | true => 17138785 | false => 17882887))) | false => (match Nat.blt i 19 with | true => (match Nat.blt i 17 with | true => 18591394 | false => (match Nat.blt i 18 with | true => 19268051 | false => 19915657)) | false => (match Nat.blt i 20 with | true => 20522759 | false => (match Nat.blt i 21 with | true => 21117141 | false => 21689157))))) | false => (match Nat.blt i 33 with | true => (match Nat.blt i 27 with | true => (match Nat.blt i 24 with | true => (match Nat.blt i 23 with | true => 22241109 | false => 22773450) | false => (match Nat.blt i 25 with | true => 23288622 | false => (match Nat.blt i 26 with | true => 23787021 | false => 24270014))) | false => (match Nat.blt i 30 with | true => (match Nat.blt i 28 with | true => 24738759 | false => (match Nat.blt i 29 with | true => 25194052 | false => 25612399)) | false => (match Nat.blt i 31 with | true => 26043390 | false => (match Nat.blt i 32 with | true => 26458177 | false => 26864579)))) | false => (match Nat.blt i 39 with | true => (match Nat.blt i 36 with | true => (match Nat.blt i 34 with | true => 27261167 | false => (match Nat.blt i 35 with | true => 27648206 | false => 28029765)) | false => (match Nat.blt i 37 with | true => 28398853 | false => (match Nat.blt i 38 with | true => 28756276 | false => 29109818))) | false => (match Nat.blt i 42 with | true => (match Nat.blt i 40 with | true => 29454176 | false => (match Nat.blt i 41 with | true => 29781229 | false => 30139605)) | false => (match Nat.blt i 43 with | true => 30434767 | false => (match Nat.blt i 44 with | true => 30774917 | false => 31065198)))))) | false => (match Nat.blt i 67 with | true => (match Nat.blt i 56 with | true => (match Nat.blt i 50 with | true => (match Nat.blt i 47 with | true => (match Nat.blt i 46 with | true => 31390356 | false => 31687645) | false => (match Nat.blt i 48 with | true => 31967678 | false => (match Nat.blt i 49 with | true => 32296040 | false => 32567683))) | false => (match Nat.blt i 53 with | true => (match Nat.blt i 51 with | true => 32818896 | false => (match Nat.blt i 52 with | true => 33099615 | false => 33375706)) | false => (match Nat.blt i 54 with | true => 33648382 | false => (match Nat.blt i 55 with | true => 33893637 | false => 34157167)))) | false => (match Nat.blt i 61 with | true => (match Nat.blt i 58 with | true => (match Nat.blt i 57 with | true => 34416600 | false => 34672103) | false => (match Nat.blt i 59 with | true => 34923774 | false => (match Nat.blt i 60 with | true => 35151176 | false => 35395813))) | false => (match Nat.blt i 64 with | true => (match Nat.blt i 62 with | true => 35636935 | false => (match Nat.blt i 63 with | true => 35874620 | false => 36109004)) | false => (match Nat.blt i 65 with | true => 36321013 | false => (match Nat.blt i 66 with | true => 36492493 | false => 36718459))))) | false => (match Nat.blt i 78 with | true => (match Nat.blt i 72 with | true => (match Nat.blt i 69 with | true => (match Nat.blt i 68 with | true => 36922950 | false => 37143212) | false => (match Nat.blt i 70 with | true => 37360637 | false => (match Nat.blt i 71 with | true => 37557493 | false => 37769649))) | false => (match Nat.blt i 75 with | true => (match Nat.blt i 73 with | true => 37979137 | false => (match Nat.blt i 74 with | true => 38186060 | false => 38373518)) | false => (match Nat.blt i 76 with | true => 38575645 | false => (match Nat.blt i 77 with | true => 38775382 | false => 38972769)))) | false => (match Nat.blt i 84 with | true => (match Nat.blt i 81 with | true => (match Nat.blt i 79 with | true => 39167845 | false => (match Nat.blt i 80 with | true => 39360694 | false => 39551336)) | false => (match Nat.blt i 82 with | true => 39645867 | false => (match Nat.blt i 83 with | true => 39833313 | false => 40018704))) | false => (match Nat.blt i 87 with | true => (match Nat.blt i 85 with | true => 40186861 | false => (match Nat.blt i 86 with | true => 40368407 | false => 40547994)) | false => (match Nat.blt i 88 with | true => 40710953 | false => (match Nat.blt i 89 with | true => 40886944 | false => 40886944))))))) | false => (match Nat.blt i 135 with | true => (match Nat.blt i 112 with | true => (match Nat.blt i 101 with | true => (match Nat.blt i 95 with | true => (match Nat.blt i 92 with | true => (match Nat.blt i 91 with | true => 40959721 | false => 41118749) | false => (match Nat.blt i 93 with | true => 41276283 | false => (match Nat.blt i 94 with | true => 41432351 | false => 41586981))) | false => (match Nat.blt i 98 with | true => (match Nat.blt i 96 with | true => 41740198 | false => (match Nat.blt i 97 with | true => 41898893 | false => 42049300)) | false => (match Nat.blt i 99 with | true => 42198371 | false => (match Nat.blt i 100 with | true => 42346129 | false => 42492597)))) | false => (match Nat.blt i 106 with | true => (match Nat.blt i 103 with | true => (match Nat.blt i 102 with | true => 42637797 | false => 42781737) | false => (match Nat.blt i 104 with | true => 42924466 | false => (match Nat.blt i 105 with | true => 43072404 | false => 43212691))) | false => (match Nat.blt i 109 with | true => (match Nat.blt i 107 with | true => 43351802 | false => (match Nat.blt i 108 with | true => 43489781 | false => 43626634)) | false => (match Nat.blt i 110 with | true => 43768520 | false => (match Nat.blt i 111 with | true => 43903127 | false => 44036662))))) | false => (match Nat.blt i 123 with | true => (match Nat.blt i 117 with | true => (match Nat.blt i 114 with | true => (match Nat.blt i 113 with | true => 44169142 | false => 44300584) | false => (match Nat.blt i 115 with | true => 44431004 | false => (match Nat.blt i 116 with | true => 44566272 | false => 44694649))) | false => (match Nat.blt i 120 with | true => (match Nat.blt i 118 with | true => 44822052 | false => (match Nat.blt i 119 with | true => 44948494 | false => 45073989)) | false => (match Nat.blt i 121 with | true => 45198553 | false => (match Nat.blt i 122 with | true => 45322197 | false => 45444937)))) | false => (match Nat.blt i 129 with | true => (match Nat.blt i 126 with | true => (match Nat.blt i 124 with | true => 45649353 | false => (match Nat.blt i 125 with | true => 45682267 | false => 45807845)) | false => (match Nat.blt i 127 with | true => 45932501 | false => (match Nat.blt i 128 with | true => 46066944 | false => 46184359))) | false => (match Nat.blt i 132 with | true => (match Nat.blt i 130 with | true => 46290409 | false => (match Nat.blt i 131 with | true => 46406285 | false => 46521356)) | false => (match Nat.blt i 133 with | true => 46640836 | false => (match Nat.blt i 134 with | true => 46759460 | false => 46872150)))))) | false => (match Nat.blt i 158 with | true => (match Nat.blt i 146 with | true => (match Nat.blt i 140 with | true => (match Nat.blt i 137 with | true => (match Nat.blt i 136 with | true => 46984087 | false => 47100315) | false => (match Nat.blt i 138 with | true => 47215743 | false => (match Nat.blt i 139 with | true => 47330391 | false => 47444250))) | false => (match Nat.blt i 143 with | true => (match Nat.blt i 141 with | true => 47557341 | false => (match Nat.blt i 142 with | true => 47659942 | false => 47771592)) | false => (match Nat.blt i 144 with | true => 47887305 | false => (match Nat.blt i 145 with | true => 47997464 | false => 48073660)))) | false => (match Nat.blt i 152 with | true => (match Nat.blt i 149 with | true => (match Nat.blt i 147 with | true => 48173158 | false => (match Nat.blt i 148 with | true => 48276760 | false => 48375053)) | false => (match Nat.blt i 150 with | true => 48491328 | false => (match Nat.blt i 151 with | true => 48602202 | false => 48694034))) | false => (match Nat.blt i 155 with | true => (match Nat.blt i 153 with | true => 48794475 | false => (match Nat.blt i 154 with | true => 48903366 | false => 49007055)) | false => (match Nat.blt i 156 with | true => 49105641 | false => (match Nat.blt i 157 with | true => 49203651 | false => 49301091))))) | false => (match Nat.blt i 169 with | true => (match Nat.blt i 163 with | true => (match Nat.blt i 160 with | true => (match Nat.blt i 159 with | true => 49397967 | false => 49498648) | false => (match Nat.blt i 161 with | true => 49594391 | false => (match Nat.blt i 162 with | true => 49689591 | false => 49784252))) | false => (match Nat.blt i 166 with | true => (match Nat.blt i 164 with | true => 49878381 | false => (match Nat.blt i 165 with | true => 49976223 | false => 50069282)) | false => (match Nat.blt i 167 with | true => 50161827 | false => (match Nat.blt i 168 with | true => 50262198 | false => 50350600)))) | false => (match Nat.blt i 175 with | true => (match Nat.blt i 172 with | true => (match Nat.blt i 170 with | true => 50441647 | false => (match Nat.blt i 171 with | true => 50540404 | false => 50626351)) | false => (match Nat.blt i 173 with | true => 50724030 | false => (match Nat.blt i 174 with | true => 50813078 | false => 50905675))) | false => (match Nat.blt i 178 with | true => (match Nat.blt i 176 with | true => 50993767 | false => (match Nat.blt i 177 with | true => 51081390 | false => 51172523)) | false => (match Nat.blt i 179 with | true => 51259228 | false => (match Nat.blt i 180 with | true => 51345479 | false => 51435192))))))))
  | false => 0

def lnGbHiLit180 (i : Nat) : Nat :=
  match Nat.blt i 181 with
  | true => (match Nat.blt i 90 with | true => (match Nat.blt i 45 with | true => (match Nat.blt i 22 with | true => (match Nat.blt i 11 with | true => (match Nat.blt i 5 with | true => (match Nat.blt i 2 with | true => (match Nat.blt i 1 with | true => 0 | false => 0) | false => (match Nat.blt i 3 with | true => 2455038 | false => (match Nat.blt i 4 with | true => 4479640 | false => 6242825))) | false => (match Nat.blt i 8 with | true => (match Nat.blt i 6 with | true => 7804207 | false => (match Nat.blt i 7 with | true => 9204193 | false => 10476455)) | false => (match Nat.blt i 9 with | true => 11642078 | false => (match Nat.blt i 10 with | true => 12718907 | false => 13720184)))) | false => (match Nat.blt i 16 with | true => (match Nat.blt i 13 with | true => (match Nat.blt i 12 with | true => 14649857 | false => 15527384) | false => (match Nat.blt i 14 with | true => 16355020 | false => (match Nat.blt i 15 with | true => 17138787 | false => 17882889))) | false => (match Nat.blt i 19 with | true => (match Nat.blt i 17 with | true => 18591397 | false => (match Nat.blt i 18 with | true => 19268054 | false => 19915660)) | false => (match Nat.blt i 20 with | true => 20522762 | false => (match Nat.blt i 21 with | true => 21117145 | false => 21689163))))) | false => (match Nat.blt i 33 with | true => (match Nat.blt i 27 with | true => (match Nat.blt i 24 with | true => (match Nat.blt i 23 with | true => 22241115 | false => 22773458) | false => (match Nat.blt i 25 with | true => 23288631 | false => (match Nat.blt i 26 with | true => 23787034 | false => 24270030))) | false => (match Nat.blt i 30 with | true => (match Nat.blt i 28 with | true => 24738779 | false => (match Nat.blt i 29 with | true => 25194078 | false => 25612432)) | false => (match Nat.blt i 31 with | true => 26043431 | false => (match Nat.blt i 32 with | true => 26458229 | false => 26864643)))) | false => (match Nat.blt i 39 with | true => (match Nat.blt i 36 with | true => (match Nat.blt i 34 with | true => 27261246 | false => (match Nat.blt i 35 with | true => 27648302 | false => 28029881)) | false => (match Nat.blt i 37 with | true => 28398992 | false => (match Nat.blt i 38 with | true => 28756440 | false => 29110012))) | false => (match Nat.blt i 42 with | true => (match Nat.blt i 40 with | true => 29454403 | false => (match Nat.blt i 41 with | true => 29781491 | false => 30139911)) | false => (match Nat.blt i 43 with | true => 30435114 | false => (match Nat.blt i 44 with | true => 30775316 | false => 31065647)))))) | false => (match Nat.blt i 67 with | true => (match Nat.blt i 56 with | true => (match Nat.blt i 50 with | true => (match Nat.blt i 47 with | true => (match Nat.blt i 46 with | true => 31390866 | false => 31688217) | false => (match Nat.blt i 48 with | true => 31968315 | false => (match Nat.blt i 49 with | true => 32296760 | false => 32568478))) | false => (match Nat.blt i 53 with | true => (match Nat.blt i 51 with | true => 32819765 | false => (match Nat.blt i 52 with | true => 33100574 | false => 33376760)) | false => (match Nat.blt i 54 with | true => 33648451 | false => (match Nat.blt i 55 with | true => 33893710 | false => 34157243)))) | false => (match Nat.blt i 61 with | true => (match Nat.blt i 58 with | true => (match Nat.blt i 57 with | true => 34416680 | false => 34672188) | false => (match Nat.blt i 59 with | true => 34923862 | false => (match Nat.blt i 60 with | true => 35151268 | false => 35395910))) | false => (match Nat.blt i 64 with | true => (match Nat.blt i 62 with | true => 35637036 | false => (match Nat.blt i 63 with | true => 35874725 | false => 36109114)) | false => (match Nat.blt i 65 with | true => 36321127 | false => (match Nat.blt i 66 with | true => 36492610 | false => 36718582))))) | false => (match Nat.blt i 78 with | true => (match Nat.blt i 72 with | true => (match Nat.blt i 69 with | true => (match Nat.blt i 68 with | true => 36923077 | false => 37143343) | false => (match Nat.blt i 70 with | true => 37360774 | false => (match Nat.blt i 71 with | true => 37557635 | false => 37769796))) | false => (match Nat.blt i 75 with | true => (match Nat.blt i 73 with | true => 37979290 | false => (match Nat.blt i 74 with | true => 38186218 | false => 38373681)) | false => (match Nat.blt i 76 with | true => 38575814 | false => (match Nat.blt i 77 with | true => 38775557 | false => 38972950)))) | false => (match Nat.blt i 84 with | true => (match Nat.blt i 81 with | true => (match Nat.blt i 79 with | true => 39168032 | false => (match Nat.blt i 80 with | true => 39360887 | false => 39551536)) | false => (match Nat.blt i 82 with | true => 39646069 | false => (match Nat.blt i 83 with | true => 39833523 | false => 40018920))) | false => (match Nat.blt i 87 with | true => (match Nat.blt i 85 with | true => 40187083 | false => (match Nat.blt i 86 with | true => 40368636 | false => 40548230)) | false => (match Nat.blt i 88 with | true => 40711197 | false => (match Nat.blt i 89 with | true => 40887195 | false => 40887195))))))) | false => (match Nat.blt i 135 with | true => (match Nat.blt i 112 with | true => (match Nat.blt i 101 with | true => (match Nat.blt i 95 with | true => (match Nat.blt i 92 with | true => (match Nat.blt i 91 with | true => 40959976 | false => 41119010) | false => (match Nat.blt i 93 with | true => 41276552 | false => (match Nat.blt i 94 with | true => 41432628 | false => 41587265))) | false => (match Nat.blt i 98 with | true => (match Nat.blt i 96 with | true => 41740491 | false => (match Nat.blt i 97 with | true => 41899194 | false => 42049610)) | false => (match Nat.blt i 99 with | true => 42198689 | false => (match Nat.blt i 100 with | true => 42346456 | false => 42492933)))) | false => (match Nat.blt i 106 with | true => (match Nat.blt i 103 with | true => (match Nat.blt i 102 with | true => 42638142 | false => 42782092) | false => (match Nat.blt i 104 with | true => 42924831 | false => (match Nat.blt i 105 with | true => 43072779 | false => 43213077))) | false => (match Nat.blt i 109 with | true => (match Nat.blt i 107 with | true => 43352199 | false => (match Nat.blt i 108 with | true => 43490189 | false => 43627053)) | false => (match Nat.blt i 110 with | true => 43768951 | false => (match Nat.blt i 111 with | true => 43903570 | false => 44037117))))) | false => (match Nat.blt i 123 with | true => (match Nat.blt i 117 with | true => (match Nat.blt i 114 with | true => (match Nat.blt i 113 with | true => 44169610 | false => 44301065) | false => (match Nat.blt i 115 with | true => 44431498 | false => (match Nat.blt i 116 with | true => 44566781 | false => 44695172))) | false => (match Nat.blt i 120 with | true => (match Nat.blt i 118 with | true => 44822589 | false => (match Nat.blt i 119 with | true => 44949046 | false => 45074557)) | false => (match Nat.blt i 121 with | true => 45199136 | false => (match Nat.blt i 122 with | true => 45322797 | false => 45445553)))) | false => (match Nat.blt i 129 with | true => (match Nat.blt i 126 with | true => (match Nat.blt i 124 with | true => 45649998 | false => (match Nat.blt i 125 with | true => 45682917 | false => 45808514)) | false => (match Nat.blt i 127 with | true => 45933188 | false => (match Nat.blt i 128 with | true => 46067653 | false => 46185088))) | false => (match Nat.blt i 132 with | true => (match Nat.blt i 130 with | true => 46291156 | false => (match Nat.blt i 131 with | true => 46407052 | false => 46522144)) | false => (match Nat.blt i 133 with | true => 46641646 | false => (match Nat.blt i 134 with | true => 46760293 | false => 46873005)))))) | false => (match Nat.blt i 158 with | true => (match Nat.blt i 146 with | true => (match Nat.blt i 140 with | true => (match Nat.blt i 137 with | true => (match Nat.blt i 136 with | true => 46984965 | false => 47101218) | false => (match Nat.blt i 138 with | true => 47216670 | false => (match Nat.blt i 139 with | true => 47331344 | false => 47445230))) | false => (match Nat.blt i 143 with | true => (match Nat.blt i 141 with | true => 47558348 | false => (match Nat.blt i 142 with | true => 47660974 | false => 47772652)) | false => (match Nat.blt i 144 with | true => 47888395 | false => (match Nat.blt i 145 with | true => 47998584 | false => 48074801)))) | false => (match Nat.blt i 152 with | true => (match Nat.blt i 149 with | true => (match Nat.blt i 147 with | true => 48174326 | false => (match Nat.blt i 148 with | true => 48277958 | false => 48376281)) | false => (match Nat.blt i 150 with | true => 48492591 | false => (match Nat.blt i 151 with | true => 48603499 | false => 48695360))) | false => (match Nat.blt i 155 with | true => (match Nat.blt i 153 with | true => 48795834 | false => (match Nat.blt i 154 with | true => 48904762 | false => 49008487)) | false => (match Nat.blt i 156 with | true => 49107108 | false => (match Nat.blt i 157 with | true => 49205154 | false => 49302630))))) | false => (match Nat.blt i 169 with | true => (match Nat.blt i 163 with | true => (match Nat.blt i 160 with | true => (match Nat.blt i 159 with | true => 49399543 | false => 49500263) | false => (match Nat.blt i 161 with | true => 49596045 | false => (match Nat.blt i 162 with | true => 49691283 | false => 49785983))) | false => (match Nat.blt i 166 with | true => (match Nat.blt i 164 with | true => 49880153 | false => (match Nat.blt i 165 with | true => 49978038 | false => 50071138)) | false => (match Nat.blt i 167 with | true => 50163726 | false => (match Nat.blt i 168 with | true => 50264144 | false => 50351529)))) | false => (match Nat.blt i 175 with | true => (match Nat.blt i 172 with | true => (match Nat.blt i 170 with | true => 50442586 | false => (match Nat.blt i 171 with | true => 50541355 | false => 50627312)) | false => (match Nat.blt i 173 with | true => 50725003 | false => (match Nat.blt i 174 with | true => 50814062 | false => 50906671))) | false => (match Nat.blt i 178 with | true => (match Nat.blt i 176 with | true => 50994773 | false => (match Nat.blt i 177 with | true => 51082408 | false => 51173552)) | false => (match Nat.blt i 179 with | true => 51260268 | false => (match Nat.blt i 180 with | true => 51346530 | false => 51436255))))))))
  | false => 0

def lnGbCENat180Lo (d : Nat) : Nat := lnGbLoLit180 d

private def checkLnGbLo180All : Bool :=
  (List.range' 1 180).all fun d =>
    expMulCheckNat 1 (lnGbLoLit180 d) D24 (gammaBarCENum180 d) 100000

private theorem checkLnGbLo180All_true : checkLnGbLo180All = true := by decide

theorem lnGbCENat180Lo_spec {d : Nat} (hd1 : 1 ≤ d) (hd2 : d ≤ 180) :
    (lnGbCENat180Lo d : ℝ) / (D24 : ℝ) ≤ Real.log ((gammaBarRatCE180 d : Rat) : ℝ) := by
  have hmem : d ∈ List.range' 1 180 := by
    rw [List.mem_range']; exact ⟨d - 1, by omega, by omega⟩
  have hchk := List.all_eq_true.mp checkLnGbLo180All_true d hmem
  have hexp := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul] at hexp
  have hrat : ((gammaBarRatCE180 d : Rat) : ℝ) = (gammaBarCENum180 d : ℝ) / (100000 : ℝ) := by
    unfold gammaBarRatCE180; push_cast; rfl
  rw [hrat]
  have hlog := Real.log_le_log (Real.exp_pos _) hexp
  rwa [Real.log_exp] at hlog

private def checkLnGbHiLit180All : Bool :=
  (List.range 181).all fun d => Nat.beq (lnGbHiLit180 d) (lnGbCENat180 d)

private theorem checkLnGbHiLit180All_true : checkLnGbHiLit180All = true := by decide

theorem lnGbHiLit180_eq {d : Nat} (hd : d ≤ 180) : lnGbHiLit180 d = lnGbCENat180 d :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp checkLnGbHiLit180All_true d (List.mem_range.mpr (by omega)))

theorem lnGbHiLit180_eq_all (d : Nat) : lnGbHiLit180 d = lnGbCENat180 d := by
  by_cases hd : d ≤ 180
  · exact lnGbHiLit180_eq hd
  · have h1 : lnGbHiLit180 d = 0 := by
      unfold lnGbHiLit180
      have hb : Nat.blt d 181 = false := by
        cases h : Nat.blt d 181
        · rfl
        · have := Nat.le_of_ble_eq_true h; omega
      simp [hb]
    have h2 : lnGbCENat180 d = 0 := by
      unfold lnGbCENat180
      have hgt160 : ¬ d ≤ 160 := by omega
      simp only [hgt160, ↓reduceIte]
      split <;> omega
    rw [h1, h2]

theorem lnGbCENat180_eq_160 {d : Nat} (hd : d ≤ 160) : lnGbCENat180 d = lnGbCENat160 d := by
  unfold lnGbCENat180; simp [hd]

private def checkLnGbLo180Eq160 : Bool :=
  (List.range 161).all fun d => Nat.beq (lnGbCENat180Lo d) (lnGbCENat160Lo d)

private theorem checkLnGbLo180Eq160_true : checkLnGbLo180Eq160 = true := by decide

theorem lnGbCENat180Lo_eq_160 {d : Nat} (hd : d ≤ 160) : lnGbCENat180Lo d = lnGbCENat160Lo d :=
  Nat.eq_of_beq_eq_true (List.all_eq_true.mp checkLnGbLo180Eq160_true d (List.mem_range.mpr (by omega)))

private def checkLnGb180Mono : Bool :=
  (List.range' 2 178).all fun d => Nat.ble (lnGbCENat180 d) (lnGbCENat180 (d + 1))

private theorem checkLnGb180Mono_true : checkLnGb180Mono = true := by decide

theorem lnGbCENat180_mono {a b : Nat} (ha : 2 ≤ a) (hab : a ≤ b) (hb : b ≤ 180) :
    lnGbCENat180 a ≤ lnGbCENat180 b := by
  induction b with
  | zero => omega
  | succ k ih =>
    by_cases heq : a = k + 1
    · subst heq; exact le_rfl
    · have h1 := ih (by omega) (by omega)
      have hmem : k ∈ List.range' 2 178 := by
        rw [List.mem_range']; exact ⟨k - 2, by omega, by omega⟩
      have h2 := Nat.le_of_ble_eq_true (List.all_eq_true.mp checkLnGb180Mono_true k hmem)
      exact h1.trans h2

/-! ## Section 2: `O(T * s)` Pure-`Nat` `gsIterUQ24_180` for `β ≤ 180` -/

def EPS_TOP_W8 : Nat := 16500

def gsTourFastAux180 (s b_prev : Nat) : Nat → Nat → Nat → List Nat → List Nat → List Nat
  | 0, _, _, _, acc => (0 :: acc).reverse
  | rem + 1, i, prev, tail, acc =>
    let L := fastMin b_prev (s - i)
    let sTail := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val : Nat := ((L - 1) * prev + sTail + L - 1) / L + lnGbHiLit180 L + EPS_TOP_W8
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    gsTourFastAux180 s b_prev rem (i + 1) val tail' (val :: acc)

def gsIterUQ24Aux180 (s b_prev : Nat) : Nat → List Nat → List Nat
  | 0, S => S
  | t + 1, S => gsIterUQ24Aux180 s b_prev t (gsTourFastAux180 s b_prev (s - 1) 0 0 (S.drop b_prev) [0])

def gsInitList180 (s : Nat) : List Nat :=
  (List.range (s + 1)).map fun (r : Nat) => (r * (s - r) * LN_LLL_NAT + 1) / 2

def gsIterUQ24_180 (s b_prev T_inner : Nat) : List Nat :=
  gsIterUQ24Aux180 s b_prev T_inner (gsInitList180 s)

private theorem gsTourFastAux180_length (s b_prev : Nat) :
    ∀ rem i prev tail acc, (gsTourFastAux180 s b_prev rem i prev tail acc).length = rem + acc.length + 1
  | 0, _, _, _, acc => by simp [gsTourFastAux180]
  | r + 1, i, prev, tail, acc => by
    unfold gsTourFastAux180; dsimp only
    rw [gsTourFastAux180_length s b_prev r]; simp; omega

theorem gsIterUQ24_180_length {s b_prev T : Nat} (hs : 2 ≤ s) :
    (gsIterUQ24_180 s b_prev T).length = s + 1 := by
  unfold gsIterUQ24_180
  have haux : ∀ (t : Nat) (S : List Nat), S.length = s + 1 → (gsIterUQ24Aux180 s b_prev t S).length = s + 1 := by
    intro t
    induction t with
    | zero => intro S hS; rw [gsIterUQ24Aux180.eq_1]; exact hS
    | succ t' ih =>
      intro S _; rw [gsIterUQ24Aux180.eq_2]; apply ih
      rw [gsTourFastAux180_length]; simp; omega
  exact haux T (gsInitList180 s) (by simp [gsInitList180])

private theorem gsTourFastAux180_spec (s b_prev : Nat) :
    ∀ (rem i prev : Nat) (tail acc : List Nat),
      i + rem + 1 = s →
      acc.length = i + 1 →
      acc.headD 0 = prev →
      let out := gsTourFastAux180 s b_prev rem i prev tail acc
      out.length = s + 1 ∧
      out.getD s 0 = 0 ∧
      (∀ r ≤ i, out.getD r 0 = acc.reverse.getD r 0) ∧
      (∀ k < rem,
        let j := i + k
        let L := min b_prev (s - j)
        let sTail := if j + b_prev < s then tail.getD k 0 else 0
        out.getD (j + 1) 0 = ((L - 1) * out.getD j 0 + sTail + L - 1) / L + lnGbCENat180 L + EPS_TOP_W8)
  | 0, i, prev, tail, acc, hsum, hlen, _ => by
    unfold gsTourFastAux180; dsimp only
    have hi_eq : i + 1 = s := by omega
    have hrev_len : acc.reverse.length = s := by simp [hlen, hi_eq]
    refine ⟨by simp [hlen, hi_eq], ?_, ?_, fun k hk => by omega⟩
    · simp only [List.reverse_cons, List.getD, List.getElem?_append_right (by rw [hrev_len])]; simp [hrev_len]
    · intro r hr; simp only [List.reverse_cons, List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
  | r + 1, i, prev, tail, acc, hsum, hlen, hhead => by
    unfold gsTourFastAux180; dsimp only
    let L0 := fastMin b_prev (s - i)
    let sTail0 := match Nat.blt (i + b_prev) s with | true => tail.headD 0 | false => 0
    let val0 := ((L0 - 1) * prev + sTail0 + L0 - 1) / L0 + lnGbHiLit180 L0 + EPS_TOP_W8
    let tail' := match Nat.blt (i + b_prev) s with | true => tail.drop 1 | false => tail
    have hih := gsTourFastAux180_spec s b_prev r (i + 1) val0 tail' (val0 :: acc)
      (by omega) (by simp [hlen]) rfl
    obtain ⟨hout_len, hout_s, hout_pre, hout_rec⟩ := hih
    have hacc_rev : (val0 :: acc).reverse = acc.reverse ++ [val0] := by simp
    have hrev_len : acc.reverse.length = i + 1 := by simp [hlen]
    have hprev_eq : acc.reverse.getD i 0 = prev := by
      cases acc with
      | nil => simp at hlen
      | cons hd tl =>
        simp only [List.headD] at hhead; subst hhead
        simp only [List.reverse_cons, List.length_cons] at hlen ⊢
        have htl : tl.reverse.length = i := by simp; omega
        simp only [List.getD, List.getElem?_append_right (by rw [htl])]; simp [htl]
    refine ⟨hout_len, hout_s, ?_, ?_⟩
    · intro idx hidx
      rw [hout_pre idx (by omega), hacc_rev]
      simp only [List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
    · intro k hk
      cases k with
      | zero =>
        simp only [Nat.add_zero]
        have h1 := hout_pre (i + 1) (le_refl _)
        have h2 := hout_pre i (by omega)
        rw [hacc_rev] at h1 h2
        have hget1 : (acc.reverse ++ [val0]).getD (i + 1) 0 = val0 := by
          simp only [List.getD, List.getElem?_append_right (by rw [hrev_len])]; simp [hrev_len]
        have hget2 : (acc.reverse ++ [val0]).getD i 0 = prev := by
          rw [← hprev_eq]; simp only [List.getD]; rw [List.getElem?_append_left (by rw [hrev_len]; omega)]
        rw [h1, hget1, h2, hget2]
        dsimp only [val0, sTail0, L0]
        rw [fastMin_eq, lnGbHiLit180_eq_all]
        by_cases hlt : i + b_prev < s
        · have hb : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt
          simp only [hb, hlt, ↓reduceIte]
          have hhd : tail.headD 0 = tail.getD 0 0 := by cases tail <;> rfl
          rw [hhd]
        · have hb : Nat.blt (i + b_prev) s = false := by
            cases h : Nat.blt (i + b_prev) s
            · rfl
            · exact absurd (Nat.le_of_ble_eq_true h) hlt
          simp only [hb, hlt, ↓reduceIte]
      | succ k' =>
        have hrec := hout_rec k' (by omega)
        have hidx : i + 1 + k' = i + (k' + 1) := by omega
        rw [hidx] at hrec
        by_cases hlt : i + (k' + 1) + b_prev < s
        · have hlt0 : i + b_prev < s := by omega
          have hb0 : Nat.blt (i + b_prev) s = true := Nat.ble_eq_true_of_le hlt0
          have hdrop : tail'.getD k' 0 = tail.getD (k' + 1) 0 := by
            dsimp only [tail']; simp only [hb0]
            simp only [List.getD, List.getElem?_drop, Nat.add_comm 1 k']
          simp only [hlt, ↓reduceIte, hdrop] at hrec ⊢
          exact hrec
        · simp only [hlt, ↓reduceIte] at hrec ⊢
          exact hrec

private theorem gsTourFast180_mono {k n β : Nat} (hk : 2 ≤ k) (hkn : k ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180)
    {Sk Sn : List Nat} (hSk_len : Sk.length = k + 1) (hSn_len : Sn.length = n + 1)
    (hle : ∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) :
    let Tk := gsTourFastAux180 k β (k - 1) 0 0 (Sk.drop β) [0]
    let Tn := gsTourFastAux180 n β (n - 1) 0 0 (Sn.drop β) [0]
    Tk.length = k + 1 ∧ Tn.length = n + 1 ∧ ∀ r ≤ k, Tk.getD r 0 ≤ Tn.getD r 0 := by
  have hsk := gsTourFastAux180_spec k β (k - 1) 0 0 (Sk.drop β) [0] (by omega) rfl rfl
  have hsn := gsTourFastAux180_spec n β (n - 1) 0 0 (Sn.drop β) [0] (by omega) rfl rfl
  obtain ⟨hlk, hsk_end, hsk_0, hsk_rec⟩ := hsk
  obtain ⟨hln, hsn_end, hsn_0, hsn_rec⟩ := hsn
  set Tk := gsTourFastAux180 k β (k - 1) 0 0 (Sk.drop β) [0]
  set Tn := gsTourFastAux180 n β (n - 1) 0 0 (Sn.drop β) [0]
  refine ⟨hlk, hln, ?_⟩
  intro r hr
  induction r with
  | zero => rw [hsk_0 0 (le_refl 0), hsn_0 0 (le_refl 0)]
  | succ i ih =>
    by_cases hik : i + 1 = k
    · subst hik; rw [hsk_end]; exact Nat.zero_le _
    · have hi_lt : i < k - 1 := by omega
      have htk := hsk_rec i hi_lt
      have htn := hsn_rec i (by omega)
      simp only [Nat.zero_add] at htk htn
      rw [htk, htn]
      set Lk := min β (k - i)
      set Ln := min β (n - i)
      have hLk2 : 2 ≤ Lk := by dsimp only [Lk]; omega
      have hLkLn : Lk ≤ Ln := by dsimp only [Lk, Ln]; omega
      have hLn180 : Ln ≤ 180 := by dsimp only [Ln]; omega
      have hce : lnGbCENat180 Lk ≤ lnGbCENat180 Ln := lnGbCENat180_mono hLk2 hLkLn hLn180
      have hprev : Tk.getD i 0 ≤ Tn.getD i 0 := ih (by omega)
      have hdiv : ((Lk - 1) * Tk.getD i 0 + (if i + β < k then (Sk.drop β).getD i 0 else 0) + Lk - 1) / Lk ≤
                  ((Ln - 1) * Tn.getD i 0 + (if i + β < n then (Sn.drop β).getD i 0 else 0) + Ln - 1) / Ln := by
        by_cases hlt_k : i + β < k
        · have hlt_n : i + β < n := by omega
          have hLeq : Lk = Ln := by dsimp only [Lk, Ln]; omega
          rw [hLeq]
          simp only [hlt_k, hlt_n, ↓reduceIte]
          have htail : (Sk.drop β).getD i 0 ≤ (Sn.drop β).getD i 0 := by
            have h1 : (Sk.drop β).getD i 0 = Sk.getD (β + i) 0 := by simp [List.getD, List.getElem?_drop]
            have h2 : (Sn.drop β).getD i 0 = Sn.getD (β + i) 0 := by simp [List.getD, List.getElem?_drop]
            rw [h1, h2]; exact hle (β + i) (by omega)
          exact Nat.div_le_div_right (by have := Nat.mul_le_mul_left (Ln - 1) hprev; omega)
        · simp only [hlt_k, ↓reduceIte, Nat.add_zero]
          have h1 : ((Lk - 1) * Tk.getD i 0 + Lk - 1) / Lk ≤ ((Ln - 1) * Tn.getD i 0 + Ln - 1) / Ln := by
            have hLk_pos : 0 < Lk := by omega
            have hLn_pos : 0 < Ln := by omega
            set A := Tk.getD i 0
            set B := Tn.getD i 0
            set q := ((Lk - 1) * A + Lk - 1) / Lk
            have hq_le : q * Lk ≤ (Lk - 1) * A + Lk - 1 := by
              rw [Nat.mul_comm]; exact Nat.mul_div_le _ _
            have hqA : q ≤ A := by
              have h1 : 1 ≤ (Lk - 1) * A + Lk := by omega
              have hlt : (Lk - 1) * A + Lk - 1 < (A + 1) * Lk := by zify [h1, hLk_pos]; nlinarith
              have hlt' : (Lk - 1) * A + Lk - 1 < Lk * (A + 1) := by rw [Nat.mul_comm Lk (A + 1)]; exact hlt
              have : q < A + 1 := Nat.div_lt_of_lt_mul hlt'
              omega
            have hstep : q * Ln ≤ (Ln - 1) * B + Ln - 1 := by
              have hsplit : q * Ln = q * (Ln - Lk) + q * Lk := by
                rw [← Nat.mul_add, Nat.sub_add_cancel hLkLn]
              have hm1 : q * (Ln - Lk) ≤ A * (Ln - Lk) := Nat.mul_le_mul_right _ hqA
              have hm2 : A * (Ln - Lk) + (Lk - 1) * A = (Ln - 1) * A := by
                zify [hLkLn, hLk_pos, hLn_pos]; ring
              have hm3 : (Ln - 1) * A ≤ (Ln - 1) * B := Nat.mul_le_mul_left _ hprev
              omega
            exact (Nat.le_div_iff_mul_le hLn_pos).mpr hstep
          have h2 : ((Ln - 1) * Tn.getD i 0 + Ln - 1) / Ln ≤
              ((Ln - 1) * Tn.getD i 0 + (if i + β < n then (Sn.drop β).getD i 0 else 0) + Ln - 1) / Ln :=
            Nat.div_le_div_right (by omega)
          exact le_trans h1 h2
      omega

private theorem gsInitList180_mono (c : Nat) {k n : Nat} (hkn : k ≤ n) :
    let initK : List Nat := (List.range (k + 1)).map fun r => (r * (k - r) * c + 1) / 2
    let initN : List Nat := (List.range (n + 1)).map fun r => (r * (n - r) * c + 1) / 2
    ∀ r ≤ k, initK.getD r 0 ≤ initN.getD r 0 := by
  intro initK initN r hr
  have hk_get : initK.getD r 0 = (r * (k - r) * c + 1) / 2 := by
    dsimp only [initK]; rw [List.getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  have hn_get : initN.getD r 0 = (r * (n - r) * c + 1) / 2 := by
    dsimp only [initN]; rw [List.getD, List.getElem?_map, List.getElem?_range (by omega)]; rfl
  rw [hk_get, hn_get]
  exact Nat.div_le_div_right (Nat.add_le_add_right
    (Nat.mul_le_mul_right c (Nat.mul_le_mul_left r (by omega))) 1)

theorem gsIterUQ24_180_mono_k {k n β T : Nat} (hk : 2 ≤ k) (hkn : k ≤ n) (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180) :
    ∀ r ≤ k, (gsIterUQ24_180 k β T).getD r 0 ≤ (gsIterUQ24_180 n β T).getD r 0 := by
  unfold gsIterUQ24_180
  have haux : ∀ (t : Nat) (Sk Sn : List Nat),
      Sk.length = k + 1 → Sn.length = n + 1 → (∀ r ≤ k, Sk.getD r 0 ≤ Sn.getD r 0) →
      ∀ r ≤ k, (gsIterUQ24Aux180 k β t Sk).getD r 0 ≤ (gsIterUQ24Aux180 n β t Sn).getD r 0 := by
    intro t
    induction t with
    | zero => intro Sk Sn _ _ h r hr; exact h r hr
    | succ t' ih =>
      intro Sk Sn hlk hln hle r hr
      obtain ⟨hlk', hln', hle'⟩ := gsTourFast180_mono hk hkn hβ2 hβ180 hlk hln hle
      exact ih _ _ hlk' hln' hle' r hr
  exact haux T (gsInitList180 k) (gsInitList180 n) (by simp [gsInitList180])
    (by simp [gsInitList180]) (gsInitList180_mono LN_LLL_NAT hkn)

theorem gsTourFast180_sound {s b_prev : Nat} (hs : 2 ≤ s) (hb2 : 2 ≤ b_prev)
    {S : List Nat} (hS_len : S.length = s + 1)
    {g g' : Nat → ℝ}
    (hg_le : ∀ r ≤ s, g r ≤ (S.getD r 0 : ℝ) / (D24 : ℝ))
    (hg'_0 : g' 0 = 0) (hg'_s : g' s = 0)
    (hstep : ∀ i < s - 1,
      let L := min b_prev (s - i)
      g' (i + 1) ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i + (1 : ℝ) / (L : ℝ) * g (i + L) +
        ((lnGbCENat180 L + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ))
    (hgs : g s = 0) :
    ∀ r ≤ s, g' r ≤ ((gsTourFastAux180 s b_prev (s - 1) 0 0 (S.drop b_prev) [0]).getD r 0 : ℝ) / (D24 : ℝ) := by
  have hspec := gsTourFastAux180_spec s b_prev (s - 1) 0 0 (S.drop b_prev) [0] (by omega) rfl rfl
  obtain ⟨_, hout_s, hout_0, hout_rec⟩ := hspec
  set out := gsTourFastAux180 s b_prev (s - 1) 0 0 (S.drop b_prev) [0]
  have hd_pos : (0 : ℝ) < (D24 : ℝ) := by unfold D24; norm_num
  intro r hr
  induction r with
  | zero => rw [hg'_0, hout_0 0 (le_refl 0)]; simp
  | succ i ih =>
    by_cases his : i + 1 = s
    · subst his; rw [hg'_s, hout_s]; simp
    · have hi_lt : i < s - 1 := by omega
      have hrec := hout_rec i hi_lt
      simp only [Nat.zero_add] at hrec
      have hst := hstep i hi_lt
      set L := min b_prev (s - i)
      have hL_pos : 0 < L := by dsimp only [L]; omega
      have hL_R : (0 : ℝ) < (L : ℝ) := Nat.cast_pos.mpr hL_pos
      have hgi : g' i ≤ (out.getD i 0 : ℝ) / (D24 : ℝ) := ih (by omega)
      have hgtail : g (i + L) ≤ ((if i + b_prev < s then (S.drop b_prev).getD i 0 else 0 : Nat) : ℝ) / (D24 : ℝ) := by
        by_cases hlt : i + b_prev < s
        · simp only [hlt, ↓reduceIte]
          have hLeq : L = b_prev := by dsimp only [L]; omega
          have hget : (S.drop b_prev).getD i 0 = S.getD (i + b_prev) 0 := by
            simp [List.getD, List.getElem?_drop, Nat.add_comm]
          rw [hLeq, hget]; exact hg_le (i + b_prev) (by omega)
        · simp only [hlt, ↓reduceIte, Nat.cast_zero, zero_div]
          have hLeq : i + L = s := by dsimp only [L]; omega
          rw [hLeq, hgs]
      set sTail := if i + b_prev < s then (S.drop b_prev).getD i 0 else 0
      have hceil : (((L - 1 : Nat) : ℝ) * (out.getD i 0 : ℝ) + (sTail : ℝ)) / (L : ℝ) ≤
          ((((L - 1) * out.getD i 0 + sTail + L - 1) / L : Nat) : ℝ) := by
        rw [div_le_iff₀ hL_R]
        have hnat : (L - 1) * out.getD i 0 + sTail ≤ (((L - 1) * out.getD i 0 + sTail + L - 1) / L) * L := by
          have hdm := Nat.div_add_mod ((L - 1) * out.getD i 0 + sTail + L - 1) L
          have hmod := Nat.mod_lt ((L - 1) * out.getD i 0 + sTail + L - 1) hL_pos
          rw [Nat.mul_comm] at hdm; omega
        exact_mod_cast hnat
      have hcomb : ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i + (1 : ℝ) / (L : ℝ) * g (i + L) ≤
          ((((L - 1) * out.getD i 0 + sTail + L - 1) / L : Nat) : ℝ) / (D24 : ℝ) := by
        have hm1 : ((L - 1 : Nat) : ℝ) / (L : ℝ) * g' i ≤ ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((out.getD i 0 : ℝ) / (D24 : ℝ)) :=
          mul_le_mul_of_nonneg_left hgi (div_nonneg (Nat.cast_nonneg _) hL_R.le)
        have hm2 : (1 : ℝ) / (L : ℝ) * g (i + L) ≤ (1 : ℝ) / (L : ℝ) * ((sTail : ℝ) / (D24 : ℝ)) :=
          mul_le_mul_of_nonneg_left hgtail (div_nonneg zero_le_one hL_R.le)
        have hrew : ((L - 1 : Nat) : ℝ) / (L : ℝ) * ((out.getD i 0 : ℝ) / (D24 : ℝ)) +
            (1 : ℝ) / (L : ℝ) * ((sTail : ℝ) / (D24 : ℝ)) =
            ((((L - 1 : Nat) : ℝ) * (out.getD i 0 : ℝ) + (sTail : ℝ)) / (L : ℝ)) / (D24 : ℝ) := by ring
        have hdiv := div_le_div_of_nonneg_right hceil hd_pos.le
        linarith
      dsimp only at hst
      rw [hrec]; push_cast at hst ⊢
      rw [add_div] at hst
      rw [add_div, add_div]
      linarith

/-! ## Section 3: `W8Top34BlockHyp180` & Zero-Glue Bridge to `W8BinValid` and `W6Top34BlockHyp` -/

/-- Exact hypotheses for TOP-level `δ = 3/4` boundary `Dm-2HKZ` blocks up to `s ≤ 180`! -/
structure W8Top34BlockHyp180 (s b_prev m_split T_inner : Nat) (z : Nat → ℝ) : Prop where
  hs_pos : 2 ≤ s
  hs_le  : s ≤ 180
  hbp_ne : b_prev ≠ 2
  hm_bounds : 1 ≤ m_split ∧ m_split < s
  hprefix : ∀ r, 1 ≤ r → r < s →
    -(∑ j ∈ Finset.Ico 0 r, z j) ≤
      ((r : Int) * ((lnGbCENat180 r : Int) + EPS_TOP_Q24 - ((lnGbCENat180Lo s : Int) + EPS_TOP_LO_Q24)) : ℝ) / (D24 : ℝ)
  hsplit_U :
    ((s - m_split : Nat) : ℝ) * (∑ j ∈ Finset.Ico 0 m_split, z j) -
    (m_split : ℝ) * (∑ j ∈ Finset.Ico m_split s, z j) ≤
      ((s : Int) * ((gsIterUQ24 s b_prev T_inner).getD m_split 0 : Int) : ℝ) / (D24 : ℝ)
  hlovasz_lo : ∀ i < m_split - 1, z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)
  hlovasz_hi : ∀ i, m_split ≤ i → i < s - 1 → z i - z (i + 1) ≤ (LN_LOVASZ_Q24 : ℝ) / (D24 : ℝ)
  hce_lo : ∀ i < m_split - 1, ∀ k, 2 ≤ k → i + k ≤ m_split →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbCENat180 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hce_hi : ∀ i, m_split ≤ i → i < s - 1 → ∀ k, 2 ≤ k → i + k ≤ s →
    ((k - 1 : Nat) : ℝ) * z i - (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) ≤
      ((k : Int) * ((lnGbCENat180 k : Int) + EPS_FP_Q24) : ℝ) / (D24 : ℝ)
  hbdry34 : z (m_split - 1) - z m_split ≤ (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ)
  htop_sum : ∑ j ∈ Finset.Ico 0 s, z j = 0

/-- Convert `W8Top34BlockHyp180` directly to `W6Top34BlockHyp` whenever `s ≤ 160` (reusing ALL Wave-7 certs!). -/
theorem W8Top34BlockHyp180.toW6Top34 {s b_prev m_split T_inner : Nat} {z : Nat → ℝ}
    (hs160 : s ≤ 160) (hyp : W8Top34BlockHyp180 s b_prev m_split T_inner z) :
    W6Top34BlockHyp s b_prev m_split T_inner z where
  hs_pos := hyp.hs_pos
  hs_le := hs160
  hbp_ne := hyp.hbp_ne
  hm_bounds := hyp.hm_bounds
  hprefix := fun r hr1 hrs => by
    have h := hyp.hprefix r hr1 hrs
    rwa [lnGbCENat180_eq_160 (by omega), lnGbCENat180Lo_eq_160 hs160] at h
  hsplit_U := hyp.hsplit_U
  hlovasz_lo := hyp.hlovasz_lo
  hlovasz_hi := hyp.hlovasz_hi
  hce_lo := fun i hi k hk1 hk2 => by
    have h := hyp.hce_lo i hi k hk1 hk2
    have hms := hyp.hm_bounds.2
    rwa [lnGbCENat180_eq_160 (by omega)] at h
  hce_hi := fun i hi1 hi2 k hk1 hk2 => by
    have h := hyp.hce_hi i hi1 hi2 k hk1 hk2
    rwa [lnGbCENat180_eq_160 (by omega)] at h
  hbdry34 := hyp.hbdry34
  htop_sum := hyp.htop_sum

/-- Convert `W8Top34BlockHyp180` directly to `W8Dm2HkzHyp lnGbHiLit180 lnGbLoLit180`! -/
theorem W8Dm2HkzHyp.ofTop34_180 {s b_prev m T_inner : Nat} {z : Nat → ℝ}
    (hyp : W8Top34BlockHyp180 s b_prev m T_inner z) :
    W8Dm2HkzHyp lnGbHiLit180 lnGbLoLit180 s m LN_BDRY34_Q24 LN_LOVASZ_Q24
      0 0 ((gsIterUQ24 s b_prev T_inner).getD m 0 : Int) z where
  hm_ge := hyp.hm_bounds.1
  hm_lt := hyp.hm_bounds.2
  hprefix := fun r hr1 hrs => by
    have h := hyp.hprefix r hr1 hrs
    have h1 : lnGbHiLit180 r = lnGbCENat180 r := lnGbHiLit180_eq_all r
    rw [h1]; exact h
  hsplit_U := hyp.hsplit_U
  hlov_lo := hyp.hlovasz_lo
  hlov_hi := hyp.hlovasz_hi
  hce_lo := fun i hi k hk1 hk2 => by
    have h := hyp.hce_lo i hi k hk1 hk2
    rw [lnGbHiLit180_eq_all k]; exact h
  hce_hi := fun i hi1 hi2 k hk1 hk2 => by
    have h := hyp.hce_hi i hi1 hi2 k hk1 hk2
    rw [lnGbHiLit180_eq_all k]; exact h
  hbdry := hyp.hbdry34
  htot_lo := by rw [hyp.htop_sum]; simp
  htot_hi := by rw [hyp.htop_sum]; simp

/-- One-line lift from a merged full-range `W8BinValid` to the exact `Real.log (theta3 ...)` TOP bound! -/
theorem log_bound_of_w8_top34_180_bin {s b_prev m boundQ24 : Nat} {lo hi : Int} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 s b_prev m 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ))
    (hlo : lo ≤ prefLo16Of lnGbHiLit180 lnGbLoLit180 s 0 m)
    (hhi : q24ToQ16Ceil (((gsIterUQ24 s b_prev 25).getD m 0 : Int) + ceilDiv ((m : Int) * 0) (s : Int)) ≤ hi)
    (hbin : W8BinValid lnGbHiLit180 lnGbLoLit180 s m 0 1 boundQ24 LN_BDRY34_Q24 LN_LOVASZ_Q24 0 0
      ((gsIterUQ24 s b_prev 25).getD m 0 : Int) ((lnGbHiLit180 s + EPS_TOP_W8 : Nat) : Int) lo hi) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  have hlgs' : lgsR ≤ (((lnGbHiLit180 s + EPS_TOP_W8 : Nat) : Int) : ℝ) / (D24 : ℝ) := by
    rw [lnGbHiLit180_eq_all s]; simpa using hlgsHi
  obtain ⟨c, hc, _, hle⟩ := w8BinValid_global hyp.hm_bounds.1 hyp.hm_bounds.2
    (W8Dm2HkzHyp.ofTop34_180 hyp) hlgs' hlo hhi hbin
  have hico : Finset.Ico 0 s = Finset.range s := by ext x; simp [Finset.mem_range]
  rw [hico] at hle
  exact ⟨c, hc, hle⟩

#print axioms lnGbCENat180Lo_spec
#print axioms lnGbHiLit180_eq_all
#print axioms lnGbCENat180_mono
#print axioms gsIterUQ24_180_mono_k
#print axioms gsTourFast180_sound
#print axioms W8Top34BlockHyp180.toW6Top34
#print axioms log_bound_of_w8_top34_180_bin

end HermiteSVP.W8.Poly180
