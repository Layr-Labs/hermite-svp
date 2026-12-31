import Submission.FenchelADR
import Submission.BkzMath.CohnElkiesBounds160

/-!
# Pure-`match` `FullSD-160` Tables & `FenchelADR` Soundness Wrapper (`FPSlideDualCut160`)

Provides `O(log d)` pure-`match` `lnGb160Match` (matching `lnGbCENat160` for `2 ≤ d ≤ 160`) and
`lnClamp160Match` (`2 ≤ d ≤ 160`), plus `FullSDProfile160` and `fenchelADRBundle160_to_provider_fast`
reusing `FenchelADR.fenchelADRBundle_sound` directly with `isFullSD = true`.

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 65536
set_option maxHeartbeats 4000000

namespace HermiteSVP.Gen.FPSlideDualCut160

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Gen.FenchelADR

def lnGb160Match (d : Nat) : Nat :=
  match Nat.ble 2 d && Nat.ble d 160 with
  | true => (match Nat.ble d 81 with | true => (match Nat.ble d 41 with | true => (match Nat.ble d 21 with | true => (match Nat.ble d 11 with | true => (match Nat.ble d 6 with | true => (match Nat.ble d 4 with | true => (match Nat.ble d 3 with | true => (match Nat.ble d 2 with | true => 2455038 | false => 4479640) | false => 6242825) | false => (match Nat.ble d 5 with | true => 7804207 | false => 9204193)) | false => (match Nat.ble d 9 with | true => (match Nat.ble d 8 with | true => (match Nat.ble d 7 with | true => 10476455 | false => 11642078) | false => 12718907) | false => (match Nat.ble d 10 with | true => 13720184 | false => 14649857))) | false => (match Nat.ble d 16 with | true => (match Nat.ble d 14 with | true => (match Nat.ble d 13 with | true => (match Nat.ble d 12 with | true => 15527384 | false => 16355020) | false => 17138787) | false => (match Nat.ble d 15 with | true => 17882889 | false => 18591397)) | false => (match Nat.ble d 19 with | true => (match Nat.ble d 18 with | true => (match Nat.ble d 17 with | true => 19268054 | false => 19915660) | false => 20522762) | false => (match Nat.ble d 20 with | true => 21117145 | false => 21689163)))) | false => (match Nat.ble d 31 with | true => (match Nat.ble d 26 with | true => (match Nat.ble d 24 with | true => (match Nat.ble d 23 with | true => (match Nat.ble d 22 with | true => 22241115 | false => 22773458) | false => 23288631) | false => (match Nat.ble d 25 with | true => 23787034 | false => 24270030)) | false => (match Nat.ble d 29 with | true => (match Nat.ble d 28 with | true => (match Nat.ble d 27 with | true => 24738779 | false => 25194078) | false => 25612432) | false => (match Nat.ble d 30 with | true => 26043431 | false => 26458229))) | false => (match Nat.ble d 36 with | true => (match Nat.ble d 34 with | true => (match Nat.ble d 33 with | true => (match Nat.ble d 32 with | true => 26864643 | false => 27261246) | false => 27648302) | false => (match Nat.ble d 35 with | true => 28029881 | false => 28398992)) | false => (match Nat.ble d 39 with | true => (match Nat.ble d 38 with | true => (match Nat.ble d 37 with | true => 28756440 | false => 29110012) | false => 29454403) | false => (match Nat.ble d 40 with | true => 29781491 | false => 30139911))))) | false => (match Nat.ble d 61 with | true => (match Nat.ble d 51 with | true => (match Nat.ble d 46 with | true => (match Nat.ble d 44 with | true => (match Nat.ble d 43 with | true => (match Nat.ble d 42 with | true => 30435114 | false => 30775316) | false => 31065647) | false => (match Nat.ble d 45 with | true => 31390866 | false => 31688217)) | false => (match Nat.ble d 49 with | true => (match Nat.ble d 48 with | true => (match Nat.ble d 47 with | true => 31968315 | false => 32296760) | false => 32568478) | false => (match Nat.ble d 50 with | true => 32819765 | false => 33100574))) | false => (match Nat.ble d 56 with | true => (match Nat.ble d 54 with | true => (match Nat.ble d 53 with | true => (match Nat.ble d 52 with | true => 33376760 | false => 33648451) | false => 33893710) | false => (match Nat.ble d 55 with | true => 34157243 | false => 34416680)) | false => (match Nat.ble d 59 with | true => (match Nat.ble d 58 with | true => (match Nat.ble d 57 with | true => 34672188 | false => 34923862) | false => 35151268) | false => (match Nat.ble d 60 with | true => 35395910 | false => 35637036)))) | false => (match Nat.ble d 71 with | true => (match Nat.ble d 66 with | true => (match Nat.ble d 64 with | true => (match Nat.ble d 63 with | true => (match Nat.ble d 62 with | true => 35874725 | false => 36109114) | false => 36321127) | false => (match Nat.ble d 65 with | true => 36492610 | false => 36718582)) | false => (match Nat.ble d 69 with | true => (match Nat.ble d 68 with | true => (match Nat.ble d 67 with | true => 36923077 | false => 37143343) | false => 37360774) | false => (match Nat.ble d 70 with | true => 37557635 | false => 37769796))) | false => (match Nat.ble d 76 with | true => (match Nat.ble d 74 with | true => (match Nat.ble d 73 with | true => (match Nat.ble d 72 with | true => 37979290 | false => 38186218) | false => 38373681) | false => (match Nat.ble d 75 with | true => 38575814 | false => 38775557)) | false => (match Nat.ble d 79 with | true => (match Nat.ble d 78 with | true => (match Nat.ble d 77 with | true => 38972950 | false => 39168032) | false => 39360887) | false => (match Nat.ble d 80 with | true => 39551536 | false => 39646069)))))) | false => (match Nat.ble d 121 with | true => (match Nat.ble d 101 with | true => (match Nat.ble d 91 with | true => (match Nat.ble d 86 with | true => (match Nat.ble d 84 with | true => (match Nat.ble d 83 with | true => (match Nat.ble d 82 with | true => 39833523 | false => 40018920) | false => 40187083) | false => (match Nat.ble d 85 with | true => 40368636 | false => 40548230)) | false => (match Nat.ble d 89 with | true => (match Nat.ble d 88 with | true => (match Nat.ble d 87 with | true => 40711197 | false => 40887195) | false => 41075789) | false => (match Nat.ble d 90 with | true => 41248024 | false => 41432628))) | false => (match Nat.ble d 96 with | true => (match Nat.ble d 94 with | true => (match Nat.ble d 93 with | true => (match Nat.ble d 92 with | true => 41573262 | false => 41740491) | false => 41906055) | false => (match Nat.ble d 95 with | true => 42083611 | false => 42218915)) | false => (match Nat.ble d 99 with | true => (match Nat.ble d 98 with | true => (match Nat.ble d 97 with | true => 42218915 | false => 42218915) | false => 42346456) | false => (match Nat.ble d 100 with | true => 42492933 | false => 42638142)))) | false => (match Nat.ble d 111 with | true => (match Nat.ble d 106 with | true => (match Nat.ble d 104 with | true => (match Nat.ble d 103 with | true => (match Nat.ble d 102 with | true => 42782092 | false => 42924831) | false => 43072779) | false => (match Nat.ble d 105 with | true => 43213077 | false => 43352199)) | false => (match Nat.ble d 109 with | true => (match Nat.ble d 108 with | true => (match Nat.ble d 107 with | true => 43490189 | false => 43627053) | false => 43768951) | false => (match Nat.ble d 110 with | true => 43903570 | false => 44037117))) | false => (match Nat.ble d 116 with | true => (match Nat.ble d 114 with | true => (match Nat.ble d 113 with | true => (match Nat.ble d 112 with | true => 44169610 | false => 44301065) | false => 44431498) | false => (match Nat.ble d 115 with | true => 44566781 | false => 44695172)) | false => (match Nat.ble d 119 with | true => (match Nat.ble d 118 with | true => (match Nat.ble d 117 with | true => 44822589 | false => 44949046) | false => 45074557) | false => (match Nat.ble d 120 with | true => 45199136 | false => 45322797))))) | false => (match Nat.ble d 141 with | true => (match Nat.ble d 131 with | true => (match Nat.ble d 126 with | true => (match Nat.ble d 124 with | true => (match Nat.ble d 123 with | true => (match Nat.ble d 122 with | true => 45445553 | false => 45649998) | false => 45682917) | false => (match Nat.ble d 125 with | true => 45808514 | false => 45933188)) | false => (match Nat.ble d 129 with | true => (match Nat.ble d 128 with | true => (match Nat.ble d 127 with | true => 46067653 | false => 46185088) | false => 46291156) | false => (match Nat.ble d 130 with | true => 46407052 | false => 46522144))) | false => (match Nat.ble d 136 with | true => (match Nat.ble d 134 with | true => (match Nat.ble d 133 with | true => (match Nat.ble d 132 with | true => 46641646 | false => 46760293) | false => 46873005) | false => (match Nat.ble d 135 with | true => 46984965 | false => 47101218)) | false => (match Nat.ble d 139 with | true => (match Nat.ble d 138 with | true => (match Nat.ble d 137 with | true => 47216670 | false => 47331344) | false => 47445230) | false => (match Nat.ble d 140 with | true => 47558348 | false => 47660974)))) | false => (match Nat.ble d 151 with | true => (match Nat.ble d 146 with | true => (match Nat.ble d 144 with | true => (match Nat.ble d 143 with | true => (match Nat.ble d 142 with | true => 47772652 | false => 47888395) | false => 47998584) | false => (match Nat.ble d 145 with | true => 48074801 | false => 48174326)) | false => (match Nat.ble d 149 with | true => (match Nat.ble d 148 with | true => (match Nat.ble d 147 with | true => 48277958 | false => 48376281) | false => 48492591) | false => (match Nat.ble d 150 with | true => 48603499 | false => 48695360))) | false => (match Nat.ble d 156 with | true => (match Nat.ble d 154 with | true => (match Nat.ble d 153 with | true => (match Nat.ble d 152 with | true => 48795834 | false => 48904762) | false => 49008487) | false => (match Nat.ble d 155 with | true => 49107108 | false => 49205154)) | false => (match Nat.ble d 158 with | true => (match Nat.ble d 157 with | true => 49302630 | false => 49399543) | false => (match Nat.ble d 159 with | true => 49500263 | false => 49596045)))))))
  | false => 0

private theorem lnGb160Match_all :
    (List.range 161).all (fun d => if 2 ≤ d then Nat.beq (lnGb160Match d) (lnGbCENat160 d) else true) = true := by
  decide

theorem lnGb160Match_eq {d : Nat} (hd2 : 2 ≤ d) (hd160 : d ≤ 160) :
    lnGb160Match d = lnGbCENat160 d := by
  have h := List.all_eq_true.mp lnGb160Match_all d (List.mem_range.mpr (by omega))
  simp only [hd2, ↓reduceIte] at h
  exact Nat.eq_of_beq_eq_true h

def ceGammaNum160Cut (m : Nat) : Nat :=
  if m < 9 then 147 * m + 916
  else if m < 19 then 132 * m + 1031
  else if m < 41 then 124 * m + 1181
  else if m < 85 then 120 * m + 1357
  else 125 * m + 890

def lnClamp160Match (d : Nat) : Nat :=
  match Nat.ble 2 d && Nat.ble d 160 with
  | true => (match Nat.ble d 81 with | true => (match Nat.ble d 41 with | true => (match Nat.ble d 21 with | true => (match Nat.ble d 11 with | true => (match Nat.ble d 6 with | true => (match Nat.ble d 4 with | true => (match Nat.ble d 3 with | true => (match Nat.ble d 2 with | true => 2883859 | false => 4807468) | false => 6533036) | false => (match Nat.ble d 5 with | true => 8097560 | false => 9528552)) | false => (match Nat.ble d 9 with | true => (match Nat.ble d 8 with | true => (match Nat.ble d 7 with | true => 10847024 | false => 12069388) | false => 13058172) | false => (match Nat.ble d 10 with | true => 14027629 | false => 14944113))) | false => (match Nat.ble d 16 with | true => (match Nat.ble d 14 with | true => (match Nat.ble d 13 with | true => (match Nat.ble d 12 with | true => 15813116 | false => 16639315) | false => 17426731) | false => (match Nat.ble d 15 with | true => 18178841 | false => 18898676)) | false => (match Nat.ble d 19 with | true => (match Nat.ble d 18 with | true => (match Nat.ble d 17 with | true => 19588893 | false => 20251833) | false => 20880086) | false => (match Nat.ble d 20 with | true => 21458187 | false => 22017029)))) | false => (match Nat.ble d 31 with | true => (match Nat.ble d 26 with | true => (match Nat.ble d 24 with | true => (match Nat.ble d 23 with | true => (match Nat.ble d 22 with | true => 22557855 | false => 23081790) | false => 23589858) | false => (match Nat.ble d 25 with | true => 24082991 | false => 24562042)) | false => (match Nat.ble d 29 with | true => (match Nat.ble d 28 with | true => (match Nat.ble d 27 with | true => 25027794 | false => 25480965) | false => 25922216) | false => (match Nat.ble d 30 with | true => 26352160 | false => 26771360))) | false => (match Nat.ble d 36 with | true => (match Nat.ble d 34 with | true => (match Nat.ble d 33 with | true => (match Nat.ble d 32 with | true => 27180341 | false => 27579589) | false => 27969557) | false => (match Nat.ble d 35 with | true => 28350666 | false => 28723310)) | false => (match Nat.ble d 39 with | true => (match Nat.ble d 38 with | true => (match Nat.ble d 37 with | true => 29087857 | false => 29444651) | false => 29794015) | false => (match Nat.ble d 40 with | true => 30136252 | false => 30503753))))) | false => (match Nat.ble d 61 with | true => (match Nat.ble d 51 with | true => (match Nat.ble d 46 with | true => (match Nat.ble d 44 with | true => (match Nat.ble d 43 with | true => (match Nat.ble d 42 with | true => 30821465 | false => 31133272) | false => 31439391) | false => (match Nat.ble d 45 with | true => 31740024 | false => 32035364)) | false => (match Nat.ble d 49 with | true => (match Nat.ble d 48 with | true => (match Nat.ble d 47 with | true => 32325596 | false => 32610892) | false => 32891419) | false => (match Nat.ble d 50 with | true => 33167331 | false => 33438780))) | false => (match Nat.ble d 56 with | true => (match Nat.ble d 54 with | true => (match Nat.ble d 53 with | true => (match Nat.ble d 52 with | true => 33705907 | false => 33968847) | false => 34227731) | false => (match Nat.ble d 55 with | true => 34482680 | false => 34733813)) | false => (match Nat.ble d 59 with | true => (match Nat.ble d 58 with | true => (match Nat.ble d 57 with | true => 34981243 | false => 35225076) | false => 35465417) | false => (match Nat.ble d 60 with | true => 35702364 | false => 35936011)))) | false => (match Nat.ble d 71 with | true => (match Nat.ble d 66 with | true => (match Nat.ble d 64 with | true => (match Nat.ble d 63 with | true => (match Nat.ble d 62 with | true => 36166449 | false => 36393765) | false => 36618042) | false => (match Nat.ble d 65 with | true => 36839361 | false => 37057799)) | false => (match Nat.ble d 69 with | true => (match Nat.ble d 68 with | true => (match Nat.ble d 67 with | true => 37273429 | false => 37486323) | false => 37696550) | false => (match Nat.ble d 70 with | true => 37904176 | false => 38109263))) | false => (match Nat.ble d 76 with | true => (match Nat.ble d 74 with | true => (match Nat.ble d 73 with | true => (match Nat.ble d 72 with | true => 38311874 | false => 38512067) | false => 38709900) | false => (match Nat.ble d 75 with | true => 38905428 | false => 39098703)) | false => (match Nat.ble d 79 with | true => (match Nat.ble d 78 with | true => (match Nat.ble d 77 with | true => 39289777 | false => 39478700) | false => 39665520) | false => (match Nat.ble d 80 with | true => 39850282 | false => 40033031)))))) | false => (match Nat.ble d 121 with | true => (match Nat.ble d 101 with | true => (match Nat.ble d 91 with | true => (match Nat.ble d 86 with | true => (match Nat.ble d 84 with | true => (match Nat.ble d 83 with | true => (match Nat.ble d 82 with | true => 40213812 | false => 40392666) | false => 40569633) | false => (match Nat.ble d 85 with | true => 40683669 | false => 40864818)) | false => (match Nat.ble d 89 with | true => (match Nat.ble d 88 with | true => (match Nat.ble d 87 with | true => 41044033 | false => 41221353) | false => 41396819) | false => (match Nat.ble d 90 with | true => 41570469 | false => 41742340))) | false => (match Nat.ble d 96 with | true => (match Nat.ble d 94 with | true => (match Nat.ble d 93 with | true => (match Nat.ble d 92 with | true => 41912469 | false => 42080890) | false => 42247637) | false => (match Nat.ble d 95 with | true => 42412744 | false => 42576242)) | false => (match Nat.ble d 99 with | true => (match Nat.ble d 98 with | true => (match Nat.ble d 97 with | true => 42738162 | false => 42898534) | false => 43057389) | false => (match Nat.ble d 100 with | true => 43214753 | false => 43370655)))) | false => (match Nat.ble d 111 with | true => (match Nat.ble d 106 with | true => (match Nat.ble d 104 with | true => (match Nat.ble d 103 with | true => (match Nat.ble d 102 with | true => 43525123 | false => 43678181) | false => 43829856) | false => (match Nat.ble d 105 with | true => 43980172 | false => 44129153)) | false => (match Nat.ble d 109 with | true => (match Nat.ble d 108 with | true => (match Nat.ble d 107 with | true => 44276824 | false => 44423206) | false => 44568322) | false => (match Nat.ble d 110 with | true => 44712194 | false => 44854843))) | false => (match Nat.ble d 116 with | true => (match Nat.ble d 114 with | true => (match Nat.ble d 113 with | true => (match Nat.ble d 112 with | true => 44996290 | false => 45136554) | false => 45275655) | false => (match Nat.ble d 115 with | true => 45413613 | false => 45550446)) | false => (match Nat.ble d 119 with | true => (match Nat.ble d 118 with | true => (match Nat.ble d 117 with | true => 45686172 | false => 45820810) | false => 45954375) | false => (match Nat.ble d 120 with | true => 46086886 | false => 46218359))))) | false => (match Nat.ble d 141 with | true => (match Nat.ble d 131 with | true => (match Nat.ble d 126 with | true => (match Nat.ble d 124 with | true => (match Nat.ble d 123 with | true => (match Nat.ble d 122 with | true => 46348809 | false => 46478254) | false => 46606707) | false => (match Nat.ble d 125 with | true => 46734185 | false => 46860701)) | false => (match Nat.ble d 129 with | true => (match Nat.ble d 128 with | true => (match Nat.ble d 127 with | true => 46986271 | false => 47110909) | false => 47234627) | false => (match Nat.ble d 130 with | true => 47357440 | false => 47479360))) | false => (match Nat.ble d 136 with | true => (match Nat.ble d 134 with | true => (match Nat.ble d 133 with | true => (match Nat.ble d 132 with | true => 47600402 | false => 47720576) | false => 47839896) | false => (match Nat.ble d 135 with | true => 47958374 | false => 48076021)) | false => (match Nat.ble d 139 with | true => (match Nat.ble d 138 with | true => (match Nat.ble d 137 with | true => 48192849 | false => 48308869) | false => 48424093) | false => (match Nat.ble d 140 with | true => 48538531 | false => 48652193)))) | false => (match Nat.ble d 151 with | true => (match Nat.ble d 146 with | true => (match Nat.ble d 144 with | true => (match Nat.ble d 143 with | true => (match Nat.ble d 142 with | true => 48765092 | false => 48877235) | false => 48988635) | false => (match Nat.ble d 145 with | true => 49099299 | false => 49209239)) | false => (match Nat.ble d 149 with | true => (match Nat.ble d 148 with | true => (match Nat.ble d 147 with | true => 49318463 | false => 49426981) | false => 49534802) | false => (match Nat.ble d 150 with | true => 49641935 | false => 49748387))) | false => (match Nat.ble d 156 with | true => (match Nat.ble d 154 with | true => (match Nat.ble d 153 with | true => (match Nat.ble d 152 with | true => 49854169 | false => 49959289) | false => 50063754) | false => (match Nat.ble d 155 with | true => 50167572 | false => 50270753)) | false => (match Nat.ble d 158 with | true => (match Nat.ble d 157 with | true => 50373303 | false => 50475230) | false => (match Nat.ble d 159 with | true => 50576542 | false => 50677246)))))))
  | false => 0

private def expLower6NumCL160 (n : Nat) : Nat :=
  let d := 67108864
  720 * d ^ 6 + 720 * n * d ^ 5 + 360 * n ^ 2 * d ^ 4 + 120 * n ^ 3 * d ^ 3 +
    30 * n ^ 4 * d ^ 2 + 6 * n ^ 5 * d + n ^ 6

private def expLower6DenCL160 : Nat := 720 * 67108864 ^ 6

private theorem expLower6CL160_eq (n : Nat) :
    ((expLower6NumCL160 n : Rat) / (expLower6DenCL160 : Rat)) = expLowerRat 7 ((n : Rat) / 67108864) := by
  unfold expLower6NumCL160 expLower6DenCL160 expLowerRat
  simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, Nat.factorial]
  push_cast
  ring

private def lnClamp160Check (m : Nat) : Bool :=
  if 2 ≤ m ∧ m ≤ 160 then
    decide (ceGammaNum160Cut m * 1005 * expLower6DenCL160 ^ 4 ≤ 1024000 * expLower6NumCL160 (lnClamp160Match m) ^ 4)
  else true

private theorem lnClamp160Check_all : (List.range 161).all lnClamp160Check = true := by decide

theorem lnClamp160Match_spec {m : Nat} (hm2 : 2 ≤ m) (hm160 : m ≤ 160) :
    Real.log ((((ceGammaNum160Cut m : Nat) : ℝ) / 1024) * ((1005 : ℝ) / 1000)) ≤
      (lnClamp160Match m : ℝ) / 16777216 := by
  have hchk := List.all_eq_true.mp lnClamp160Check_all m (List.mem_range.mpr (by omega))
  unfold lnClamp160Check at hchk
  have hcond : 2 ≤ m ∧ m ≤ 160 := ⟨hm2, hm160⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : ceGammaNum160Cut m * 1005 * expLower6DenCL160 ^ 4 ≤ 1024000 * expLower6NumCL160 (lnClamp160Match m) ^ 4 :=
    of_decide_eq_true hchk
  have hQ : (((ceGammaNum160Cut m : Nat) : Rat) * 1005) / 1024000 ≤
      (expLowerRat 7 ((lnClamp160Match m : Rat) / 67108864)) ^ 4 := by
    rw [← expLower6CL160_eq, div_pow]
    have hden_pos : (0 : Rat) < (expLower6DenCL160 : Rat) ^ 4 := by
      unfold expLower6DenCL160; positivity
    rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 1024000) hden_pos, mul_comm _ (1024000 : Rat)]
    exact_mod_cast hnat
  have hy_nn : (0 : Rat) ≤ (lnClamp160Match m : Rat) / 67108864 := by positivity
  have hlow := expLowerRat_le_exp hy_nn 7
  have hlow_nn : (0 : ℝ) ≤ (expLowerRat 7 ((lnClamp160Match m : Rat) / 67108864) : ℝ) := by
    rw [← expLower6CL160_eq]; positivity
  have hpow : ((expLowerRat 7 ((lnClamp160Match m : Rat) / 67108864) : ℝ)) ^ 4 ≤
      (Real.exp (((lnClamp160Match m : Rat) / 67108864 : Rat) : ℝ)) ^ 4 :=
    pow_le_pow_left₀ hlow_nn hlow 4
  have hexp4 : (Real.exp (((lnClamp160Match m : Rat) / 67108864 : Rat) : ℝ)) ^ 4 =
      Real.exp ((lnClamp160Match m : ℝ) / 16777216) := by
    rw [← Real.exp_nat_mul]; congr 1; push_cast; ring
  have hQR : ((((ceGammaNum160Cut m : Nat) : ℝ) / 1024) * ((1005 : ℝ) / 1000)) ≤
      ((expLowerRat 7 ((lnClamp160Match m : Rat) / 67108864) : ℝ)) ^ 4 := by
    have hc := (Rat.cast_le (K := ℝ)).mpr hQ
    rw [Rat.cast_pow, Rat.cast_div, Rat.cast_mul, Rat.cast_natCast] at hc
    have hcast : ((((ceGammaNum160Cut m : Nat) : ℝ) / 1024) * ((1005 : ℝ) / 1000)) =
        (((ceGammaNum160Cut m : Nat) : ℝ) * (1005 : ℝ)) / (1024000 : ℝ) := by ring
    rw [hcast]; simpa using hc
  have hpos : (0 : ℝ) < ((((ceGammaNum160Cut m : Nat) : ℝ) / 1024) * ((1005 : ℝ) / 1000)) := by
    unfold ceGammaNum160Cut; split_ifs <;> positivity
  exact (Real.log_le_iff_le_exp hpos).mpr (hQR.trans (hpow.trans hexp4.le))

private def ceGammaNum160GeCheck (m : Nat) : Bool :=
  if 2 ≤ m ∧ m ≤ 160 then decide (gammaBarCENum160 m * 1024 ≤ ceGammaNum160Cut m * 100000) else true

private theorem ceGammaNum160GeCheck_all : (List.range 161).all ceGammaNum160GeCheck = true := by decide

theorem gammaBarRatCE160_le_ceGammaNum160Cut {m : Nat} (hm2 : 2 ≤ m) (hm160 : m ≤ 160) :
    gammaBarRatCE160 m ≤ (ceGammaNum160Cut m : Rat) / 1024 := by
  have hchk := List.all_eq_true.mp ceGammaNum160GeCheck_all m (List.mem_range.mpr (by omega))
  unfold ceGammaNum160GeCheck at hchk
  have hcond : 2 ≤ m ∧ m ≤ 160 := ⟨hm2, hm160⟩
  simp only [hcond, and_self, ↓reduceIte] at hchk
  have hnat : gammaBarCENum160 m * 1024 ≤ ceGammaNum160Cut m * 100000 := of_decide_eq_true hchk
  unfold gammaBarRatCE160
  rw [div_le_div_iff₀ (by norm_num : (0 : Rat) < 100000) (by norm_num : (0 : Rat) < 1024)]
  exact_mod_cast hnat

theorem fenchelADRBundle160_to_provider_fast {s β₁ pbCap lllNat slackNat nodeCap : Nat}
    (b : FenchelADRBundle)
    (hchk : checkFenchelADRBundle s β₁ pbCap lllNat slackNat nodeCap lnGb160Match lnClamp160Match true b = true)
    {gsRatio : Nat → ℝ} (hpos : ∀ j < s, 0 < gsRatio j)
    (hprof : PolyProfile s β₁ pbCap lllNat slackNat 83886080 lnGb160Match lnClamp160Match true (fun j => Real.log (gsRatio j))) :
    (∃ ch : ChernoffProfile s gsRatio, ch.nodeUB ≤ nodeCap ∧ 1 ≤ ch.c ∧ ch.c ≤ 50 ∧ ch.fZ 0 ≤ 3) ∧
    (∀ j < s, (1 : ℝ) / 122 ^ 2 ≤ gsRatio j) :=
  fenchelADRBundle_sound b hchk hpos hprof

end HermiteSVP.Gen.FPSlideDualCut160
