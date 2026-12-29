import Submission.W6.W12Helpers
import Submission.W6.W14Top131_143Farkas
import Submission.W6.W14Top144_152
import Submission.W6.W14Top153_160
import Submission.W6.W14Top161_162
import Submission.W6.W12ATop163
import Submission.W6.W12ATop164
import Submission.W6.W12ATop165
import Submission.W6.W12ATop166
import Submission.W6.W12ATop167
import Submission.W6.W12ATop168

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W12.CertsTop168

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers

def w12TopEnumCapArr168 : Array Nat := #[
  58288063765680194278873667542705378468004010950136043216370014128450750,
  296843096129708408661271845606063619748300696369190626450324501959625900,
  172987613244266469798315340588365387424131114438800847278396290150850,
  1071574381102024100381325528154638867142074824112345263185871386198600,
  5339997603599370960554761656936918717692394047564535372268420446082625,
  22378528630360010661236658904911461500990797736944441023792794221708500,
  72244065638040711410854509809873840329576861052060065631139282309718000,
  196256422039437559215908700359072843414049082968537406362669431554131200,
  307164035924509952781212772813537644576301126633319469893086422634650,
  1015839439434700279382344477631141720946995250673096799581970444298500,
  6681620844582835416108379884634394647707951226797324491317925336973875,
  35955486389705031440168926258012788647662530467961441542615723206940000,
  163563898744043565538197774508727532506715733246677770318872136199416200,
  1112285698226331672858089640028923425934009871514828600017400,
  4867085812033093863356429360304327824817820058217626632738625,
  24402277493111016338442310273858210112628904569818112044337000,
  133189078146383089564372854489886122897480789561278825922377900,
  804900887363809855418559024353102448037881259899541426540372400,
  4876930788736360525706709794545088383714486809219632030601665050,
  31128417716829261391184120949062911439154545751066109086433011500,
  205453155948773087754486866154004354074208630629188243827965489500,
  1388893014386763311787987669077693750654725901989547760153777956700,
  9493135821079883653788537093349557254699018924616300750544762552250,
  68987533409861168819935632277413951670688436121638177774481397075900,
  491679389788543057821597333905705856173893631716419346029055228360375,
  3778305678578267550518744368479360201961642999200244177135375567373000,
  29017558894561394572227467936927180312148790537024585753971035648599700,
  229226883117326348429966710550527431304243462079761337799828043098471300,
  983162963868188233742721383277939713766961783113460812958926937749904175,
  604268881573276372797001964833075973838773008028647270104333954959184500,
  693966107110531766833843388841627722655108373977918939899351524596191375,
  1285277499455677348929881126192544501349091410538714790293611498647563600,
  1281387568376309333849663446069475248859206161040378699949858120891085350,
  1598583086218132592436771509871166249653406168743159516417703236147668750,
  1447176201002740241735486254274163414288468857688619801715754321998345200,
  1797270992951490650283497644591356701468598317171414108505295139336849900,
  1818507806484619031834341086897971450966564054218038388677304193567916800,
  1847485556416831123034935376094367326612204607556368533466926042485473850
]
def w12TopEnumCap168 (s : Nat) : Nat := w12TopEnumCapArr168.getD (s - 131) 0

theorem w12_top168_dw5_bound {s : Nat} (h1 : 131 ≤ s) (h2 : s ≤ 168) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 s 130 (s - 130) 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 1 z lgsR caps ∧
      w6EnumCyFn s caps.toFn ≤ w12TopEnumCap168 s := by
  if hle : s ≤ 149 then
    if hle : s ≤ 140 then
      if hle : s ≤ 135 then
        if hle : s ≤ 133 then
          if hle : s ≤ 132 then
            if hle : s ≤ 131 then
              have hs : s = 131 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s131 hyp hlgsHi
            else
              have hs : s = 132 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s132 hyp hlgsHi
          else
            have hs : s = 133 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s133 hyp hlgsHi
        else
          if hle : s ≤ 134 then
            have hs : s = 134 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s134 hyp hlgsHi
          else
            have hs : s = 135 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s135 hyp hlgsHi
      else
        if hle : s ≤ 138 then
          if hle : s ≤ 137 then
            if hle : s ≤ 136 then
              have hs : s = 136 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s136 hyp hlgsHi
            else
              have hs : s = 137 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s137 hyp hlgsHi
          else
            have hs : s = 138 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s138 hyp hlgsHi
        else
          if hle : s ≤ 139 then
            have hs : s = 139 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s139 hyp hlgsHi
          else
            have hs : s = 140 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s140 hyp hlgsHi
    else
      if hle : s ≤ 145 then
        if hle : s ≤ 143 then
          if hle : s ≤ 142 then
            if hle : s ≤ 141 then
              have hs : s = 141 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s141 hyp hlgsHi
            else
              have hs : s = 142 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s142 hyp hlgsHi
          else
            have hs : s = 143 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_143Farkas.w12a_top_dw5_s143 hyp hlgsHi
        else
          if hle : s ≤ 144 then
            have hs : s = 144 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top144_152.w12a_top_dw5_s144 hyp hlgsHi
          else
            have hs : s = 145 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top144_152.w12a_top_dw5_s145 hyp hlgsHi
      else
        if hle : s ≤ 147 then
          if hle : s ≤ 146 then
            have hs : s = 146 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top144_152.w12a_top_dw5_s146 hyp hlgsHi
          else
            have hs : s = 147 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top144_152.w12a_top_dw5_s147 hyp hlgsHi
        else
          if hle : s ≤ 148 then
            have hs : s = 148 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top144_152.w12a_top_dw5_s148 hyp hlgsHi
          else
            have hs : s = 149 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top144_152.w12a_top_dw5_s149 hyp hlgsHi
  else
    if hle : s ≤ 159 then
      if hle : s ≤ 154 then
        if hle : s ≤ 152 then
          if hle : s ≤ 151 then
            if hle : s ≤ 150 then
              have hs : s = 150 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top144_152.w12a_top_dw5_s150 hyp hlgsHi
            else
              have hs : s = 151 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top144_152.w12a_top_dw5_s151 hyp hlgsHi
          else
            have hs : s = 152 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top144_152.w12a_top_dw5_s152 hyp hlgsHi
        else
          if hle : s ≤ 153 then
            have hs : s = 153 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top153_160.w12a_top_dw5_s153 hyp hlgsHi
          else
            have hs : s = 154 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top153_160.w12a_top_dw5_s154 hyp hlgsHi
      else
        if hle : s ≤ 157 then
          if hle : s ≤ 156 then
            if hle : s ≤ 155 then
              have hs : s = 155 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top153_160.w12a_top_dw5_s155 hyp hlgsHi
            else
              have hs : s = 156 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top153_160.w12a_top_dw5_s156 hyp hlgsHi
          else
            have hs : s = 157 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top153_160.w12a_top_dw5_s157 hyp hlgsHi
        else
          if hle : s ≤ 158 then
            have hs : s = 158 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top153_160.w12a_top_dw5_s158 hyp hlgsHi
          else
            have hs : s = 159 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top153_160.w12a_top_dw5_s159 hyp hlgsHi
    else
      if hle : s ≤ 164 then
        if hle : s ≤ 162 then
          if hle : s ≤ 161 then
            if hle : s ≤ 160 then
              have hs : s = 160 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top153_160.w12a_top_dw5_s160 hyp hlgsHi
            else
              have hs : s = 161 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top161_162.w12a_top_dw5_s161 hyp hlgsHi
          else
            have hs : s = 162 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top161_162.w12a_top_dw5_s162 hyp hlgsHi
        else
          if hle : s ≤ 163 then
            have hs : s = 163 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop163.w12a_top_dw5_s163 hyp hlgsHi
          else
            have hs : s = 164 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop164.w12a_top_dw5_s164 hyp hlgsHi
      else
        if hle : s ≤ 166 then
          if hle : s ≤ 165 then
            have hs : s = 165 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop165.w12a_top_dw5_s165 hyp hlgsHi
          else
            have hs : s = 166 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop166.w12a_top_dw5_s166 hyp hlgsHi
        else
          if hle : s ≤ 167 then
            have hs : s = 167 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop167.w12a_top_dw5_s167 hyp hlgsHi
          else
            have hs : s = 168 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop168.w12a_top_dw5_s168 hyp hlgsHi

end HermiteSVP.W12.CertsTop168
