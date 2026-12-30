import Submission.W6.W12Helpers
import Submission.W6.W14Top131_145Farkas
import Submission.W6.W14Top146_154
import Submission.W6.W14Top155_161
import Submission.W6.W12ATop162
import Submission.W6.W12ATop163
import Submission.W6.W12ATop164
import Submission.W6.W12ATop165
import Submission.W6.W12ATop166
import Submission.W6.W12ATop167
import Submission.W6.W12ATop168
import Submission.W6.W12ATop169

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
  610226105383670993015075315281672544640989478686316560042536785154018700,
  2393739514284748292742563050108470733629023713109084307236618708305796000,
  17034287141894848793803877060470730360507400098000266739116500,
  94943655590593342163428897157256278639245877814567006605166425,
  579476613733370543452371388557232491532888325809920595554289700,
  3610019263208373310798944658454889407151049677781548604101033925,
  23354849728550713447102200907470143693349807099135265675342133000,
  157616273122958419337205362235317447574984884980731335282788860125,
  1105123523913915991506210738640315322651364178638300389878098171100,
  7722919148340108731630455407114487596358935140298451323762500462450,
  56375560917707854592411807154343815770865995765158564174101950179700,
  418954209967029759918156051139061314690083658859256623824756112638000,
  3185730607081453610812527593806158059153970621818205411540160800714500,
  25311857235491361628031895423920156323117256975070041256196907969433725,
  211015584148616484248340701220032957214690237285134673779477132654526800,
  1713387113044519801448439050499039054676127668270411921803818563471128650,
  1660516014215549096150578836704629489310155799071634182560422186933447000,
  1847143501223266561542672837339342632292538249911228047011627715669778000,
  1645167345983232438529992935884362245940235471271406321556555977581828100,
  2632824170916394364379892123939260936090020124642127229933270473045649250,
  2637991229736994667842680335495622375303463103450701932501448363626955400,
  3332869047269975129870169991626491860813962395002788517941360526095820200,
  3660102345811344414869047890964301153882672871769151503724279813624908500,
  2725890301684137834826565314520232619681074098586303275331011684061734750,
  3779501235518355278141227782812875956911450334921507514678429371533229500,
  3770997652527552667072871669307032853271069699286217418485374205992065500
]
def w12TopEnumCap168 (s : Nat) : Nat := w12TopEnumCapArr168.getD (s - 131) 0

theorem w12_top168_dw5_bound {s : Nat} (h1 : 131 ≤ s) (h2 : s ≤ 169) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 s 130 (s - 130) 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 1 z lgsR caps ∧
      w6EnumCyFn s caps.toFn ≤ w12TopEnumCap168 s := by
  if hle : s ≤ 150 then
    if hle : s ≤ 140 then
      if hle : s ≤ 135 then
        if hle : s ≤ 133 then
          if hle : s ≤ 132 then
            if hle : s ≤ 131 then
              have hs : s = 131 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s131 hyp hlgsHi
            else
              have hs : s = 132 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s132 hyp hlgsHi
          else
            have hs : s = 133 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s133 hyp hlgsHi
        else
          if hle : s ≤ 134 then
            have hs : s = 134 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s134 hyp hlgsHi
          else
            have hs : s = 135 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s135 hyp hlgsHi
      else
        if hle : s ≤ 138 then
          if hle : s ≤ 137 then
            if hle : s ≤ 136 then
              have hs : s = 136 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s136 hyp hlgsHi
            else
              have hs : s = 137 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s137 hyp hlgsHi
          else
            have hs : s = 138 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s138 hyp hlgsHi
        else
          if hle : s ≤ 139 then
            have hs : s = 139 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s139 hyp hlgsHi
          else
            have hs : s = 140 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s140 hyp hlgsHi
    else
      if hle : s ≤ 145 then
        if hle : s ≤ 143 then
          if hle : s ≤ 142 then
            if hle : s ≤ 141 then
              have hs : s = 141 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s141 hyp hlgsHi
            else
              have hs : s = 142 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s142 hyp hlgsHi
          else
            have hs : s = 143 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s143 hyp hlgsHi
        else
          if hle : s ≤ 144 then
            have hs : s = 144 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s144 hyp hlgsHi
          else
            have hs : s = 145 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top131_145Farkas.w12a_top_dw5_s145 hyp hlgsHi
      else
        if hle : s ≤ 148 then
          if hle : s ≤ 147 then
            if hle : s ≤ 146 then
              have hs : s = 146 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top146_154.w12a_top_dw5_s146 hyp hlgsHi
            else
              have hs : s = 147 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top146_154.w12a_top_dw5_s147 hyp hlgsHi
          else
            have hs : s = 148 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top146_154.w12a_top_dw5_s148 hyp hlgsHi
        else
          if hle : s ≤ 149 then
            have hs : s = 149 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top146_154.w12a_top_dw5_s149 hyp hlgsHi
          else
            have hs : s = 150 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top146_154.w12a_top_dw5_s150 hyp hlgsHi
  else
    if hle : s ≤ 160 then
      if hle : s ≤ 155 then
        if hle : s ≤ 153 then
          if hle : s ≤ 152 then
            if hle : s ≤ 151 then
              have hs : s = 151 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top146_154.w12a_top_dw5_s151 hyp hlgsHi
            else
              have hs : s = 152 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top146_154.w12a_top_dw5_s152 hyp hlgsHi
          else
            have hs : s = 153 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top146_154.w12a_top_dw5_s153 hyp hlgsHi
        else
          if hle : s ≤ 154 then
            have hs : s = 154 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top146_154.w12a_top_dw5_s154 hyp hlgsHi
          else
            have hs : s = 155 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top155_161.w12a_top_dw5_s155 hyp hlgsHi
      else
        if hle : s ≤ 158 then
          if hle : s ≤ 157 then
            if hle : s ≤ 156 then
              have hs : s = 156 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top155_161.w12a_top_dw5_s156 hyp hlgsHi
            else
              have hs : s = 157 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top155_161.w12a_top_dw5_s157 hyp hlgsHi
          else
            have hs : s = 158 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top155_161.w12a_top_dw5_s158 hyp hlgsHi
        else
          if hle : s ≤ 159 then
            have hs : s = 159 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top155_161.w12a_top_dw5_s159 hyp hlgsHi
          else
            have hs : s = 160 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top155_161.w12a_top_dw5_s160 hyp hlgsHi
    else
      if hle : s ≤ 165 then
        if hle : s ≤ 163 then
          if hle : s ≤ 162 then
            if hle : s ≤ 161 then
              have hs : s = 161 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top155_161.w12a_top_dw5_s161 hyp hlgsHi
            else
              have hs : s = 162 := by omega
              subst hs
              exact HermiteSVP.W12.W12ATop162.w12a_top_dw5_s162 hyp hlgsHi
          else
            have hs : s = 163 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop163.w12a_top_dw5_s163 hyp hlgsHi
        else
          if hle : s ≤ 164 then
            have hs : s = 164 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop164.w12a_top_dw5_s164 hyp hlgsHi
          else
            have hs : s = 165 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop165.w12a_top_dw5_s165 hyp hlgsHi
      else
        if hle : s ≤ 167 then
          if hle : s ≤ 166 then
            have hs : s = 166 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop166.w12a_top_dw5_s166 hyp hlgsHi
          else
            have hs : s = 167 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop167.w12a_top_dw5_s167 hyp hlgsHi
        else
          if hle : s ≤ 168 then
            have hs : s = 168 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop168.w12a_top_dw5_s168 hyp hlgsHi
          else
            have hs : s = 169 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop169.w12a_top_dw5_s169 hyp hlgsHi

end HermiteSVP.W12.CertsTop168
