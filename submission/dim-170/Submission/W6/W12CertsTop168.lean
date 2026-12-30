import Submission.W6.W12Helpers
import Submission.W6.W14Top131_145Farkas
import Submission.W6.W14Top146_154
import Submission.W6.W14Top155_162
import Submission.W6.W12ATop163
import Submission.W6.W12ATop164
import Submission.W6.W12ATop165
import Submission.W6.W12ATop166
import Submission.W6.W12ATop167
import Submission.W6.W12ATop168
import Submission.W6.W12ATop169
import Submission.W6.W12ATop170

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
  2044176807417819721242508848199094908524510932884753816360187544650091250,
  1939027954396275753635961215770549424614772501562149111703652873741136600,
  1113493900427616612854102922653736530623282351790070269370461777024805875,
  4262702905757314891142698220167878524298510368620270605231548074643233600,
  2444297038951692083501231655809386680889454048744905864429995694894389500,
  4255418021483173798264966297405330216291370967990644975863392723446405000,
  4179715290845797430070965010689425492436656331725971708034809221005661425,
  4084098983672599754734864393881577505350544367922920402441195169643262800,
  2841632964297667376208546395714288731456605824890865404656069613773559925,
  4279410146449057668395967601050357211104145908837757676460721917423924000,
  4317428072000107755479532956487612282624028465754970666342481096850910125,
  4140105773564606761825874782881540673353158972711792650812949178422709600,
  4389896463999892599542500007134399178589605080157653152583817371092478025,
  3829430759897444596853948967875601850818668868103365508400290467201594200,
  4397049887107766128879107190948386495562305043630290976779702522003038375,
  17217996982982300340445789417200743947213158211491417609927000,
  95980771491514516733306173822575510876826276504881367221393125,
  585861659479978539278736882439309013557406599857101015173371500,
  3650681764092573523180983964399758538292327579000228304295080650,
  23608531482860332914653766513265327620311383071463634502344894000,
  159423127022727720142820713008609175783963032509656448313337307000,
  1117348810509245874251688188878797374163918248222405692721288743100,
  7812881599228955043517777800213094727687683013385854832129318189200,
  57014863878031378327841097899751313186564017894062476464950601135200,
  423698715472913815658462628352257693742849808379901000813427602934875,
  3222397854332600612829312207054954455472683042941123547217034735322000,
  25608272440671661987321979041098758338884575745683773204700087210592050,
  213659430161115738506582941464710468694675690921230735548538417240763800,
  1733796119316636296711061671546083106990697817186685872828538020335299000,
  15323194515618222883331912435763766952541836788755702853483624845939062000,
  14713690981866087209556747111401410244632947674360200358645845720318318750,
  16936504755011711567139206508555933490494752917380498218847643497167501300,
  15094416199350965910178007625152074347368122684887021402526207300455929850,
  14285728629240304956756472328540337968828811751855120825718590762507831700,
  19959131609800004634628974142838513574544050338540298959810156309383757300,
  19836735641549366371819916123308045324829267504116179390537777999263512050,
  18792315985214855152548460903742827558601692989051098829400907455345379800,
  20242121154339738898475825555448824251628835589885569999746950172471168050,
  20726081886449623803459261502647279297914543327162094299651446428296262600,
  21255734783277705190664592916677968045211976790550412462699758752236751950
]
def w12TopEnumCap168 (s : Nat) : Nat := w12TopEnumCapArr168.getD (s - 131) 0

theorem w12_top168_dw5_bound {s : Nat} (h1 : 131 ≤ s) (h2 : s ≤ 170) {z : Nat → ℝ} {lgsR : ℝ}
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
            exact HermiteSVP.W12.W14Top155_162.w12a_top_dw5_s155 hyp hlgsHi
      else
        if hle : s ≤ 158 then
          if hle : s ≤ 157 then
            if hle : s ≤ 156 then
              have hs : s = 156 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top155_162.w12a_top_dw5_s156 hyp hlgsHi
            else
              have hs : s = 157 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top155_162.w12a_top_dw5_s157 hyp hlgsHi
          else
            have hs : s = 158 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top155_162.w12a_top_dw5_s158 hyp hlgsHi
        else
          if hle : s ≤ 159 then
            have hs : s = 159 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top155_162.w12a_top_dw5_s159 hyp hlgsHi
          else
            have hs : s = 160 := by omega
            subst hs
            exact HermiteSVP.W12.W14Top155_162.w12a_top_dw5_s160 hyp hlgsHi
    else
      if hle : s ≤ 165 then
        if hle : s ≤ 163 then
          if hle : s ≤ 162 then
            if hle : s ≤ 161 then
              have hs : s = 161 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top155_162.w12a_top_dw5_s161 hyp hlgsHi
            else
              have hs : s = 162 := by omega
              subst hs
              exact HermiteSVP.W12.W14Top155_162.w12a_top_dw5_s162 hyp hlgsHi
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
        if hle : s ≤ 168 then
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
            have hs : s = 168 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop168.w12a_top_dw5_s168 hyp hlgsHi
        else
          if hle : s ≤ 169 then
            have hs : s = 169 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop169.w12a_top_dw5_s169 hyp hlgsHi
          else
            have hs : s = 170 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop170.w12a_top_dw5_s170 hyp hlgsHi

end HermiteSVP.W12.CertsTop168
