import Submission.W6.W12Helpers
import Submission.W6.W8Top126_135
import Submission.W6.W8Top136_145
import Submission.W6.W8Top146_151
import Submission.W6.W8Top152_154
import Submission.W6.W12ATop155
import Submission.W6.W12ATop156
import Submission.W6.W12ATop157
import Submission.W6.W12ATop158
import Submission.W6.W12ATop159
import Submission.W6.W12ATop160
import Submission.W6.W12ATop161
import Submission.W6.W12ATop162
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
  145228562266719564377553568924733255965944242504124500,
  401406496497262906765474993995561038930693313056399975,
  12051037176985387438077135771299167793307286766319943117334576300,
  6123693964030375620586087166604531402130748156599670239717963011875,
  12383095190682310885427906042600288647535304269365719500,
  37605573505516583735058227464344222276731012061856222375,
  108868197944363201228853966817227086191512384958366181300,
  340296667578089487775414101859681172674436593015063020275,
  1172149163780698430986402504134975062272455634073525132900,
  3976102050109628725928452133007047747755105165686866426375,
  12152746691318667113145005698650918540051681745154605569500,
  49639177695581975278705174144444060101467926768733336891875,
  269662814202569188552486847854232531259278122744776386678300,
  1597361869841463667242451271119300706295993186971679719959175,
  14370976530094233597968048199794037139288656483467237786142500,
  166683254020896255206873035235912112988096769366847664423461875,
  1713143042198666501503404474286443055662724694623531539471302900,
  18494428926710501554519106731266206572525274267366795820977921575,
  254784247627917570237908729873289994370151335140844523587057007500,
  4642466984029227884665336585672725777253116595152371272931869251875,
  55188624106619274131579434188762752893126724641645429293053903435500,
  733155638305674186036026079779097085799526406561582840332491214623975,
  11098344439386639957640722802941456388509239086674551482404974258369300,
  139200835343269202995182419351187793807252979270806834197471213440815475,
  69771869629706057320064652152246857969342197563261717293815092478570500,
  867062126505323173327649241349186338623566727826483549767599128576626375,
  681974402059361717609190950049689963553561410771194432251318719061011900,
  424673175943592607068310458270530204775167346198838079013680015265615075,
  540588030181262040406691360850605424233892906529535021300277550095395900,
  5771114836044070594253710479627203123541849788978481056870951149798500,
  53865282863640793430317652410087182243049626166809235888930155704502500,
  513728406966839838190724533345547307074205818832045355385259534531308675,
  938514285819133175761972966533351821937892374113663289497615441215387300,
  259423080582770592028230575374042522448838267621836581907739574977044600,
  1235119400969307988500289661795509122174443982379240052224078440514089500,
  1492779112310901022462681885204685930614212925927486847107663933608315875,
  1353263199764584365899936315650655657296772329261277899053218698725446600,
  1535132122073636579429024592764607191468749848693620994776350026811713700,
  1823459610674174581394923094277569558514793893998729648517182119547578050,
  1807066644337602840588763162078249964319097689033021999388328376642872700,
  921399164295978909448570346815921373282771041923671053348962251470919851652592500,
  10162845854979761235978267660204718132776008653563073944432163618724152965592979575,
  118574686536086770411618153913279963971634594011397947796297785539176355428714303600
]
def w12TopEnumCap168 (s : Nat) : Nat := w12TopEnumCapArr168.getD (s - 126) 0

theorem w12_top168_dw5_bound {s : Nat} (h1 : 126 ≤ s) (h2 : s ≤ 168) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W8Top34BlockHyp180 s 125 (s - 125) 25 z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + EPS_TOP_W8 : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ w12TopEnumCap168 s := by
  if hle : s ≤ 146 then
    if hle : s ≤ 135 then
      if hle : s ≤ 130 then
        if hle : s ≤ 127 then
          if hle : s ≤ 126 then
            have hs : s = 126 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 1847215104) (N_cap := 656400281431500855943744944292579687981668892672) (by omega) (HermiteSVP.W8.W8Top126_135.w8_top_s126 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            have hs : s = 127 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 1864020736) (N_cap := 1787305600254969251474258335818160133269631270912) (by omega) (HermiteSVP.W8.W8Top126_135.w8_top_s127 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
        else
          if hle : s ≤ 128 then
            have hs : s = 128 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 2268525056) (N_cap := 52867019859554233112863065458649562594021876579600540106752) (by omega) (HermiteSVP.W8.W8Top126_135.w8_top_s128 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            if hle : s ≤ 129 then
              have hs : s = 129 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2372812544) (N_cap := 26470822776378129877715835809605150060542489464957779174227968) (by omega) (HermiteSVP.W8.W8Top126_135.w8_top_s129 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
            else
              have hs : s = 130 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 1920809216) (N_cap := 52750139257432634229724839372099206166284576227328) (by omega) (HermiteSVP.W8.W8Top126_135.w8_top_s130 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
      else
        if hle : s ≤ 132 then
          if hle : s ≤ 131 then
            have hs : s = 131 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 1939201792) (N_cap := 157882229359292925678544119503937957603698817368064) (by omega) (HermiteSVP.W8.W8Top126_135.w8_top_s131 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            have hs : s = 132 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 1956793600) (N_cap := 450520165298420034052778675014388935201789302538240) (by omega) (HermiteSVP.W8.W8Top126_135.w8_top_s132 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
        else
          if hle : s ≤ 133 then
            have hs : s = 133 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 1975673856) (N_cap := 1388186905626799195453221566915225833152563736739840) (by omega) (HermiteSVP.W8.W8Top126_135.w8_top_s133 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            if hle : s ≤ 134 then
              have hs : s = 134 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 1996184832) (N_cap := 4714052538832489165438980511300925245415063881252864) (by omega) (HermiteSVP.W8.W8Top126_135.w8_top_s134 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
            else
              have hs : s = 135 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2016440576) (N_cap := 15766451747646607091661768061490152159623713172488192) (by omega) (HermiteSVP.W8.W8Top126_135.w8_top_s135 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
    else
      if hle : s ≤ 140 then
        if hle : s ≤ 137 then
          if hle : s ≤ 136 then
            have hs : s = 136 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 2034949632) (N_cap := 47518071129300751175542544276249925865304718456127488) (by omega) (HermiteSVP.W8.W8Top136_145.w8_top_s136 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            have hs : s = 137 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 2058325248) (N_cap := 191407635592931894842455002243964178344697264255008768) (by omega) (HermiteSVP.W8.W8Top136_145.w8_top_s137 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
        else
          if hle : s ≤ 138 then
            have hs : s = 138 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 2086486784) (N_cap := 1025528861770561660211016725058880134091188905665626112) (by omega) (HermiteSVP.W8.W8Top136_145.w8_top_s138 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            if hle : s ≤ 139 then
              have hs : s = 139 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2116101888) (N_cap := 5991885853018103501636240525603416162783300743552040960) (by omega) (HermiteSVP.W8.W8Top136_145.w8_top_s139 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
            else
              have hs : s = 140 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2152730112) (N_cap := 53176601406454148373609799074168500052871994388407910400) (by omega) (HermiteSVP.W8.W8Top136_145.w8_top_s140 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
      else
        if hle : s ≤ 143 then
          if hle : s ≤ 141 then
            have hs : s = 141 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 2193621760) (N_cap := 608471837630467735183656984662239061786344583588766285824) (by omega) (HermiteSVP.W8.W8Top136_145.w8_top_s141 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            if hle : s ≤ 142 then
              have hs : s = 142 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2232486656) (N_cap := 6170153222397502256450223210107844608905905617228638715904) (by omega) (HermiteSVP.W8.W8Top136_145.w8_top_s142 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
            else
              have hs : s = 143 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2272177664) (N_cap := 65725836885826490354117033383736685433877746052567352213504) (by omega) (HermiteSVP.W8.W8Top136_145.w8_top_s143 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
        else
          if hle : s ≤ 144 then
            have hs : s = 144 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 2315960576) (N_cap := 893509548055120358540798631854427474557781291042765294010368) (by omega) (HermiteSVP.W8.W8Top136_145.w8_top_s144 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            if hle : s ≤ 145 then
              have hs : s = 145 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2364436480) (N_cap := 16067374376912750628303133327009217485626187653566502350618624) (by omega) (HermiteSVP.W8.W8Top136_145.w8_top_s145 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
            else
              have hs : s = 146 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2405748736) (N_cap := 188517930338579928715899006622588395877461057699898989899415552) (by omega) (HermiteSVP.W8.W8Top146_151.w8_top_s146 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
  else
    if hle : s ≤ 157 then
      if hle : s ≤ 151 then
        if hle : s ≤ 148 then
          if hle : s ≤ 147 then
            have hs : s = 147 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 2448926208) (N_cap := 2471970795484213549242722905648744757616306845573676706983575552) (by omega) (HermiteSVP.W8.W8Top146_151.w8_top_s147 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            have hs : s = 148 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 2494296064) (N_cap := 36939072855339124505377676162228179026491060365034286844416622592) (by omega) (HermiteSVP.W8.W8Top146_151.w8_top_s148 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
        else
          if hle : s ≤ 149 then
            have hs : s = 149 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 2536512000) (N_cap := 457389691849572277472156468891240132442610520461023811385291702272) (by omega) (HermiteSVP.W8.W8Top146_151.w8_top_s149 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            if hle : s ≤ 150 then
              have hs : s = 150 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2524709888) (N_cap := 226348319966605214339220282732349904199001451948943121796642635776) (by omega) (HermiteSVP.W8.W8Top146_151.w8_top_s150 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
            else
              have hs : s = 151 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2566773504) (N_cap := 2777376180998032186835312885202598882477891420465212571828145356800) (by omega) (HermiteSVP.W8.W8Top146_151.w8_top_s151 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
      else
        if hle : s ≤ 154 then
          if hle : s ≤ 152 then
            have hs : s = 152 := by omega
            subst hs
            exact w12_top_dw5_of_unif (boundQ24 := 2562533376) (N_cap := 2157122891220502032608543254941293574422145850928971792665882394624) (by omega) (HermiteSVP.W8.W8Top152_154.w8_top_s152 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
          else
            if hle : s ≤ 153 then
              have hs : s = 153 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2554376192) (N_cap := 1326533679883152105168280686487931606810096743426927738904939331584) (by omega) (HermiteSVP.W8.W8Top152_154.w8_top_s153 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
            else
              have hs : s = 154 := by omega
              subst hs
              exact w12_top_dw5_of_unif (boundQ24 := 2558216192) (N_cap := 1667709486908104397367550087461377214974218437542912297702537560064) (by omega) (HermiteSVP.W8.W8Top152_154.w8_top_s154 hyp hlgsHi) (by decide +kernel) (by decide +kernel)
        else
          if hle : s ≤ 155 then
            have hs : s = 155 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop155.w12a_top_dw5_s155 hyp hlgsHi
          else
            if hle : s ≤ 156 then
              have hs : s = 156 := by omega
              subst hs
              exact HermiteSVP.W12.W12ATop156.w12a_top_dw5_s156 hyp hlgsHi
            else
              have hs : s = 157 := by omega
              subst hs
              exact HermiteSVP.W12.W12ATop157.w12a_top_dw5_s157 hyp hlgsHi
    else
      if hle : s ≤ 162 then
        if hle : s ≤ 159 then
          if hle : s ≤ 158 then
            have hs : s = 158 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop158.w12a_top_dw5_s158 hyp hlgsHi
          else
            have hs : s = 159 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop159.w12a_top_dw5_s159 hyp hlgsHi
        else
          if hle : s ≤ 160 then
            have hs : s = 160 := by omega
            subst hs
            exact HermiteSVP.W12.W12ATop160.w12a_top_dw5_s160 hyp hlgsHi
          else
            if hle : s ≤ 161 then
              have hs : s = 161 := by omega
              subst hs
              exact HermiteSVP.W12.W12ATop161.w12a_top_dw5_s161 hyp hlgsHi
            else
              have hs : s = 162 := by omega
              subst hs
              exact HermiteSVP.W12.W12ATop162.w12a_top_dw5_s162 hyp hlgsHi
      else
        if hle : s ≤ 165 then
          if hle : s ≤ 163 then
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
          if hle : s ≤ 166 then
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

theorem gs_hermite_sq_bound_180 {n β T gammaNum gammaDen : Nat}
    (hβ2 : 2 ≤ β) (hβ180 : β ≤ 180) (_hden : 0 < gammaDen)
    (hchk : expMulCheckNat 1 ((gsIterUQ24_180 n β T).getD 1 0) D24 (gammaNum * gammaNum) (gammaDen * gammaDen) = true) :
    ∀ k, 2 ≤ k → k ≤ n →
      Real.exp (((gsIterUQ24_180 k β T).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
  intro k hk hkn
  have hmono : (gsIterUQ24_180 k β T).getD 1 0 ≤ (gsIterUQ24_180 n β T).getD 1 0 :=
    gsIterUQ24_180_mono_k hk hkn hβ2 hβ180 1 (by omega)
  have hexp_le : Real.exp (((gsIterUQ24_180 k β T).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
      Real.exp (((gsIterUQ24_180 n β T).getD 1 0 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul, Nat.cast_mul] at hmain
  have hsq : ((gammaNum : ℝ) * (gammaNum : ℝ)) / ((gammaDen : ℝ) * (gammaDen : ℝ)) =
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by ring
  rw [hsq] at hmain
  exact hexp_le.trans hmain

#print axioms w12_top168_dw5_bound

end HermiteSVP.W12.CertsTop168
