import Submission.W6.W14DPTop131_140
import Submission.W6.W14DPTop141_150
import Submission.W6.W14DPTop151_153
import Submission.W6.W14DPTop154_157
import Submission.W6.W14DPTop158_161
import Submission.W6.W14DPTop162_165
import Submission.W6.W14DPTop166_167
import Submission.W6.W14DPTop168
import Submission.W6.W14DPTop169
import Submission.W6.W14DPTop170
import Submission.W6.W14DPTop171
import Submission.W6.W14DPTop172
import Submission.W6.W12Helpers
import Submission.W6.W13PLZBellman
import Submission.W6.W13PLZDualPrimal
import Submission.W6.W14DPConsts

set_option autoImplicit false
set_option maxRecDepth 2097152
set_option maxHeartbeats 80000000

namespace HermiteSVP.W14.DPTopCerts

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W8.BellmanCert HermiteSVP.W8.BellmanFast HermiteSVP.W8.Poly180
open HermiteSVP.W12.Helpers
open HermiteSVP.W13.PLZBellman
open HermiteSVP.W14.DualPrimal
open HermiteSVP.W14.L2Helpers

/-- Certified Wave-16 5-Level `D+P` (`b_3 = 130`, `K = 415` CE `167..172`, `EPS_TOP_172 = 44000`)
    TOP enumeration cycle caps for `s = 131..172` (42 entries). -/
def w14DPTopEnumCapArr : Array Nat := #[
  31297700365904011934191222682723049565813480715242797568000,  -- s = 131
  104424248672432078953941315321939137243294399435068834127300,  -- s = 132
  356391639496297135660135665738132438856962691201925578066550,  -- s = 133
  1245107063252050477985626057978867893173766006405728117570500,  -- s = 134
  4583928249278998505386532636265970181324956307889806623050125,  -- s = 135
  16613708398620514996386187216853432520527364640816068104121500,  -- s = 136
  65157851098134753366835122086896468032240853234155318244065400,  -- s = 137
  240816886751169609915471851167449405714885326722168120548383000,  -- s = 138
  988578284601105352623377992392723687403760804114766721462944650,  -- s = 139
  3723048476428031870307276127919964295851512983830506141449231000,  -- s = 140
  16153117178308432782037375246938674472699527245054891573022897375,  -- s = 141
  61303726705136362545100630408095386594223620184881616446621152100,  -- s = 142
  270928143326646732465169705893222054538312844065282946614689784150,  -- s = 143
  1079398082069288285236927494931175546251618729745410951826663174600,  -- s = 144
  5022623676432798393504895604010591845953408718975379386591259863375,  -- s = 145
  23011346590864954312026169189522336781367860764248311644913076434000,  -- s = 146
  99830773230712160716432886389939837991852815556730265758950767732850,  -- s = 147
  487066636798768068011179560159552143678226404658969535646703339081200,  -- s = 148
  2164527569793612268749979325563519914162430129765850296669019768040200,  -- s = 149
  10404317532073053368460858734158793248229742155149414006893805385936000,  -- s = 150
  54320533971027214189479283391389854824828422759238331870643804496072000,  -- s = 151
  247815791309759098952700814541177035821832010545521596182885556583764200,  -- s = 152
  1290081908930441209402447413736538766281141530682950456013283941355295700,  -- s = 153
  1325484680757244900055709657285419886276267444467521013685281996900,  -- s = 154
  7049798426963876230019978303114130821616545156952635700833004822875,  -- s = 155
  38624062769995470224378745443049268610430741574473658638714362640500,  -- s = 156
  220284998710584146340564601573650612150420604537650391937419716182675,  -- s = 157
  1244181553103969246374160863669878119431019619677453264761245358115100,  -- s = 158
  7189839215400686534832908581726021908671711516568708619273421932732775,  -- s = 159
  39662922510017561016676933593612467372918021596758994972598370795024500,  -- s = 160
  234483036754828182590019493149575975495521839996325604305647106788329500,  -- s = 161
  50938092398090659332805096051050050138589197018699162037108981564580100,  -- s = 162
  314070262475225963062646252958993172781519514534949322785759804537827575,  -- s = 163
  704302912741444129123561528020768291931389957784894781180397079577843400,  -- s = 164
  369058555508450521833866791269109186888774788555539475670118327272731125,  -- s = 165
  245112801415726716743205517314831126408559782599760811474211174802534500,  -- s = 166
  1620563607369739289494510590394563155833155242119072398301410206250999875,  -- s = 167
  751386619898258356035325870727168514111640037845971340417587143969249750,  -- s = 168
  1280912495287038919736997326686876112794612949433720868461832746313515400,  -- s = 169
  2985728489549903766139737474274299047809441283543936491760500778437202450,  -- s = 170
  5611058594235931042748020387444452670685758966812235397146159391082876200,  -- s = 171
  10565270035194561522611868371091946289835083250251468185353441173062866900  -- s = 172
]
def w14DPTopEnumCap (s : Nat) : Nat := w14DPTopEnumCapArr.getD (s - 131) 0
def w14TopEps (_s : Nat) : Nat := EPS_TOP_172

theorem w14_dp_top_dw5_bound {s : Nat} (h1 : 131 ≤ s) (h2 : s ≤ 172) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s (s - 130) LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 ((gsIterUQ24 s 130 25).getD (s - 130) 0 : Int) z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + w14TopEps s : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ w14DPTopEnumCap s := by
  if hle : s ≤ 151 then
    if hle : s ≤ 141 then
      if hle : s ≤ 136 then
        if hle : s ≤ 133 then
          if hle : s ≤ 132 then
            if hle : s ≤ 131 then
              have hs : s = 131 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop131_140.w14_dp_top_dw5_s131 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 132 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop131_140.w14_dp_top_dw5_s132 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 133 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop131_140.w14_dp_top_dw5_s133 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 135 then
            if hle : s ≤ 134 then
              have hs : s = 134 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop131_140.w14_dp_top_dw5_s134 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 135 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop131_140.w14_dp_top_dw5_s135 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 136 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop131_140.w14_dp_top_dw5_s136 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
      else
        if hle : s ≤ 139 then
          if hle : s ≤ 138 then
            if hle : s ≤ 137 then
              have hs : s = 137 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop131_140.w14_dp_top_dw5_s137 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 138 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop131_140.w14_dp_top_dw5_s138 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 139 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop131_140.w14_dp_top_dw5_s139 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 140 then
            have hs : s = 140 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop131_140.w14_dp_top_dw5_s140 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 141 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop141_150.w14_dp_top_dw5_s141 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
    else
      if hle : s ≤ 146 then
        if hle : s ≤ 144 then
          if hle : s ≤ 143 then
            if hle : s ≤ 142 then
              have hs : s = 142 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop141_150.w14_dp_top_dw5_s142 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 143 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop141_150.w14_dp_top_dw5_s143 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 144 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop141_150.w14_dp_top_dw5_s144 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 145 then
            have hs : s = 145 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop141_150.w14_dp_top_dw5_s145 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 146 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop141_150.w14_dp_top_dw5_s146 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
      else
        if hle : s ≤ 149 then
          if hle : s ≤ 148 then
            if hle : s ≤ 147 then
              have hs : s = 147 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop141_150.w14_dp_top_dw5_s147 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 148 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop141_150.w14_dp_top_dw5_s148 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 149 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop141_150.w14_dp_top_dw5_s149 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 150 then
            have hs : s = 150 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop141_150.w14_dp_top_dw5_s150 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 151 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop151_153.w14_dp_top_dw5_s151 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
  else
    if hle : s ≤ 162 then
      if hle : s ≤ 157 then
        if hle : s ≤ 154 then
          if hle : s ≤ 153 then
            if hle : s ≤ 152 then
              have hs : s = 152 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop151_153.w14_dp_top_dw5_s152 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 153 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop151_153.w14_dp_top_dw5_s153 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 154 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop154_157.w14_dp_top_dw5_s154 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 156 then
            if hle : s ≤ 155 then
              have hs : s = 155 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop154_157.w14_dp_top_dw5_s155 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 156 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop154_157.w14_dp_top_dw5_s156 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 157 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop154_157.w14_dp_top_dw5_s157 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
      else
        if hle : s ≤ 160 then
          if hle : s ≤ 159 then
            if hle : s ≤ 158 then
              have hs : s = 158 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop158_161.w14_dp_top_dw5_s158 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 159 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop158_161.w14_dp_top_dw5_s159 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 160 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop158_161.w14_dp_top_dw5_s160 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 161 then
            have hs : s = 161 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop158_161.w14_dp_top_dw5_s161 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 162 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop162_165.w14_dp_top_dw5_s162 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
    else
      if hle : s ≤ 167 then
        if hle : s ≤ 165 then
          if hle : s ≤ 164 then
            if hle : s ≤ 163 then
              have hs : s = 163 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop162_165.w14_dp_top_dw5_s163 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 164 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop162_165.w14_dp_top_dw5_s164 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 165 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop162_165.w14_dp_top_dw5_s165 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 166 then
            have hs : s = 166 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop166_167.w14_dp_top_dw5_s166 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 167 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop166_167.w14_dp_top_dw5_s167 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
      else
        if hle : s ≤ 170 then
          if hle : s ≤ 169 then
            if hle : s ≤ 168 then
              have hs : s = 168 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop168.w14_dp_top_dw5_s168 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 169 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop169.w14_dp_top_dw5_s169 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 170 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop170.w14_dp_top_dw5_s170 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 171 then
            have hs : s = 171 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop171.w14_dp_top_dw5_s171 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 172 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop172.w14_dp_top_dw5_s172 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩

#print axioms w14_dp_top_dw5_bound

end HermiteSVP.W14.DPTopCerts
