import Submission.W6.W14DPTop126_135
import Submission.W6.W14DPTop136_144
import Submission.W6.W14DPTop145_155
import Submission.W6.W14DPTop156_163
import Submission.W6.W14DPTop164_165
import Submission.W6.W14DPTop166
import Submission.W6.W14DPTop167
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

/-- Certified Wave-14 `D+P` (`b_2 = 125`, `EPS_DUAL_W14_Q24 = 4096`, 2-tier `73,650 / 268,359`)
    TOP enumeration cycle caps for `s = 126..175` (50 entries). -/
def w14DPTopEnumCapArr : Array Nat := #[
  94285982124923171487801929645451541373427379567228980000,  -- s = 126
  311717895825010523498793042247139779541333547378551699450,  -- s = 127
  1057917086324457652006724985953927928372233448731459151650,  -- s = 128
  3669793544812767808181030760261357903526547325218040269700,  -- s = 129
  13288092974329373070493930118402978973706536844402705955600,  -- s = 130
  47630528797801016910439761898752996578034252889340871029500,  -- s = 131
  184782153732427993994381117020797412675083796250778608697200,  -- s = 132
  675247948472870709976138074919406320622745706481889088434200,  -- s = 133
  2752705390209442324114974725104255758880373514472105044642000,  -- s = 134
  10390830888069671434319538830118322973872597719258702619214600,  -- s = 135
  44270454466429041804245172344013159982894928185400656693100750,  -- s = 136
  167473146882069250692895446719552399431392764132507895076079600,  -- s = 137
  736859063734530578697672920659652015262563942806354327874121400,  -- s = 138
  2918018112983550076078899819950816454179726923457994260680490750,  -- s = 139
  13114050617597452909527267833763194750132377508871066575027067000,  -- s = 140
  59916154561909068494725947467591819215239072696558019884819778000,  -- s = 141
  253501065388964469585549433446168020542623292432596018376724085200,  -- s = 142
  1217822099717375861955738942539936543225016414862434612465816055900,  -- s = 143
  5506676529887527756025907849815855422036766461188086987896144048350,  -- s = 144
  26550200074209649344651644271603364019548371884204922136006986048800,  -- s = 145
  135844290978458778870791642514994780239459754804718025713811270497000,  -- s = 146
  624581427776192185429362266824671340923134519080661538011276546653150,  -- s = 147
  3259044847068255539338702248459788121967234687353762563637451073721950,  -- s = 148
  17270660088616221890597499577421392665505641055739025934547550156467200,  -- s = 149
  83067952855713730811102114792097844864771822468295342667638437374057600,  -- s = 150
  456339894056557196841366497942274624818895103308808257858728946727687250,  -- s = 151
  525246947470118243191446933450540560463260577131017674913494428448225250,  -- s = 152
  27647219751797682663919049310903552664926994555487891307259338302075,  -- s = 153
  153687245085883088727931534912297536841129449284471638728184415417000,  -- s = 154
  864597566243132108817376140209622608398005045660890645032422863276625,  -- s = 155
  4994747671351414997481591687790334758875695218825384891601258927165000,  -- s = 156
  28616104974556403267764073479501547557893631366375726507631503961375150,  -- s = 157
  166779269080658396058392928139909266822365614566350896157785253293398700,  -- s = 158
  991887533568732925765200330139097141613956423746279093236776870601715400,  -- s = 159
  1057783730031630775936275451164489249685819091550779951650813576443900400,  -- s = 160
  948595637783135403882306611334985154038612321519955438283638488123437000,  -- s = 161
  1216605468304456542560938084500302011748850763561029926083347499990356300,  -- s = 162
  2037394546835396241590138764329327522240256502799575905329584709029118900,  -- s = 163
  1799410102217943830844277530139133184776330765600436509938563171745113700,  -- s = 164
  2186995536572900816464095746089382460640135148911540418757878732533742600,  -- s = 165
  2157995595206016883109527784909525605163927091044470103314157934068760400,  -- s = 166
  2444637986713160278366412097127105610969772974510992431501992387819448450,  -- s = 167
  2338924456427675814182681461986090947611369615640793371552528965048278200,  -- s = 168
  2675811108919389741281592603002279475368590928411061719335102873423180400,  -- s = 169
  456899395609871090676409002344145371371938253747329262301386762793503783610586647143306631300,  -- s = 170
  51943646356756884975958993830140915105461207770245189877601387707547381623880674413392405422813820820256250,  -- s = 171
  4751482104264291369218424154042261984133341694286973775071284062025082284581905402306355753606044511292200150,  -- s = 172
  199518372471739018151568426474162392577307962893091812079217366886909466747338875,  -- s = 173
  1333360473027508611087430071722719007089754400303978138932329131880275992485321100,  -- s = 174
  10335726244663563154501107164419650299031530285790414491442405574681511418630324125  -- s = 175
]
def w14DPTopEnumCap (s : Nat) : Nat := w14DPTopEnumCapArr.getD (s - 126) 0
def w14TopEps (s : Nat) : Nat := if s ≤ 172 then EPS_TOP_172 else EPS_TOP_175

theorem w14_dp_top_dw5_bound {s : Nat} (h1 : 126 ≤ s) (h2 : s ≤ 172) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W14DpHkzHyp lnGbHiLit180 lnGbLoLit180 s (s - 125) LN_BDRY34_Q24 LN_LOVASZ_Q24 EPS_DUAL_W14_Q24 0 0 ((gsIterUQ24 s 125 25).getD (s - 125) 0 : Int) z)
    (hlgsHi : lgsR ≤ ((lnGbCENat180 s + w14TopEps s : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps, DW5LogBoundsCap s 1 z lgsR caps ∧ w6EnumCyFn s caps.toFn ≤ w14DPTopEnumCap s := by
  if hle : s ≤ 150 then
    if hle : s ≤ 138 then
      if hle : s ≤ 132 then
        if hle : s ≤ 129 then
          if hle : s ≤ 127 then
            if hle : s ≤ 126 then
              have hs : s = 126 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop126_135.w14_dp_top_dw5_s126 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 127 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop126_135.w14_dp_top_dw5_s127 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            if hle : s ≤ 128 then
              have hs : s = 128 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop126_135.w14_dp_top_dw5_s128 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 129 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop126_135.w14_dp_top_dw5_s129 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 131 then
            if hle : s ≤ 130 then
              have hs : s = 130 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop126_135.w14_dp_top_dw5_s130 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 131 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop126_135.w14_dp_top_dw5_s131 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 132 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop126_135.w14_dp_top_dw5_s132 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
      else
        if hle : s ≤ 135 then
          if hle : s ≤ 134 then
            if hle : s ≤ 133 then
              have hs : s = 133 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop126_135.w14_dp_top_dw5_s133 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 134 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop126_135.w14_dp_top_dw5_s134 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 135 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop126_135.w14_dp_top_dw5_s135 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 137 then
            if hle : s ≤ 136 then
              have hs : s = 136 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop136_144.w14_dp_top_dw5_s136 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 137 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop136_144.w14_dp_top_dw5_s137 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 138 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop136_144.w14_dp_top_dw5_s138 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
    else
      if hle : s ≤ 144 then
        if hle : s ≤ 141 then
          if hle : s ≤ 140 then
            if hle : s ≤ 139 then
              have hs : s = 139 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop136_144.w14_dp_top_dw5_s139 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 140 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop136_144.w14_dp_top_dw5_s140 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 141 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop136_144.w14_dp_top_dw5_s141 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 143 then
            if hle : s ≤ 142 then
              have hs : s = 142 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop136_144.w14_dp_top_dw5_s142 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 143 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop136_144.w14_dp_top_dw5_s143 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 144 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop136_144.w14_dp_top_dw5_s144 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
      else
        if hle : s ≤ 147 then
          if hle : s ≤ 146 then
            if hle : s ≤ 145 then
              have hs : s = 145 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s145 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 146 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s146 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 147 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s147 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 149 then
            if hle : s ≤ 148 then
              have hs : s = 148 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s148 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 149 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s149 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 150 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s150 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
  else
    if hle : s ≤ 163 then
      if hle : s ≤ 157 then
        if hle : s ≤ 154 then
          if hle : s ≤ 152 then
            if hle : s ≤ 151 then
              have hs : s = 151 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s151 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 152 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s152 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            if hle : s ≤ 153 then
              have hs : s = 153 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s153 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 154 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s154 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 156 then
            if hle : s ≤ 155 then
              have hs : s = 155 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop145_155.w14_dp_top_dw5_s155 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 156 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop156_163.w14_dp_top_dw5_s156 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 157 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop156_163.w14_dp_top_dw5_s157 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
      else
        if hle : s ≤ 160 then
          if hle : s ≤ 159 then
            if hle : s ≤ 158 then
              have hs : s = 158 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop156_163.w14_dp_top_dw5_s158 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 159 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop156_163.w14_dp_top_dw5_s159 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 160 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop156_163.w14_dp_top_dw5_s160 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 162 then
            if hle : s ≤ 161 then
              have hs : s = 161 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop156_163.w14_dp_top_dw5_s161 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 162 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop156_163.w14_dp_top_dw5_s162 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 163 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop156_163.w14_dp_top_dw5_s163 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
    else
      if hle : s ≤ 169 then
        if hle : s ≤ 166 then
          if hle : s ≤ 165 then
            if hle : s ≤ 164 then
              have hs : s = 164 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop164_165.w14_dp_top_dw5_s164 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 165 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop164_165.w14_dp_top_dw5_s165 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 166 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop166.w14_dp_top_dw5_s166 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          if hle : s ≤ 168 then
            if hle : s ≤ 167 then
              have hs : s = 167 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop167.w14_dp_top_dw5_s167 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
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
        if hle : s ≤ 172 then
          if hle : s ≤ 171 then
            if hle : s ≤ 170 then
              have hs : s = 170 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop170.w14_dp_top_dw5_s170 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
            else
              have hs : s = 171 := by omega
              subst hs
              obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop171.w14_dp_top_dw5_s171 hyp (by simpa [w14TopEps] using hlgsHi)
              exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
          else
            have hs : s = 172 := by omega
            subst hs
            obtain ⟨caps, hdw, hcy⟩ := HermiteSVP.W14.W14DPTop172.w14_dp_top_dw5_s172 hyp (by simpa [w14TopEps] using hlgsHi)
            exact ⟨caps, hdw, hcy.trans (Nat.le_of_ble_eq_true (by decide +kernel))⟩
        else
          omega

#print axioms w14_dp_top_dw5_bound

end HermiteSVP.W14.DPTopCerts
