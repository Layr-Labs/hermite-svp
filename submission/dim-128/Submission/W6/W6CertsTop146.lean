import Submission.W6.W6CertsBase
import Submission.W6.W6FarkasDataTop146
import Submission.W6.W6PolyTop34Cut
import Submission.W6.W6FarkasDataTop160_0
import Submission.W6.W6FarkasDataTop160_1
import Submission.W6.W6FarkasDataTop160_2
import Submission.W6.W6FarkasDataTop160_3
import Submission.W6.W6FarkasDataTop160_4
import Submission.W6.W6FarkasDataTop160_5
import Submission.W6.W6FarkasDataTop160_6
import Submission.W6.W6FarkasDataTop160_7

set_option autoImplicit false
set_option maxRecDepth 1048576
set_option maxHeartbeats 4000000

namespace HermiteSVP.W6.CertsTop146

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase HermiteSVP.W6.W6FarkasDataTop146 HermiteSVP.W6.PolyTop34Cut HermiteSVP.W6.PolyDirect
open HermiteSVP.W6.W6FarkasDataTop160_0 HermiteSVP.W6.W6FarkasDataTop160_1 HermiteSVP.W6.W6FarkasDataTop160_2 HermiteSVP.W6.W6FarkasDataTop160_3 HermiteSVP.W6.W6FarkasDataTop160_4 HermiteSVP.W6.W6FarkasDataTop160_5 HermiteSVP.W6.W6FarkasDataTop160_6 HermiteSVP.W6.W6FarkasDataTop160_7

def w8TopNodeCapAt (_ _ : Nat) : Nat := 0

theorem log_bound_of_top34_direct4 {s b_prev m_split uSplit : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split 25 z)
    (hu : (gsIterUQ24 s b_prev 25).getD m_split 0 = uSplit)
    (cert : W6FastCert)
    (hchk : checkW6Direct4Cert (mkTop34DirectSpec s m_split uSplit []) (mkTop34StepFn m_split) cert = true)
    (hs : cert.s = s) (hc_pos : 0 < cert.cInt)
    (hlo_eq : cert.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT)
    (hhi_eq : cert.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    {boundQ24 : Nat} (hb : cert.boundQ24 ≤ boundQ24) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  have hsp : DirectSpecOk (mkTop34DirectSpec s m_split uSplit []) z :=
    mkTop34DirectSpec_ok hyp hu (fun _ h => by cases h)
  have hstep : ∀ i < cert.s - 1, z i - z (i + 1) ≤ (mkTop34StepFn m_split i : ℝ) / (D24 : ℝ) := by
    rw [hs]; exact mkTop34StepFn_valid hyp
  have hlo' : (cert.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; exact hlgsLo
  have hhi' : lgsR ≤ (cert.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; exact hlgsHi
  have hmain := checkW6Direct4Cert_sound hsp hstep hlo' hhi' hchk
  rw [hs] at hmain
  have hdiv : (cert.boundQ24 : ℝ) / (D24 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb) (by unfold D24; positivity)
  exact ⟨cert.cInt, hc_pos, hmain.trans hdiv⟩

def w9TopEnumCy (s : Nat) : Nat :=
  match s with
  | 126 => 878643987741812576041382345725721019735050713652267979405952096000
  | 127 => 2157099591048385748776674157697517492493227091722222943310265608450
  | 128 => 4805287388525498705236399679079624063409789749874120950059081159600
  | 129 => 54746978336625439111037596979131434068004889857652128131541561271500
  | 130 => 503708115848972396190806284049072431326774498840913928128309034162600
  | 131 => 3673563856690084865010656754787472851054365233042453370208596170283250
  | 132 => 20646955586305073589854668982059395046666949971295800506914306455443850
  | 133 => 94796458036235183152609011097976104360143595519629062311479435992104400
  | 134 => 348701843067730021822299610220848943996442332097705109058543601328662800
  | 135 => 2800400602001819069761438459876267466756835220043676793201353495700
  | 136 => 1766578800900868522077257724483815394800710494406107128670425016500
  | 137 => 9621164398292121327352171113809735993692282376604212873148478671400
  | 138 => 46404039845257186204349361571204648088360877911938124883490029140400
  | 139 => 235532128529962320055012287298019060661330618703079587932122370737300
  | 140 => 1190271169847748829380923772226472932871251405874111978176296596730350
  | 141 => 8634761020400579386701528454200049708513491074184164513606381473762000
  | 142 => 56208196371693271623468753012429406269574879550992850311046718272388800
  | 143 => 309263546034473817550993338686276795257482527604558779749672363146309800
  | 144 => 7412745486550430334522774091364801730584458029009523664201132923741300
  | 145 => 45282928513003159516167382481728227225396040502677069973540503384088300
  | 146 => 129805678392247500403469798721119667491228595434426762321135394059436500
  | 147 => 190635322434314884779483187175408891766535066672127907357797058649600800
  | 148 => 426868260027600061586436921363421601270416270606684526568261134354939000
  | 149 => 23688854644274459426132992628225582572218568721610747271680522606667400
  | 150 => 134950188613725137898302365610930474172529337951911577413818832235399200
  | 151 => 315379062627176039373551694726418338350634376482870358834441301853852500
  | 152 => 1516727099431256391310625974262045052929435336722676595833305141829405650
  | 153 => 633390073201711115994890611331636832677133589926346586394076950821482600
  | 154 => 1477911818075129353772696347537216232730289064918337228729960363956588100
  | 155 => 1533661703037017148130738088798272881241803038201344513647401122377765400
  | 156 => 1545074656379431783048688167132485160392539557602921136948264197963606350
  | 157 => 1544841571614065313793043010966532733679227788939949351687366398382867250
  | 158 => 1537333322187183238903862861897828700904563161603941659845844430239818750
  | _ => 0

private def tree_w9_152 : W9CutTree :=
  W9CutTree.leaf leaf_w9_152_0

private theorem tree_w9_152_ok : W9CutTreeOkD4 152 27 1312783510 1516727099431256391310625974262045052929435336722676595833305141829405650 [] tree_w9_152 :=
  ok_w9_152_0

private def tree_w9_153 : W9CutTree :=
  W9CutTree.node 76 (1609286254) (W9CutTree.leaf leaf_w9_153_0) (W9CutTree.leaf leaf_w9_153_1)

private theorem tree_w9_153_ok : W9CutTreeOkD4 153 28 1362249914 633390073201711115994890611331636832677133589926346586394076950821482600 [] tree_w9_153 :=
  ⟨by decide, ok_w9_153_0, ok_w9_153_1⟩

private def tree_w9_154 : W9CutTree :=
  W9CutTree.node 77 (1626761075) (W9CutTree.leaf leaf_w9_154_0) (W9CutTree.leaf leaf_w9_154_1)

private theorem tree_w9_154_ok : W9CutTreeOkD4 154 29 1411714072 1477911818075129353772696347537216232730289064918337228729960363956588100 [] tree_w9_154 :=
  ⟨by decide, ok_w9_154_0, ok_w9_154_1⟩

private def tree_w9_155 : W9CutTree :=
  W9CutTree.node 77 (1642339389) (W9CutTree.node 116 (1139334959) (W9CutTree.leaf leaf_w9_155_0) (W9CutTree.leaf leaf_w9_155_1)) (W9CutTree.leaf leaf_w9_155_2)

private theorem tree_w9_155_ok : W9CutTreeOkD4 155 30 1461172507 1533661703037017148130738088798272881241803038201344513647401122377765400 [] tree_w9_155 :=
  ⟨by decide, ⟨by decide, ok_w9_155_0, ok_w9_155_1⟩, ok_w9_155_2⟩

private def tree_w9_156 : W9CutTree :=
  W9CutTree.node 78 (1660084167) (W9CutTree.node 58 (1469020607) (W9CutTree.node 117 (1144958417) (W9CutTree.leaf leaf_w9_156_0) (W9CutTree.leaf leaf_w9_156_1)) (W9CutTree.node 117 (1144958417) (W9CutTree.leaf leaf_w9_156_2) (W9CutTree.leaf leaf_w9_156_3))) (W9CutTree.node 97 (1607915884) (W9CutTree.leaf leaf_w9_156_4) (W9CutTree.leaf leaf_w9_156_5))

private theorem tree_w9_156_ok : W9CutTreeOkD4 156 31 1510622024 1545074656379431783048688167132485160392539557602921136948264197963606350 [] tree_w9_156 :=
  ⟨by decide, ⟨by decide, ⟨by decide, ok_w9_156_0, ok_w9_156_1⟩, ⟨by decide, ok_w9_156_2, ok_w9_156_3⟩⟩, ⟨by decide, ok_w9_156_4, ok_w9_156_5⟩⟩

private def tree_w9_157 : W9CutTree :=
  W9CutTree.node 78 (1676024554) (W9CutTree.node 58 (1480207387) (W9CutTree.node 117 (1166989929) (W9CutTree.node 98 (1251173926) (W9CutTree.leaf leaf_w9_157_0) (W9CutTree.leaf leaf_w9_157_1)) (W9CutTree.leaf leaf_w9_157_2)) (W9CutTree.node 117 (1166989929) (W9CutTree.node 98 (1251173926) (W9CutTree.leaf leaf_w9_157_3) (W9CutTree.leaf leaf_w9_157_4)) (W9CutTree.leaf leaf_w9_157_5))) (W9CutTree.node 98 (1620933583) (W9CutTree.node 117 (1073892470) (W9CutTree.leaf leaf_w9_157_6) (W9CutTree.leaf leaf_w9_157_7)) (W9CutTree.leaf leaf_w9_157_8))

private theorem tree_w9_157_ok : W9CutTreeOkD4 157 32 1560059627 1544841571614065313793043010966532733679227788939949351687366398382867250 [] tree_w9_157 :=
  ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, ok_w9_157_0, ok_w9_157_1⟩, ok_w9_157_2⟩, ⟨by decide, ⟨by decide, ok_w9_157_3, ok_w9_157_4⟩, ok_w9_157_5⟩⟩, ⟨by decide, ⟨by decide, ok_w9_157_6, ok_w9_157_7⟩, ok_w9_157_8⟩⟩

private def tree_w9_158 : W9CutTree :=
  W9CutTree.node 79 (1693826597) (W9CutTree.node 59 (1500185305) (W9CutTree.node 118 (1172489570) (W9CutTree.node 98 (1265825116) (W9CutTree.node 39 (1250359323) (W9CutTree.leaf leaf_w9_158_0) (W9CutTree.node 79 (1258462139) (W9CutTree.leaf leaf_w9_158_1) (W9CutTree.leaf leaf_w9_158_2))) (W9CutTree.node 39 (1250359465) (W9CutTree.leaf leaf_w9_158_3) (W9CutTree.leaf leaf_w9_158_4))) (W9CutTree.node 98 (1431206769) (W9CutTree.leaf leaf_w9_158_5) (W9CutTree.leaf leaf_w9_158_6))) (W9CutTree.node 118 (1172489570) (W9CutTree.node 98 (1265825116) (W9CutTree.node 39 (1315243769) (W9CutTree.leaf leaf_w9_158_7) (W9CutTree.leaf leaf_w9_158_8)) (W9CutTree.leaf leaf_w9_158_9)) (W9CutTree.leaf leaf_w9_158_10))) (W9CutTree.node 98 (1641501454) (W9CutTree.node 118 (1084515167) (W9CutTree.node 59 (1742116775) (W9CutTree.leaf leaf_w9_158_11) (W9CutTree.leaf leaf_w9_158_12)) (W9CutTree.leaf leaf_w9_158_13)) (W9CutTree.node 118 (1392927270) (W9CutTree.node 59 (1752053868) (W9CutTree.leaf leaf_w9_158_14) (W9CutTree.leaf leaf_w9_158_15)) (W9CutTree.leaf leaf_w9_158_16)))

private theorem tree_w9_158_ok : W9CutTreeOkD4 158 33 1609482530 1537333322187183238903862861897828700904563161603941659845844430239818750 [] tree_w9_158 :=
  ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, ⟨by decide, ok_w9_158_0, ⟨by decide, ok_w9_158_1, ok_w9_158_2⟩⟩, ⟨by decide, ok_w9_158_3, ok_w9_158_4⟩⟩, ⟨by decide, ok_w9_158_5, ok_w9_158_6⟩⟩, ⟨by decide, ⟨by decide, ⟨by decide, ok_w9_158_7, ok_w9_158_8⟩, ok_w9_158_9⟩, ok_w9_158_10⟩⟩, ⟨by decide, ⟨by decide, ⟨by decide, ok_w9_158_11, ok_w9_158_12⟩, ok_w9_158_13⟩, ⟨by decide, ⟨by decide, ok_w9_158_14, ok_w9_158_15⟩, ok_w9_158_16⟩⟩⟩

theorem w9_top160_enum_bound {s : Nat} (h1 : 126 ≤ s) (h2 : s ≤ 158) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 125 (s - 125) 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ N_at : Nat → Nat,
      w6EnumCyDepth s N_at ≤ w9TopEnumCy s ∧
      ∀ j ≤ s, ∃ (jStart : Nat) (_ : jStart ≤ j) (c : Nat) (_ : 0 < c) (bd : Nat),
        (c : ℝ) + ∑ u ∈ Finset.Ico jStart s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤ (bd : ℝ) / (D24 : ℝ) ∧
        Real.exp ((bd : ℝ) / (D24 : ℝ)) ≤ (N_at j : ℝ) := by
  if hle : s ≤ 141 then
    if hle : s ≤ 133 then
      if hle : s ≤ 129 then
        if hle : s ≤ 127 then
          if hle : s ≤ 126 then
            have hs : s = 126 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_126 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_126_0) (fun _ h => by cases h) ok_w9_126_0
          else
            have hs : s = 127 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_127 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_127_0) (fun _ h => by cases h) ok_w9_127_0
        else
          if hle : s ≤ 128 then
            have hs : s = 128 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_128 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_128_0) (fun _ h => by cases h) ok_w9_128_0
          else
            have hs : s = 129 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_129 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_129_0) (fun _ h => by cases h) ok_w9_129_0
      else
        if hle : s ≤ 131 then
          if hle : s ≤ 130 then
            have hs : s = 130 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_130 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_130_0) (fun _ h => by cases h) ok_w9_130_0
          else
            have hs : s = 131 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_131 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_131_0) (fun _ h => by cases h) ok_w9_131_0
        else
          if hle : s ≤ 132 then
            have hs : s = 132 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_132 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_132_0) (fun _ h => by cases h) ok_w9_132_0
          else
            have hs : s = 133 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_133 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_133_0) (fun _ h => by cases h) ok_w9_133_0
    else
      if hle : s ≤ 137 then
        if hle : s ≤ 135 then
          if hle : s ≤ 134 then
            have hs : s = 134 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_134 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_134_0) (fun _ h => by cases h) ok_w9_134_0
          else
            have hs : s = 135 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_135 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_135_0) (fun _ h => by cases h) ok_w9_135_0
        else
          if hle : s ≤ 136 then
            have hs : s = 136 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_136 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_136_0) (fun _ h => by cases h) ok_w9_136_0
          else
            have hs : s = 137 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_137 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_137_0) (fun _ h => by cases h) ok_w9_137_0
      else
        if hle : s ≤ 139 then
          if hle : s ≤ 138 then
            have hs : s = 138 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_138 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_138_0) (fun _ h => by cases h) ok_w9_138_0
          else
            have hs : s = 139 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_139 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_139_0) (fun _ h => by cases h) ok_w9_139_0
        else
          if hle : s ≤ 140 then
            have hs : s = 140 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_140 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_140_0) (fun _ h => by cases h) ok_w9_140_0
          else
            have hs : s = 141 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_141 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_141_0) (fun _ h => by cases h) ok_w9_141_0
  else
    if hle : s ≤ 149 then
      if hle : s ≤ 145 then
        if hle : s ≤ 143 then
          if hle : s ≤ 142 then
            have hs : s = 142 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_142 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_142_0) (fun _ h => by cases h) ok_w9_142_0
          else
            have hs : s = 143 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_143 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_143_0) (fun _ h => by cases h) ok_w9_143_0
        else
          if hle : s ≤ 144 then
            have hs : s = 144 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_144 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_144_0) (fun _ h => by cases h) ok_w9_144_0
          else
            have hs : s = 145 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_145 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_145_0) (fun _ h => by cases h) ok_w9_145_0
      else
        if hle : s ≤ 147 then
          if hle : s ≤ 146 then
            have hs : s = 146 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_146 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_146_0) (fun _ h => by cases h) ok_w9_146_0
          else
            have hs : s = 147 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_147 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_147_0) (fun _ h => by cases h) ok_w9_147_0
        else
          if hle : s ≤ 148 then
            have hs : s = 148 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_148 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_148_0) (fun _ h => by cases h) ok_w9_148_0
          else
            have hs : s = 149 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_149 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_149_0) (fun _ h => by cases h) ok_w9_149_0
    else
      if hle : s ≤ 153 then
        if hle : s ≤ 151 then
          if hle : s ≤ 150 then
            have hs : s = 150 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_150 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_150_0) (fun _ h => by cases h) ok_w9_150_0
          else
            have hs : s = 151 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_151 hlgsLo hlgsHi [] (W9CutTree.leaf leaf_w9_151_0) (fun _ h => by cases h) ok_w9_151_0
        else
          if hle : s ≤ 152 then
            have hs : s = 152 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_152 hlgsLo hlgsHi [] tree_w9_152 (fun _ h => by cases h) tree_w9_152_ok
          else
            have hs : s = 153 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_153 hlgsLo hlgsHi [] tree_w9_153 (fun _ h => by cases h) tree_w9_153_ok
      else
        if hle : s ≤ 155 then
          if hle : s ≤ 154 then
            have hs : s = 154 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_154 hlgsLo hlgsHi [] tree_w9_154 (fun _ h => by cases h) tree_w9_154_ok
          else
            have hs : s = 155 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_155 hlgsLo hlgsHi [] tree_w9_155 (fun _ h => by cases h) tree_w9_155_ok
        else
          if hle : s ≤ 156 then
            have hs : s = 156 := by omega
            subst hs
            exact W9CutTreeOkD4.sound hyp uSplit_top_156 hlgsLo hlgsHi [] tree_w9_156 (fun _ h => by cases h) tree_w9_156_ok
          else
            if hle : s ≤ 157 then
              have hs : s = 157 := by omega
              subst hs
              exact W9CutTreeOkD4.sound hyp uSplit_top_157 hlgsLo hlgsHi [] tree_w9_157 (fun _ h => by cases h) tree_w9_157_ok
            else
              have hs : s = 158 := by omega
              subst hs
              exact W9CutTreeOkD4.sound hyp uSplit_top_158 hlgsLo hlgsHi [] tree_w9_158 (fun _ h => by cases h) tree_w9_158_ok

#print axioms w9_top160_enum_bound

end HermiteSVP.W6.CertsTop146
