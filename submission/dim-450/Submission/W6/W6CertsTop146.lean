import Submission.W6.W6CertsBase
import Submission.W6.W6PolyTop34Cut
import Submission.W6.W6FarkasDataTop146a
import Submission.W6.W6FarkasDataTop146b
import Submission.W6.W6FarkasDataTop146c

/-!
# Wave-7 Verified TOP-Level `δ = 3/4` Certificates (`s = 126..155`, `b2 = 125`, DW5 + `S_{s/2}`-Cut)

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 1048576
set_option maxHeartbeats 8000000

namespace HermiteSVP.W6.CertsTop146

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.PolyTop34Cut HermiteSVP.W6.CertsBase
open HermiteSVP.W6.W6FarkasDataTop146a HermiteSVP.W6.W6FarkasDataTop146b HermiteSVP.W6.W6FarkasDataTop146c

theorem log_bound_of_top34_cert {s b_prev m_split : Nat} {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s b_prev m_split 25 z)
    (cert : W6FastCert)
    (hchk : checkW6FastCert (mkTop34PolyConstrs s b_prev m_split) (mkTop34StepFn m_split) cert = true)
    (hs : cert.s = s) (hc_pos : 0 < cert.cInt)
    (hlo_eq : cert.lgsRLoQ24 = lnGbCENat160Lo s + EPS_TOP_LO_NAT)
    (hhi_eq : cert.lgsRHiQ24 = lnGbCENat160 s + EPS_TOP_NAT)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ))
    {boundQ24 : Nat} (hb : cert.boundQ24 ≤ boundQ24) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (boundQ24 : ℝ) / (D24 : ℝ) := by
  have hvalid : PolyConstrsValid cert.s (mkTop34PolyConstrs s b_prev m_split) z := by
    rw [hs]; exact mkTop34PolyConstrs_valid hyp
  have hstep : ∀ i < cert.s - 1, z i - z (i + 1) ≤ (mkTop34StepFn m_split i : ℝ) / (D24 : ℝ) := by
    rw [hs]; exact mkTop34StepFn_valid hyp
  have hlo' : (cert.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; simpa using hlgsLo
  have hhi' : lgsR ≤ (cert.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; simpa using hlgsHi
  have hmain := checkW6FastCert_sound hvalid hstep hlo' hhi' hchk
  rw [hs] at hmain
  have hdiv : (cert.boundQ24 : ℝ) / (D24 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb) (by unfold D24; positivity)
  exact ⟨cert.cInt, hc_pos, hmain.trans hdiv⟩

/-! ## Section 1: TOP (`s = 126..155`) Exact `Nat` DW5 Cycle Caps & Master Dispatcher -/

def w6TopEnumCapArr : Array Nat := #[
  435058314976826892701758309347719032954845515339199547654931066000,
  9812866152362405978712300462960709820765290956015650254690487300900,
  77478397807580577443971345923291770542780623487741645511764827306000,
  41011843681072872918779728499399806691671389162557266537908839522300,
  561085078783169670892226445207819654941038086103246870369126413439100,
  1754575451136367360155889091226058062540117470087366693478124044466500,
  1394816236527889870283682405330865151612691913332525089556052450947400,
  5531700530786043019263864159700957947819264054825594863062889887645400,
  34781392349431546357603303369445550111604940073766573889372423514095600,
  187383190009971867705788614927046680036846084811536711774112597050,
  945485819760735912797901194227943746189939466575355178630947568500,
  3725514412648390074643137671417756856660249625734957498306290792700,
  24696358547193589110837989506004836093371207371847375391260027204800,
  78977023541672927080899200619290117565261019933868836925118375807200,
  437853380783430037296372324577239643437511434477261130752904455870500,
  2393694416146472021729439838884357871027111681097605073487245084162000,
  7594364376376388044549433664746258221124412645960855043686589278544400,
  58776151019952969546299992045140046225683594577403801442052619744663500,
  405309137471029683285562688161983271680134435922009496321634777402200,
  1999409766704465229159730904909774755362247226101779124118420709056900,
  11239055569705868621898666951381330999865481571462122932614811361468000,
  69297888505599004967785502794218622648999878401998641374479791010557800,
  43205781890470609871358812250025436631607556576612799175484502588830600,
  98747376133256144116719857052434268441982592368661682067772817475451200,
  49734022113316076828144153682139802736082048252958965246706226119347250,
  308401722796255487811963560441424237495010732029548366924048396916685100,
  96841244096314367374396253768054934063711721062416678548588928315905200,
  288731334377063708308679051715657051018419885456940515919799569497918900,
  468226006180372839807038778537499285089267706060103312410421479024527950,
  999915793535216779369293660755798479641696528778315075979064484056967150
]
def w6TopEnumCap (s : Nat) : Nat := w6TopEnumCapArr.getD (s - 126) 0

private theorem w6_top155_dw5_s126 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 126 125 1 25 z)
    (hlgsLo : ((lnGbCENat160Lo 126 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 126 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 126 1 z lgsR caps ∧
      w6EnumCyFn 126 caps.toFn ≤ w6TopEnumCap 126 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 1) (boundQ24 := 2329335014) hyp cert_top155_126 ok_top155_126 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2329335014 : ℝ) / (D24 : ℝ)) ≤ (1982042437252058736682270202039722245807952233891569693188750 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2329335014 D24 1982042437252058736682270202039722245807952233891569693188750 1 = true)).2.2
  exact ⟨DW5Caps.unif 1982042437252058736682270202039722245807952233891569693188750, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s127 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 127 125 2 25 z)
    (hlgsLo : ((lnGbCENat160Lo 127 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 127 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 127 1 z lgsR caps ∧
      w6EnumCyFn 127 caps.toFn ≤ w6TopEnumCap 127 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 2) (boundQ24 := 2381359290) hyp cert_top155_127 ok_top155_127 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2381359290 : ℝ) / (D24 : ℝ)) ≤ (44038443407886933596823967072638661823248248428208909479145010 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2381359290 D24 44038443407886933596823967072638661823248248428208909479145010 1 = true)).2.2
  exact ⟨DW5Caps.unif 44038443407886933596823967072638661823248248428208909479145010, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s128 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 128 125 3 25 z)
    (hlgsLo : ((lnGbCENat160Lo 128 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 128 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 128 1 z lgsR caps ∧
      w6EnumCyFn 128 caps.toFn ≤ w6TopEnumCap 128 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 3) (boundQ24 := 2415775189) hyp cert_top155_128 ok_top155_128 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2415775189 : ℝ) / (D24 : ℝ)) ≤ (342559512800179407290687944836041872633052386372241165079097278 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2415775189 D24 342559512800179407290687944836041872633052386372241165079097278 1 = true)).2.2
  exact ⟨DW5Caps.unif 342559512800179407290687944836041872633052386372241165079097278, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s129 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 129 125 4 25 z)
    (hlgsLo : ((lnGbCENat160Lo 129 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 129 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 129 1 z lgsR caps ∧
      w6EnumCyFn 129 caps.toFn ≤ w6TopEnumCap 129 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 4) (boundQ24 := 2404856220) hyp cert_top155_129 ok_top155_129 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2404856220 : ℝ) / (D24 : ℝ)) ≤ (178661919760718244037376294922238321462301847800293036540661465 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2404856220 D24 178661919760718244037376294922238321462301847800293036540661465 1 = true)).2.2
  exact ⟨DW5Caps.unif 178661919760718244037376294922238321462301847800293036540661465, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s130 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 130 125 5 25 z)
    (hlgsLo : ((lnGbCENat160Lo 130 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 130 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 130 1 z lgsR caps ∧
      w6EnumCyFn 130 caps.toFn ≤ w6TopEnumCap 130 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 5) (boundQ24 := 2448497346) hyp cert_top155_130 ok_top155_130 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2448497346 : ℝ) / (D24 : ℝ)) ≤ (2408607335407468001254459949378921034303662099606125221588866337 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2448497346 D24 2408607335407468001254459949378921034303662099606125221588866337 1 = true)).2.2
  exact ⟨DW5Caps.unif 2408607335407468001254459949378921034303662099606125221588866337, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s131 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 131 125 6 25 z)
    (hlgsLo : ((lnGbCENat160Lo 131 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 131 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 131 1 z lgsR caps ∧
      w6EnumCyFn 131 caps.toFn ≤ w6TopEnumCap 131 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 6) (boundQ24 := 2467381931) hyp cert_top155_131 ok_top155_131 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2467381931 : ℝ) / (D24 : ℝ)) ≤ (7422846964088280741008520745535941036658349952775744869288732075 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2467381931 D24 7422846964088280741008520745535941036658349952775744869288732075 1 = true)).2.2
  exact ⟨DW5Caps.unif 7422846964088280741008520745535941036658349952775744869288732075, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s132 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 132 125 7 25 z)
    (hlgsLo : ((lnGbCENat160Lo 132 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 132 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 132 1 z lgsR caps ∧
      w6EnumCyFn 132 caps.toFn ≤ w6TopEnumCap 132 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 7) (boundQ24 := 2463288351) hyp cert_top155_132 ok_top155_132 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2463288351 : ℝ) / (D24 : ℝ)) ≤ (5815975134068132472776743064029459612687134007432607482773073911 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2463288351 D24 5815975134068132472776743064029459612687134007432607482773073911 1 = true)).2.2
  exact ⟨DW5Caps.unif 5815975134068132472776743064029459612687134007432607482773073911, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s133 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 133 125 8 25 z)
    (hlgsLo : ((lnGbCENat160Lo 133 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 133 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 133 1 z lgsR caps ∧
      w6EnumCyFn 133 caps.toFn ≤ w6TopEnumCap 133 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 8) (boundQ24 := 2486162223) hyp cert_top155_133 ok_top155_133 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2486162223 : ℝ) / (D24 : ℝ)) ≤ (22736130418356115985465943936296580139002318351112186038071886096 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2486162223 D24 22736130418356115985465943936296580139002318351112186038071886096 1 = true)).2.2
  exact ⟨DW5Caps.unif 22736130418356115985465943936296580139002318351112186038071886096, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s134 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 134 125 9 25 z)
    (hlgsLo : ((lnGbCENat160Lo 134 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 134 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 134 1 z lgsR caps ∧
      w6EnumCyFn 134 caps.toFn ≤ w6TopEnumCap 134 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 9) (boundQ24 := 2516768969) hyp cert_top155_134 ok_top155_134 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2516768969 : ℝ) / (D24 : ℝ)) ≤ (140929466569819879893044178968580024763391167235683038449645152001 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2516768969 D24 140929466569819879893044178968580024763391167235683038449645152001 1 = true)).2.2
  exact ⟨DW5Caps.unif 140929466569819879893044178968580024763391167235683038449645152001, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s135 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 135 125 10 25 z)
    (hlgsLo : ((lnGbCENat160Lo 135 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 135 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 135 1 z lgsR caps ∧
      w6EnumCyFn 135 caps.toFn ≤ w6TopEnumCap 135 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 10) (boundQ24 := 2312998334) hyp cert_top155_135 ok_top155_135 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2312998334 : ℝ) / (D24 : ℝ)) ≤ (748559632517614571879710835621878278385483211071753567458752 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2312998334 D24 748559632517614571879710835621878278385483211071753567458752 1 = true)).2.2
  exact ⟨DW5Caps.unif 748559632517614571879710835621878278385483211071753567458752, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s136 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 136 125 11 25 z)
    (hlgsLo : ((lnGbCENat160Lo 136 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 136 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 136 1 z lgsR caps ∧
      w6EnumCyFn 136 caps.toFn ≤ w6TopEnumCap 136 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 11) (boundQ24 := 2339917665) hyp cert_top155_136 ok_top155_136 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2339917665 : ℝ) / (D24 : ℝ)) ≤ (3724217901568629887928709775393180684155349942197361609575371 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2339917665 D24 3724217901568629887928709775393180684155349942197361609575371 1 = true)).2.2
  exact ⟨DW5Caps.unif 3724217901568629887928709775393180684155349942197361609575371, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s137 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 137 125 12 25 z)
    (hlgsLo : ((lnGbCENat160Lo 137 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 137 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 137 1 z lgsR caps ∧
      w6EnumCyFn 137 caps.toFn ≤ w6TopEnumCap 137 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 12) (boundQ24 := 2362688301) hyp cert_top155_137 ok_top155_137 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2362688301 : ℝ) / (D24 : ℝ)) ≤ (14470827005820120701662993479967981575685568559856117686177085 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2362688301 D24 14470827005820120701662993479967981575685568559856117686177085 1 = true)).2.2
  exact ⟨DW5Caps.unif 14470827005820120701662993479967981575685568559856117686177085, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s138 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 138 125 13 25 z)
    (hlgsLo : ((lnGbCENat160Lo 138 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 138 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 138 1 z lgsR caps ∧
      w6EnumCyFn 138 caps.toFn ≤ w6TopEnumCap 138 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 13) (boundQ24 := 2394189062) hyp cert_top155_138 ok_top155_138 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2394189062 : ℝ) / (D24 : ℝ)) ≤ (94603940039048416436843476368530304897035845132531604639954135 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2394189062 D24 94603940039048416436843476368530304897035845132531604639954135 1 = true)).2.2
  exact ⟨DW5Caps.unif 94603940039048416436843476368530304897035845132531604639954135, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s139 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 139 125 14 25 z)
    (hlgsLo : ((lnGbCENat160Lo 139 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 139 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 139 1 z lgsR caps ∧
      w6EnumCyFn 139 caps.toFn ≤ w6TopEnumCap 139 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 14) (boundQ24 := 2413460616) hyp cert_top155_139 ok_top155_139 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2413460616 : ℝ) / (D24 : ℝ)) ≤ (298392456944074533223384152712912506150036912945570367148836783 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2413460616 D24 298392456944074533223384152712912506150036912945570367148836783 1 = true)).2.2
  exact ⟨DW5Caps.unif 298392456944074533223384152712912506150036912945570367148836783, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s140 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 140 125 15 25 z)
    (hlgsLo : ((lnGbCENat160Lo 140 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 140 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 140 1 z lgsR caps ∧
      w6EnumCyFn 140 caps.toFn ≤ w6TopEnumCap 140 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 15) (boundQ24 := 2441966446) hyp cert_top155_140 ok_top155_140 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2441966446 : ℝ) / (D24 : ℝ)) ≤ (1631802406721066010607928163895423994922245167156474911964611779 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2441966446 D24 1631802406721066010607928163895423994922245167156474911964611779 1 = true)).2.2
  exact ⟨DW5Caps.unif 1631802406721066010607928163895423994922245167156474911964611779, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s141 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 141 125 16 25 z)
    (hlgsLo : ((lnGbCENat160Lo 141 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 141 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 141 1 z lgsR caps ∧
      w6EnumCyFn 141 caps.toFn ≤ w6TopEnumCap 141 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 16) (boundQ24 := 2470237891) hyp cert_top155_141 ok_top155_141 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2470237891 : ℝ) / (D24 : ℝ)) ≤ (8800347118185558903417058231192492172893792945211783358408989278 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2470237891 D24 8800347118185558903417058231192492172893792945211783358408989278 1 = true)).2.2
  exact ⟨DW5Caps.unif 8800347118185558903417058231192492172893792945211783358408989278, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s142 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 142 125 17 25 z)
    (hlgsLo : ((lnGbCENat160Lo 142 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 142 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 142 1 z lgsR caps ∧
      w6EnumCyFn 142 caps.toFn ≤ w6TopEnumCap 142 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 17) (boundQ24 := 2489381650) hyp cert_top155_142 ok_top155_142 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2489381650 : ℝ) / (D24 : ℝ)) ≤ (27545753994836373030647202266036482485035954464856202552363399630 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2489381650 D24 27545753994836373030647202266036482485035954464856202552363399630 1 = true)).2.2
  exact ⟨DW5Caps.unif 27545753994836373030647202266036482485035954464856202552363399630, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s143 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 143 125 18 25 z)
    (hlgsLo : ((lnGbCENat160Lo 143 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 143 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 143 1 z lgsR caps ∧
      w6EnumCyFn 143 caps.toFn ≤ w6TopEnumCap 143 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 18) (boundQ24 := 2523488202) hyp cert_top155_143 ok_top155_143 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2523488202 : ℝ) / (D24 : ℝ)) ≤ (210346787223594773360651309099543871255913374169826613374081129978 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2523488202 D24 210346787223594773360651309099543871255913374169826613374081129978 1 = true)).2.2
  exact ⟨DW5Caps.unif 210346787223594773360651309099543871255913374169826613374081129978, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s144 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 144 125 19 25 z)
    (hlgsLo : ((lnGbCENat160Lo 144 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 144 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 144 1 z lgsR caps ∧
      w6EnumCyFn 144 caps.toFn ≤ w6TopEnumCap 144 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 19) (boundQ24 := 2439766998) hyp cert_top155_144 ok_top155_144 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2439766998 : ℝ) / (D24 : ℝ)) ≤ (1431302683750435890476075529838380053606901866061656206662434102 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2439766998 D24 1431302683750435890476075529838380053606901866061656206662434102 1 = true)).2.2
  exact ⟨DW5Caps.unif 1431302683750435890476075529838380053606901866061656206662434102, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s145 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 145 125 20 25 z)
    (hlgsLo : ((lnGbCENat160Lo 145 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 145 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 145 1 z lgsR caps ∧
      w6EnumCyFn 145 caps.toFn ≤ w6TopEnumCap 145 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 20) (boundQ24 := 2466320548) hyp cert_top155_145 ok_top155_145 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2466320548 : ℝ) / (D24 : ℝ)) ≤ (6967798455147117020943477626449816188751514989028677902486219580 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2466320548 D24 6967798455147117020943477626449816188751514989028677902486219580 1 = true)).2.2
  exact ⟨DW5Caps.unif 6967798455147117020943477626449816188751514989028677902486219580, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s146 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 146 125 21 25 z)
    (hlgsLo : ((lnGbCENat160Lo 146 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 146 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 146 1 z lgsR caps ∧
      w6EnumCyFn 146 caps.toFn ≤ w6TopEnumCap 146 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 21) (boundQ24 := 2495066109) hyp cert_top155_146 ok_top155_146 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2495066109 : ℝ) / (D24 : ℝ)) ≤ (38655393189014165509539697167261671538660297752234300714066419127 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2495066109 D24 38655393189014165509539697167261671538660297752234300714066419127 1 = true)).2.2
  exact ⟨DW5Caps.unif 38655393189014165509539697167261671538660297752234300714066419127, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s147 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 147 125 22 25 z)
    (hlgsLo : ((lnGbCENat160Lo 147 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 147 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 147 1 z lgsR caps ∧
      w6EnumCyFn 147 caps.toFn ≤ w6TopEnumCap 147 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 22) (boundQ24 := 2525365180) hyp cert_top155_147 ok_top155_147 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2525365180 : ℝ) / (D24 : ℝ)) ≤ (235247011815663260520361547294300679450054751428324336330237769702 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2525365180 D24 235247011815663260520361547294300679450054751428324336330237769702 1 = true)).2.2
  exact ⟨DW5Caps.unif 235247011815663260520361547294300679450054751428324336330237769702, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s148 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 148 125 23 25 z)
    (hlgsLo : ((lnGbCENat160Lo 148 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 148 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 148 1 z lgsR caps ∧
      w6EnumCyFn 148 caps.toFn ≤ w6TopEnumCap 148 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 23) (boundQ24 := 2517221139) hyp cert_top155_148 ok_top155_148 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2517221139 : ℝ) / (D24 : ℝ)) ≤ (144779364632556286743264847951831906279995163195485630143200142710 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2517221139 D24 144779364632556286743264847951831906279995163195485630143200142710 1 = true)).2.2
  exact ⟨DW5Caps.unif 144779364632556286743264847951831906279995163195485630143200142710, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s149 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 149 125 24 25 z)
    (hlgsLo : ((lnGbCENat160Lo 149 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 149 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 149 1 z lgsR caps ∧
      w6EnumCyFn 149 caps.toFn ≤ w6TopEnumCap 149 := by
  obtain ⟨c, hc, hlog⟩ := log_bound_of_top34_cert (m_split := 24) (boundQ24 := 2530871710) hyp cert_top155_149 ok_top155_149 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  have hexp : Real.exp ((2530871710 : ℝ) / (D24 : ℝ)) ≤ (326653576358769911070856291936600292563620881140131267177548188802 : ℝ) := by simpa using (expMulCheckNat_sound (by decide : expMulCheckNat 1 2530871710 D24 326653576358769911070856291936600292563620881140131267177548188802 1 = true)).2.2
  exact ⟨DW5Caps.unif 326653576358769911070856291936600292563620881140131267177548188802, dw5_of_uniform hc (by omega) hlog hexp, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s150 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 150 125 25 25 z)
    (hlgsLo : ((lnGbCENat160Lo 150 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 150 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 150 1 z lgsR caps ∧
      w6EnumCyFn 150 caps.toFn ≤ w6TopEnumCap 150 := by
  exact ⟨{ n0 := 627599323897486316017791392368802288898010621155488005232007472771, n16 := 424262712040767647901357353355857002643238464550037902742408045287, n24 := 57250426978021823662970413736796280865401555275287967310325544012, n32 := 18431939540342251490781948217704870073981092825571308307048144901, n44 := 2403958991097888149283781771916808283031446096845313387696704465 }, dw5_of_box_sound rfl (mkTop34PolyConstrs_valid hyp) (mkTop34StepFn_valid hyp) ok_top155_150 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s151 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 151 125 26 25 z)
    (hlgsLo : ((lnGbCENat160Lo 151 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 151 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 151 1 z lgsR caps ∧
      w6EnumCyFn 151 caps.toFn ≤ w6TopEnumCap 151 := by
  exact ⟨{ n0 := 3859535077234801398014138621666013495838199963737248415645929168734, n16 := 2639766029024287104899390556958608053797501654841791644017980936240, n24 := 391635657565078959617124775207300558103644737993880020565550252402, n32 := 88661391494476220202487719014375999156323125329821219743838566258, n44 := 11398219242685332392325128870401643671128111629197322276278453234 }, dw5_of_box_sound rfl (mkTop34PolyConstrs_valid hyp) (mkTop34StepFn_valid hyp) ok_top155_151 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s152 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 152 125 27 25 z)
    (hlgsLo : ((lnGbCENat160Lo 152 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 152 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 152 1 z lgsR caps ∧
      w6EnumCyFn 152 caps.toFn ≤ w6TopEnumCap 152 := by
  set Sk := ∑ j ∈ Finset.Ico 0 76, z j
  by_cases hc0 : Sk ≤ (1006632960 : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 1419855794013918343289631868608626820541263568407139108096052103675, n16 := 511806411508127904603942407544083042043986226283906630180189876938, n24 := 39385807381368632248109246134612817562501348819110051702721126864, n32 := 1670189703661978319276268214714842192816697216026120884566003031, n44 := 5383227103641986394092058948390619136127818544599659901504689 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h) (fun _ h => by cases h; exact hc0)) (mkTop34StepFn_valid hyp) ok_top155_152_c0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hc1 : Sk ≤ (1342177280 : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 446540699615137528742342151558494119440572831190898766794582400764, n16 := 229821416955891399223210841323000504409550625756077984096199324955, n24 := 30122345992375804222451504649451566493686340949082541987669707274, n32 := 3636674815766319244837040315946864682797243711676567842590408395, n44 := 92922393576702778757023539197367090754454715917296186494456781 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc0) (fun _ h => by cases h; exact hc1)) (mkTop34StepFn_valid hyp) ok_top155_152_c1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hc2 : Sk ≤ (1677721600 : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 622697264256005515509626540441160508997547860371430384367153278317, n16 := 318574455121844319630978595391818395470656767600394556921901711389, n24 := 38241452981468620584243173775907557119621464269524652324061484783, n32 := 5564643364630609672226990547191086561300304296952336817642570501, n44 := 631075604279461542459206285347767313606007518110629761447401067 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc1) (fun _ h => by cases h; exact hc2)) (mkTop34StepFn_valid hyp) ok_top155_152_c2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hc3 : Sk ≤ (2013265920 : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 44994159795214310737450012843988390069530608547765957940282746053, n16 := 22997468435165446491819922987227269685375504535862408520034814025, n24 := 2818671645724349118822162945755265444632502666598870613957264695, n32 := 409017655125706210182236615410783399000583479248888589672602835, n44 := 51493541707863446751467938634019856249370489578707719745026185 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc2) (fun _ h => by cases h; exact hc3)) (mkTop34StepFn_valid hyp) ok_top155_152_c3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · exact ⟨{ n0 := 5760568388475340150035402270466934814944089655120686174814777996, n16 := 2057578588082256196251665074731604506873127998000375659558419497, n24 := 134938142170070024988234972078238562145833991387033446318658455, n32 := 12803047235102927996210982782217989564967103846106880789562499, n44 := 1883781255165737435846159057333090470729389051795176543176529 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc3) (fun _ h => by cases h)) (mkTop34StepFn_valid hyp) ok_top155_152_c4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s153 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 153 125 28 25 z)
    (hlgsLo : ((lnGbCENat160Lo 153 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 153 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 153 1 z lgsR caps ∧
      w6EnumCyFn 153 caps.toFn ≤ w6TopEnumCap 153 := by
  set Sk := ∑ j ∈ Finset.Ico 0 76, z j
  by_cases hc0 : Sk ≤ (1006632960 : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 4164196780512615428111508667233178701165883485321828342632885574301, n16 := 1577340459317834084947266519775236239322304580228089583775542104932, n24 := 139703158877906913235497979665456961764988400358366350012202983427, n32 := 6007079815038411047647106638453178817516134265995368276096354585, n44 := 16629193026544785318196786972944023778898676671049240531366328 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h) (fun _ h => by cases h; exact hc0)) (mkTop34StepFn_valid hyp) ok_top155_153_c0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hc1 : Sk ≤ (1342177280 : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 2549261470896556471648782105431561194355948060347902707662074027249, n16 := 1283863532629017564952964910091072921406807710643234071896621712240, n24 := 177151616508391205178673912810344660384136196402928498792903767567, n32 := 15745458105660686307802231697233775982688847498401026031486399274, n44 := 363811663542380068852083282179396539577688171734294292893777565 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc0) (fun _ h => by cases h; exact hc1)) (mkTop34StepFn_valid hyp) ok_top155_153_c1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hc2 : Sk ≤ (1677721600 : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 3754200505524990114759451899572202113954441589460541041572369288293, n16 := 1862511272562459838259769483110272378711321539830472796025558540764, n24 := 246053541647754556325897464521202693085284765963036462245462919461, n32 := 26130277754667519045692281413178048127249938402116429262659382392, n44 := 2816714384570097193893618828729268569204239246352754371058134669 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc1) (fun _ h => by cases h; exact hc2)) (mkTop34StepFn_valid hyp) ok_top155_153_c2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hc3 : Sk ≤ (2013265920 : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 317680651238628208812117219402226669787127809193816831013883495667, n16 := 156737382829225904184681574498607292168979608583142338869096047182, n24 := 20890859161987140826695241482270883569062750073790639576989959824, n32 := 2224500833598241954240622257260336692149509957779124804114820873, n44 := 279892903079348910840773390596420145479104960400975573672311730 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc2) (fun _ h => by cases h; exact hc3)) (mkTop34StepFn_valid hyp) ok_top155_153_c3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · exact ⟨{ n0 := 46492644582509298779804009011764863388326729640828260713365872423, n16 := 16324344823097851922489386385353331419911028859058797712482335396, n24 := 1200165168022994867077370112650261821005823005148764597932177494, n32 := 88764114839059541787817542500388227405617095712124504419349205, n44 := 12190421933675514250207174420087777711457817201358541776687120 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc3) (fun _ h => by cases h)) (mkTop34StepFn_valid hyp) ok_top155_153_c4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s154 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 154 125 29 25 z)
    (hlgsLo : ((lnGbCENat160Lo 154 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 154 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 154 1 z lgsR caps ∧
      w6EnumCyFn 154 caps.toFn ≤ w6TopEnumCap 154 := by
  set Sk := ∑ j ∈ Finset.Ico 0 77, z j
  by_cases hc0 : Sk ≤ (1006632960 : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 714032262503372376373950037121009361878111044794849263327647862131, n16 := 378839020644243699303335453063254320046028477934708606120477974703, n24 := 67085500251782748361883199496422969689160766610102689243492295776, n32 := 3162811555787695830423566587209371742164426641564263915892373730, n44 := 16502665750165211882093576450178759455063510673651594136529785 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h) (fun _ h => by cases h; exact hc0)) (mkTop34StepFn_valid hyp) ok_top155_154_c0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hc1 : Sk ≤ (1258291200 : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 1707038727249845594410605993091634156598594837988538963500905837147, n16 := 1195779520307625897419789748982857649244716185811352136740388393980, n24 := 241344795665418106042166768151232601777220865889301184972769168369, n32 := 16376166805393393286332513990230313266680232790392549769285849729, n44 := 290201507218842953017334704718469113745472474392943158099191646 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc0) (fun _ h => by cases h; exact hc1)) (mkTop34StepFn_valid hyp) ok_top155_154_c1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hc2 : Sk ≤ (1509949440 : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 3686212805732386828401849557306077767731433790689358127852710094624, n16 := 2468905261351826496325833470756386121394412031793752729062329590299, n24 := 460637853958825515328354546533057392505469442902226284864030914796, n32 := 39975520717853768627295604382598581443891075794147667118076921846, n44 := 2393893914296868182024754231806539959471086372282444222124997936 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc1) (fun _ h => by cases h; exact hc2)) (mkTop34StepFn_valid hyp) ok_top155_154_c2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hc3 : Sk ≤ (1761607680 : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 6210012966046591809872808677270733306987388769147794645722820896385, n16 := 3259175280763370817719675591333223852853656366508629711181078568638, n24 := 488420681395019471754336108503210145410028799830499610214933436980, n32 := 34209667393770786366406795922360162676875808186216938515814346674, n44 := 4224242694545857082174889020791398837767220552260949158448562138 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc2) (fun _ h => by cases h; exact hc3)) (mkTop34StepFn_valid hyp) ok_top155_154_c3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hc4 : Sk ≤ (2013265920 : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 481328610671116959388226763000702211199483529638570372034650294749, n16 := 255031345456515741431407069489121622270086288264171979166282103749, n24 := 38298083871795004617053997826176875163060319301307301268947048686, n32 := 2800817989386671584877676733263803391957029249969515601563675174, n44 := 364231507746673673150990116001050512627015577418880941052770436 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc3) (fun _ h => by cases h; exact hc4)) (mkTop34StepFn_valid hyp) ok_top155_154_c4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hc5 : Sk ≤ (2214592512 : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 279720782363461447467367504966857674723292767787222393577470158435, n16 := 107577676827084679967972883248761400050466738510653870965589018191, n24 := 9033149723770276230918983810093313251737201178896352074956070785, n32 := 465074647688007486531065368360928054878154736848777687846239399, n44 := 56821085330199305046839372188339493214232088429967593175316783 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc4) (fun _ h => by cases h; exact hc5)) (mkTop34StepFn_valid hyp) ok_top155_154_c5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · exact ⟨{ n0 := 532603295406126569258604231552680755109210147915230215531095990886, n16 := 119848523779354051852461568280469768780947863098335859393403831590, n24 := 6003443187765278500061978998728468573003264571161448226414186966, n32 := 259425299352824279529894654385460046404342002417281153913866527, n44 := 39622432004714071483910630923092424127794458909232444004445909 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc5) (fun _ h => by cases h)) (mkTop34StepFn_valid hyp) ok_top155_154_c6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

private theorem w6_top155_dw5_s155 {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp 155 125 30 25 z)
    (hlgsLo : ((lnGbCENat160Lo 155 + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 155 + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap 155 1 z lgsR caps ∧
      w6EnumCyFn 155 caps.toFn ≤ w6TopEnumCap 155 := by
  set Sk := ∑ j ∈ Finset.Ico 0 77, z j
  by_cases hc0 : Sk ≤ (1006632960 : ℝ) / (D24 : ℝ)
  · exact ⟨{ n0 := 3709319249152605041253222616386253444393412866381761381721887215652, n16 := 2072659897222542110804232060229504676023149384332066543032091321033, n24 := 362241014583287829984590265044495369303112713687202718460172715764, n32 := 14469177116896067466203139073090939937088276044978685484244344330, n44 := 64439567831201266601569861245984689355120767338784411211974819 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h) (fun _ h => by cases h; exact hc0)) (mkTop34StepFn_valid hyp) ok_top155_155_c0 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
  · by_cases hc1 : Sk ≤ (1258291200 : ℝ) / (D24 : ℝ)
    · exact ⟨{ n0 := 11182010562151252047733087639919642255814368147646203966643075837755, n16 := 7601644963071019045591188231580771353854249058476314359984877524296, n24 := 1513253187448342802899472677636566940808223113848006972182561915968, n32 := 80800863113668744731374723967389486911432773510850662799984174153, n44 := 1227892131859510997114833900964931084685081356241464263205466834 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc0) (fun _ h => by cases h; exact hc1)) (mkTop34StepFn_valid hyp) ok_top155_155_c1 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
    · by_cases hc2 : Sk ≤ (1509949440 : ℝ) / (D24 : ℝ)
      · exact ⟨{ n0 := 11949689975317639960396499814974284194017421709208892891298816152997, n16 := 8664948116102081387094547634889202350236227858375605121525797928488, n24 := 1799403419538379040515601131010538991801440355909429046776619860587, n32 := 116776816037433829582274881624610920430139693026747718919625346782, n44 := 6534206238495480790139721050180869740714438537837421505273371613 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc1) (fun _ h => by cases h; exact hc2)) (mkTop34StepFn_valid hyp) ok_top155_155_c2 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
      · by_cases hc3 : Sk ≤ (1761607680 : ℝ) / (D24 : ℝ)
        · exact ⟨{ n0 := 11652166843946375950436696480253136555411943696684806211404267221837, n16 := 7800083671106601056033152020182125432117647896642717022958632238346, n24 := 1443512484899056175931226294671007933665189083542795081979009188830, n32 := 88267876469417967897446940673896532059477727337176090847992355551, n44 := 11313674381350395345705206980675005327421923518695224692096002316 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc2) (fun _ h => by cases h; exact hc3)) (mkTop34StepFn_valid hyp) ok_top155_155_c3 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
        · by_cases hc4 : Sk ≤ (2013265920 : ℝ) / (D24 : ℝ)
          · exact ⟨{ n0 := 4330229418834353546862502342880608889284346337973984805396339461568, n16 := 2161389133450220656756791447872806288270279732843406473171390350148, n24 := 313462720703945228264491665570752981429228932820489169577220344964, n32 := 16543268507214432977782373759851039243742680837853274734419831751, n44 := 1958116406176818898169660965253832999964396690714279524100660604 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc3) (fun _ h => by cases h; exact hc4)) (mkTop34StepFn_valid hyp) ok_top155_155_c4 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
          · by_cases hc5 : Sk ≤ (2214592512 : ℝ) / (D24 : ℝ)
            · exact ⟨{ n0 := 3443022773655321043926606867140369484235914628998757692726469317130, n16 := 995591496775156589437992099380806571391723586915168715983378212597, n24 := 83118549916232635675559383649354864469501072257697908528970374918, n32 := 3267066154519474946305588834473963968030793277259787947473798390, n44 := 356108095747584726854908493835312873430240934873528912615729076 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc4) (fun _ h => by cases h; exact hc5)) (mkTop34StepFn_valid hyp) ok_top155_155_c5 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩
            · exact ⟨{ n0 := 3662913626257455227931621316167717765489479689471300426290225944579, n16 := 838984367124366133881094658217401667000833407889206599719076478226, n24 := 45374214984794235336242375332470886780953745903862397426584692015, n32 := 2114193935357746339352168683598645188861241499513510710375367577, n44 := 278128125994057179855960927179062473743060491716436780731475385 }, dw5_of_box_sound rfl (mkTop34CutConstrs_valid hyp (by omega) (fun _ h => by cases h; exact le_of_not_ge hc5) (fun _ h => by cases h)) (mkTop34StepFn_valid hyp) ok_top155_155_c6 (by decide) hlgsLo hlgsHi, Nat.le_of_ble_eq_true (by decide)⟩

theorem w6_top155_dw5_bound {s : Nat} (h1 : 126 ≤ s) (h2 : s ≤ 155) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 125 (s - 125) 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ caps : DW5Caps,
      DW5LogBoundsCap s 1 z lgsR caps ∧
      w6EnumCyFn s caps.toFn ≤ w6TopEnumCap s := by
  if hle : s ≤ 140 then
    if hle : s ≤ 132 then
      if hle : s ≤ 128 then
        if hle : s ≤ 126 then
          have hs : s = 126 := by omega
          subst hs
          exact w6_top155_dw5_s126 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 127 then
            have hs : s = 127 := by omega
            subst hs
            exact w6_top155_dw5_s127 hyp hlgsLo hlgsHi
          else
            have hs : s = 128 := by omega
            subst hs
            exact w6_top155_dw5_s128 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 130 then
          if hle : s ≤ 129 then
            have hs : s = 129 := by omega
            subst hs
            exact w6_top155_dw5_s129 hyp hlgsLo hlgsHi
          else
            have hs : s = 130 := by omega
            subst hs
            exact w6_top155_dw5_s130 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 131 then
            have hs : s = 131 := by omega
            subst hs
            exact w6_top155_dw5_s131 hyp hlgsLo hlgsHi
          else
            have hs : s = 132 := by omega
            subst hs
            exact w6_top155_dw5_s132 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 136 then
        if hle : s ≤ 134 then
          if hle : s ≤ 133 then
            have hs : s = 133 := by omega
            subst hs
            exact w6_top155_dw5_s133 hyp hlgsLo hlgsHi
          else
            have hs : s = 134 := by omega
            subst hs
            exact w6_top155_dw5_s134 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 135 then
            have hs : s = 135 := by omega
            subst hs
            exact w6_top155_dw5_s135 hyp hlgsLo hlgsHi
          else
            have hs : s = 136 := by omega
            subst hs
            exact w6_top155_dw5_s136 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 138 then
          if hle : s ≤ 137 then
            have hs : s = 137 := by omega
            subst hs
            exact w6_top155_dw5_s137 hyp hlgsLo hlgsHi
          else
            have hs : s = 138 := by omega
            subst hs
            exact w6_top155_dw5_s138 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 139 then
            have hs : s = 139 := by omega
            subst hs
            exact w6_top155_dw5_s139 hyp hlgsLo hlgsHi
          else
            have hs : s = 140 := by omega
            subst hs
            exact w6_top155_dw5_s140 hyp hlgsLo hlgsHi
  else
    if hle : s ≤ 147 then
      if hle : s ≤ 143 then
        if hle : s ≤ 141 then
          have hs : s = 141 := by omega
          subst hs
          exact w6_top155_dw5_s141 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 142 then
            have hs : s = 142 := by omega
            subst hs
            exact w6_top155_dw5_s142 hyp hlgsLo hlgsHi
          else
            have hs : s = 143 := by omega
            subst hs
            exact w6_top155_dw5_s143 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 145 then
          if hle : s ≤ 144 then
            have hs : s = 144 := by omega
            subst hs
            exact w6_top155_dw5_s144 hyp hlgsLo hlgsHi
          else
            have hs : s = 145 := by omega
            subst hs
            exact w6_top155_dw5_s145 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 146 then
            have hs : s = 146 := by omega
            subst hs
            exact w6_top155_dw5_s146 hyp hlgsLo hlgsHi
          else
            have hs : s = 147 := by omega
            subst hs
            exact w6_top155_dw5_s147 hyp hlgsLo hlgsHi
    else
      if hle : s ≤ 151 then
        if hle : s ≤ 149 then
          if hle : s ≤ 148 then
            have hs : s = 148 := by omega
            subst hs
            exact w6_top155_dw5_s148 hyp hlgsLo hlgsHi
          else
            have hs : s = 149 := by omega
            subst hs
            exact w6_top155_dw5_s149 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 150 then
            have hs : s = 150 := by omega
            subst hs
            exact w6_top155_dw5_s150 hyp hlgsLo hlgsHi
          else
            have hs : s = 151 := by omega
            subst hs
            exact w6_top155_dw5_s151 hyp hlgsLo hlgsHi
      else
        if hle : s ≤ 153 then
          if hle : s ≤ 152 then
            have hs : s = 152 := by omega
            subst hs
            exact w6_top155_dw5_s152 hyp hlgsLo hlgsHi
          else
            have hs : s = 153 := by omega
            subst hs
            exact w6_top155_dw5_s153 hyp hlgsLo hlgsHi
        else
          if hle : s ≤ 154 then
            have hs : s = 154 := by omega
            subst hs
            exact w6_top155_dw5_s154 hyp hlgsLo hlgsHi
          else
            have hs : s = 155 := by omega
            subst hs
            exact w6_top155_dw5_s155 hyp hlgsLo hlgsHi

/-! ## Section 2: Certified All-`k ≤ n` Hermite Factors via `gsIterUQ24_mono_k` -/

theorem gs_hermite_sq_bound {n β T gammaNum gammaDen : Nat}
    (hβ2 : 2 ≤ β) (hβ160 : β ≤ 160) (hden : 0 < gammaDen)
    (hchk : expMulCheckNat 1 ((gsIterUQ24 n β T).getD 1 0) D24 (gammaNum * gammaNum) (gammaDen * gammaDen) = true) :
    ∀ k, 2 ≤ k → k ≤ n →
      Real.exp (((gsIterUQ24 k β T).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
        ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by
  intro k hk hkn
  have hmono : (gsIterUQ24 k β T).getD 1 0 ≤ (gsIterUQ24 n β T).getD 1 0 :=
    gsIterUQ24_mono_k hk hkn hβ2 hβ160 1 (by omega)
  have hexp_le : Real.exp (((gsIterUQ24 k β T).getD 1 0 : ℝ) / (D24 : ℝ)) ≤
      Real.exp (((gsIterUQ24 n β T).getD 1 0 : ℝ) / (D24 : ℝ)) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (by exact_mod_cast hmono) (by unfold D24; positivity))
  have hmain := (expMulCheckNat_sound hchk).2.2
  simp only [Nat.cast_one, one_mul, Nat.cast_mul] at hmain
  have hsq : ((gammaNum : ℝ) * (gammaNum : ℝ)) / ((gammaDen : ℝ) * (gammaDen : ℝ)) =
      ((gammaNum : ℝ) / (gammaDen : ℝ)) ^ 2 := by ring
  rw [hsq] at hmain
  exact hexp_le.trans hmain

theorem hermite_dim256_all_k :
    ∀ k, 2 ≤ k → k ≤ 256 →
      Real.exp (((gsIterUQ24 k 155 8).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((12369 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim384_all_k :
    ∀ k, 2 ≤ k → k ≤ 384 →
      Real.exp (((gsIterUQ24 k 155 21).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((40812 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim512_all_k :
    ∀ k, 2 ≤ k → k ≤ 512 →
      Real.exp (((gsIterUQ24 k 155 30).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((13646 : ℝ) / 100) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim640_all_k :
    ∀ k, 2 ≤ k → k ≤ 640 →
      Real.exp (((gsIterUQ24 k 155 48).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((4587 : ℝ) / 10) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim768_all_k :
    ∀ k, 2 ≤ k → k ≤ 768 →
      Real.exp (((gsIterUQ24 k 155 58).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((1547 : ℝ) / 1) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim896_all_k :
    ∀ k, 2 ≤ k → k ≤ 896 →
      Real.exp (((gsIterUQ24 k 155 89).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((5221 : ℝ) / 1) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim1024_all_k :
    ∀ k, 2 ≤ k → k ≤ 1024 →
      Real.exp (((gsIterUQ24 k 155 120).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((17645 : ℝ) / 1) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

#print axioms w6_top155_dw5_bound
#print axioms hermite_dim256_all_k
#print axioms hermite_dim512_all_k
#print axioms hermite_dim768_all_k
#print axioms hermite_dim1024_all_k

end HermiteSVP.W6.CertsTop146
