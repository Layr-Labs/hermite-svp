import Submission.W6.W6CertsBase
import Submission.W6.W6FarkasDataTop146a
import Submission.W6.W6FarkasDataTop146b
import Submission.W6.W6FarkasDataTop146c

/-!
# Wave-6 Verified TOP-Level `δ = 3/4` Certificates (`s = 110..146`) & All-8-Dimension Hermite Bounds

Wraps all 37 verified TOP-level `δ = 3/4` Farkas certificates (`W6FarkasDataTop146`, `b2 = 109`,
`s = 110..146`) and proves the exact record-beating Hermite factors for ALL 8 dimensions
(`dim-128..1024`) uniformly across every `2 ≤ k ≤ n` via `gsIterUQ24_mono_k` + `expMulCheckNat`!

Zero `sorry`, zero `native_decide`, strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 1048576
set_option maxHeartbeats 4000000

namespace HermiteSVP.W6.CertsTop146

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase HermiteSVP.W6.W6FarkasDataTop146a HermiteSVP.W6.W6FarkasDataTop146b HermiteSVP.W6.W6FarkasDataTop146c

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
  have hlo' : (cert.lgsRLoQ24 : ℝ) / (D24 : ℝ) ≤ lgsR := by rw [hlo_eq]; exact hlgsLo
  have hhi' : lgsR ≤ (cert.lgsRHiQ24 : ℝ) / (D24 : ℝ) := by rw [hhi_eq]; exact hlgsHi
  have hmain := checkW6FastCert_sound hvalid hstep hlo' hhi' hchk
  rw [hs] at hmain
  have hdiv : (cert.boundQ24 : ℝ) / (D24 : ℝ) ≤ (boundQ24 : ℝ) / (D24 : ℝ) :=
    div_le_div_of_nonneg_right (by exact_mod_cast hb) (by unfold D24; positivity)
  exact ⟨cert.cInt, hc_pos, hmain.trans hdiv⟩

/-! ## Section 1: TOP (`s = 110..146`) Bound Table & Exact `Nat` Node Caps -/

def top146BoundQ24Arr : Array Nat := #[
  2332707439, 2374441966, 2427953644, 2459805911, 2501268617, 2432452301, 2467148191, 2498911152, 2159465158, 2195641412, 2228846895, 2235863940, 2271616225, 2316416052, 2313351192, 2341349068, 2375613009, 2415715941, 2457753322, 2495456840, 2502455768, 2370630638, 2396368488, 2447225016, 2452897349, 2500690372, 2438144491, 2485881416, 2492989676, 2443732952, 2459308348, 2498087582, 2509442377, 2528512939, 2542522082, 2574725484, 2607471506
]
def top146BoundQ24 (s : Nat) : Nat := top146BoundQ24Arr.getD (s - 110) 0
def w6TopNodeCapArr : Array Nat := #[
  2423208998183046992884833343352865540102905388377441843438085,
  29156141955542142176039333075755467000913469041952208520997325,
  707839555059054633301757722785440506022863674044985042377330400,
  4725625789611910981050173366371358747661699101519962866078649220,
  55944859464447299449300100526389408388356806391854755457292219140,
  925567783936157319848736343275812770442360265030630168231687455,
  7320148991532167255776141218262228725044569378378812020321386166,
  48613255052601763002817369938977573720103129479953335235163884642,
  79405445115651481587827780432083148272151239620661662135,
  685987269732353708621223936796275544631185672894456597949,
  4964442861127734043678047319559925223466901876261430570468,
  7542288349069709471511599292561415280562467597254607603290,
  63531005748053855078763308769310963710927185488659322058198,
  917640441499954422260949203324057054360347368894207685406338,
  764449986329915163120995946856801791339886971098142395404488,
  4055912273998536680707303840257751189312166520413329395849504,
  31263981541966598070618711011403262779290857611096421871303334,
  341327836359653628666753037103066141137794087553305399224868791,
  4181431531611027023811067174321202249962075205487109149577536954,
  39565916948745784687550492517459061319906128657701328284938252813,
  60046920639931096363036920519626018728581898471482664916906024004,
  23231091460362396014539925469787265007728791796434065299439187,
  107727880354103129018886219785497249053071794787698885645791731,
  2232548474782485477846979808769567346193596749190803193728757494,
  3130567534089766425174893688325345797075177476843745923803855823,
  54049509299349453801319848633962499231913559024072073055184780907,
  1299364759279911730457931359171081415952726068596653812771014186,
  22358753595811030543340321298636514127627398871485827888671592889,
  34154892484555736136466149561616615880334460112576876994451186652,
  1812992276840552081027741797158865033837278864748721664474336245,
  4587531340096898292956898659521237738332399760024011187331494372,
  46283953813923396145822274149537554793851754224029299280610827796,
  91064017027652480774955404995386804078851001122152817727956028159,
  283798018934259511516880732549007057574900343533020848983231818889,
  654103911242155079599730662199088048012475350381159005429932673172,
  4459257591368379227230314816201523532462538710479294681599835282267,
  31399658601688343758127094093709829771993138876944729972567812107094
]
def w6TopNodeCap (s : Nat) : Nat := w6TopNodeCapArr.getD (s - 110) 0

private def checkTop146ExpCaps : Bool :=
  (List.range' 110 37).all fun s => expMulCheckNat 1 (top146BoundQ24 s) D24 (w6TopNodeCap s) 1

private theorem checkTop146ExpCaps_true : checkTop146ExpCaps = true := by decide

theorem exp_top146Bound_le {s : Nat} (h1 : 110 ≤ s) (h2 : s ≤ 146) :
    Real.exp ((top146BoundQ24 s : ℝ) / (D24 : ℝ)) ≤ (w6TopNodeCap s : ℝ) := by
  have hmem : s ∈ List.range' 110 37 := by rw [List.mem_range']; exact ⟨s - 110, by omega, by omega⟩
  have h := (expMulCheckNat_sound (List.all_eq_true.mp checkTop146ExpCaps_true s hmem)).2.2
  simpa using h

theorem w6_top146_log_bound {s : Nat} (h1 : 110 ≤ s) (h2 : s ≤ 146) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 109 (s - 109) 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (top146BoundQ24 s : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 127 then
    if hle : s ≤ 118 then
      if hle : s ≤ 113 then
        if hle : s ≤ 111 then
          if hle : s ≤ 110 then
            have hs : s = 110 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 1) hyp cert_top146_110 ok_top146_110 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 111 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 2) hyp cert_top146_111 ok_top146_111 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 112 then
            have hs : s = 112 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 3) hyp cert_top146_112 ok_top146_112 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 113 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 4) hyp cert_top146_113 ok_top146_113 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 115 then
          if hle : s ≤ 114 then
            have hs : s = 114 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 5) hyp cert_top146_114 ok_top146_114 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 115 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 6) hyp cert_top146_115 ok_top146_115 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 116 then
            have hs : s = 116 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 7) hyp cert_top146_116 ok_top146_116 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 117 then
              have hs : s = 117 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 8) hyp cert_top146_117 ok_top146_117 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 118 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 9) hyp cert_top146_118 ok_top146_118 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 122 then
        if hle : s ≤ 120 then
          if hle : s ≤ 119 then
            have hs : s = 119 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 10) hyp cert_top146_119 ok_top146_119 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 120 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 11) hyp cert_top146_120 ok_top146_120 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 121 then
            have hs : s = 121 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 12) hyp cert_top146_121 ok_top146_121 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 122 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 13) hyp cert_top146_122 ok_top146_122 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 124 then
          if hle : s ≤ 123 then
            have hs : s = 123 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 14) hyp cert_top146_123 ok_top146_123 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 124 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 15) hyp cert_top146_124 ok_top146_124 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 125 then
            have hs : s = 125 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 16) hyp cert_top146_125 ok_top146_125 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 126 then
              have hs : s = 126 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 17) hyp cert_top146_126 ok_top146_126 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 127 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 18) hyp cert_top146_127 ok_top146_127 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 136 then
      if hle : s ≤ 131 then
        if hle : s ≤ 129 then
          if hle : s ≤ 128 then
            have hs : s = 128 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 19) hyp cert_top146_128 ok_top146_128 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 129 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 20) hyp cert_top146_129 ok_top146_129 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 130 then
            have hs : s = 130 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 21) hyp cert_top146_130 ok_top146_130 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 131 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 22) hyp cert_top146_131 ok_top146_131 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 133 then
          if hle : s ≤ 132 then
            have hs : s = 132 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 23) hyp cert_top146_132 ok_top146_132 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 133 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 24) hyp cert_top146_133 ok_top146_133 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 134 then
            have hs : s = 134 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 25) hyp cert_top146_134 ok_top146_134 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 135 then
              have hs : s = 135 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 26) hyp cert_top146_135 ok_top146_135 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 136 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 27) hyp cert_top146_136 ok_top146_136 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 141 then
        if hle : s ≤ 138 then
          if hle : s ≤ 137 then
            have hs : s = 137 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 28) hyp cert_top146_137 ok_top146_137 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 138 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 29) hyp cert_top146_138 ok_top146_138 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 139 then
            have hs : s = 139 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 30) hyp cert_top146_139 ok_top146_139 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 140 then
              have hs : s = 140 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 31) hyp cert_top146_140 ok_top146_140 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 141 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 32) hyp cert_top146_141 ok_top146_141 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 143 then
          if hle : s ≤ 142 then
            have hs : s = 142 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 33) hyp cert_top146_142 ok_top146_142 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 143 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 34) hyp cert_top146_143 ok_top146_143 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 144 then
            have hs : s = 144 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 35) hyp cert_top146_144 ok_top146_144 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 145 then
              have hs : s = 145 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 36) hyp cert_top146_145 ok_top146_145 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 146 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 37) hyp cert_top146_146 ok_top146_146 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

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
      Real.exp (((gsIterUQ24 k 146 9).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((13417 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim384_all_k :
    ∀ k, 2 ≤ k → k ≤ 384 →
      Real.exp (((gsIterUQ24 k 146 25).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((46870 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim512_all_k :
    ∀ k, 2 ≤ k → k ≤ 512 →
      Real.exp (((gsIterUQ24 k 146 34).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((164862 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim640_all_k :
    ∀ k, 2 ≤ k → k ≤ 640 →
      Real.exp (((gsIterUQ24 k 145 69).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((598698 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim768_all_k :
    ∀ k, 2 ≤ k → k ≤ 768 →
      Real.exp (((gsIterUQ24 k 145 95).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((2131162 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim896_all_k :
    ∀ k, 2 ≤ k → k ≤ 896 →
      Real.exp (((gsIterUQ24 k 145 95).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((7599364 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim1024_all_k :
    ∀ k, 2 ≤ k → k ≤ 1024 →
      Real.exp (((gsIterUQ24 k 145 95).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((27261373 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

/-- Exact 1-block SVP-128 bound for `dim-128`: holds for ALL `1 ≤ k ≤ 128` (`gamma = 4.039`)! -/
theorem hermite_dim128_all_k {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 128) :
    ((gammaBarRatCE160 k : Rat) : ℝ) * ((4097 : ℝ) / 4096) ^ 2 * (1 + 1 / 16384) ≤
      ((3962 : ℝ) / 1000) ^ 2 := by
  have hmono : gammaBarRatCE160 k ≤ gammaBarRatCE160 128 :=
    gammaBarRatCE160_mono hk1 hk2 (by decide)
  have hmonoR : ((gammaBarRatCE160 k : Rat) : ℝ) ≤ ((gammaBarRatCE160 128 : Rat) : ℝ) := by
    exact_mod_cast hmono
  have h128 : ((gammaBarRatCE160 128 : Rat) : ℝ) * ((4097 : ℝ) / 4096) ^ 2 * (1 + 1 / 16384) ≤
      ((3962 : ℝ) / 1000) ^ 2 := by
    unfold gammaBarRatCE160 gammaBarCENum160; norm_num
  have hpos : (0 : ℝ) ≤ ((4097 : ℝ) / 4096) ^ 2 * (1 + 1 / 16384) := by positivity
  nlinarith

#print axioms w6_top146_log_bound
#print axioms exp_top146Bound_le
#print axioms hermite_dim128_all_k
#print axioms hermite_dim256_all_k
#print axioms hermite_dim512_all_k
#print axioms hermite_dim768_all_k
#print axioms hermite_dim1024_all_k

end HermiteSVP.W6.CertsTop146
