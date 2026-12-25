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
  2337282541, 2372969955, 2417722544, 2491457109, 2503672279, 2437000677, 2468749791, 2502592507, 2539483948, 2209760723, 2235622642, 2247699768, 2274132054, 2308815151, 2344652181, 2391806557, 2386586803, 2420478907, 2459992868, 2505540883, 2544699347, 2546009480, 2415400334, 2459643547, 2460437745, 2515924570, 2540295760, 2505561225, 2518037432, 2460962563, 2489590180, 2526724002, 2534022122, 2544534211, 2569341370, 2601772074, 2637503312
]
def top146BoundQ24 (s : Nat) : Nat := top146BoundQ24Arr.getD (s - 110) 0
def w6TopNodeCapArr : Array Nat := #[
  3182891513026845041786285743546779260491816538668759752485660,
  26707009063511599251106357768632251243896623995967683754403354,
  384670771092371717172868734522948655791191663977789770968390251,
  31173114535232545704252920019139230044328011228449181561795023928,
  64562644058128153182145618490912155757163357231487995953451332828,
  1213730688303056085990455521037397710932479515616962542053262768,
  8053392902022188570199869052875569832153471253259864917193421374,
  60538319637047844833507600910353318481797874251609265852506805495,
  545759223485760991453729746245191053755846571657599791113551153426,
  1591474265581671535841794957377596302224403708772354088619,
  7434587849030183736338275806994465717043657944335064969428,
  15272434436440014772940610545611168160532812573398188279971,
  73809286046440980170635391328336993368858230101223163019407,
  583334014623140827970314700504292230105673334496650594426258,
  4938522658985916506346375772463648270585819443905386503891083,
  82078532174865785814113975429162069856939146300813796713456692,
  60132656040564273594684514833461274107862123628412521366253218,
  453356994235766667023400066616202970451112221468688212690859106,
  4778582210828349800404574291432346639140548113713635828019818721,
  72169211689586400586432115644281882204917571732322455096054650525,
  744747844954609984547897713536218258507074648269416232286228318765,
  805240831648078594660541907546668875314130386753575670461006347061,
  334964835805629161216099118990330921423468787171078965006613740,
  4680111958617663093223787128280147560738936897422646518405874807,
  4906994929462351282903814112552534148110651952575464951903905884,
  134018666644551221585482214955468577601061112387618698598717434460,
  572816719713935456232861893125976829295021940300451203540701332892,
  72256768443507084656438914491786767018721217065019418993964687560,
  151997764675627436130507196478838983251103637566519511762327174766,
  5062927801592033667503771987972613795467502675372733925883585925,
  27890263309169915091659495604247906405099599606532034226177467303,
  255093124354393516897393064674938214390817475363480672904726288608,
  394109024912845169748797023316863182542255319686162572227900906990,
  737452964885918430676155436892247120608061540398959602830936800670,
  3235111959344516946290225428454430510859687331447732157554382831118,
  22355762721994500586934013335122681729283035102533565841791893530037,
  188073318496503819248911482009811880284641275050175998790494323664850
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
      Real.exp (((gsIterUQ24 k 146 14).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((13848 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim384_all_k :
    ∀ k, 2 ≤ k → k ≤ 384 →
      Real.exp (((gsIterUQ24 k 145 28).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((49959 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim512_all_k :
    ∀ k, 2 ≤ k → k ≤ 512 →
      Real.exp (((gsIterUQ24 k 145 40).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((179510 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim640_all_k :
    ∀ k, 2 ≤ k → k ≤ 640 →
      Real.exp (((gsIterUQ24 k 144 55).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((667223 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim768_all_k :
    ∀ k, 2 ≤ k → k ≤ 768 →
      Real.exp (((gsIterUQ24 k 144 68).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((2428040 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim896_all_k :
    ∀ k, 2 ≤ k → k ≤ 896 →
      Real.exp (((gsIterUQ24 k 144 82).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((8857340 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

theorem hermite_dim1024_all_k :
    ∀ k, 2 ≤ k → k ≤ 1024 →
      Real.exp (((gsIterUQ24 k 144 95).getD 1 0 : ℝ) / (D24 : ℝ)) ≤ ((32449000 : ℝ) / 1000) ^ 2 :=
  gs_hermite_sq_bound (by decide) (by decide) (by decide) (by decide)

/-- Exact 1-block SVP-128 bound for `dim-128`: holds for ALL `1 ≤ k ≤ 128` (`gamma = 4.039`)! -/
theorem hermite_dim128_all_k {k : Nat} (hk1 : 1 ≤ k) (hk2 : k ≤ 128) :
    ((gammaBarRatCE160 k : Rat) : ℝ) * ((257 : ℝ) / 256) ^ 2 * (1 + 1 / 16384) ≤
      ((4039 : ℝ) / 1000) ^ 2 := by
  have hmono : gammaBarRatCE160 k ≤ gammaBarRatCE160 128 :=
    gammaBarRatCE160_mono hk1 hk2 (by decide)
  have hmonoR : ((gammaBarRatCE160 k : Rat) : ℝ) ≤ ((gammaBarRatCE160 128 : Rat) : ℝ) := by
    exact_mod_cast hmono
  have h128 : ((gammaBarRatCE160 128 : Rat) : ℝ) * ((257 : ℝ) / 256) ^ 2 * (1 + 1 / 16384) ≤
      ((4039 : ℝ) / 1000) ^ 2 := by
    unfold gammaBarRatCE160 gammaBarCENum160; norm_num
  have hpos : (0 : ℝ) ≤ ((257 : ℝ) / 256) ^ 2 * (1 + 1 / 16384) := by positivity
  nlinarith

#print axioms w6_top146_log_bound
#print axioms exp_top146Bound_le
#print axioms hermite_dim128_all_k
#print axioms hermite_dim256_all_k
#print axioms hermite_dim512_all_k
#print axioms hermite_dim768_all_k
#print axioms hermite_dim1024_all_k

end HermiteSVP.W6.CertsTop146
