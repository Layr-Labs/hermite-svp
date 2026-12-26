import Submission.W6.W6CertsBase
import Submission.W6.W6FarkasDataTopInnerA
import Submission.W6.W6FarkasDataTopInnerB
import Submission.W6.W6FarkasDataTopInnerC

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 40000000

namespace HermiteSVP.W6.W6FarkasDataTopInner

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W6.W6FarkasDataTopInnerA HermiteSVP.W6.W6FarkasDataTopInnerB HermiteSVP.W6.W6FarkasDataTopInnerC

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

theorem w6_top_inner_l1_log_bound {s : Nat} (h1 : 53 ≤ s) (h2 : s ≤ 96) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 52 (s - 52) 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (W6_TOP_INNER_BOUND_Q24 : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 74 then
    if hle : s ≤ 63 then
      if hle : s ≤ 57 then
        if hle : s ≤ 54 then
          if hle : s ≤ 53 then
            have hs : s = 53 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 1) hyp cert_ti_53 ok_ti_53 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 54 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 2) hyp cert_ti_54 ok_ti_54 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 55 then
            have hs : s = 55 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 3) hyp cert_ti_55 ok_ti_55 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 56 then
              have hs : s = 56 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 4) hyp cert_ti_56 ok_ti_56 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 57 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 5) hyp cert_ti_57 ok_ti_57 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 60 then
          if hle : s ≤ 58 then
            have hs : s = 58 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 6) hyp cert_ti_58 ok_ti_58 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 59 then
              have hs : s = 59 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 7) hyp cert_ti_59 ok_ti_59 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 60 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 8) hyp cert_ti_60 ok_ti_60 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 61 then
            have hs : s = 61 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 9) hyp cert_ti_61 ok_ti_61 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 62 then
              have hs : s = 62 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 10) hyp cert_ti_62 ok_ti_62 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 63 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 11) hyp cert_ti_63 ok_ti_63 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 68 then
        if hle : s ≤ 65 then
          if hle : s ≤ 64 then
            have hs : s = 64 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 12) hyp cert_ti_64 ok_ti_64 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 65 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 13) hyp cert_ti_65 ok_ti_65 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 66 then
            have hs : s = 66 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 14) hyp cert_ti_66 ok_ti_66 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 67 then
              have hs : s = 67 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 15) hyp cert_ti_67 ok_ti_67 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 68 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 16) hyp cert_ti_68 ok_ti_68 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 71 then
          if hle : s ≤ 69 then
            have hs : s = 69 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 17) hyp cert_ti_69 ok_ti_69 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 70 then
              have hs : s = 70 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 18) hyp cert_ti_70 ok_ti_70 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 71 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 19) hyp cert_ti_71 ok_ti_71 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 72 then
            have hs : s = 72 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 20) hyp cert_ti_72 ok_ti_72 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 73 then
              have hs : s = 73 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 21) hyp cert_ti_73 ok_ti_73 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 74 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 22) hyp cert_ti_74 ok_ti_74 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 85 then
      if hle : s ≤ 79 then
        if hle : s ≤ 76 then
          if hle : s ≤ 75 then
            have hs : s = 75 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 23) hyp cert_ti_75 ok_ti_75 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 76 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 24) hyp cert_ti_76 ok_ti_76 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 77 then
            have hs : s = 77 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 25) hyp cert_ti_77 ok_ti_77 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 78 then
              have hs : s = 78 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 26) hyp cert_ti_78 ok_ti_78 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 79 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 27) hyp cert_ti_79 ok_ti_79 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 82 then
          if hle : s ≤ 80 then
            have hs : s = 80 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 28) hyp cert_ti_80 ok_ti_80 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 81 then
              have hs : s = 81 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 29) hyp cert_ti_81 ok_ti_81 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 82 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 30) hyp cert_ti_82 ok_ti_82 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 83 then
            have hs : s = 83 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 31) hyp cert_ti_83 ok_ti_83 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 84 then
              have hs : s = 84 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 32) hyp cert_ti_84 ok_ti_84 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 85 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 33) hyp cert_ti_85 ok_ti_85 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 90 then
        if hle : s ≤ 87 then
          if hle : s ≤ 86 then
            have hs : s = 86 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 34) hyp cert_ti_86 ok_ti_86 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 87 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 35) hyp cert_ti_87 ok_ti_87 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 88 then
            have hs : s = 88 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 36) hyp cert_ti_88 ok_ti_88 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 89 then
              have hs : s = 89 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 37) hyp cert_ti_89 ok_ti_89 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 90 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 38) hyp cert_ti_90 ok_ti_90 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 93 then
          if hle : s ≤ 91 then
            have hs : s = 91 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 39) hyp cert_ti_91 ok_ti_91 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 92 then
              have hs : s = 92 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 40) hyp cert_ti_92 ok_ti_92 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 93 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 41) hyp cert_ti_93 ok_ti_93 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 94 then
            have hs : s = 94 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 42) hyp cert_ti_94 ok_ti_94 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 95 then
              have hs : s = 95 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 43) hyp cert_ti_95 ok_ti_95 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 96 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 44) hyp cert_ti_96 ok_ti_96 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

theorem w6_top_inner_l2_log_bound {s : Nat} (h1 : 97 ≤ s) (h2 : s ≤ 125) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 96 (s - 96) 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (W6_TOP_INNER_BOUND_Q24 : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 110 then
    if hle : s ≤ 103 then
      if hle : s ≤ 99 then
        if hle : s ≤ 97 then
          have hs : s = 97 := by omega
          subst hs
          exact log_bound_of_top34_cert (m_split := 1) hyp cert_ti_97 ok_ti_97 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 98 then
            have hs : s = 98 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 2) hyp cert_ti_98 ok_ti_98 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 99 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 3) hyp cert_ti_99 ok_ti_99 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 101 then
          if hle : s ≤ 100 then
            have hs : s = 100 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 4) hyp cert_ti_100 ok_ti_100 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 101 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 5) hyp cert_ti_101 ok_ti_101 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 102 then
            have hs : s = 102 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 6) hyp cert_ti_102 ok_ti_102 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 103 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 7) hyp cert_ti_103 ok_ti_103 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 106 then
        if hle : s ≤ 104 then
          have hs : s = 104 := by omega
          subst hs
          exact log_bound_of_top34_cert (m_split := 8) hyp cert_ti_104 ok_ti_104 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 105 then
            have hs : s = 105 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 9) hyp cert_ti_105 ok_ti_105 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 106 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 10) hyp cert_ti_106 ok_ti_106 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 108 then
          if hle : s ≤ 107 then
            have hs : s = 107 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 11) hyp cert_ti_107 ok_ti_107 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 108 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 12) hyp cert_ti_108 ok_ti_108 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 109 then
            have hs : s = 109 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 13) hyp cert_ti_109 ok_ti_109 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 110 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 14) hyp cert_ti_110 ok_ti_110 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 117 then
      if hle : s ≤ 113 then
        if hle : s ≤ 111 then
          have hs : s = 111 := by omega
          subst hs
          exact log_bound_of_top34_cert (m_split := 15) hyp cert_ti_111 ok_ti_111 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 112 then
            have hs : s = 112 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 16) hyp cert_ti_112 ok_ti_112 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 113 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 17) hyp cert_ti_113 ok_ti_113 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 115 then
          if hle : s ≤ 114 then
            have hs : s = 114 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 18) hyp cert_ti_114 ok_ti_114 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 115 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 19) hyp cert_ti_115 ok_ti_115 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 116 then
            have hs : s = 116 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 20) hyp cert_ti_116 ok_ti_116 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 117 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 21) hyp cert_ti_117 ok_ti_117 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 121 then
        if hle : s ≤ 119 then
          if hle : s ≤ 118 then
            have hs : s = 118 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 22) hyp cert_ti_118 ok_ti_118 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 119 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 23) hyp cert_ti_119 ok_ti_119 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 120 then
            have hs : s = 120 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 24) hyp cert_ti_120 ok_ti_120 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 121 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 25) hyp cert_ti_121 ok_ti_121 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 123 then
          if hle : s ≤ 122 then
            have hs : s = 122 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 26) hyp cert_ti_122 ok_ti_122 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 123 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 27) hyp cert_ti_123 ok_ti_123 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 124 then
            have hs : s = 124 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 28) hyp cert_ti_124 ok_ti_124 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 125 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 29) hyp cert_ti_125 ok_ti_125 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

#print axioms w6_top_inner_l1_log_bound
#print axioms w6_top_inner_l2_log_bound

end HermiteSVP.W6.W6FarkasDataTopInner
