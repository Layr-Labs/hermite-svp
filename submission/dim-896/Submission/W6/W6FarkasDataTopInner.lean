import Submission.W6.W6FarkasDataTopInnerA
import Submission.W6.W6FarkasDataTopInnerB
import Submission.W6.W6FarkasDataTopInnerC

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 40000000

namespace HermiteSVP.W6.W6FarkasDataTopInner

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase HermiteSVP.W6.CertsTop146

theorem w6_top_inner_l1_log_bound {s : Nat} (h1 : 45 ≤ s) (h2 : s ≤ 76) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 44 (s - 44) 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2BoundQ24 109 : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 60 then
    if hle : s ≤ 52 then
      if hle : s ≤ 48 then
        if hle : s ≤ 46 then
          if hle : s ≤ 45 then
            have hs : s = 45 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 1) hyp cert_topin_45 ok_topin_45 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 46 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 2) hyp cert_topin_46 ok_topin_46 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 47 then
            have hs : s = 47 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 3) hyp cert_topin_47 ok_topin_47 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 48 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 4) hyp cert_topin_48 ok_topin_48 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 50 then
          if hle : s ≤ 49 then
            have hs : s = 49 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 5) hyp cert_topin_49 ok_topin_49 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 50 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 6) hyp cert_topin_50 ok_topin_50 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 51 then
            have hs : s = 51 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 7) hyp cert_topin_51 ok_topin_51 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 52 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 8) hyp cert_topin_52 ok_topin_52 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 56 then
        if hle : s ≤ 54 then
          if hle : s ≤ 53 then
            have hs : s = 53 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 9) hyp cert_topin_53 ok_topin_53 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 54 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 10) hyp cert_topin_54 ok_topin_54 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 55 then
            have hs : s = 55 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 11) hyp cert_topin_55 ok_topin_55 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 56 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 12) hyp cert_topin_56 ok_topin_56 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 58 then
          if hle : s ≤ 57 then
            have hs : s = 57 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 13) hyp cert_topin_57 ok_topin_57 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 58 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 14) hyp cert_topin_58 ok_topin_58 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 59 then
            have hs : s = 59 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 15) hyp cert_topin_59 ok_topin_59 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 60 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 16) hyp cert_topin_60 ok_topin_60 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 68 then
      if hle : s ≤ 64 then
        if hle : s ≤ 62 then
          if hle : s ≤ 61 then
            have hs : s = 61 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 17) hyp cert_topin_61 ok_topin_61 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 62 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 18) hyp cert_topin_62 ok_topin_62 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 63 then
            have hs : s = 63 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 19) hyp cert_topin_63 ok_topin_63 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 64 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 20) hyp cert_topin_64 ok_topin_64 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 66 then
          if hle : s ≤ 65 then
            have hs : s = 65 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 21) hyp cert_topin_65 ok_topin_65 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 66 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 22) hyp cert_topin_66 ok_topin_66 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 67 then
            have hs : s = 67 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 23) hyp cert_topin_67 ok_topin_67 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 68 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 24) hyp cert_topin_68 ok_topin_68 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 72 then
        if hle : s ≤ 70 then
          if hle : s ≤ 69 then
            have hs : s = 69 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 25) hyp cert_topin_69 ok_topin_69 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 70 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 26) hyp cert_topin_70 ok_topin_70 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 71 then
            have hs : s = 71 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 27) hyp cert_topin_71 ok_topin_71 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 72 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 28) hyp cert_topin_72 ok_topin_72 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 74 then
          if hle : s ≤ 73 then
            have hs : s = 73 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 29) hyp cert_topin_73 ok_topin_73 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 74 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 30) hyp cert_topin_74 ok_topin_74 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 75 then
            have hs : s = 75 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 31) hyp cert_topin_75 ok_topin_75 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 76 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 32) hyp cert_topin_76 ok_topin_76 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

theorem w6_top_inner_l2_log_bound {s : Nat} (h1 : 77 ≤ s) (h2 : s ≤ 109) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 76 (s - 76) 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2BoundQ24 109 : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 93 then
    if hle : s ≤ 85 then
      if hle : s ≤ 81 then
        if hle : s ≤ 79 then
          if hle : s ≤ 78 then
            if hle : s ≤ 77 then
              have hs : s = 77 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 1) hyp cert_topin_77 ok_topin_77 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 78 := by omega
              subst hs
              exact log_bound_of_top34_cert (m_split := 2) hyp cert_topin_78 ok_topin_78 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 79 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 3) hyp cert_topin_79 ok_topin_79 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 80 then
            have hs : s = 80 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 4) hyp cert_topin_80 ok_topin_80 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 81 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 5) hyp cert_topin_81 ok_topin_81 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 83 then
          if hle : s ≤ 82 then
            have hs : s = 82 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 6) hyp cert_topin_82 ok_topin_82 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 83 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 7) hyp cert_topin_83 ok_topin_83 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 84 then
            have hs : s = 84 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 8) hyp cert_topin_84 ok_topin_84 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 85 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 9) hyp cert_topin_85 ok_topin_85 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 89 then
        if hle : s ≤ 87 then
          if hle : s ≤ 86 then
            have hs : s = 86 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 10) hyp cert_topin_86 ok_topin_86 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 87 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 11) hyp cert_topin_87 ok_topin_87 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 88 then
            have hs : s = 88 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 12) hyp cert_topin_88 ok_topin_88 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 89 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 13) hyp cert_topin_89 ok_topin_89 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 91 then
          if hle : s ≤ 90 then
            have hs : s = 90 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 14) hyp cert_topin_90 ok_topin_90 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 91 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 15) hyp cert_topin_91 ok_topin_91 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 92 then
            have hs : s = 92 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 16) hyp cert_topin_92 ok_topin_92 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 93 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 17) hyp cert_topin_93 ok_topin_93 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 101 then
      if hle : s ≤ 97 then
        if hle : s ≤ 95 then
          if hle : s ≤ 94 then
            have hs : s = 94 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 18) hyp cert_topin_94 ok_topin_94 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 95 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 19) hyp cert_topin_95 ok_topin_95 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 96 then
            have hs : s = 96 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 20) hyp cert_topin_96 ok_topin_96 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 97 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 21) hyp cert_topin_97 ok_topin_97 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 99 then
          if hle : s ≤ 98 then
            have hs : s = 98 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 22) hyp cert_topin_98 ok_topin_98 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 99 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 23) hyp cert_topin_99 ok_topin_99 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 100 then
            have hs : s = 100 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 24) hyp cert_topin_100 ok_topin_100 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 101 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 25) hyp cert_topin_101 ok_topin_101 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 105 then
        if hle : s ≤ 103 then
          if hle : s ≤ 102 then
            have hs : s = 102 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 26) hyp cert_topin_102 ok_topin_102 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 103 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 27) hyp cert_topin_103 ok_topin_103 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 104 then
            have hs : s = 104 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 28) hyp cert_topin_104 ok_topin_104 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 105 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 29) hyp cert_topin_105 ok_topin_105 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 107 then
          if hle : s ≤ 106 then
            have hs : s = 106 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 30) hyp cert_topin_106 ok_topin_106 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 107 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 31) hyp cert_topin_107 ok_topin_107 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 108 then
            have hs : s = 108 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 32) hyp cert_topin_108 ok_topin_108 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 109 := by omega
            subst hs
            exact log_bound_of_top34_cert (m_split := 33) hyp cert_topin_109 ok_topin_109 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

#print axioms w6_top_inner_l1_log_bound
#print axioms w6_top_inner_l2_log_bound

end HermiteSVP.W6.W6FarkasDataTopInner
