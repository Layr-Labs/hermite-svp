import Submission.W6.W6FarkasDataTopInner_0
import Submission.W6.W6CertsTop146

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 40000000

namespace HermiteSVP.W6.W6FarkasDataTopInner

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase HermiteSVP.W6.CertsTop146 HermiteSVP.W6.W6FarkasDataL1 HermiteSVP.W6.W6FarkasDataL2

theorem w6_top_inner_l1_log_bound {s : Nat} (h1 : 45 ≤ s) (h2 : s ≤ 101) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 44 (s - 44) 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2BoundQ24 125 : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 72 then
    if hle : s ≤ 58 then
      if hle : s ≤ 51 then
        if hle : s ≤ 47 then
          if hle : s ≤ 45 then
            have hs : s = 45 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 1) (uSplit := 32237815) hyp uSplit_l1_45 cert_topin_45 ok_topin_45 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 46 then
              have hs : s = 46 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 2) (uSplit := 64828115) hyp uSplit_l1_46 cert_topin_46 ok_topin_46 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 47 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 3) (uSplit := 97695471) hyp uSplit_l1_47 cert_topin_47 ok_topin_47 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 49 then
            if hle : s ≤ 48 then
              have hs : s = 48 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 4) (uSplit := 130778501) hyp uSplit_l1_48 cert_topin_48 ok_topin_48 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 49 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 5) (uSplit := 164026757) hyp uSplit_l1_49 cert_topin_49 ok_topin_49 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 50 then
              have hs : s = 50 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 6) (uSplit := 197398541) hyp uSplit_l1_50 cert_topin_50 ok_topin_50 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 51 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 7) (uSplit := 230859156) hyp uSplit_l1_51 cert_topin_51 ok_topin_51 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 54 then
          if hle : s ≤ 52 then
            have hs : s = 52 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 8) (uSplit := 264379690) hyp uSplit_l1_52 cert_topin_52 ok_topin_52 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 53 then
              have hs : s = 53 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 9) (uSplit := 297935994) hyp uSplit_l1_53 cert_topin_53 ok_topin_53 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 54 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 10) (uSplit := 331507906) hyp uSplit_l1_54 cert_topin_54 ok_topin_54 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 56 then
            if hle : s ≤ 55 then
              have hs : s = 55 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 11) (uSplit := 365078757) hyp uSplit_l1_55 cert_topin_55 ok_topin_55 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 56 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 12) (uSplit := 398634631) hyp uSplit_l1_56 cert_topin_56 ok_topin_56 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 57 then
              have hs : s = 57 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 13) (uSplit := 432164043) hyp uSplit_l1_57 cert_topin_57 ok_topin_57 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 58 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 14) (uSplit := 465657577) hyp uSplit_l1_58 cert_topin_58 ok_topin_58 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 65 then
        if hle : s ≤ 61 then
          if hle : s ≤ 59 then
            have hs : s = 59 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 15) (uSplit := 499107612) hyp uSplit_l1_59 cert_topin_59 ok_topin_59 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 60 then
              have hs : s = 60 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 16) (uSplit := 532508069) hyp uSplit_l1_60 cert_topin_60 ok_topin_60 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 61 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 17) (uSplit := 565854204) hyp uSplit_l1_61 cert_topin_61 ok_topin_61 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 63 then
            if hle : s ≤ 62 then
              have hs : s = 62 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 18) (uSplit := 599142438) hyp uSplit_l1_62 cert_topin_62 ok_topin_62 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 63 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 19) (uSplit := 632370438) hyp uSplit_l1_63 cert_topin_63 ok_topin_63 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 64 then
              have hs : s = 64 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 20) (uSplit := 665536568) hyp uSplit_l1_64 cert_topin_64 ok_topin_64 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 65 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 21) (uSplit := 698639967) hyp uSplit_l1_65 cert_topin_65 ok_topin_65 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 68 then
          if hle : s ≤ 66 then
            have hs : s = 66 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 22) (uSplit := 731680442) hyp uSplit_l1_66 cert_topin_66 ok_topin_66 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 67 then
              have hs : s = 67 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 23) (uSplit := 764658410) hyp uSplit_l1_67 cert_topin_67 ok_topin_67 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 68 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 24) (uSplit := 797574808) hyp uSplit_l1_68 cert_topin_68 ok_topin_68 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 70 then
            if hle : s ≤ 69 then
              have hs : s = 69 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 25) (uSplit := 830431041) hyp uSplit_l1_69 cert_topin_69 ok_topin_69 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 70 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 26) (uSplit := 863228926) hyp uSplit_l1_70 cert_topin_70 ok_topin_70 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 71 then
              have hs : s = 71 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 27) (uSplit := 895970646) hyp uSplit_l1_71 cert_topin_71 ok_topin_71 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 72 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 28) (uSplit := 928658709) hyp uSplit_l1_72 cert_topin_72 ok_topin_72 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 86 then
      if hle : s ≤ 79 then
        if hle : s ≤ 75 then
          if hle : s ≤ 73 then
            have hs : s = 73 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 29) (uSplit := 961296262) hyp uSplit_l1_73 cert_topin_73 ok_topin_73 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 74 then
              have hs : s = 74 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 30) (uSplit := 993886362) hyp uSplit_l1_74 cert_topin_74 ok_topin_74 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 75 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 31) (uSplit := 1026432368) hyp uSplit_l1_75 cert_topin_75 ok_topin_75 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 77 then
            if hle : s ≤ 76 then
              have hs : s = 76 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 32) (uSplit := 1058937810) hyp uSplit_l1_76 cert_topin_76 ok_topin_76 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 77 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 33) (uSplit := 1091406409) hyp uSplit_l1_77 cert_topin_77 ok_topin_77 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 78 then
              have hs : s = 78 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 34) (uSplit := 1123842046) hyp uSplit_l1_78 cert_topin_78 ok_topin_78 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 79 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 35) (uSplit := 1156248714) hyp uSplit_l1_79 cert_topin_79 ok_topin_79 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 82 then
          if hle : s ≤ 80 then
            have hs : s = 80 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 36) (uSplit := 1188630589) hyp uSplit_l1_80 cert_topin_80 ok_topin_80 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 81 then
              have hs : s = 81 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 37) (uSplit := 1220992025) hyp uSplit_l1_81 cert_topin_81 ok_topin_81 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 82 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 38) (uSplit := 1253337433) hyp uSplit_l1_82 cert_topin_82 ok_topin_82 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 84 then
            if hle : s ≤ 83 then
              have hs : s = 83 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 39) (uSplit := 1285671360) hyp uSplit_l1_83 cert_topin_83 ok_topin_83 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 84 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 40) (uSplit := 1317998575) hyp uSplit_l1_84 cert_topin_84 ok_topin_84 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 85 then
              have hs : s = 85 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 41) (uSplit := 1350323468) hyp uSplit_l1_85 cert_topin_85 ok_topin_85 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 86 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 42) (uSplit := 1382651203) hyp uSplit_l1_86 cert_topin_86 ok_topin_86 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 93 then
        if hle : s ≤ 89 then
          if hle : s ≤ 87 then
            have hs : s = 87 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 43) (uSplit := 1414986410) hyp uSplit_l1_87 cert_topin_87 ok_topin_87 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 88 then
              have hs : s = 88 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 44) (uSplit := 1447334317) hyp uSplit_l1_88 cert_topin_88 ok_topin_88 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 89 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 45) (uSplit := 1479689795) hyp uSplit_l1_89 cert_topin_89 ok_topin_89 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 91 then
            if hle : s ≤ 90 then
              have hs : s = 90 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 46) (uSplit := 1512048637) hyp uSplit_l1_90 cert_topin_90 ok_topin_90 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 91 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 47) (uSplit := 1544407358) hyp uSplit_l1_91 cert_topin_91 ok_topin_91 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 92 then
              have hs : s = 92 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 48) (uSplit := 1576763085) hyp uSplit_l1_92 cert_topin_92 ok_topin_92 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 93 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 49) (uSplit := 1609113460) hyp uSplit_l1_93 cert_topin_93 ok_topin_93 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 97 then
          if hle : s ≤ 95 then
            if hle : s ≤ 94 then
              have hs : s = 94 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 50) (uSplit := 1641456565) hyp uSplit_l1_94 cert_topin_94 ok_topin_94 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 95 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 51) (uSplit := 1673790848) hyp uSplit_l1_95 cert_topin_95 ok_topin_95 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 96 then
              have hs : s = 96 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 52) (uSplit := 1706115088) hyp uSplit_l1_96 cert_topin_96 ok_topin_96 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 97 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 53) (uSplit := 1738428337) hyp uSplit_l1_97 cert_topin_97 ok_topin_97 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 99 then
            if hle : s ≤ 98 then
              have hs : s = 98 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 54) (uSplit := 1770729897) hyp uSplit_l1_98 cert_topin_98 ok_topin_98 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 99 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 55) (uSplit := 1803019280) hyp uSplit_l1_99 cert_topin_99 ok_topin_99 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            if hle : s ≤ 100 then
              have hs : s = 100 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 56) (uSplit := 1835296163) hyp uSplit_l1_100 cert_topin_100 ok_topin_100 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
            else
              have hs : s = 101 := by omega
              subst hs
              exact log_bound_of_top34_direct4 (m_split := 57) (uSplit := 1867560409) hyp uSplit_l1_101 cert_topin_101 ok_topin_101 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

theorem w6_top_inner_l2_log_bound {s : Nat} (h1 : 102 ≤ s) (h2 : s ≤ 125) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 101 (s - 101) 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (l2BoundQ24 125 : ℝ) / (D24 : ℝ) := by
  if hle : s ≤ 113 then
    if hle : s ≤ 107 then
      if hle : s ≤ 104 then
        if hle : s ≤ 102 then
          have hs : s = 102 := by omega
          subst hs
          exact log_bound_of_top34_direct4 (m_split := 1) (uSplit := 43434013) hyp uSplit_l2_102 cert_topin_102 ok_topin_102 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 103 then
            have hs : s = 103 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 2) (uSplit := 87207099) hyp uSplit_l2_103 cert_topin_103 ok_topin_103 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 104 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 3) (uSplit := 131279769) hyp uSplit_l2_104 cert_topin_104 ok_topin_104 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 105 then
          have hs : s = 105 := by omega
          subst hs
          exact log_bound_of_top34_direct4 (m_split := 4) (uSplit := 175617786) hyp uSplit_l2_105 cert_topin_105 ok_topin_105 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 106 then
            have hs : s = 106 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 5) (uSplit := 220191118) hyp uSplit_l2_106 cert_topin_106 ok_topin_106 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 107 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 6) (uSplit := 264973191) hyp uSplit_l2_107 cert_topin_107 ok_topin_107 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 110 then
        if hle : s ≤ 108 then
          have hs : s = 108 := by omega
          subst hs
          exact log_bound_of_top34_direct4 (m_split := 7) (uSplit := 309940305) hyp uSplit_l2_108 cert_topin_108 ok_topin_108 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 109 then
            have hs : s = 109 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 8) (uSplit := 355071193) hyp uSplit_l2_109 cert_topin_109 ok_topin_109 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 110 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 9) (uSplit := 400346715) hyp uSplit_l2_110 cert_topin_110 ok_topin_110 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 111 then
          have hs : s = 111 := by omega
          subst hs
          exact log_bound_of_top34_direct4 (m_split := 10) (uSplit := 445749532) hyp uSplit_l2_111 cert_topin_111 ok_topin_111 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 112 then
            have hs : s = 112 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 11) (uSplit := 491263991) hyp uSplit_l2_112 cert_topin_112 ok_topin_112 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 113 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 12) (uSplit := 536875808) hyp uSplit_l2_113 cert_topin_113 ok_topin_113 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
  else
    if hle : s ≤ 119 then
      if hle : s ≤ 116 then
        if hle : s ≤ 114 then
          have hs : s = 114 := by omega
          subst hs
          exact log_bound_of_top34_direct4 (m_split := 13) (uSplit := 582571966) hyp uSplit_l2_114 cert_topin_114 ok_topin_114 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 115 then
            have hs : s = 115 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 14) (uSplit := 628340569) hyp uSplit_l2_115 cert_topin_115 ok_topin_115 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 116 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 15) (uSplit := 674170737) hyp uSplit_l2_116 cert_topin_116 ok_topin_116 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 117 then
          have hs : s = 117 := by omega
          subst hs
          exact log_bound_of_top34_direct4 (m_split := 16) (uSplit := 720052509) hyp uSplit_l2_117 cert_topin_117 ok_topin_117 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 118 then
            have hs : s = 118 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 17) (uSplit := 765976754) hyp uSplit_l2_118 cert_topin_118 ok_topin_118 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 119 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 18) (uSplit := 811935095) hyp uSplit_l2_119 cert_topin_119 ok_topin_119 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
    else
      if hle : s ≤ 122 then
        if hle : s ≤ 120 then
          have hs : s = 120 := by omega
          subst hs
          exact log_bound_of_top34_direct4 (m_split := 19) (uSplit := 857919961) hyp uSplit_l2_120 cert_topin_120 ok_topin_120 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 121 then
            have hs : s = 121 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 20) (uSplit := 903924322) hyp uSplit_l2_121 cert_topin_121 ok_topin_121 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 122 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 21) (uSplit := 949941713) hyp uSplit_l2_122 cert_topin_122 ok_topin_122 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
      else
        if hle : s ≤ 123 then
          have hs : s = 123 := by omega
          subst hs
          exact log_bound_of_top34_direct4 (m_split := 22) (uSplit := 995966191) hyp uSplit_l2_123 cert_topin_123 ok_topin_123 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
        else
          if hle : s ≤ 124 then
            have hs : s = 124 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 23) (uSplit := 1041992316) hyp uSplit_l2_124 cert_topin_124 ok_topin_124 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)
          else
            have hs : s = 125 := by omega
            subst hs
            exact log_bound_of_top34_direct4 (m_split := 24) (uSplit := 1088015083) hyp uSplit_l2_125 cert_topin_125 ok_topin_125 rfl (by decide) rfl rfl hlgsLo hlgsHi (by decide)

#print axioms w6_top_inner_l1_log_bound
#print axioms w6_top_inner_l2_log_bound

end HermiteSVP.W6.W6FarkasDataTopInner
