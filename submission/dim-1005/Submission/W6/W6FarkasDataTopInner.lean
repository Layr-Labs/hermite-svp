import Submission.W6.W6CertsBase
import Submission.W6.W6PolyTop34
import Submission.W6.W6FarkasDataTopInnerC

set_option autoImplicit false
set_option maxRecDepth 2000000
set_option maxHeartbeats 40000000

namespace HermiteSVP.W6.W6FarkasDataTopInner

open scoped BigOperators
open HermiteSVP.Bkz HermiteSVP.Bkz.Chernoff HermiteSVP.Bkz.ChernoffFarkas
open HermiteSVP.W6.MathElem HermiteSVP.W6.PolyFast HermiteSVP.W6.PolyConstrs HermiteSVP.W6.MathBase
open HermiteSVP.W6.PolyTop34 HermiteSVP.W6.CertsBase
open HermiteSVP.W6.W6FarkasDataTopInnerC

private def DELTA_BDRY_NAT : Nat := LN_BDRY34_NAT - LN_LLL_NAT

private theorem delta_bdry_add : LN_LLL_NAT + DELTA_BDRY_NAT = LN_BDRY34_NAT := by decide

private theorem top34_tail_shift_check :
    (List.range' 53 44).all (fun s =>
      decide (((s - 1 : Int) * ((lnGbCENat160 (s - 1) : Int) + EPS_TOP_Q24 -
        ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) + (DELTA_BDRY_NAT : Int)) ≤
        ((lnGbCENat160 s : Int) + EPS_TOP_Q24))) = true := by decide

private theorem l1_shift_le_topInner_check :
    (List.range' 53 44).all (fun s =>
      Nat.ble (l1BoundQ24 s + 26 * DELTA_BDRY_NAT) W6_TOP_INNER_BOUND_Q24) = true := by decide

private theorem log_theta3_shift {x δ : ℝ} (hx : 0 < x) (hδ : 0 ≤ δ) :
    Real.log (theta3 x) ≤ δ / 2 + Real.log (theta3 (x * Real.exp δ)) := by
  have hx' : 0 < x * Real.exp δ := by positivity
  have h1 := theta3_eq_dual hx
  have h2 := theta3_eq_dual hx'
  have hpi_le : Real.pi ^ 2 / (x * Real.exp δ) ≤ Real.pi ^ 2 / x := by
    apply div_le_div_of_nonneg_left (sq_nonneg Real.pi) hx
    calc x = x * 1 := (mul_one x).symm
      _ ≤ x * Real.exp δ := mul_le_mul_of_nonneg_left (Real.one_le_exp hδ) hx.le
  have hth_le : theta3 (Real.pi ^ 2 / x) ≤ theta3 (Real.pi ^ 2 / (x * Real.exp δ)) :=
    MathElem.theta3_antitone (by positivity) hpi_le
  have hsqrt : Real.sqrt (Real.pi / x) = Real.exp (δ / 2) * Real.sqrt (Real.pi / (x * Real.exp δ)) := by
    rw [Real.exp_half, ← Real.sqrt_mul (Real.exp_pos δ).le]
    congr 1; field_simp
  have hle : theta3 x ≤ Real.exp (δ / 2) * theta3 (x * Real.exp δ) := by
    rw [h1, h2, hsqrt, mul_assoc]
    exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_left hth_le (Real.sqrt_nonneg _)) (Real.exp_pos _).le
  have hlog := Real.log_le_log (MathBase.theta3_pos hx) hle
  rw [Real.log_mul (Real.exp_pos _).ne' (MathBase.theta3_pos hx').ne', Real.log_exp] at hlog
  exact hlog

private theorem top34_shift_to_inner_hyp {s b_prev m_split : Nat} {z : Nat → ℝ}
    (hs1 : 53 ≤ s) (hs2 : s ≤ 96)
    (hyp : W6Top34BlockHyp s b_prev m_split 25 z) :
    let δ : ℝ := (DELTA_BDRY_NAT : ℝ) / (D24 : ℝ)
    W6BlockHyp s b_prev m_split false 0 none 25 (fun u => if u < m_split then z u else z u + δ) := by
  intro δ
  have hδ : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) (by unfold D24; positivity)
  have hz_le : ∀ u, z u ≤ if u < m_split then z u else z u + δ := fun u => by
    split_ifs <;> linarith
  refine {
    hs_pos := hyp.hs_pos
    hs_le := hyp.hs_le
    hm_bounds := fun _ => hyp.hm_bounds
    hprefix := fun r hr1 hrs => by
      have hsum : ∑ j ∈ Finset.Ico 0 r, z j ≤
          ∑ j ∈ Finset.Ico 0 r, (if j < m_split then z j else z j + δ) :=
        Finset.sum_le_sum fun j _ => hz_le j
      linarith [hyp.hprefix r hr1 hrs]
    hlll_base := fun h => absurd h hyp.hbp_ne
    hsplit_U := fun _ => by
      have hL : ∑ j ∈ Finset.Ico 0 m_split, (if j < m_split then z j else z j + δ) =
          ∑ j ∈ Finset.Ico 0 m_split, z j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        rw [if_pos (Finset.mem_Ico.mp hj).2]
      have hR : ∑ j ∈ Finset.Ico m_split s, z j ≤
          ∑ j ∈ Finset.Ico m_split s, (if j < m_split then z j else z j + δ) :=
        Finset.sum_le_sum fun j _ => hz_le j
      rw [hL]
      have hm_nn : (0 : ℝ) ≤ (m_split : ℝ) := Nat.cast_nonneg _
      nlinarith [hyp.hsplit_U]
    hlovasz_lo := fun _ i hi => by
      have h1 : i < m_split := by omega
      have h2 : i + 1 < m_split := by omega
      rw [if_pos h1, if_pos h2]
      exact hyp.hlovasz_lo i hi
    hlovasz_hi := fun _ i hi1 hi2 => by
      have h1 : ¬(i < m_split) := by omega
      have h2 : ¬(i + 1 < m_split) := by omega
      rw [if_neg h1, if_neg h2]
      have heq : (z i + δ) - (z (i + 1) + δ) = z i - z (i + 1) := by ring
      rw [heq]; exact hyp.hlovasz_hi i hi1 hi2
    hce_lo := fun _ i hi k hk hik => by
      rw [if_pos (by omega : i < m_split)]
      have hsum : ∑ j ∈ Finset.Ico (i + 1) (i + k), (if j < m_split then z j else z j + δ) =
          ∑ j ∈ Finset.Ico (i + 1) (i + k), z j := by
        refine Finset.sum_congr rfl fun j hj => ?_
        have := (Finset.mem_Ico.mp hj).2
        rw [if_pos (by omega)]
      rw [hsum]; exact hyp.hce_lo i hi k hk hik
    hce_hi := fun _ i hi1 hi2 k hk hik => by
      rw [if_neg (by omega : ¬(i < m_split))]
      have hsum : ∑ j ∈ Finset.Ico (i + 1) (i + k), (if j < m_split then z j else z j + δ) =
          (∑ j ∈ Finset.Ico (i + 1) (i + k), z j) + ((k - 1 : Nat) : ℝ) * δ := by
        have h1 : ∑ j ∈ Finset.Ico (i + 1) (i + k), (if j < m_split then z j else z j + δ) =
            ∑ j ∈ Finset.Ico (i + 1) (i + k), (z j + δ) := by
          refine Finset.sum_congr rfl fun j hj => ?_
          have := (Finset.mem_Ico.mp hj).1
          rw [if_neg (by omega)]
        rw [h1, Finset.sum_add_distrib, Finset.sum_const, Nat.card_Ico,
          show i + k - (i + 1) = k - 1 by omega, nsmul_eq_mul]
      rw [hsum]
      have heq : ((k - 1 : Nat) : ℝ) * (z i + δ) - ((∑ j ∈ Finset.Ico (i + 1) (i + k), z j) + ((k - 1 : Nat) : ℝ) * δ) =
          ((k - 1 : Nat) : ℝ) * z i - ∑ j ∈ Finset.Ico (i + 1) (i + k), z j := by ring
      rw [heq]; exact hyp.hce_hi i hi1 hi2 k hk hik
    hbdry_lll := fun _ => by
      have hm1 := hyp.hm_bounds.1
      rw [if_pos (by omega : m_split - 1 < m_split), if_neg (by omega : ¬(m_split < m_split))]
      have hsum_nat : (LN_LLL_Q24 : ℝ) / (D24 : ℝ) + δ = (LN_BDRY34_Q24 : ℝ) / (D24 : ℝ) := by
        dsimp only [δ]
        rw [← add_div]
        congr 1
        unfold LN_LLL_Q24 LN_BDRY34_Q24
        have hcast : ((LN_LLL_NAT + DELTA_BDRY_NAT : Nat) : ℝ) = (LN_BDRY34_NAT : ℝ) := by
          exact_mod_cast delta_bdry_add
        push_cast at hcast
        simpa using hcast
      linarith [hyp.hbdry34]
    htop_sum := fun h => Bool.noConfusion h
    hinner_tail := fun _ => by
      have hm2 := hyp.hm_bounds.2
      rw [if_neg (by omega : ¬(s - 1 < m_split))]
      have hsplit : ∑ j ∈ Finset.Ico 0 s, z j = (∑ j ∈ Finset.Ico 0 (s - 1), z j) + z (s - 1) := by
        have hs' : s = (s - 1) + 1 := by omega
        conv_lhs => rw [hs']
        exact Finset.sum_Ico_succ_top (Nat.zero_le (s - 1)) z
      have hzs : z (s - 1) = -(∑ j ∈ Finset.Ico 0 (s - 1), z j) := by linarith [hyp.htop_sum, hsplit]
      have hpre := hyp.hprefix (s - 1) (by omega) (by omega)
      have hmem : s ∈ List.range' 53 44 := by rw [List.mem_range']; exact ⟨s - 53, by omega, by omega⟩
      have hall := List.all_eq_true.mp top34_tail_shift_check s hmem
      have hint : ((s - 1 : Int) * ((lnGbCENat160 (s - 1) : Int) + EPS_TOP_Q24 -
          ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) + (DELTA_BDRY_NAT : Int)) ≤
          ((lnGbCENat160 s : Int) + EPS_TOP_Q24) :=
        of_decide_eq_true hall
      have hcast : ((s - 1 : Nat) : Int) = (s : Int) - 1 := by omega
      have hreal : (((s - 1 : Nat) : Int) : ℝ) * (((lnGbCENat160 (s - 1) : Int) : ℝ) + (EPS_TOP_Q24 : ℝ) -
          (((lnGbCENat160Lo s : Int) : ℝ) + (EPS_TOP_LO_Q24 : ℝ))) / (D24 : ℝ) + δ ≤
          (((lnGbCENat160 s : Int) + EPS_TOP_Q24 : Int) : ℝ) / (D24 : ℝ) := by
        dsimp only [δ]
        rw [← add_div]
        apply div_le_div_of_nonneg_right _ (by unfold D24; positivity)
        calc (((s - 1 : Nat) : Int) : ℝ) * (((lnGbCENat160 (s - 1) : Int) : ℝ) + (EPS_TOP_Q24 : ℝ) -
              (((lnGbCENat160Lo s : Int) : ℝ) + (EPS_TOP_LO_Q24 : ℝ))) + (DELTA_BDRY_NAT : ℝ)
            = ((((s - 1 : Nat) : Int) * ((lnGbCENat160 (s - 1) : Int) + EPS_TOP_Q24 -
                ((lnGbCENat160Lo s : Int) + EPS_TOP_LO_Q24)) + (DELTA_BDRY_NAT : Int) : Int) : ℝ) := by push_cast; rfl
          _ ≤ (((lnGbCENat160 s : Int) + EPS_TOP_Q24 : Int) : ℝ) := by rw [hcast]; exact_mod_cast hint
      rw [hzs]
      linarith
    hinner_t0 := fun _ => by
      have hsum : ∑ j ∈ Finset.Ico 0 s, z j ≤
          ∑ j ∈ Finset.Ico 0 s, (if j < m_split then z j else z j + δ) :=
        Finset.sum_le_sum fun j _ => hz_le j
      rw [hyp.htop_sum] at hsum
      simp only [mul_zero, Int.cast_zero, zero_div]
      linarith
    hinner_t1 := fun _ _ ht => nomatch ht
  }

theorem w6_top_inner_l1_log_bound {s : Nat} (h1 : 53 ≤ s) (h2 : s ≤ 96) {z : Nat → ℝ} {lgsR : ℝ}
    (hyp : W6Top34BlockHyp s 52 (s - 52) 25 z)
    (hlgsLo : ((lnGbCENat160Lo s + EPS_TOP_LO_NAT : Nat) : ℝ) / (D24 : ℝ) ≤ lgsR)
    (hlgsHi : lgsR ≤ ((lnGbCENat160 s + EPS_TOP_NAT : Nat) : ℝ) / (D24 : ℝ)) :
    ∃ c : Nat, 0 < c ∧
      (c : ℝ) + ∑ u ∈ Finset.range s, Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        (W6_TOP_INNER_BOUND_Q24 : ℝ) / (D24 : ℝ) := by
  let δ : ℝ := (DELTA_BDRY_NAT : ℝ) / (D24 : ℝ)
  have hδ : 0 ≤ δ := div_nonneg (Nat.cast_nonneg _) (by unfold D24; positivity)
  let z' : Nat → ℝ := fun u => if u < s - 52 then z u else z u + δ
  obtain ⟨c, hc, hlog⟩ := w6_l1_log_bound h1 h2 (top34_shift_to_inner_hyp h1 h2 hyp) hlgsLo hlgsHi
  have hc_pos : (0 : ℝ) < (c : ℝ) := by exact_mod_cast (by omega : 0 < c)
  have hterm : ∀ u ∈ Finset.range s,
      Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z u)))) ≤
        Real.log (theta3 ((c : ℝ) * Real.exp (-(lgsR - z' u)))) + (if u < s - 52 then 0 else δ / 2) := by
    intro u _
    dsimp only [z']
    split_ifs with hu
    · linarith
    · have harg : (c : ℝ) * Real.exp (-(lgsR - (z u + δ))) =
          ((c : ℝ) * Real.exp (-(lgsR - z u))) * Real.exp δ := by
        rw [mul_assoc, ← Real.exp_add]; congr 2; ring
      rw [harg]
      have hs := log_theta3_shift (by positivity : 0 < (c : ℝ) * Real.exp (-(lgsR - z u))) hδ
      linarith
  have hsum_le := Finset.sum_le_sum hterm
  rw [Finset.sum_add_distrib] at hsum_le
  have hpen : ∑ u ∈ Finset.range s, (if u < s - 52 then (0 : ℝ) else δ / 2) =
      ((26 * DELTA_BDRY_NAT : Nat) : ℝ) / (D24 : ℝ) := by
    have hsplit : Finset.range s = Finset.range (s - 52) ∪ Finset.Ico (s - 52) s := by
      ext u; simp only [Finset.mem_range, Finset.mem_union, Finset.mem_Ico]; omega
    have hdisj : Disjoint (Finset.range (s - 52)) (Finset.Ico (s - 52) s) := by
      rw [Finset.disjoint_left]; intro u hu1 hu2
      simp only [Finset.mem_range, Finset.mem_Ico] at hu1 hu2; omega
    rw [hsplit, Finset.sum_union hdisj]
    have hz0 : ∑ u ∈ Finset.range (s - 52), (if u < s - 52 then (0 : ℝ) else δ / 2) = 0 := by
      refine Finset.sum_eq_zero fun u hu => ?_
      rw [if_pos (Finset.mem_range.mp hu)]
    have hhi : ∑ u ∈ Finset.Ico (s - 52) s, (if u < s - 52 then (0 : ℝ) else δ / 2) = (52 : ℝ) * (δ / 2) := by
      have hcongr : ∑ u ∈ Finset.Ico (s - 52) s, (if u < s - 52 then (0 : ℝ) else δ / 2) =
          ∑ _u ∈ Finset.Ico (s - 52) s, (δ / 2) := by
        refine Finset.sum_congr rfl fun u hu => ?_
        rw [if_neg (by have := (Finset.mem_Ico.mp hu).1; omega)]
      rw [hcongr, Finset.sum_const, Nat.card_Ico, show s - (s - 52) = 52 by omega, nsmul_eq_mul]
      norm_num
    rw [hz0, zero_add, hhi]
    dsimp only [δ]
    push_cast; ring
  have hmem : s ∈ List.range' 53 44 := by rw [List.mem_range']; exact ⟨s - 53, by omega, by omega⟩
  have hle_nat : l1BoundQ24 s + 26 * DELTA_BDRY_NAT ≤ W6_TOP_INNER_BOUND_Q24 :=
    Nat.le_of_ble_eq_true (List.all_eq_true.mp l1_shift_le_topInner_check s hmem)
  have hle_real : ((l1BoundQ24 s : ℝ) / (D24 : ℝ)) + (((26 * DELTA_BDRY_NAT : Nat) : ℝ) / (D24 : ℝ)) ≤
      (W6_TOP_INNER_BOUND_Q24 : ℝ) / (D24 : ℝ) := by
    rw [← add_div]
    apply div_le_div_of_nonneg_right _ (by unfold D24; positivity)
    exact_mod_cast hle_nat
  refine ⟨c, by omega, ?_⟩
  linarith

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
