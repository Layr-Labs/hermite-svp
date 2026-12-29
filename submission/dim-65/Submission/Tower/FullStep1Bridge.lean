import Submission.Tower.FullStep1Math
import Submission.Step0.Step1TrialDet

/-!
# Complete Step 1 Superlattice Trial Bridge (`FullStep1Bridge`)

Instantiates `Step1Trial.step1Trial_spec` on `FullImage.fullImage` to satisfy the `step1_spec`
side of `TrialLoopModel.Step0Step1Contract` (building on pure-math helpers in `FullStep1Math`):
1. **`step1Outcome2_hermite`**: Outcome-2 (`x10 = 2#64`) early-hit soundness bridge.
2. **`step3VerifiedVec_hermite_step1`**: Step-3 short-vector soundness bridge for Step-1-LLL `PB0`.
3. **`dBabai_ge_512_of_hN`**: Uniform `512 ≤ D_j / 2^dShift` lower bound.
4. **`fullStep1_trial_spec`**: Complete instantiation of `Step1Trial.step1Trial_spec` on
   `FullImage.fullImage`, matching `TrialLoopModel.Step0Step1Contract.step1_spec` (`s0Fp32 < 3 * 2^31`).

Zero `sorry`, zero `admit`, zero `axiom`, zero `native_decide`, zero bare `by simp`.
-/

set_option autoImplicit false
set_option maxHeartbeats 1200000
set_option maxRecDepth 8192

namespace Submission.Tower

open scoped BigOperators
open Real
open HermiteSVP HermiteSVP.Gen HermiteSVP.FP
open HermiteSVP.Riscv HermiteSVP.RiscvCandidate RiscvZkvm.Rv64 RiscvZkvm.Interpreter
open Submission.Common Submission.Step0 Submission.Babai Submission.Klein
open Submission.Math.ProthPrimes Submission.Math.SuperlatticeStep1
open Submission.Step0.UVecDim65Cert

-- =====================================================================
-- Section 1: Outcome-2 & Step-3 Soundness Bridges
-- =====================================================================

/-- Exact Outcome-2 (`x10 = 2#64`) soundness bridge from `Step1Trial.step1Trial_spec` to
`HermiteShortVector GAMMA_NUM GAMMA_DEN basis` for the real superlattice `B_sup`. -/
theorem step1Outcome2_hermite {p k m pv detSqFp32 outPtr : Nat} {image : Image} {basis : Basis k}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ}
    {s sf : State} {B_init : Fin k → Fin k → Int} {psi_vec psi_init : Nat → Nat} {M_sq S1 : ℚ} {sp : Nat}
    (H : Step0HandoffData p k m detSqFp32 image basis B_act D_s0 η_s0 s)
    (hp_pos : 0 < pv)
    (hB_sup_pref : ∀ r (hr : r < m - 1) c, B_init ⟨r, by have := H.hmk; omega⟩ c = (pv : Int) * B_act ⟨r, by have := H.hmk; omega⟩ c)
    (hB_sup_last : ∀ c, B_init ⟨m - 1, by have := H.hmk; have := H.hm40; omega⟩ c =
      B_act ⟨m - 1, by have := H.hmk; have := H.hm40; omega⟩ c +
      ∑ j : Fin (m - 1), (psi_vec j.val : Int) * B_act ⟨j.val, by have := H.hmk; omega⟩ c)
    (hpsi_init : ∀ r, psi_init r = if r = m - 1 then 1 else 0)
    (hInv : LLLMathInv (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
      m 0 m (2 * sp) 1 pv B_init psi_init M_sq S1 (fun _ => 1) m sf)
    (hpsi0 : getU sf (psiEntryAddr (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 0) 4 = 0)
    (hsq : (∑ c ∈ Finset.range k,
      ((getS sf (bEntryAddr (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 k 0 c) 4 / (pv : Int)) *
       (getS sf (bEntryAddr (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 k 0 c) 4 / (pv : Int))).toNat) ≤
      getU s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + Submission.Tower.OFF_T_SQ) 2)
    (hout : ∀ c < k, (rdW sf (outPtr + 8 * c)).toInt =
      getS sf (bEntryAddr (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 k 0 c) 4 / (pv : Int)) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec sf outPtr k) := by
  set sb := (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
  have hm1 : 1 ≤ m := by have := H.hm40; omega
  have hk1 : 1 ≤ k := H.hk1
  have hmk : m ≤ k := H.hmk
  obtain ⟨_, _, U, hUB, hUpsi⟩ := (hInv.2.2.2.2.2.2.2 (by decide)).2.2.2
  have hpv_ne : (pv : Int) ≠ 0 := Int.natCast_ne_zero.mpr hp_pos.ne'
  have hU0_dvd : (pv : Int) ∣ U 0 (m - 1) := by
    have h0 := (hUpsi 0 hm1).2
    dsimp only at h0
    rw [hpsi0, Nat.cast_zero, zero_sub] at h0
    have hsum_e : ∑ u ∈ Finset.range m, U 0 u * (psi_init u : Int) = U 0 (m - 1) := by
      rw [Finset.sum_eq_single (m - 1)]
      · rw [hpsi_init (m - 1), ite_eq_left rfl, Nat.cast_one, mul_one]
      · intro u _ hne; rw [hpsi_init u, ite_eq_right hne, Nat.cast_zero, mul_zero]
      · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
    rw [hsum_e] at h0
    have hd := Int.dvd_of_emod_eq_zero h0
    exact dvd_neg.mp hd
  obtain ⟨q0, hq0⟩ := hU0_dvd
  let coeff0 : Nat → Int := fun u =>
    if u < m - 1 then U 0 u + q0 * (psi_vec u : Int) else if u = m - 1 then q0 else 0
  have hb0_eq : ∀ c : Fin k,
      getS sf (bEntryAddr sb k 0 c.val) 4 = (pv : Int) * ∑ u ∈ Finset.range m,
        if hu : u < m then coeff0 u * B_act ⟨u, by omega⟩ c else 0 := fun c => by
    have h1 := hUB 0 hm1 c
    dsimp only [stateToMat] at h1
    rw [ite_eq_left (by omega : 0 < m)] at h1
    rw [h1]
    have hsplit : ∀ f : Nat → Int,
        ∑ u ∈ Finset.range m, f u = (∑ u ∈ Finset.range (m - 1), f u) + f (m - 1) := fun f => by
      conv_lhs => rw [show m = (m - 1) + 1 by omega, Finset.sum_range_succ]
    rw [hsplit, hsplit]
    simp only [show m - 1 < m by omega, dite_true, coeff0, lt_irrefl, ↓reduceIte]
    rw [hB_sup_last c, hq0, mul_add, Finset.mul_sum, mul_add, ← add_assoc]
    have hpref_sum : (∑ u ∈ Finset.range (m - 1), if hu : u < m then U 0 u * B_init ⟨u, by omega⟩ c else 0) +
        ∑ j : Fin (m - 1), (pv : Int) * q0 * ((psi_vec j.val : Int) * B_act ⟨j.val, by omega⟩ c) =
        (pv : Int) * ∑ u ∈ Finset.range (m - 1), if hu : u < m then
          (if u < m - 1 then U 0 u + q0 * (psi_vec u : Int) else if u = m - 1 then q0 else 0) * B_act ⟨u, by omega⟩ c else 0 := by
      have hfin1 : (∑ u ∈ Finset.range (m - 1), if hu : u < m then U 0 u * B_init ⟨u, by omega⟩ c else 0) =
          ∑ j : Fin (m - 1), U 0 j.val * B_init ⟨j.val, by omega⟩ c := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp only [show j.val < m by omega, dite_true]
      have hfin2 : (∑ u ∈ Finset.range (m - 1), if hu : u < m then
            (if u < m - 1 then U 0 u + q0 * (psi_vec u : Int) else if u = m - 1 then q0 else 0) * B_act ⟨u, by omega⟩ c else 0) =
          ∑ j : Fin (m - 1), (U 0 j.val + q0 * (psi_vec j.val : Int)) * B_act ⟨j.val, by omega⟩ c := by
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun j _ => by simp only [show j.val < m by omega, dite_true, j.isLt, ↓reduceIte]
      rw [hfin1, hfin2, Finset.mul_sum, ← Finset.sum_add_distrib]
      refine Finset.sum_congr rfl fun j _ => ?_
      rw [hB_sup_pref j.val j.isLt c]; ring
    linarith [hpref_sum]
  have hv_eq : readOutVec sf outPtr k =
      fun c : Fin k => ∑ u ∈ Finset.range m, if hu : u < m then coeff0 u * B_act ⟨u, by omega⟩ c else 0 := by
    funext c; unfold readOutVec; rw [hout c.val c.isLt, hb0_eq c, Int.mul_ediv_cancel_left _ hpv_ne]
  have hlat : InLattice basis (readOutVec sf outPtr k) := by
    have hrow : InRowLat B_act (readOutVec sf outPtr k) := by
      refine ⟨fun j => if j.val < m then coeff0 j.val else 0, fun c => ?_⟩
      rw [hv_eq]
      dsimp only
      rw [← Fin.sum_univ_eq_sum_range]
      let g : Fin m → Fin k := fun u => ⟨u.val, by omega⟩
      have hinj : Function.Injective g := fun _ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h)
      let f : Fin k → Int := fun j => (if j.val < m then coeff0 j.val else 0) * B_act j c
      have h1 : ∑ u : Fin m, (if hu : u.val < m then coeff0 u.val * B_act ⟨u.val, by omega⟩ c else 0) =
          ∑ u : Fin m, f (g u) := Finset.sum_congr rfl fun u _ => by
        dsimp only [f, g]; simp only [u.isLt, dite_true, ↓reduceIte, Fin.eta]
      rw [h1, ← Finset.sum_image (fun a _ b _ h => hinj h)]
      exact Finset.sum_subset (Finset.subset_univ _) fun j _ hj => by
        simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hj
        have hnm : ¬j.val < m := fun hlt => hj ⟨j.val, hlt⟩ (Fin.ext rfl)
        dsimp only [f]; simp only [hnm, ↓reduceIte, zero_mul]
    obtain ⟨c, hc⟩ := hrow
    have hrows := inLattice_of_sameRowLat_row H.hB_lat
    choose coeff hcoeff using hrows
    refine ⟨fun t => ∑ j : Fin k, c j * coeff j t, fun i => ?_⟩
    rw [hc i]
    calc ∑ j : Fin k, c j * B_act j i
        = ∑ j : Fin k, c j * ∑ t : Fin k, basis i t * coeff j t := Finset.sum_congr rfl fun j _ => by rw [hcoeff j i]
      _ = ∑ j : Fin k, ∑ t : Fin k, basis i t * (c j * coeff j t) := Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin k, ∑ j : Fin k, basis i t * (c j * coeff j t) := Finset.sum_comm
      _ = ∑ t : Fin k, basis i t * ∑ j : Fin k, c j * coeff j t :=
          Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  have hnz : readOutVec sf outPtr k ≠ 0 := by
    intro h0
    have hdetL : (Matrix.of (stateToMat sb m B_init sf)).det ≠ 0 := hInv.2.2.2.2.2.2.1.hdet
    have hgs0 : 0 < gsSqQ (stateToMat sb m B_init sf) 0 hk1 := (bStar_props _ hdetL 0 hk1).2.1
    have hrow0 : rowSqQ (stateToMat sb m B_init sf) 0 hk1 = 0 := by
      rw [rowSqQ_eq_sum]
      refine Finset.sum_eq_zero fun c _ => ?_
      have hvc : (readOutVec sf outPtr k) c = 0 := congrFun h0 c
      unfold readOutVec at hvc
      rw [hout c.val c.isLt, hb0_eq c, Int.mul_ediv_cancel_left _ hpv_ne] at hvc
      have hmat : stateToMat sb m B_init sf ⟨0, hk1⟩ c = 0 := by
        dsimp only [stateToMat]; rw [ite_eq_left (by omega : 0 < m), hb0_eq c, hvc, mul_zero]
      rw [hmat]; norm_num
    have hrow_eq := rowSqQ_eq_gsSqQ_add_sum (stateToMat sb m B_init sf) hdetL (a := 0) hk1
    simp only [Finset.univ_eq_empty, Finset.sum_empty, add_zero] at hrow_eq
    linarith
  have hsq_fin : (∑ i : Fin k, (readOutVec sf outPtr k i).natAbs ^ 2) ≤ certifiedTSq m 384 D_s0 := by
    rw [← H.hT_eq]
    refine (le_of_eq ?_).trans hsq
    rw [← Fin.sum_univ_eq_sum_range]
    refine Finset.sum_congr rfl fun c _ => ?_
    unfold readOutVec; rw [hout c.val c.isLt]
    set z : Int := getS sf (bEntryAddr sb k 0 c.val) 4 / (pv : Int)
    have hz_eq : z * z = (z.natAbs ^ 2 : Nat) := by
      rw [show z * z = z ^ 2 from (sq z).symm, ← Int.natAbs_sq]; norm_cast
    rw [hz_eq, Int.toNat_natCast]
  exact hermite_of_sqNorm_le_TSq hk1 hm1 H.hη_0 H.hη_1
    (fun i _ => gsSqR_pos H.hB_det i) (prod_gsSqR_ge_one H.hB_det H.hmk)
    H.hD_pos H.hD_hi H.hpref hnz hlat hsq_fin

/-- Exact Step-3 soundness bridge for Step-1-LLL-reduced superlattice `PB0` (`B_LLL = U * B_sup`,
using `Step3VerifiedVec`'s `p ∣ ⟨psi', w⟩` divisibility check!). -/
theorem step3VerifiedVec_hermite_step1 {p k m pv detSqFp32 : Nat} {image : Image} {basis : Basis k}
    {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ}
    {s sf : State} {B_init : Fin k → Fin k → Int} {psi_vec psi_init : Nat → Nat} {M_sq S1 : ℚ} {sp : Nat}
    {w : Fin m → Int} {v : Fin k → BitVec 64}
    (H : Step0HandoffData p k m detSqFp32 image basis B_act D_s0 η_s0 s)
    (hp_pos : 0 < pv)
    (hB_sup_pref : ∀ r (hr : r < m - 1) c, B_init ⟨r, by have := H.hmk; omega⟩ c = (pv : Int) * B_act ⟨r, by have := H.hmk; omega⟩ c)
    (hB_sup_last : ∀ c, B_init ⟨m - 1, by have := H.hmk; have := H.hm40; omega⟩ c =
      B_act ⟨m - 1, by have := H.hmk; have := H.hm40; omega⟩ c +
      ∑ j : Fin (m - 1), (psi_vec j.val : Int) * B_act ⟨j.val, by have := H.hmk; omega⟩ c)
    (hpsi_init : ∀ r, psi_init r = if r = m - 1 then 1 else 0)
    (hInv : LLLMathInv (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
      m 0 m (2 * sp) 1 pv B_init psi_init M_sq S1 (fun _ => 1) m sf)
    (hp_sf : getU sf ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + Submission.Tower.OFF_P_LIMBS) 4 = pv)
    (hT_sf : getU sf ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + Submission.Tower.OFF_T_SQ) 2 =
      getU s ((dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 + Submission.Tower.OFF_T_SQ) 2)
    (hver : Step3VerifiedVec sf (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 k m w v) :
    HermiteShortVector GAMMA_NUM GAMMA_DEN basis (fun i => (v i).toInt) := by
  set sb := (dimensionRegions p k image S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
  have hm1 : 1 ≤ m := by have := H.hm40; omega
  have hk1 : 1 ≤ k := H.hk1
  have hmk : m ≤ k := H.hmk
  obtain ⟨_, hpsi_dvd, hcoord, ⟨i0, hi0⟩, hsq⟩ := hver
  have hInvPsi := hInv.2.2.2.2.2.2.2 (by decide)
  have hp_lt144 : pv < 2 ^ 144 := hInvPsi.2.1
  obtain ⟨_, _, U, hUB, hUpsi⟩ := hInvPsi.2.2.2
  have hpv_ne : (pv : Int) ≠ 0 := Int.natCast_ne_zero.mpr hp_pos.ne'
  have hnz : (fun i : Fin k => (v i).toInt) ≠ 0 := fun h0 =>
    hi0 (BitVec.eq_of_toInt_eq (by
      have h : (v i0).toInt = 0 := congrFun h0 i0
      rw [BitVec.toInt_zero]; exact h))
  -- From `Step3VerifiedVec`'s `p ∣ ∑ j, psi'[j] * w j` and `PsiInv`, deduce `p ∣ ∑ j, w j * U j (m - 1)`!
  have hqW_dvd : (pv : Int) ∣ ∑ j : Fin m, w j * U j.val (m - 1) := by
    rw [hp_sf] at hpsi_dvd
    have hdiff_dvd : (pv : Int) ∣ (∑ j : Fin m, getS sf (sb + Submission.Tower.OFF_PSI_ARR + 32 * j.val) 4 * w j) -
        (∑ j : Fin m, w j * U j.val (m - 1)) := by
      rw [← Finset.sum_sub_distrib]
      refine Finset.dvd_sum fun j _ => ?_
      have hltp : getU sf (psiEntryAddr sb j.val) 4 < pv := (hUpsi j.val j.isLt).1
      have hgetS : getS sf (sb + Submission.Tower.OFF_PSI_ARR + 32 * j.val) 4 =
          (getU sf (psiEntryAddr sb j.val) 4 : Int) := by
        change getS sf (psiEntryAddr sb j.val) 4 = _
        unfold getS; dsimp only
        rw [ite_eq_left (by have h2 : 2 ^ 144 ≤ 2 ^ (64 * 4 - 1) := Nat.pow_le_pow_right (by decide) (by decide); omega)]
      rw [hgetS, show (getU sf (psiEntryAddr sb j.val) 4 : Int) * w j - w j * U j.val (m - 1) =
          w j * ((getU sf (psiEntryAddr sb j.val) 4 : Int) - U j.val (m - 1)) by ring]
      apply dvd_mul_of_dvd_right
      have h0 := (hUpsi j.val j.isLt).2
      have hsum_e : ∑ u ∈ Finset.range m, U j.val u * (psi_init u : Int) = U j.val (m - 1) := by
        rw [Finset.sum_eq_single (m - 1)]
        · rw [hpsi_init (m - 1), ite_eq_left rfl, Nat.cast_one, mul_one]
        · intro u _ hne; rw [hpsi_init u, ite_eq_right hne, Nat.cast_zero, mul_zero]
        · intro h; exact absurd (Finset.mem_range.mpr (by omega)) h
      rw [hsum_e] at h0
      exact Int.dvd_of_emod_eq_zero h0
    have hsub := dvd_sub hpsi_dvd hdiff_dvd
    rwa [sub_sub_cancel] at hsub
  obtain ⟨qW, hqW⟩ := hqW_dvd
  have hrow : InRowLat B_act (fun i => (v i).toInt) := by
    let cvec : Fin k → Int := fun u =>
      if u.val < m - 1 then (∑ j : Fin m, w j * U j.val u.val) + qW * (psi_vec u.val : Int)
      else if u.val = m - 1 then qW else 0
    refine ⟨cvec, fun i => ?_⟩
    have hc := hcoord i
    rw [hp_sf] at hc
    have hsum : ∑ j : Fin m, getS sf (sb + Submission.Tower.OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 * w j =
        (pv : Int) * ∑ u : Fin k, cvec u * B_act u i := by
      have hterm : ∀ j : Fin m, getS sf (sb + Submission.Tower.OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 =
          (∑ u : Fin (m - 1), U j.val u.val * ((pv : Int) * B_act ⟨u.val, by omega⟩ i)) +
          U j.val (m - 1) * (B_act ⟨m - 1, by omega⟩ i +
            ∑ u : Fin (m - 1), (psi_vec u.val : Int) * B_act ⟨u.val, by omega⟩ i) := fun j => by
        have h1 := hUB j.val j.isLt i
        have haddr : sb + Submission.Tower.OFF_PB0 + 32 * i.val + j.val * (32 * k) = bEntryAddr sb k j.val i.val := by
          change sb + 0x001000 + 32 * i.val + j.val * (32 * k) = sb + 0x001000 + 32 * (j.val * k + i.val); ring
        rw [haddr]
        have hst : stateToMat sb m B_init sf ⟨j.val, by omega⟩ i = getS sf (bEntryAddr sb k j.val i.val) 4 := by
          dsimp only [stateToMat]; rw [ite_eq_left j.isLt]
        rw [← hst, h1, show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ, dif_pos (by omega : m - 1 < m), hB_sup_last i]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        refine Finset.sum_congr rfl fun u _ => ?_
        simp only [show u.val < m by omega, dite_true, hB_sup_pref u.val u.isLt i]
      have hsplit_lhs : ∑ j : Fin m, getS sf (sb + Submission.Tower.OFF_PB0 + 32 * i.val + j.val * (32 * k)) 4 * w j =
          (pv : Int) * ((∑ u : Fin (m - 1), ((∑ j : Fin m, w j * U j.val u.val) + qW * (psi_vec u.val : Int)) * B_act ⟨u.val, by omega⟩ i) +
            qW * B_act ⟨m - 1, by omega⟩ i) := by
        simp_rw [hterm, add_mul, Finset.sum_add_distrib]
        have hA : ∑ j : Fin m, (∑ u : Fin (m - 1), U j.val u.val * ((pv : Int) * B_act ⟨u.val, by omega⟩ i)) * w j =
            (pv : Int) * ∑ u : Fin (m - 1), (∑ j : Fin m, w j * U j.val u.val) * B_act ⟨u.val, by omega⟩ i := by
          simp_rw [Finset.sum_mul]
          rw [Finset.sum_comm, Finset.mul_sum]
          refine Finset.sum_congr rfl fun u _ => ?_
          rw [Finset.mul_sum]
          exact Finset.sum_congr rfl fun j _ => by ring
        have hB : ∑ j : Fin m, U j.val (m - 1) * (B_act ⟨m - 1, by omega⟩ i +
              ∑ u : Fin (m - 1), (psi_vec u.val : Int) * B_act ⟨u.val, by omega⟩ i) * w j =
            (pv : Int) * ((∑ u : Fin (m - 1), (qW * (psi_vec u.val : Int)) * B_act ⟨u.val, by omega⟩ i) +
              qW * B_act ⟨m - 1, by omega⟩ i) := by
          have hfac : ∀ j : Fin m, U j.val (m - 1) * (B_act ⟨m - 1, by omega⟩ i +
                ∑ u : Fin (m - 1), (psi_vec u.val : Int) * B_act ⟨u.val, by omega⟩ i) * w j =
              (w j * U j.val (m - 1)) * (B_act ⟨m - 1, by omega⟩ i +
                ∑ u : Fin (m - 1), (psi_vec u.val : Int) * B_act ⟨u.val, by omega⟩ i) := fun j => by ring
          simp_rw [hfac, ← Finset.sum_mul, hqW]
          rw [mul_add, mul_add, Finset.mul_sum, Finset.mul_sum, add_comm]
          congr 1
          · refine Finset.sum_congr rfl fun u _ => by ring
          · ring
        rw [hA, hB, ← mul_add, ← add_assoc, ← Finset.sum_add_distrib]
      rw [hsplit_lhs]; congr 1
      have hfin_k : ∑ u : Fin k, cvec u * B_act u i = ∑ u : Fin m, cvec ⟨u.val, by omega⟩ * B_act ⟨u.val, by omega⟩ i := by
        let g : Fin m → Fin k := fun u => ⟨u.val, by omega⟩
        have hinj : Function.Injective g := fun _ _ h => Fin.ext (congrArg (fun x : Fin k => x.val) h)
        let f : Fin k → Int := fun u => cvec u * B_act u i
        change ∑ u : Fin k, f u = ∑ u : Fin m, f (g u)
        rw [← Finset.sum_image (s := Finset.univ) (f := f) (fun a _ b _ h => hinj h)]
        exact (Finset.sum_subset (Finset.subset_univ _) fun u _ hu => by
          simp only [Finset.mem_image, Finset.mem_univ, true_and, not_exists] at hu
          have hnm : ¬u.val < m := fun hlt => hu ⟨u.val, hlt⟩ (Fin.ext rfl)
          dsimp only [f, cvec]; simp only [show ¬u.val < m - 1 by omega, show ¬u.val = m - 1 by omega, ↓reduceIte, zero_mul]).symm
      rw [hfin_k]
      have hsplit_m : ∑ u : Fin m, cvec ⟨u.val, by omega⟩ * B_act ⟨u.val, by omega⟩ i =
          (∑ u : Fin (m - 1), cvec ⟨u.val, by omega⟩ * B_act ⟨u.val, by omega⟩ i) +
          cvec ⟨m - 1, by omega⟩ * B_act ⟨m - 1, by omega⟩ i := by
        have h1 : ∑ u : Fin m, cvec ⟨u.val, by omega⟩ * B_act ⟨u.val, by omega⟩ i =
            ∑ u ∈ Finset.range m, if hu : u < m then cvec ⟨u, by omega⟩ * B_act ⟨u, by omega⟩ i else 0 := by
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun u _ => by simp only [u.isLt, dite_true]
        rw [h1, show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ, dif_pos (by omega : m - 1 < m)]
        congr 1
        rw [← Fin.sum_univ_eq_sum_range]
        exact Finset.sum_congr rfl fun u _ => by simp only [show u.val < m by omega, dite_true]
      rw [hsplit_m]
      congr 1
      · refine Finset.sum_congr rfl fun u _ => by simp only [cvec, u.isLt, ↓reduceIte]
      · simp only [cvec, lt_irrefl, ↓reduceIte]
    rw [hsum] at hc
    exact mul_left_cancel₀ hpv_ne hc
  have hlat : InLattice basis (fun i => (v i).toInt) := by
    obtain ⟨c, hc⟩ := hrow
    have hrows := inLattice_of_sameRowLat_row H.hB_lat
    choose coeff hcoeff using hrows
    refine ⟨fun t => ∑ j : Fin k, c j * coeff j t, fun i => ?_⟩
    rw [hc i]
    calc ∑ j : Fin k, c j * B_act j i
        = ∑ j : Fin k, c j * ∑ t : Fin k, basis i t * coeff j t := Finset.sum_congr rfl fun j _ => by rw [hcoeff j i]
      _ = ∑ j : Fin k, ∑ t : Fin k, basis i t * (c j * coeff j t) := Finset.sum_congr rfl fun j _ => by
          rw [Finset.mul_sum]; exact Finset.sum_congr rfl fun t _ => by ring
      _ = ∑ t : Fin k, ∑ j : Fin k, basis i t * (c j * coeff j t) := Finset.sum_comm
      _ = ∑ t : Fin k, basis i t * ∑ j : Fin k, c j * coeff j t :=
          Finset.sum_congr rfl fun t _ => (Finset.mul_sum _ _ _).symm
  have hTsq : (rdW sf (sb + Submission.Tower.OFF_T_SQ)).toNat + (rdW sf (sb + Submission.Tower.OFF_T_SQ + 8)).toNat * 2 ^ 64 =
      certifiedTSq m 384 D_s0 := by
    have hget2 : getU sf (sb + Submission.Tower.OFF_T_SQ) 2 =
        (rdW sf (sb + Submission.Tower.OFF_T_SQ)).toNat + (rdW sf (sb + Submission.Tower.OFF_T_SQ + 8)).toNat * 2 ^ 64 := by
      rw [getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one,
          Nat.pow_zero, Nat.mul_one]
    rw [← hget2, hT_sf, H.hT_eq]
  rw [hTsq] at hsq
  exact hermite_of_sqNorm_le_TSq hk1 hm1 H.hη_0 H.hη_1
    (fun i _ => gsSqR_pos H.hB_det i) (prod_gsSqR_ge_one H.hB_det H.hmk)
    H.hD_pos H.hD_hi H.hpref hnz hlat hsq

-- =====================================================================
-- Section 2: `dBabai_ge_512_of_hN` & Master `fullStep1_trial_spec`
-- =====================================================================

private theorem dBabai_ge_512_of_hN {m sTop : Nat} {D_j : Nat → Nat}
    (_hm1 : 1 ≤ m) (hsTop : 0 < sTop)
    (hN_lo : ∀ j < m, 2 ^ 76 ≤ ((D_j j * PI_136) / 2 ^ 384) / sTop)
    (hRatio : ∀ i j, i < m → j < m → D_j i ≤ 2 ^ 26 * D_j j) :
    ∀ j < m, 512 ≤ D_j j / 2 ^ dBabaiShift sTop D_j m := by
  intro j hj
  set dsh := dBabaiShift sTop D_j m
  have hmax_le : dBabaiMaxBit sTop D_j m ≤ max (Nat.log2 sTop + 353) (Nat.log2 (D_j j) + 26) := by
    have hD_le : ∀ n ≤ m, dBabaiMaxBit sTop D_j n ≤ max (Nat.log2 sTop + 353) (Nat.log2 (D_j j) + 26) := by
      intro n; induction n with
      | zero => intro _; exact le_max_left _ _
      | succ n ih =>
        intro hn; unfold dBabaiMaxBit
        refine max_le (ih (by omega)) (le_trans ?_ (le_max_right _ _))
        have h1 : D_j n < 2 ^ (Nat.log2 (D_j j) + 27) := by
          have hlt := Nat.lt_log2_self (n := D_j j)
          calc D_j n ≤ 2 ^ 26 * D_j j := hRatio n j (by omega) hj
            _ < 2 ^ 26 * 2 ^ (Nat.log2 (D_j j) + 1) := Nat.mul_lt_mul_of_pos_left hlt (Nat.pow_pos (by decide))
            _ = 2 ^ (Nat.log2 (D_j j) + 27) := by rw [← Nat.pow_add]; congr 1; omega
        by_cases h0 : D_j n = 0
        · rw [h0]; exact Nat.zero_le _
        · have := (Nat.log2_lt h0).mpr h1; omega
    exact hD_le m le_rfl
  have hDj_ge_sTop : 2 ^ 322 * sTop ≤ D_j j := by
    have h1 := hN_lo j hj
    rw [Nat.le_div_iff_mul_le hsTop, Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))] at h1
    have hpi : PI_136 ≤ 2 ^ 138 := by unfold PI_136; decide
    have hmul : 2 ^ 322 * sTop * 2 ^ 138 ≤ 2 ^ 76 * sTop * 2 ^ 384 := by
      rw [show 2 ^ 322 * sTop * 2 ^ 138 = sTop * 2 ^ 460 by rw [show 460 = 322 + 138 by decide, Nat.pow_add]; ring,
          show 2 ^ 76 * sTop * 2 ^ 384 = sTop * 2 ^ 460 by rw [show 460 = 76 + 384 by decide, Nat.pow_add]; ring]
    exact Nat.le_of_mul_le_mul_right (hmul.trans (h1.trans (Nat.mul_le_mul_left _ hpi))) (Nat.pow_pos (by decide))
  have hDj_log : Nat.log2 sTop + 322 ≤ Nat.log2 (D_j j) := by
    have hpow : 2 ^ (Nat.log2 sTop + 322) ≤ D_j j := by
      calc 2 ^ (Nat.log2 sTop + 322) = 2 ^ 322 * 2 ^ Nat.log2 sTop := by rw [Nat.pow_add, Nat.mul_comm]
        _ ≤ 2 ^ 322 * sTop := Nat.mul_le_mul_left _ (Nat.log2_self_le hsTop.ne')
        _ ≤ D_j j := hDj_ge_sTop
    exact (Nat.le_log2 (by have : 0 < 2 ^ 322 * sTop := Nat.mul_pos (Nat.pow_pos (by decide)) hsTop; omega)).mpr hpow
  have hdsh_le : dsh + 9 ≤ Nat.log2 (D_j j) := by
    have h1 : dsh ≤ max (Nat.log2 sTop + 353) (Nat.log2 (D_j j) + 26) - 40 := by
      unfold dsh dBabaiShift; omega
    omega
  rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
  rw [show 512 * 2 ^ dsh = 2 ^ (dsh + 9) by rw [Nat.pow_add, show 2 ^ 9 = 512 by decide, Nat.mul_comm]]
  exact (Nat.pow_le_pow_right (by decide) hdsh_le).trans
    (Nat.log2_self_le (by have : 0 < 2 ^ 322 * sTop := Nat.mul_pos (Nat.pow_pos (by decide)) hsTop; omega))

private theorem herr_192_le (j : Nat) (hj : j < 65) :
    (8 : ℝ) ^ j / (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ (-192 : ℤ) := by
  have h8 : (8 : ℝ) ^ j ≤ (2 : ℝ) ^ 192 := by
    rw [show (8 : ℝ) = (2 : ℝ) ^ 3 by norm_num, ← pow_mul]
    exact pow_le_pow_right₀ (by norm_num) (by omega)
  exact (div_le_div_of_nonneg_right h8 (by positivity)).trans_eq (by
    rw [← zpow_natCast (2 : ℝ) 192, ← zpow_natCast (2 : ℝ) 384, ← zpow_sub₀ (by norm_num)]; congr 1)

private theorem two_pow_neg192_le : (2 : ℝ) ^ (-192 : ℤ) ≤ 1 / 1000 := by
  rw [zpow_neg, show (192 : ℤ) = (192 : Nat) from rfl, zpow_natCast, ← one_div,
    one_div_le_one_div (by positivity) (by norm_num)]
  have : (1000 : ℝ) ≤ (2 : ℝ) ^ 10 := by norm_num
  exact this.trans (pow_le_pow_right₀ (by norm_num) (by decide : 10 ≤ 192))

private theorem int_div_bounds_63 {x a b c : Int}
    (ha : a = 2 ^ 63 * b) (hb : b = 2 * c) (hc : 0 < c)
    (hlo : -a + b ≤ x) (hhi : x ≤ a - b) :
    -(2 ^ 63 : Int) ≤ (x + c) / b ∧ (x + c) / b < (2 ^ 63 : Int) := by
  have hb_pos : 0 < b := by omega
  constructor
  · exact (Int.le_ediv_iff_mul_le hb_pos).mpr (by rw [neg_mul, ← ha]; omega)
  · exact (Int.ediv_lt_iff_lt_mul hb_pos).mpr (by rw [← ha]; omega)

/-- Canonical Steinitz extension of the superlattice prefix rows (pure function of `(B_act, m, pv, psi)`). -/
noncomputable def fullStep1BInit {k : Nat} (B_act : Fin k → Fin k → Int) (m pv : Nat) (psi : List Nat) :
    Fin k → Fin k → Int :=
  if h : (Matrix.of B_act).det ≠ 0 ∧ 1 ≤ m ∧ m ≤ k ∧ 0 < pv then
    Classical.choose (steinitz_extend_super_rows h.1 h.2.1 h.2.2.1 h.2.2.2 (fun j => psi.getD j 0))
  else B_act

theorem fullStep1BInit_spec {k m pv : Nat} {B_act : Fin k → Fin k → Int}
    (hdet : (Matrix.of B_act).det ≠ 0) (hm1 : 1 ≤ m) (hmk : m ≤ k) (hpv : 0 < pv) (psi : List Nat) :
    let B_init := fullStep1BInit B_act m pv psi
    (Matrix.of B_init).det ≠ 0 ∧
    (∀ r (hr : r < m - 1), ∀ c : Fin k, B_init ⟨r, by omega⟩ c = (pv : Int) * B_act ⟨r, by omega⟩ c) ∧
    (∀ c : Fin k, B_init ⟨m - 1, by omega⟩ c =
      B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), ((psi.getD j.val 0 : Nat) : Int) * B_act ⟨j.val, by omega⟩ c) ∧
    (∀ r (hr : r < k), m ≤ r → ∃ c0 : Fin k, B_init ⟨r, hr⟩ = Pi.single c0 1) := by
  have h : (Matrix.of B_act).det ≠ 0 ∧ 1 ≤ m ∧ m ≤ k ∧ 0 < pv := ⟨hdet, hm1, hmk, hpv⟩
  have hdef : fullStep1BInit B_act m pv psi =
      Classical.choose (steinitz_extend_super_rows h.1 h.2.1 h.2.2.1 h.2.2.2 (fun j => psi.getD j 0)) := by
    unfold fullStep1BInit; rw [dite_eq_left h]
  rw [hdef]
  exact Classical.choose_spec (steinitz_extend_super_rows h.1 h.2.1 h.2.2.1 h.2.2.2 (fun j => psi.getD j 0))

/-- Deterministic + pure-math postcondition of `fullStep1_trial_det_spec` on Outcome 1 (`x10 = 1#64`). -/
def Step1AbortDet (sb k m sp pv detSqFp32 Tsq : Nat) (B_init : Fin k → Fin k → Int) (sf : State) : Prop :=
  let psi_init : Nat → Nat := fun r => if r = m - 1 then 1 else 0
  let st0 := lllPureInit B_init psi_init
  let thresh := ((pv * pv * (detSqFp32 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)
  let B_LLL := stateToMat sb m B_init sf
  ( (Matrix.of B_LLL).det ≠ 0 ∧ SameRowLat B_LLL B_init ∧
    (∀ r (hr : r < k), m ≤ r → B_LLL ⟨r, hr⟩ = B_init ⟨r, hr⟩) ∧
    PsiInv B_LLL B_init (fun r => getU sf (psiEntryAddr sb r) 4) psi_init pv m ∧
    (∃ hk1 : 0 < k, gsSqQ B_LLL 0 hk1 < (2 : ℚ) ^ (2 * sp)) ∧
    ∃ n st_f, lllPureRun 0 m (2 * sp) 1 pv n (.running 0 st0) = .done true st_f ∧
      LLLMatchesPure sb m 1 B_init 1 st_f sf ) ∨
  ( (Matrix.of B_LLL).det ≠ 0 ∧ SameRowLat B_LLL B_init ∧
    (∀ r (hr : r < k), m ≤ r → B_LLL ⟨r, hr⟩ = B_init ⟨r, hr⟩) ∧
    PsiInv B_LLL B_init (fun r => getU sf (psiEntryAddr sb r) 4) psi_init pv m ∧
    getU sf (dEntryAddr sb 0) 14 = (getS sf (dEntryAddr sb 0) 14).toNat ∧
    |(getU sf (dEntryAddr sb 0) 14 : ℝ) / (2 : ℝ) ^ 384 - gsSqR B_LLL 0 / (2 : ℝ) ^ (2 * sp)| ≤
      ((1 : ℝ) / (2 : ℝ) ^ 384) * (gsSqR B_LLL 0 / (2 : ℝ) ^ (2 * sp)) ∧
    getU sf (dEntryAddr sb 0) 14 ≤ thresh ∧
    (getU sf (psiEntryAddr sb 0) 4 ≠ 0 ∨
      Tsq < ∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (pv : Int)) *
        (getS sf (bEntryAddr sb k 0 c) 4 / (pv : Int))).toNat) ∧
    ∃ n st_f, lllPureRun 0 m (2 * sp) 1 pv n (.running 0 st0) = .done false st_f ∧
      LLLMatchesPure sb m 1 B_init m st_f sf )

/-- Deterministic + pure-math postcondition of `fullStep1_trial_det_spec` on Outcome 0 (`x10 = 0#64`). -/
def Step1ReadyDet (sb k m sp pv detSqFp32 sTopSq Tsq : Nat)
    (B_act B_init : Fin k → Fin k → Int) (sf : State) : Prop :=
  let psi_init : Nat → Nat := fun r => if r = m - 1 then 1 else 0
  let st0 := lllPureInit B_init psi_init
  let thresh := ((pv * pv * (detSqFp32 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38)
  let B_LLL := stateToMat sb m B_init sf
  let Dfn : Nat → Nat := fun j => getU sf (dEntryAddr sb j) 14
  let dShift := dBabaiShift sTopSq Dfn m
  let det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
  (Matrix.of B_LLL).det ≠ 0 ∧ SameRowLat B_LLL B_init ∧
  (∀ r (hr : r < k), m ≤ r → B_LLL ⟨r, hr⟩ = B_init ⟨r, hr⟩) ∧
  PsiInv B_LLL B_init (fun r => getU sf (psiEntryAddr sb r) 4) psi_init pv m ∧
  thresh < Dfn 0 ∧
  (∀ j < m, gsSqR B_LLL j ≤ (pv : ℝ) ^ 2 * (((dimEntry m).bNum : ℝ) / 10000) ^ 2 * det2m) ∧
  (∀ j < m, Dfn j = (getS sf (dEntryAddr sb j) 14).toNat ∧
    |(Dfn j : ℝ) / (2 : ℝ) ^ 384 - gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)| ≤
      ((8 : ℝ) ^ j / (2 : ℝ) ^ 384) * (gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp))) ∧
  (∀ i (hi : i < m) j (hji : j < i) (hik : i < k) (hjk : j < k),
    |gsMuQ B_LLL i j hik hjk| ≤ 501 / 1000 ∧
    |(getS sf (muTriAddr sb i j) 7 : ℚ) / (2 : ℚ) ^ 384 - gsMuQ B_LLL i j hik hjk| ≤
      4 * ((1 : ℚ) * (8 : ℚ) ^ j / (2 : ℚ) ^ 384)) ∧
  (∀ j < m, 2 ^ 76 ≤ ((Dfn j * PI_136) / 2 ^ 384) / sTopSq ∧
    ((Dfn j * PI_136) / 2 ^ 384) / sTopSq < 2 ^ 104) ∧
  (∀ j < m, 512 ≤ Dfn j / 2 ^ dShift) ∧
  (∀ j < m, (1 : ℝ) / 1240 ≤ Real.sqrt (gsSqR B_LLL j / ((pv : ℝ) ^ 2 * det2m))) ∧
  getU sf (sb + Submission.Tower.OFF_P_LIMBS) 4 = pv ∧
  getU sf (sb + Submission.Tower.OFF_T_SQ) 2 = Tsq ∧
  (getU sf (psiEntryAddr sb 0) 4 ≠ 0 ∨
    Tsq < ∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (pv : Int)) *
      (getS sf (bEntryAddr sb k 0 c) 4 / (pv : Int))).toNat) ∧
  (∃ n st_f, lllPureRun 0 m (2 * sp) 1 pv n (.running 0 st0) = .done false st_f ∧
    LLLMatchesPure sb m 1 B_init m st_f sf)

/-- **Master Deterministic Step 1 Trial Bridge (`fullStep1_trial_det_spec`, Real Superlattice `B_sup`):**
Instantiates `Step1TrialDet.step1Trial_det_spec` on `FullImage.fullImage` with fixed `B_act, D_s0, η_s0`,
exposing exact `lllPureRun` determinism and pure-math invariants across all 3 outcomes. -/
theorem fullStep1_trial_det_spec {p k m pIdx s0Fp32 detSqFp32 ret : Nat} {isHeavy : Bool}
    {psi : List Nat} {basis : Basis k} {B_act : Fin k → Fin k → Int} {D_s0 : Nat → Nat} {η_s0 : ℝ} {s : State}
    (himg : fullImage.byteSize < MAX_PROGRAM_BYTES)
    (hk : 0 < k) (hkp : k ≤ p) (hp65 : p ≤ 65)
    (hpIdx : pIdx < 144) (hpMode : isHeavy = false → pIdx < 18) (hm40 : 40 ≤ m) (hmk : m ≤ k)
    (H : Step0HandoffData p k m detSqFp32 fullImage basis B_act D_s0 η_s0 s)
    (hs0Lo : 2 ^ 32 ≤ s0Fp32) (hs0Hi : s0Fp32 < (if m ≤ 52 then 27 else 23) * 2 ^ 28)
    (hP_mem : getU s ((dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
      Submission.Tower.OFF_P_LIMBS) 4 =
      (prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)).val)
    (hSp_mem : rdW s ((dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
      Submission.Tower.OFF_S_P_SHIFT) =
      BitVec.ofNat 64 (Nat.log2 (prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)).val - 3))
    (hSTopLo : let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
      let sp := Nat.log2 e.val - 3
      let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
      rdW s ((dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
        Submission.Tower.OFF_S_TOP_SQ) = BitVec.ofNat 64 (sTopSq % 2 ^ 64))
    (hSTopHi : let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
      let sp := Nat.log2 e.val - 3
      let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
      rdW s ((dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1 +
        Submission.Tower.OFF_S_TOP_SQ + 8) = BitVec.ofNat 64 (sTopSq / 2 ^ 64))
    (hPB0_pref : let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
      let sb := (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
      ∀ r c, r < m - 1 → c < k → getU s (sb + Submission.Tower.OFF_PB0 + 32 * (r * k + c)) 4 =
        (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r * k + c)) 4 * e.val) % 2 ^ 256)
    (hPB0_last : let sb := (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
      ∀ c, c < k → getU s (sb + Submission.Tower.OFF_PB0 + 32 * ((m - 1) * k + c)) 4 =
        (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * ((m - 1) * k + c)) 4 +
         ∑ j ∈ Finset.range (m - 1),
           getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j * k + c)) 4 * psi.getD j 0) % 2 ^ 256)
    (hpsiLen : psi.length = m)
    (hpsiLt : let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
      ∀ j (hj : j < m), psi[j]'(by omega) < e.val)
    (hpsiBasis : let sb := (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1
      ∀ j, j < m → getU s (sb + Submission.Tower.OFF_PSI_ARR + 32 * j) 4 = if j = m - 1 then 1 else 0)
    (hret : 0x1000 + 4 * ret < 2 ^ 64)
    (hpc : s.pc = pcAt fullTrialBases.step1Trial) (hra : s.getReg .x1 = pcAt ret)
    (hx10 : s.getReg .x10 = BitVec.ofNat 64 k)
    (hx11 : s.getReg .x11 = BitVec.ofNat 64 m)
    (hx12 : s.getReg .x12 = BitVec.ofNat 64 (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).output.1)
    (hx13 : s.getReg .x13 = BitVec.ofNat 64 (dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN).scratch.1) :
    let regs := dimensionRegions p k fullImage S_CLAIM GAMMA_NUM GAMMA_DEN
    let sb := regs.scratch.1
    let outPtr := regs.output.1
    let e := prothPrimeTable[pIdx]'(by rw [prothPrimeTable_length]; exact hpIdx)
    let sp := Nat.log2 e.val - 3
    let sTopSq := computeSTopSqModel ((e.val * 2 ^ 32) / 2 ^ sp) s0Fp32 detSqFp32
    let B_init := fullStep1BInit B_act m e.val psi
    let psi_init : Nat → Nat := fun r => if r = m - 1 then 1 else 0
    let st0 := lllPureInit B_init psi_init
    let Tsq := certifiedTSq m 384 D_s0
    ∃ sf : State,
      GuardedRunsLe regs fullImage s sf STEP1_MAX_CYC STEP1_MAX_CYC ∧
      sf.pc = pcAt ret ∧
      MemExcept s sf (Step1Written sb outPtr k) ∧
      (∀ r, IsCalleeSaved r → sf.getReg r = s.getReg r) ∧
      ((sf.getReg .x10 = 2#64 ∧ HermiteShortVector GAMMA_NUM GAMMA_DEN basis (readOutVec sf outPtr k) ∧
        getU sf (psiEntryAddr sb 0) 4 = 0 ∧
        (∑ c ∈ Finset.range k, ((getS sf (bEntryAddr sb k 0 c) 4 / (e.val : Int)) *
          (getS sf (bEntryAddr sb k 0 c) 4 / (e.val : Int))).toNat) ≤ Tsq ∧
        ∃ n st_f, lllPureRun 0 m (2 * sp) 1 e.val n (.running 0 st0) = .done false st_f ∧
          LLLMatchesPure sb m 1 B_init m st_f sf) ∨
       (sf.getReg .x10 = 1#64 ∧ Step1AbortDet sb k m sp e.val detSqFp32 Tsq B_init sf) ∨
       (let Dfn : Nat → Nat := fun j => getU sf (dEntryAddr sb j) 14
        let dShift := dBabaiShift sTopSq Dfn m
        let M_b : Fin m → Fin m → Int := fun j r =>
          if r < j then (getS sf (muTriAddr sb j.val r.val) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0
        let D_b : Fin m → Nat := fun j => Dfn j.val / 2 ^ dShift
        let M_k : Nat → Nat → Int := fun i j => (-(getS sf (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258
        let P_k : Nat → KleinCoordParam := fun j => step1KleinParam (Dfn j) sTopSq
        sf.getReg .x10 = 0#64 ∧
        dShift < 2 ^ 20 ∧
        (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41 ∧
        rdW sf (sb + Submission.Tower.OFF_D_BABAI_SHIFT) = BitVec.ofNat 64 dShift ∧
        (∀ j : Fin m, rdW sf (sb + Submission.Tower.OFF_D_BABAI + 8 * j.val) = BitVec.ofNat 64 (D_b j) ∧ 0 < D_b j ∧ D_b j < 2 ^ 42) ∧
        (∀ r j : Fin m, r < j →
          (rdW sf (sb + Submission.Tower.OFF_MU_BABAI + 8 * (j.val * m + r.val))).toInt = M_b j r ∧
          -(2 ^ 63 : Int) ≤ M_b j r ∧ M_b j r < 2 ^ 63) ∧
        (∀ l, l ≤ 13 → KleinNDMemValid regs fullImage sf sb (sb + wCurOff l) m M_k P_k) ∧
        (∀ l, 1 ≤ l → l ≤ towerLevels isHeavy →
          let d := towerLevelDesc m isHeavy l
          let csSq := levelCsSqModel sTopSq dShift (towerLevels isHeavy) (towerTopShift isHeavy) l d.shift
          wordsPerVec (initParams M_b D_b csSq).B ≤ towerSlotWords isHeavy) ∧
        (∀ wOut v, Step3VerifiedVec sf sb k m wOut v →
          HermiteShortVector GAMMA_NUM GAMMA_DEN basis (fun i => (v i).toInt)) ∧
        Step1ReadyDet sb k m sp e.val detSqFp32 sTopSq Tsq B_act B_init sf)) := by
  intro regs sb outPtr e sp sTopSq B_init psi_init st0 Tsq
  have hk1 : 1 ≤ k := H.hk1
  have hk65 : k ≤ 65 := H.hk65
  have hm1 : 1 ≤ m := by omega
  have hm65 : m ≤ 65 := by omega
  have heBd := prothTable_entry_bounds ⟨pIdx, hpIdx⟩; dsimp only at heBd
  have hp_pos : 0 < e.val := heBd.2.2.2.2.2.1
  have hsp_ge : 5 ≤ sp := heBd.2.2.2.2.2.2.1
  have hsp_le : sp ≤ 139 := heBd.2.2.2.2.2.2.2
  have hp_pow_lo : 2 ^ (sp + 3) ≤ e.val := by
    have h := Nat.log2_self_le hp_pos.ne'; rwa [show Nat.log2 e.val = sp + 3 by omega] at h
  have hp_pow_hi : e.val < 2 ^ (sp + 4) := by
    have h := Nat.lt_log2_self (n := e.val); rwa [show Nat.log2 e.val + 1 = sp + 4 by omega] at h
  have hp_lt_tight : e.val < 9 * 2 ^ 139 := by
    have hall : (List.range 144).all (fun i => decide ((prothPrimeTable.getD i ⟨1, 6, 3⟩).val < 9 * 2 ^ 139)) = true := by decide
    have h1 := of_decide_eq_true (List.all_eq_true.mp hall pIdx (List.mem_range.mpr hpIdx))
    simpa only [List.getD, List.getElem?_eq_getElem (by rw [prothPrimeTable_length]; exact hpIdx), Option.getD_some] using h1
  have hp_lt143 : e.val < 2 ^ 143 := lt_of_lt_of_le hp_lt_tight (by decide)
  have hp_lt144 : e.val < 2 ^ 144 := lt_of_lt_of_le hp_lt143 (by decide)
  have hp_mode_lt : e.val < if isHeavy then 2 ^ 143 else 2 ^ 24 := by
    cases isHeavy with
    | true => simpa only [↓reduceIte] using hp_lt143
    | false =>
      simp only [Bool.false_eq_true, ↓reduceIte]
      have h18 := hpMode rfl
      have hall : (List.range 18).all (fun i => decide ((prothPrimeTable.getD i ⟨1, 6, 3⟩).val < 2 ^ 24)) = true := by decide
      have h1 := of_decide_eq_true (List.all_eq_true.mp hall pIdx (List.mem_range.mpr h18))
      simpa only [List.getD, List.getElem?_eq_getElem (by rw [prothPrimeTable_length]; exact hpIdx), Option.getD_some] using h1
  have hb60089 : ((dimEntry m).bNum : ℝ) ≤ 60089 := by
    have hb := List.all_eq_true.mp
      (by decide : (List.range 26).all (fun i => decide ((dimEntry (40 + i)).bNum ≤ 60089)) = true)
      (m - 40) (List.mem_range.mpr (by omega))
    rw [show 40 + (m - 40) = m by omega] at hb; exact_mod_cast of_decide_eq_true hb
  have hdataLen : fullImage.data.length ≤ MAX_DATA_BYTES := fullImage_data_le
  have hval := dimensionLayoutValid_all himg hdataLen hk hkp hp65
  have ⟨hsbAl, hsbLe⟩ := scratch_base_aligned (image := fullImage) hk hkp hp65
  have hfit_ab : REGION_AB_BYTES ≤ regs.scratch.2 :=
    le_trans ((by decide : REGION_AB_BYTES ≤ REGION_C_OFF).trans (Nat.le_add_right _ _))
      (arena_fits_scratch himg hk hkp hp65 hm40 (by omega))
  have hsb_lt : sb + REGION_AB_BYTES < 2 ^ 63 := by
    change sb ≤ 0x208618 at hsbLe; unfold REGION_AB_BYTES; omega
  have mem : Step0Mem regs fullImage sb :=
    ⟨bufOk_of_scratch hval hsbAl (by decide : 0 % 8 = 0)
      (by simpa only [Nat.add_zero, REGION_AB_WORDS, REGION_AB_BYTES] using hfit_ab), hsb_lt⟩
  have hout : BufOk regs fullImage outPtr k true := bufOk_output hk hkp hp65
  have hdisj_out : outPtr + 8 * k ≤ sb ∨ sb + REGION_AB_BYTES ≤ outPtr :=
    Or.inl (output_end_le_scratch hk hkp hp65)
  have hpFpLo : 2 ^ 35 ≤ (e.val * 2 ^ 32) / 2 ^ sp := by
    rw [Nat.le_div_iff_mul_le (Nat.pow_pos (by decide))]
    rw [show 2 ^ 35 * 2 ^ sp = 2 ^ (sp + 3) * 2 ^ 32 by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_le_mul_right _ hp_pow_lo
  have hpFpHi : (e.val * 2 ^ 32) / 2 ^ sp < 2 ^ 36 := by
    rw [Nat.div_lt_iff_lt_mul (Nat.pow_pos (by decide))]
    rw [show 2 ^ 36 * 2 ^ sp = 2 ^ (sp + 4) * 2 ^ 32 by rw [← Nat.pow_add, ← Nat.pow_add]; congr 1; omega]
    exact Nat.mul_lt_mul_of_pos_right hp_pow_hi (Nat.pow_pos (by decide))
  have hs0Hi33 : s0Fp32 < 2 ^ 33 := by split_ifs at hs0Hi <;> omega
  have hsTopBd := computeSTopSqModel_bounds hpFpLo hpFpHi hs0Lo hs0Hi33 H.hdet_lo H.hdet_hi
  have hsTop_mem : getU s (sb + Submission.Step0.OFF_S_TOP_SQ) 2 = sTopSq := by
    change getU s (sb + Submission.Tower.OFF_S_TOP_SQ) 2 = sTopSq
    rw [getU_succ, getU_succ, getU_zero, Nat.zero_add, Nat.mul_zero, Nat.add_zero, Nat.mul_one,
        Nat.pow_zero, Nat.mul_one, hSTopLo, hSTopHi,
        bv64_toNat_eq (Nat.mod_lt _ (Nat.two_pow_pos 64)),
        bv64_toNat_eq (by have := hsTopBd.2; omega : sTopSq / 2 ^ 64 < 2 ^ 64)]
    rw [show 64 * 1 = 64 by decide]
    change sTopSq % 2 ^ 64 + sTopSq / 2 ^ 64 * 2 ^ 64 = sTopSq
    rw [Nat.mul_comm]; exact Nat.mod_add_div sTopSq (2 ^ 64)
  let psi_vec : Nat → Nat := fun j => psi.getD j 0
  have hpsi_vec_lt : ∀ j, j < m → psi_vec j < e.val := fun j hj => by
    dsimp only [psi_vec]; simp only [List.getD, List.getElem?_eq_getElem (by omega : j < psi.length), Option.getD_some]
    exact hpsiLt j hj
  obtain ⟨hB_init_det, hB_sup_pref, hB_sup_last, hB_init_tail⟩ :=
    fullStep1BInit_spec H.hB_det hm1 hmk hp_pos psi
  change (Matrix.of B_init).det ≠ 0 at hB_init_det
  change ∀ r (hr : r < m - 1), ∀ c : Fin k, B_init ⟨r, by omega⟩ c = (e.val : Int) * B_act ⟨r, by omega⟩ c at hB_sup_pref
  change ∀ c : Fin k, B_init ⟨m - 1, by omega⟩ c =
    B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), (psi_vec j.val : Int) * B_act ⟨j.val, by omega⟩ c at hB_sup_last
  change ∀ r (hr : r < k), m ≤ r → ∃ c0 : Fin k, B_init ⟨r, hr⟩ = Pi.single c0 1 at hB_init_tail
  set det2m := (∏ i ∈ Finset.range m, gsSqR B_act i) ^ ((1 : ℝ) / (m : ℝ))
  have hdet2m_pos : 0 < det2m := Real.rpow_pos_of_pos (Finset.prod_pos fun i _ => gsSqR_pos H.hB_det i) _
  have hdet2m_ge1 : 1 ≤ det2m := Real.one_le_rpow (prod_gsSqR_ge_one H.hB_det hmk) (by positivity)
  have hdet2m_le_65 : det2m ≤ (65 : ℝ) * (2 : ℝ) ^ 66 := H.hdet2m_le
  have heb_lt := exp_bmaxLogBound_lt_bNum hm40 hm65
  obtain ⟨M_sq, hM_gt, hM_lt⟩ := exists_rat_btwn (show
      (e.val : ℝ) ^ 2 * (Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ))) ^ 2 * det2m <
      (e.val : ℝ) ^ 2 * (((dimEntry m).bNum : ℝ) / 10000) ^ 2 * det2m from
    mul_lt_mul_of_pos_right (mul_lt_mul_of_pos_left
      (pow_lt_pow_left₀ heb_lt (Real.exp_pos _).le (by decide : 2 ≠ 0))
      (by exact_mod_cast Nat.pow_pos hp_pos (n := 2))) hdet2m_pos)
  have hM_nn : (0 : ℚ) ≤ M_sq := by
    have hR : (0 : ℝ) ≤ (M_sq : ℝ) := (lt_trans (by positivity) hM_gt).le; exact_mod_cast hR
  have hM_le_65 : M_sq ≤ (65 : ℚ) * (2 : ℚ) ^ (2 * sp + 80) := by
    suffices hR : (M_sq : ℝ) ≤ (65 : ℝ) * (2 : ℝ) ^ (2 * sp + 80) by exact_mod_cast hR
    have hp_sq : (e.val : ℝ) ^ 2 ≤ (2 : ℝ) ^ (2 * sp + 8) := by
      calc (e.val : ℝ) ^ 2 ≤ ((2 : ℝ) ^ (sp + 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp_pow_hi.le) 2
        _ = (2 : ℝ) ^ (2 * sp + 8) := by rw [← pow_mul]; congr 1; omega
    have hb_sq : (((dimEntry m).bNum : ℝ) / 10000) ^ 2 ≤ 37 :=
      (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hb60089 (by norm_num)) 2).trans (by norm_num)
    have hhi_le : (e.val : ℝ) ^ 2 * (((dimEntry m).bNum : ℝ) / 10000) ^ 2 * det2m ≤ (65 : ℝ) * (2 : ℝ) ^ (2 * sp + 80) := by
      calc _ ≤ (2 : ℝ) ^ (2 * sp + 8) * 37 * ((65 : ℝ) * (2 : ℝ) ^ 66) :=
            mul_le_mul (mul_le_mul hp_sq hb_sq (by positivity) (by positivity)) hdet2m_le_65 hdet2m_pos.le (by positivity)
        _ = (37 / 64 : ℝ) * ((65 : ℝ) * (2 : ℝ) ^ (2 * sp + 80)) := by
            rw [show 2 * sp + 80 = (2 * sp + 8) + 66 + 6 by omega, pow_add, pow_add]; ring
        _ ≤ _ := mul_le_of_le_one_left (by positivity) (by norm_num)
    exact hM_lt.le.trans hhi_le
  have hM_le_500 : M_sq ≤ (2 : ℚ) ^ 500 := hM_le_65.trans <| by
    have h1 := pow_le_pow_right₀ (by norm_num : (1 : ℚ) ≤ 2) (by omega : 2 * sp + 80 ≤ 358)
    calc (65 : ℚ) * (2 : ℚ) ^ (2 * sp + 80) ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 358 :=
          mul_le_mul (by norm_num) h1 (by positivity) (by positivity)
      _ = (2 : ℚ) ^ 365 := by rw [← pow_add]
      _ ≤ (2 : ℚ) ^ 500 := pow_le_pow_right₀ (by norm_num) (by decide)
  have hgs0 : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ M_sq := fun l hl => by
    by_cases hlm : l < m
    · have hgs_le_p2 : gsSqQ B_init l hl ≤ (e.val : ℚ) ^ 2 * gsSqQ B_act l hl := by
        by_cases hlm1 : l < m - 1
        · rw [gsSqQ_scale_prefix hB_init_det H.hB_det hp_pos (by omega : m - 1 ≤ k) hB_sup_pref l hlm1]
        · have hleq : l = m - 1 := by omega
          subst hleq
          rw [gsSqQ_super_last hB_init_det H.hB_det hp_pos hm1 hmk hB_sup_pref hB_sup_last]
          have h1 : (1 : ℚ) ≤ (e.val : ℚ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp_pos)
          have hnn : (0 : ℚ) ≤ gsSqQ B_act (m - 1) hl := (bStar_props B_act H.hB_det (m - 1) hl).2.1.le
          exact le_mul_of_one_le_left hnn h1
      refine hgs_le_p2.trans ?_
      suffices hR : (e.val : ℝ) ^ 2 * (gsSqQ B_act l (by omega) : ℝ) ≤ (M_sq : ℝ) by exact_mod_cast hR
      have hsq : gsSqR B_act l ≤ (Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ))) ^ 2 * det2m := by
        calc gsSqR B_act l = (Real.sqrt (gsSqR B_act l)) ^ 2 := (Real.sq_sqrt (gsSqR_pos H.hB_det l).le).symm
          _ ≤ (Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ)) * Real.sqrt det2m) ^ 2 := pow_le_pow_left₀ (Real.sqrt_nonneg _) (H.hB_bmax l hlm) 2
          _ = _ := by rw [mul_pow, Real.sq_sqrt hdet2m_pos.le]
      rw [show (gsSqQ B_act l (by omega) : ℝ) = gsSqR B_act l by unfold gsSqR; simp only [show l < k by omega, dite_true]]
      exact (mul_le_mul_of_nonneg_left hsq (by positivity)).trans (by rw [← mul_assoc]; exact hM_gt.le)
    · obtain ⟨c0, hc0⟩ := hB_init_tail l hl (by omega)
      have hrow_eq1 : rowSqQ B_init l hl = 1 := by
        rw [rowSqQ_eq_sum, hc0]; simp only [Pi.single_apply]
        rw [Finset.sum_eq_single c0]
        · simp only [↓reduceIte, Int.cast_one, one_pow]
        · intro c _ hne; simp only [hne, ↓reduceIte, Int.cast_zero, zero_pow (by decide : 2 ≠ 0)]
        · intro h; exact absurd (Finset.mem_univ _) h
      have hnn : (0 : ℚ) ≤ ∑ j : Fin l, gsMuQ B_init l j.val hl (by omega) ^ 2 * gsSqQ B_init j.val (by omega) :=
        Finset.sum_nonneg fun j _ => mul_nonneg (sq_nonneg _) (bStar_props B_init hB_init_det j.val (by omega)).2.1.le
      have hle1 : gsSqQ B_init l hl ≤ 1 := by have := rowSqQ_eq_gsSqQ_add_sum B_init hB_init_det (a := l) hl; linarith
      have hM_ge1 : (1 : ℚ) ≤ M_sq := by
        suffices hR : (1 : ℝ) ≤ (M_sq : ℝ) by exact_mod_cast hR
        have hp1 : (1 : ℝ) ≤ (e.val : ℝ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp_pos)
        have he1 : (1 : ℝ) ≤ (Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ))) ^ 2 :=
          one_le_pow₀ (Real.one_le_exp (by positivity))
        have h1 : (1 : ℝ) ≤ (e.val : ℝ) ^ 2 * (Real.exp ((bmaxLogBound m : ℝ) / (SCALE : ℝ))) ^ 2 * det2m :=
          one_le_mul_of_one_le_of_one_le (one_le_mul_of_one_le_of_one_le hp1 he1) hdet2m_ge1
        exact h1.trans hM_gt.le
      exact hle1.trans hM_ge1
  have hrow_raw : ∀ r (hr : r < m) (hrk : r < k), rowSqQ B_init r hrk ≤ (65 : ℚ) ^ 2 * (e.val : ℚ) ^ 2 * (2 : ℚ) ^ 83 := fun r hr hrk => by
    by_cases hrm1 : r < m - 1
    · have hreq : rowSqQ B_init r hrk = (e.val : ℚ) ^ 2 * rowSqQ B_act r hrk := by
        rw [rowSqQ_eq_sum, rowSqQ_eq_sum, Finset.mul_sum]
        exact Finset.sum_congr rfl fun c _ => by rw [hB_sup_pref r hrm1 c]; push_cast; ring
      rw [hreq]
      calc (e.val : ℚ) ^ 2 * rowSqQ B_act r hrk
          ≤ (e.val : ℚ) ^ 2 * (2 : ℚ) ^ 83 := mul_le_mul_of_nonneg_left (H.hB_row r hr) (sq_nonneg _)
        _ ≤ (65 : ℚ) ^ 2 * (e.val : ℚ) ^ 2 * (2 : ℚ) ^ 83 := by
            have : (1 : ℚ) ≤ (65 : ℚ) ^ 2 := by norm_num
            have hnn : (0 : ℚ) ≤ (e.val : ℚ) ^ 2 * (2 : ℚ) ^ 83 := by positivity
            rw [mul_assoc]; exact le_mul_of_one_le_left hnn this
    · have hreq : r = m - 1 := by omega
      subst hreq
      rw [rowSqQ_eq_sum]
      have hcs : ∀ c : Fin k, (B_init ⟨m - 1, hrk⟩ c : ℚ) ^ 2 ≤
          (m : ℚ) * ((B_act ⟨m - 1, hrk⟩ c : ℚ) ^ 2 +
            ∑ j : Fin (m - 1), (psi_vec j.val : ℚ) ^ 2 * (B_act ⟨j.val, by omega⟩ c : ℚ) ^ 2) := fun c => by
        rw [hB_sup_last c]
        push_cast
        let f : Fin m → ℚ := fun j =>
          if j.val < m - 1 then (psi_vec j.val : ℚ) * (B_act ⟨j.val, by omega⟩ c : ℚ)
          else (B_act ⟨m - 1, hrk⟩ c : ℚ)
        have hsplitQ : ∀ g : Fin m → ℚ,
            ∑ j : Fin m, g j = g ⟨m - 1, by omega⟩ + ∑ j : Fin (m - 1), g ⟨j.val, by omega⟩ := fun g => by
          have h1 : ∑ j : Fin m, g j = ∑ j ∈ Finset.range m, if hj : j < m then g ⟨j, hj⟩ else 0 := by
            rw [← Fin.sum_univ_eq_sum_range]
            exact Finset.sum_congr rfl fun j _ => by simp only [j.isLt, dite_true, Fin.eta]
          rw [h1, show Finset.range m = Finset.range ((m - 1) + 1) by congr 1; omega, Finset.sum_range_succ, dif_pos (by omega : m - 1 < m), add_comm]
          congr 1
          rw [← Fin.sum_univ_eq_sum_range]
          exact Finset.sum_congr rfl fun j _ => by simp only [show j.val < m by omega, dite_true]
        have hf_sum : (B_act ⟨m - 1, hrk⟩ c : ℚ) +
            ∑ j : Fin (m - 1), (psi_vec j.val : ℚ) * (B_act ⟨j.val, by omega⟩ c : ℚ) = ∑ j : Fin m, f j := by
          rw [hsplitQ f]
          simp only [f, lt_irrefl, ↓reduceIte]
          congr 1; exact Finset.sum_congr rfl fun j _ => by simp only [j.isLt, ↓reduceIte]
        have hsq_sum : (B_act ⟨m - 1, hrk⟩ c : ℚ) ^ 2 +
            ∑ j : Fin (m - 1), (psi_vec j.val : ℚ) ^ 2 * (B_act ⟨j.val, by omega⟩ c : ℚ) ^ 2 = ∑ j : Fin m, (f j) ^ 2 := by
          rw [hsplitQ (fun j => (f j) ^ 2)]
          simp only [f, lt_irrefl, ↓reduceIte]
          congr 1; exact Finset.sum_congr rfl fun j _ => by simp only [j.isLt, ↓reduceIte, mul_pow]
        rw [hf_sum, hsq_sum]
        have hcs_nn : (0 : ℚ) ≤ ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 :=
          Finset.sum_nonneg fun _ _ => Finset.sum_nonneg fun _ _ => sq_nonneg _
        have hcs_eq : ∑ i : Fin m, ∑ j : Fin m, (f i - f j) ^ 2 =
            2 * ((m : ℚ) * ∑ i : Fin m, (f i) ^ 2 - (∑ i : Fin m, f i) ^ 2) := by
          have hsq : ∀ x : ℚ, x * x = x ^ 2 := fun _ => (sq _).symm
          have h2 : ∑ i : Fin m, ∑ j : Fin m, (2 * f i * f j) = 2 * (∑ i : Fin m, f i) ^ 2 := by
            have : ∀ i : Fin m, ∑ j : Fin m, (2 * f i * f j) = 2 * f i * ∑ j : Fin m, f j := fun i => by rw [Finset.mul_sum]
            simp_rw [this, ← Finset.sum_mul, ← Finset.mul_sum, mul_assoc, hsq]
          simp_rw [sub_sq, Finset.sum_add_distrib, Finset.sum_sub_distrib, Finset.sum_const,
            Finset.card_univ, Fintype.card_fin, nsmul_eq_mul, h2, ← Finset.mul_sum]
          ring
        linarith
      calc ∑ c : Fin k, (B_init ⟨m - 1, hrk⟩ c : ℚ) ^ 2
          ≤ ∑ c : Fin k, (m : ℚ) * ((B_act ⟨m - 1, hrk⟩ c : ℚ) ^ 2 +
              ∑ j : Fin (m - 1), (psi_vec j.val : ℚ) ^ 2 * (B_act ⟨j.val, by omega⟩ c : ℚ) ^ 2) :=
            Finset.sum_le_sum fun c _ => hcs c
        _ = (m : ℚ) * (rowSqQ B_act (m - 1) hrk +
              ∑ j : Fin (m - 1), (psi_vec j.val : ℚ) ^ 2 * rowSqQ B_act j.val (by omega)) := by
            rw [← Finset.mul_sum, Finset.sum_add_distrib, ← rowSqQ_eq_sum, Finset.sum_comm]
            congr 2; refine Finset.sum_congr rfl fun j _ => ?_
            rw [rowSqQ_eq_sum, Finset.mul_sum]
        _ ≤ (m : ℚ) * ((e.val : ℚ) ^ 2 * (2 : ℚ) ^ 83 +
              ∑ _j : Fin (m - 1), (e.val : ℚ) ^ 2 * (2 : ℚ) ^ 83) := by
            refine mul_le_mul_of_nonneg_left (add_le_add ?_ (Finset.sum_le_sum fun j _ => ?_)) (Nat.cast_nonneg m)
            · have hp1 : (1 : ℚ) ≤ (e.val : ℚ) ^ 2 := one_le_pow₀ (by exact_mod_cast hp_pos)
              have hrb := H.hB_row (m - 1) (by omega)
              exact hrb.trans (le_mul_of_one_le_left (by positivity) hp1)
            · have hps : (psi_vec j.val : ℚ) ^ 2 ≤ (e.val : ℚ) ^ 2 :=
                pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast (hpsi_vec_lt j.val (by omega)).le) 2
              exact mul_le_mul hps (H.hB_row j.val (by omega))
                (by rw [rowSqQ_eq_sum]; exact Finset.sum_nonneg fun _ _ => sq_nonneg _) (sq_nonneg _)
        _ = (m : ℚ) ^ 2 * (e.val : ℚ) ^ 2 * (2 : ℚ) ^ 83 := by
            rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]
            have hm_cast : ((m - 1 : Nat) : ℚ) + 1 = (m : ℚ) := by
              rw [Nat.cast_sub hm1, Nat.cast_one]; ring
            calc (m : ℚ) * ((e.val : ℚ) ^ 2 * 2 ^ 83 + ((m - 1 : Nat) : ℚ) * ((e.val : ℚ) ^ 2 * 2 ^ 83))
                = (m : ℚ) * ((((m - 1 : Nat) : ℚ) + 1) * ((e.val : ℚ) ^ 2 * 2 ^ 83)) := by ring
              _ = (m : ℚ) ^ 2 * (e.val : ℚ) ^ 2 * 2 ^ 83 := by rw [hm_cast]; ring
        _ ≤ (65 : ℚ) ^ 2 * (e.val : ℚ) ^ 2 * (2 : ℚ) ^ 83 := by
            have hm2 : (m : ℚ) ^ 2 ≤ (65 : ℚ) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg m) (by exact_mod_cast hm65) 2
            exact mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right hm2 (sq_nonneg _)) (by positivity)
  have hrow0 : ∀ r (hr : r < m) (hrk : r < k), rowSqS B_init r hrk (2 * sp) ≤ ((2 : ℚ) ^ 60) ^ 2 := fun r hr hrk => by
    unfold rowSqS; rw [div_le_iff₀ (by positivity)]
    have hp_sq : (e.val : ℚ) ^ 2 ≤ (2 : ℚ) ^ (2 * sp + 8) := by
      calc _ ≤ ((2 : ℚ) ^ (sp + 4)) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) (by exact_mod_cast hp_pow_hi.le) 2
        _ = (2 : ℚ) ^ (2 * sp + 8) := by rw [← pow_mul]; congr 1; omega
    calc rowSqQ B_init r hrk ≤ (65 : ℚ) ^ 2 * (e.val : ℚ) ^ 2 * (2 : ℚ) ^ 83 := hrow_raw r hr hrk
      _ ≤ (2 : ℚ) ^ 13 * (2 : ℚ) ^ (2 * sp + 8) * (2 : ℚ) ^ 83 :=
          mul_le_mul_of_nonneg_right (mul_le_mul (by norm_num) hp_sq (sq_nonneg _) (by positivity)) (by positivity)
      _ = (2 : ℚ) ^ (2 * sp + 104) := by rw [← pow_add, ← pow_add]; congr 1; omega
      _ ≤ (2 : ℚ) ^ (2 * sp + 120) := pow_le_pow_right₀ (by norm_num) (by omega)
      _ = ((2 : ℚ) ^ 60) ^ 2 * (2 : ℚ) ^ (2 * sp) := by rw [← pow_mul, ← pow_add]; congr 1; omega
  have hB190_0 : ∀ r (hr : r < m) (hrk : r < k), ∀ c : Fin k, |(B_init ⟨r, hrk⟩ c : ℚ)| ≤ (2 : ℚ) ^ 190 := fun r hr hrk c => by
    have hsq : (B_init ⟨r, hrk⟩ c : ℚ) ^ 2 ≤ ((2 : ℚ) ^ 190) ^ 2 := by
      have h1 : (B_init ⟨r, hrk⟩ c : ℚ) ^ 2 ≤ rowSqQ B_init r hrk := by
        rw [rowSqQ_eq_sum]
        exact Finset.single_le_sum (f := fun c : Fin k => (B_init ⟨r, hrk⟩ c : ℚ) ^ 2) (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
      have hp_tightQ : (e.val : ℚ) ^ 2 ≤ (9 : ℚ) ^ 2 * (2 : ℚ) ^ 278 := by
        have hltQ : (e.val : ℚ) ≤ 9 * (2 : ℚ) ^ 139 := by exact_mod_cast hp_lt_tight.le
        calc (e.val : ℚ) ^ 2 ≤ (9 * (2 : ℚ) ^ 139) ^ 2 := pow_le_pow_left₀ (Nat.cast_nonneg _) hltQ 2
          _ = (9 : ℚ) ^ 2 * (2 : ℚ) ^ 278 := by rw [mul_pow, ← pow_mul]
      refine h1.trans ((hrow_raw r hr hrk).trans ?_)
      calc (65 : ℚ) ^ 2 * (e.val : ℚ) ^ 2 * (2 : ℚ) ^ 83
          ≤ (65 : ℚ) ^ 2 * ((9 : ℚ) ^ 2 * (2 : ℚ) ^ 278) * (2 : ℚ) ^ 83 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hp_tightQ (by positivity)) (by positivity)
        _ = ((65 : ℚ) ^ 2 * (9 : ℚ) ^ 2) * (2 : ℚ) ^ 361 := by
            rw [show (65 : ℚ) ^ 2 * ((9 : ℚ) ^ 2 * (2 : ℚ) ^ 278) * (2 : ℚ) ^ 83 =
              ((65 : ℚ) ^ 2 * (9 : ℚ) ^ 2) * ((2 : ℚ) ^ 278 * (2 : ℚ) ^ 83) by ring, ← pow_add]
        _ ≤ (2 : ℚ) ^ 19 * (2 : ℚ) ^ 361 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
        _ = ((2 : ℚ) ^ 190) ^ 2 := by rw [← pow_add, ← pow_mul]
    rw [← sq_abs] at hsq
    exact le_of_sq_le_sq hsq (by positivity)
  have hB0_eq : stateToMat sb m B_init s = B_init := by
    have hbc_abs_all : ∀ (r : Nat) (hr : r < m) (c : Fin k), |B_act ⟨r, by omega⟩ c| < 2 ^ 42 := fun r hr c => by
      have h1 : (B_act ⟨r, by omega⟩ c : ℚ) ^ 2 ≤ (2 : ℚ) ^ 83 := by
        have hs := Finset.single_le_sum (f := fun c : Fin k => (B_act ⟨r, by omega⟩ c : ℚ) ^ 2)
          (fun _ _ => sq_nonneg _) (Finset.mem_univ c)
        rw [← rowSqQ_eq_sum] at hs; exact hs.trans (H.hB_row r hr)
      have hlt_sq : |(B_act ⟨r, by omega⟩ c : ℚ)| ^ 2 < ((2 : ℚ) ^ 42) ^ 2 := by
        rw [sq_abs]; exact lt_of_le_of_lt h1 (by norm_num)
      exact_mod_cast (sq_lt_sq₀ (abs_nonneg _) (by positivity)).mp hlt_sq
    have horig_mod_all : ∀ (r : Nat) (hr : r < m) (c : Fin k),
        (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r * k + c.val)) 4 : Int) % (2 ^ 256 : Int) =
          B_act ⟨r, by omega⟩ c % (2 ^ 256 : Int) := fun r hr c => by
      rw [← H.hB_orig r hr c.val c.isLt]; unfold getS; dsimp only
      change _ = (if getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r * k + c.val)) 4 < 2 ^ (64 * 4 - 1)
        then (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r * k + c.val)) 4 : Int)
        else (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r * k + c.val)) 4 : Int) - (2 ^ (64 * 4) : Nat)) % (2 ^ 256 : Int)
      split_ifs
      · rfl
      · rw [show (2 ^ (64 * 4) : Nat) = 2 ^ 256 by decide, Nat.cast_pow, Nat.cast_ofNat,
          Int.sub_emod, Int.emod_self, sub_zero, Int.emod_emod]
    have hgetS_of_mod : ∀ (addr : Nat) (z : Int),
        -(2 ^ 255 : Int) ≤ z → z < (2 ^ 255 : Int) →
        (getU s addr 4 : Int) % (2 ^ 256 : Int) = z % (2 ^ 256 : Int) →
        getS s addr 4 = z := fun addr z hlo hhi hmod => by
      unfold getS; dsimp only; rw [show 64 * 4 - 1 = 255 by decide, show 64 * 4 = 256 by decide]
      have hlt256 := getU_lt s addr 4; rw [show 64 * 4 = 256 by decide] at hlt256
      obtain ⟨q, hq⟩ := Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp hmod)
      split_ifs with hge
      · have hdiff : (getU s addr 4 : Int) - 2 ^ 256 - z = 2 ^ 256 * (q - 1) := by linarith
        omega
      · omega
    funext r c; dsimp only [stateToMat]; split_ifs with hr
    · have haddr : bEntryAddr sb k r.val c.val = sb + Submission.Tower.OFF_PB0 + 32 * (r.val * k + c.val) := rfl
      rw [haddr]
      by_cases hrm1 : r.val < m - 1
      · rw [hB_sup_pref r.val hrm1 c]
        have habs : |(e.val : Int) * B_act ⟨r.val, by omega⟩ c| < (2 : Int) ^ 255 := by
          rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
          calc (e.val : Int) * |B_act ⟨r.val, by omega⟩ c|
              < (2 : Int) ^ 144 * (2 : Int) ^ 42 := mul_lt_mul'' (by exact_mod_cast hp_lt144) (hbc_abs_all r.val hr c) (Int.natCast_nonneg _) (abs_nonneg _)
            _ = (2 : Int) ^ 186 := by rw [← pow_add]
            _ < (2 : Int) ^ 255 := int_pow2_lt (by decide)
        refine hgetS_of_mod _ _ (abs_lt.mp habs).1.le (abs_lt.mp habs).2 ?_
        rw [hPB0_pref r.val c.val hrm1 c.isLt]
        have h1 : (((getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r.val * k + c.val)) 4 * e.val) % 2 ^ 256 : Nat) : Int) =
            ((getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (r.val * k + c.val)) 4 : Int) * (e.val : Int)) % (2 ^ 256 : Int) := by push_cast; rfl
        rw [h1, Int.emod_emod, Int.mul_emod, horig_mod_all r.val hr c, ← Int.mul_emod, mul_comm]
      · have hreq : r.val = m - 1 := by omega
        have hr_fin : r = ⟨m - 1, by omega⟩ := Fin.ext hreq
        rw [hr_fin, hB_sup_last c]
        have habs : |B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), (psi_vec j.val : Int) * B_act ⟨j.val, by omega⟩ c| < (2 : Int) ^ 255 := by
          have htri1 : |B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), (psi_vec j.val : Int) * B_act ⟨j.val, by omega⟩ c| ≤
              |B_act ⟨m - 1, by omega⟩ c| + ∑ j : Fin (m - 1), |(psi_vec j.val : Int) * B_act ⟨j.val, by omega⟩ c| :=
            (abs_add_le _ _).trans (add_le_add le_rfl (Finset.abs_sum_le_sum_abs _ _))
          have hterm : ∀ j : Fin (m - 1), |(psi_vec j.val : Int) * B_act ⟨j.val, by omega⟩ c| ≤ (2 : Int) ^ 186 := fun j => by
            rw [abs_mul, abs_of_nonneg (Int.natCast_nonneg _)]
            have hpj : (psi_vec j.val : Int) < (2 : Int) ^ 144 := by exact_mod_cast lt_trans (hpsi_vec_lt j.val (by omega)) hp_lt144
            exact (mul_lt_mul'' hpj (hbc_abs_all j.val (by omega) c) (Int.natCast_nonneg _) (abs_nonneg _)).le.trans_eq (by rw [← pow_add])
          have hsum_le : |B_act ⟨m - 1, by omega⟩ c| + ∑ j : Fin (m - 1), |(psi_vec j.val : Int) * B_act ⟨j.val, by omega⟩ c| ≤
              (2 : Int) ^ 186 + (m - 1 : Nat) * (2 : Int) ^ 186 := by
            refine add_le_add ?_ ((Finset.sum_le_sum fun j _ => hterm j).trans_eq (by rw [Finset.sum_const, Finset.card_univ, Fintype.card_fin, nsmul_eq_mul]))
            exact (hbc_abs_all (m - 1) (by omega) c).le.trans (int_pow2_le (by decide))
          have hm1_le : ((m - 1 : Nat) : Int) ≤ 64 := by exact_mod_cast (by omega : m - 1 ≤ 64)
          calc _ ≤ (2 : Int) ^ 186 + (m - 1 : Nat) * (2 : Int) ^ 186 := htri1.trans hsum_le
            _ ≤ (2 : Int) ^ 186 + 64 * (2 : Int) ^ 186 := add_le_add le_rfl (mul_le_mul_of_nonneg_right hm1_le (by positivity))
            _ = 65 * (2 : Int) ^ 186 := by ring
            _ < (2 : Int) ^ 255 := by
                have h65 : (65 : Int) < (2 : Int) ^ 7 := by decide
                calc 65 * (2 : Int) ^ 186 < (2 : Int) ^ 7 * (2 : Int) ^ 186 := mul_lt_mul_of_pos_right h65 (by positivity)
                  _ = (2 : Int) ^ 193 := by rw [← pow_add]
                  _ < (2 : Int) ^ 255 := int_pow2_lt (by decide)
        refine hgetS_of_mod _ _ (abs_lt.mp habs).1.le (abs_lt.mp habs).2 ?_
        rw [hPB0_last c.val c.isLt]
        have hcast : (((getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * ((m - 1) * k + c.val)) 4 +
            ∑ j ∈ Finset.range (m - 1), getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j * k + c.val)) 4 * psi.getD j 0) % 2 ^ 256 : Nat) : Int) =
            ((getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * ((m - 1) * k + c.val)) 4 : Int) +
            ∑ j : Fin (m - 1), (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j.val * k + c.val)) 4 : Int) * (psi_vec j.val : Int)) % (2 ^ 256 : Int) := by
          rw [← Fin.sum_univ_eq_sum_range]; push_cast; rfl
        rw [hcast, Int.emod_emod]
        have hdvd_diff : (2 ^ 256 : Int) ∣
            ((getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * ((m - 1) * k + c.val)) 4 : Int) +
             ∑ j : Fin (m - 1), (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j.val * k + c.val)) 4 : Int) * (psi_vec j.val : Int)) -
            (B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), (psi_vec j.val : Int) * B_act ⟨j.val, by omega⟩ c) := by
          rw [show (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * ((m - 1) * k + c.val)) 4 : Int) +
              (∑ j : Fin (m - 1), (getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j.val * k + c.val)) 4 : Int) * (psi_vec j.val : Int)) -
              (B_act ⟨m - 1, by omega⟩ c + ∑ j : Fin (m - 1), (psi_vec j.val : Int) * B_act ⟨j.val, by omega⟩ c) =
              ((getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * ((m - 1) * k + c.val)) 4 : Int) - B_act ⟨m - 1, by omega⟩ c) +
              ∑ j : Fin (m - 1), (psi_vec j.val : Int) *
                ((getU s (sb + Submission.Tower.OFF_B_ORIG + 32 * (j.val * k + c.val)) 4 : Int) - B_act ⟨j.val, by omega⟩ c) by
            rw [show ∀ a b s1 s2 : Int, a + s1 - (b + s2) = (a - b) + (s1 - s2) from fun _ _ _ _ => by ring, ← Finset.sum_sub_distrib]
            congr 1; refine Finset.sum_congr rfl fun j _ => by ring]
          refine dvd_add (Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (horig_mod_all (m - 1) (by omega) c))) ?_
          refine Finset.dvd_sum fun j _ => dvd_mul_of_dvd_right ?_ _
          exact Int.dvd_of_emod_eq_zero (Int.emod_eq_emod_iff_emod_sub_eq_zero.mp (horig_mod_all j.val (by omega) c))
        exact Int.emod_eq_emod_iff_emod_sub_eq_zero.mpr (Int.emod_eq_zero_of_dvd hdvd_diff)
    · rfl
  have hchol0 : FPCholeskyInvGen B_init (fun a b => getS s (muTriAddr sb a b) 7)
      (fun a => getS s (dEntryAddr sb a) 14) 0 384 (2 * sp) (136 / 100) (fun _ => 1) :=
    { hi := Nat.zero_le k, hdet := hB_init_det, halpha_ge := by norm_num, halpha_le := by norm_num
      hG_ge1 := fun _ => le_rfl, hG_mono := fun _ _ _ => le_rfl
      hG_big := by
        have h8 : (8 : ℚ) ^ k ≤ (2 : ℚ) ^ 195 := by
          rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc (1 : ℚ) * (8 : ℚ) ^ k * 10000 ≤ (2 : ℚ) ^ 195 * (2 : ℚ) ^ 14 := by
              rw [one_mul]; exact mul_le_mul h8 (by norm_num) (by norm_num) (by positivity)
          _ = (2 : ℚ) ^ 209 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 384 := pow_le_pow_right₀ (by norm_num) (by decide)
      hlow0 := fun h => absurd h (Nat.not_lt_zero _)
      hmu := fun _ _ h => absurd h (Nat.not_lt_zero _)
      hlov := fun _ h => absurd h (Nat.not_lt_zero _)
      hD_err := fun _ h => absurd h (Nat.not_lt_zero _)
      hMU_err := fun _ _ h => absurd h (Nat.not_lt_zero _) }
  have hpsi0 : PsiInv B_init B_init (fun r => getU s (psiEntryAddr sb r) 4) psi_init e.val m := by
    have hp_gt1 : 1 < e.val := by have := hp_pow_lo; have h1 : 2 ^ 8 ≤ 2 ^ (sp + 3) := Nat.pow_le_pow_right (by decide) (by omega); omega
    obtain ⟨hp', hm', U, hUB, hUpsi⟩ := PsiInv.refl B_init psi_init hp_pos hmk
      (fun r _ => by dsimp only [psi_init]; split_ifs <;> omega)
    exact ⟨hp', hm', U, hUB, fun r hr => by
      have heq : getU s (psiEntryAddr sb r) 4 = psi_init r := hpsiBasis r hr
      dsimp only; rw [heq]; exact hUpsi r hr⟩
  set maxSwaps := 130000000
  have hpot0 : lllPot (lllPhi (gramMat B_init)).toNat ≤ maxSwaps := by
    have hgs_bd : ∀ l (hl : l < k), gsSqQ B_init l hl ≤ (2 : ℚ) ^ 368 := fun l hl =>
      (hgs0 l hl).trans (hM_le_65.trans <| by
        calc (65 : ℚ) * (2 : ℚ) ^ (2 * sp + 80) ≤ (2 : ℚ) ^ 7 * (2 : ℚ) ^ 358 :=
              mul_le_mul (by norm_num) (pow_le_pow_right₀ (by norm_num) (by omega)) (by positivity) (by positivity)
          _ = (2 : ℚ) ^ 365 := by rw [← pow_add]
          _ ≤ (2 : ℚ) ^ 368 := pow_le_pow_right₀ (by norm_num) (by decide))
    have hbD_le : ∀ t, t ≤ k → bD (gramMat B_init) t ≤ (2 : Int) ^ (368 * t) := fun t ht => by
      have hQ : (bD (gramMat B_init) t : ℚ) ≤ ((2 : ℚ) ^ 368) ^ t := by
        rw [bD_eq_prod_gsSqQ B_init hB_init_det ht]
        exact (Finset.prod_le_prod₀ (fun l _ => (bStar_props B_init hB_init_det l.val (by omega)).2.1.le)
          (fun l _ => hgs_bd l.val (by omega))).trans_eq (by rw [Finset.prod_const, Finset.card_fin])
      rw [← pow_mul] at hQ; exact_mod_cast hQ
    have hphi_le : (lllPhi (gramMat B_init)).toNat ≤ 2 ^ (368 * (k * k)) := by
      have hZ : lllPhi (gramMat B_init) ≤ (2 : Int) ^ (368 * (k * k)) := by
        unfold lllPhi
        calc _ ≤ ∏ t ∈ Finset.Ico 1 k, (2 : Int) ^ (368 * k) :=
              Finset.prod_le_prod₀ (fun t ht => le_trans (by decide : (0 : Int) ≤ 1)
                (bD_gramMat_ge_one hB_init_det (le_of_lt (Finset.mem_Ico.mp ht).2)))
                (fun t ht => (hbD_le t (by have := (Finset.mem_Ico.mp ht).2; omega)).trans
                  (int_pow2_le (Nat.mul_le_mul_left 368 (by have := (Finset.mem_Ico.mp ht).2; omega))))
          _ = (2 : Int) ^ (368 * k * (Finset.Ico 1 k).card) := by rw [Finset.prod_const, ← pow_mul]
          _ ≤ (2 : Int) ^ (368 * (k * k)) := int_pow2_le (by
              rw [Nat.card_Ico, Nat.mul_assoc]; exact Nat.mul_le_mul_left 368 (Nat.mul_le_mul_left k (by omega)))
      have hphi_nn : 0 ≤ lllPhi (gramMat B_init) := Finset.prod_nonneg fun t ht =>
        le_trans (by decide : (0 : Int) ≤ 1) (bD_gramMat_ge_one hB_init_det (le_of_lt (Finset.mem_Ico.mp ht).2))
      exact_mod_cast (by rwa [Int.toNat_of_nonneg hphi_nn] : ((lllPhi (gramMat B_init)).toNat : Int) ≤ (2 : Int) ^ (368 * (k * k)))
    have hkk : k * k ≤ 65 * 65 := Nat.mul_le_mul hk65 hk65
    have hlog : Nat.log2 (lllPhi (gramMat B_init)).toNat ≤ 368 * 4225 := by
      have h1 : (lllPhi (gramMat B_init)).toNat < 2 ^ (368 * 4225 + 1) :=
        lt_of_le_of_lt hphi_le (Nat.pow_lt_pow_right (by decide) (by omega))
      by_cases h0 : (lllPhi (gramMat B_init)).toNat = 0
      · rw [h0]; exact Nat.zero_le _
      · have := (Nat.log2_lt h0).mpr h1; omega
    exact (lllPot_le _).trans (by dsimp only [maxSwaps]; omega)
  have hPost_props : ∀ s_post : State,
      LLLMathInv sb m 0 m (2 * sp) 1 e.val B_init psi_init M_sq ((2 : ℚ) ^ 60) (fun _ => 1) m s_post →
      let B_LLL := stateToMat sb m B_init s_post
      (∏ i ∈ Finset.range m, gsSqR B_LLL i = (e.val : ℝ) ^ (2 * (m - 1)) * det2m ^ m) ∧
      (∀ j < m, gsSqR B_LLL j ≤ (e.val : ℝ) ^ 2 * (((dimEntry m).bNum : ℝ) / 10000) ^ 2 * det2m) ∧
      (∀ a, a + 1 < m → gsSqR B_LLL a ≤ (136 / 100 : ℝ) * gsSqR B_LLL (a + 1)) ∧
      (∀ j < m, getU s_post (dEntryAddr sb j) 14 = (getS s_post (dEntryAddr sb j) 14).toNat ∧
        |(getU s_post (dEntryAddr sb j) 14 : ℝ) / (2 : ℝ) ^ 384 - gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)| ≤
          ((8 : ℝ) ^ j / (2 : ℝ) ^ 384) * (gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp))) := by
    intro s_post hInvP B_LLL
    have hdetL := hInvP.2.2.2.2.2.2.1.hdet
    have hprod_eq : ∏ i ∈ Finset.range m, gsSqR B_LLL i = (e.val : ℝ) ^ (2 * (m - 1)) * det2m ^ m := by
      rw [prod_gsSqR_prefix_eq_of_psiInv hdetL hB_init_det hInvP.1
        (fun r hr hrm => hInvP.2.2.1 r hr (Or.inr hrm)) (hInvP.2.2.2.2.2.2.2 (by decide)).2.2.2]
      rw [prod_gsSqR_super_prefix hB_init_det H.hB_det hm1 hmk hB_sup_pref hB_sup_last]
      have hdm : det2m ^ m = ∏ i ∈ Finset.range m, gsSqR B_act i := by
        dsimp only [det2m]
        rw [← Real.rpow_natCast _ m, ← Real.rpow_mul (Finset.prod_nonneg fun i _ => (gsSqR_pos H.hB_det i).le),
            show ((1 : ℝ) / (m : ℝ)) * (m : ℝ) = 1 by field_simp [(by exact_mod_cast hm1 : (0 : ℝ) < m).ne'], Real.rpow_one]
      rw [hdm]
    have hub_eq : ∀ j < m, gsSqR B_LLL j ≤ (e.val : ℝ) ^ 2 * (((dimEntry m).bNum : ℝ) / 10000) ^ 2 * det2m := fun j hj => by
      have h1 : (gsSqQ B_LLL j (by omega) : ℝ) ≤ (M_sq : ℝ) := by exact_mod_cast hInvP.2.2.2.1 j (by omega)
      rw [show gsSqR B_LLL j = (gsSqQ B_LLL j (by omega) : ℝ) by unfold gsSqR; simp only [show j < k by omega, dite_true]]
      exact h1.trans hM_lt.le
    have hlov_eq : ∀ a, a + 1 < m → gsSqR B_LLL a ≤ (136 / 100 : ℝ) * gsSqR B_LLL (a + 1) := fun a ha => by
      have h1 := hInvP.2.2.2.2.2.2.1.hlov a ha; unfold gsSqS at h1; simp only [mul_one] at h1
      have h1R : (gsSqQ B_LLL a (by omega) : ℝ) / (2 : ℝ) ^ (2 * sp) ≤
          (136 / 100 : ℝ) * ((gsSqQ B_LLL (a + 1) (by omega) : ℝ) / (2 : ℝ) ^ (2 * sp)) := by
        have hcast := Rat.cast_le (K := ℝ).mpr h1
        simpa only [Rat.cast_div, Rat.cast_mul, Rat.cast_pow, Rat.cast_ofNat] using hcast
      have h2sp : (0 : ℝ) < (2 : ℝ) ^ (2 * sp) := by positivity
      rw [show gsSqR B_LLL a = (gsSqQ B_LLL a (by omega) : ℝ) by unfold gsSqR; simp only [show a < k by omega, dite_true],
          show gsSqR B_LLL (a + 1) = (gsSqQ B_LLL (a + 1) (by omega) : ℝ) by unfold gsSqR; simp only [show a + 1 < k by omega, dite_true]]
      rw [mul_div_assoc', div_le_div_iff_of_pos_right h2sp] at h1R; exact h1R
    have hD_eq : ∀ j < m, getU s_post (dEntryAddr sb j) 14 = (getS s_post (dEntryAddr sb j) 14).toNat ∧
        |(getU s_post (dEntryAddr sb j) 14 : ℝ) / (2 : ℝ) ^ 384 - gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)| ≤
          ((8 : ℝ) ^ j / (2 : ℝ) ^ 384) * (gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)) := fun j hj => by
      have hE := hInvP.2.2.2.2.2.2.1.hD_err j hj; unfold gsSqS at hE
      have hE_R : |(getS s_post (dEntryAddr sb j) 14 : ℝ) / (2 : ℝ) ^ 384 - gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)| ≤
          ((8 : ℝ) ^ j / (2 : ℝ) ^ 384) * (gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp)) := by
        rw [show gsSqR B_LLL j = (gsSqQ B_LLL j (by omega) : ℝ) by unfold gsSqR; simp only [show j < k by omega, dite_true]]
        simpa only [one_mul, Rat.cast_abs, Rat.cast_sub, Rat.cast_div, Rat.cast_mul,
          Rat.cast_pow, Rat.cast_intCast, Rat.cast_ofNat] using (Rat.cast_le (K := ℝ)).mpr hE
      have hposS : 0 < getS s_post (dEntryAddr sb j) 14 := by
        have hlo := (abs_le.mp hE_R).1; have hsm := (herr_192_le j (by omega)).trans two_pow_neg192_le
        have hgsp : 0 < gsSqR B_LLL j / (2 : ℝ) ^ (2 * sp) := div_pos (gsSqR_pos hdetL j) (by positivity)
        have h2 : (0 : ℝ) < (getS s_post (dEntryAddr sb j) 14 : ℝ) :=
          (div_pos_iff_of_pos_right (by positivity : (0 : ℝ) < (2 : ℝ) ^ 384)).mp (by
            have hsm' := mul_le_mul_of_nonneg_right hsm hgsp.le; linarith)
        exact_mod_cast h2
      have hgu : getU s_post (dEntryAddr sb j) 14 = (getS s_post (dEntryAddr sb j) 14).toNat :=
        (getU_eq_getS_toNat_of_pos hposS).symm
      refine ⟨hgu, ?_⟩
      rwa [show (getU s_post (dEntryAddr sb j) 14 : ℝ) = (getS s_post (dEntryAddr sb j) 14 : ℝ) by
        rw [hgu]; exact_mod_cast Int.toNat_of_nonneg hposS.le]
    exact ⟨hprod_eq, hub_eq, hlov_eq, hD_eq⟩
  have hN_post : ∀ s_post : State,
      LLLMathInv sb m 0 m (2 * sp) 1 e.val B_init psi_init M_sq ((2 : ℚ) ^ 60) (fun _ => 1) m s_post →
      ((e.val * e.val * (getU s sb 2 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38) < getU s_post (dEntryAddr sb 0) 14 →
      ∀ j < m,
        let N := ((getU s_post (dEntryAddr sb j) 14 * PI_136) / 2 ^ 384) / getU s (sb + Submission.Step0.OFF_S_TOP_SQ) 2
        2 ^ 76 ≤ N ∧ N < 2 ^ 104 := by
    intro s_post hInvP hpass j hj
    rw [H.hdet_m] at hpass; rw [hsTop_mem]
    obtain ⟨hprod_eq, hub_eq, hlov_eq, hD_eq⟩ := hPost_props s_post hInvP
    exact step1_hN_post_bound hm40 hmk hk65 hp_pow_lo hp_pow_hi hp_lt143 hsp_le hs0Lo hs0Hi33
      H.hdet_lo hdet2m_pos H.hdet_lb H.hdet_ub hInvP.2.2.2.2.2.2.1.hdet
      hprod_eq hub_eq hlov_eq (fun t ht => (hD_eq t ht).2) hpass j hj
  have ⟨_, _, _, hTr, hSlice1, hmy1⟩ := fullImage_step0All_slicesOk
  have P : LLLMathParams m 0 m (2 * sp) 1 e.val B_init M_sq ((2 : ℚ) ^ 60) 1 1 (fun _ => 1) :=
    step1_lllMathParams_of_le hk1 hk65 hmk hsp_le hM_nn hM_le_65
  obtain ⟨sf, rsf, hpcf, hmemf, hcsf, hres⟩ :=
    step1Trial_det_spec (sp := sp) hSlice1 hTr hmy1 mem hout hdisj_out hm1 hSp_mem hsp_le P hM_le_500
      hB0_eq hchol0 hgs0 hrow0 hB190_0 hp_pos hp_lt144 hP_mem hpsi0 (fun r hr => hpsiBasis r hr) hpot0
      H.hT_lt (by rw [H.hdet_m]; exact H.hdet_hi)
      (by rw [hsTop_mem]; exact lt_of_lt_of_le (by decide) hsTopBd.1)
      (by rw [hsTop_mem]; exact hsTopBd.2)
      hN_post hret hpc hra hx10 hx11 hx12 hx13
  have hcyc_le : cyStep1Trial k m maxSwaps ≤ STEP1_MAX_CYC := by
    have h1 : cyStep1Trial k m maxSwaps ≤ cyStep1Trial 65 65 maxSwaps := by
      unfold cyStep1Trial
      refine Nat.add_le_add (Nat.add_le_add (Nat.add_le_add (Nat.add_le_add ?_ ?_) le_rfl) ?_) le_rfl
      · exact Nat.add_le_add_right (Nat.mul_le_mul_right _ (Nat.add_le_add_left hm65 _)) _
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hk65) _
      · exact Nat.add_le_add_right (Nat.mul_le_mul_left _ hm65) _
    exact h1.trans (by unfold cyStep1Trial LLL_ITER_CYC STEP1_MAX_CYC maxSwaps; norm_num)
  have hmem_w : MemExcept s sf (Step1Written sb outPtr k) :=
    fun a ha hn => hmemf.rdW_eq ha (fun hw => hn (step1TrialMod_sub_step1Written hmk hk65 hw))
  have hdisj_ab : outPtr + 8 * k ≤ sb ∨ sb + 0x500000 ≤ outPtr := hdisj_out
  have hT_sf : getU sf (sb + Submission.Tower.OFF_T_SQ) 2 = getU s (sb + Submission.Tower.OFF_T_SQ) 2 :=
    getU_congr fun w hw => hmem_w.rdW_eq
      (by have := (mem.sub_bufOk (byteOff := 0x464840) (words := 2) (by decide) (by decide)).lt_pow64
          change sb + 0x464840 + 8 * w < 2 ^ 64; omega)
      (by intro hIn
          simp only [Step1Written, Submission.Tower.OFF_B_ORIG, REGION_A_BYTES, Submission.Tower.OFF_M_KLEIN,
            Submission.Tower.OFF_KLEIN_META, SIZE_KLEIN_META, Submission.Tower.OFF_PSI_ARR,
            Submission.Tower.OFF_D_BABAI_SHIFT, Submission.Tower.OFF_T_SQ, InRange] at hIn
          rcases hIn with h | h | h | h | h | h <;> rcases hdisj_ab with hd | hd <;> omega)
  have hp_sf : getU sf (sb + Submission.Tower.OFF_P_LIMBS) 4 = e.val :=
    (getU_congr fun w hw => hmem_w.rdW_eq
      (by have := (mem.sub_bufOk (byteOff := 0x464000) (words := 4) (by decide) (by decide)).lt_pow64
          change sb + 0x464000 + 8 * w < 2 ^ 64; omega)
      (by intro hIn
          simp only [Step1Written, Submission.Tower.OFF_B_ORIG, REGION_A_BYTES, Submission.Tower.OFF_M_KLEIN,
            Submission.Tower.OFF_KLEIN_META, SIZE_KLEIN_META, Submission.Tower.OFF_PSI_ARR,
            Submission.Tower.OFF_D_BABAI_SHIFT, Submission.Tower.OFF_P_LIMBS, InRange] at hIn
          rcases hIn with h | h | h | h | h | h <;> rcases hdisj_ab with hd | hd <;> omega)).trans hP_mem
  have hT_eq0 : getU s (sb + Submission.Step0.OFF_T_SQ) 2 = Tsq := H.hT_eq
  refine ⟨sf, rsf.mono hcyc_le hcyc_le, hpcf, hmem_w, hcsf, ?_⟩
  rcases hres with ⟨hx10_2, hInv2, hpsi0_2, hsq2, hout2, hdet2⟩ | ⟨hx10_1, hAb⟩ |
      ⟨hx10_0, hInv0, hpass0, hnohit0, hdet0, hKlein0, hMuB0, hSh0, hDB0, hCs0⟩
  · exact Or.inl ⟨hx10_2, step1Outcome2_hermite H hp_pos hB_sup_pref hB_sup_last (fun _ => rfl) hInv2 hpsi0_2 hsq2 hout2,
      hpsi0_2, by rwa [hT_eq0] at hsq2, hdet2⟩
  · right; left; refine ⟨hx10_1, ?_⟩
    rcases hAb with ⟨hEarly, hdet1⟩ | ⟨hInv1, hD0_le, hnohit1, hdet1⟩
    · left
      have hdetE : (Matrix.of (stateToMat sb m B_init sf)).det ≠ 0 := fun hd =>
        hB_init_det (abs_eq_zero.mp (by rw [← hEarly.2.1, hd, abs_zero]))
      have hfixE : ∀ r (hr : r < k), m ≤ r → stateToMat sb m B_init sf ⟨r, hr⟩ = B_init ⟨r, hr⟩ := fun r hr hrm => by
        funext c; simp only [stateToMat, show ¬ r < m by omega, ↓reduceIte]
      exact ⟨hdetE, hEarly.1, hfixE, hEarly.2.2.2.2, hEarly.2.2.2.1, hdet1⟩
    · right
      obtain ⟨_, _, _, hD_eq1⟩ := hPost_props sf hInv1
      have hD0_eq1 := hD_eq1 0 hm1
      rw [pow_zero] at hD0_eq1
      rw [H.hdet_m] at hD0_le; rw [hT_eq0] at hnohit1
      exact ⟨hInv1.2.2.2.2.2.2.1.hdet, hInv1.1, fun r hr hrm => hInv1.2.2.1 r hr (Or.inr hrm),
        (hInv1.2.2.2.2.2.2.2 (by decide)).2.2.2, hD0_eq1.1, hD0_eq1.2, hD0_le, hnohit1, hdet1⟩
  · right; right
    rw [hsTop_mem] at hKlein0 hSh0 hDB0 hCs0
    set Dfn : Nat → Nat := fun j => getU sf (dEntryAddr sb j) 14
    set dShift := dBabaiShift sTopSq Dfn m
    set M_b : Fin m → Fin m → Int := fun j r =>
      if r < j then (getS sf (muTriAddr sb j.val r.val) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 else 0
    set D_b : Fin m → Nat := fun j => Dfn j.val / 2 ^ dShift
    set M_k : Nat → Nat → Int := fun i j => (-(getS sf (muTriAddr sb i j) 7) + (2 : Int) ^ 257) / (2 : Int) ^ 258
    set P_k : Nat → KleinCoordParam := fun j => step1KleinParam (Dfn j) sTopSq
    obtain ⟨hprod_eq, hub_eq, hlov_eq, hD_eq⟩ := hPost_props sf hInv0
    have hD_bmax : ∀ j < m, gsSqR (stateToMat sb m B_init sf) j ≤ (e.val : ℝ) ^ 2 * (60089 / 10000 : ℝ) ^ 2 * det2m := fun j hj =>
      (hub_eq j hj).trans (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
        (pow_le_pow_left₀ (by positivity) (div_le_div_of_nonneg_right hb60089 (by norm_num)) 2) (by positivity)) hdet2m_pos.le)
    have hDfn_lt895 : ∀ j < m, Dfn j < 2 ^ 895 := fun j hj => by
      have h1 := (hD_eq j hj).2; have hsm := (herr_192_le j (by omega)).trans two_pow_neg192_le
      have hgsR : gsSqR (stateToMat sb m B_init sf) j ≤ (65 : ℝ) * (2 : ℝ) ^ (2 * sp + 80) := by
        unfold gsSqR; simp only [show j < k by omega, dite_true]
        exact_mod_cast (hInv0.2.2.2.1 j (by omega)).trans hM_le_65
      have hnn : 0 ≤ gsSqR (stateToMat sb m B_init sf) j / (2 : ℝ) ^ (2 * sp) :=
        div_nonneg (gsSqR_pos hInv0.2.2.2.2.2.2.1.hdet j).le (by positivity)
      have h4 : gsSqR (stateToMat sb m B_init sf) j / (2 : ℝ) ^ (2 * sp) ≤ (65 : ℝ) * (2 : ℝ) ^ 80 :=
        (div_le_iff₀ (by positivity)).mpr (hgsR.trans_eq (by rw [pow_add]; ring))
      have h2 := (abs_le.mp h1).2
      have h3 : (Dfn j : ℝ) / (2 : ℝ) ^ 384 ≤ 2 * (65 : ℝ) * (2 : ℝ) ^ 80 := by
        have hsm' := mul_le_mul_of_nonneg_right hsm hnn; linarith
      have h5 := (div_le_iff₀ (by positivity : (0 : ℝ) < (2 : ℝ) ^ 384)).mp h3
      have hlt : 2 * (65 : ℝ) * (2 : ℝ) ^ 80 * (2 : ℝ) ^ 384 < (2 : ℝ) ^ 895 := by
        calc 2 * (65 : ℝ) * (2 : ℝ) ^ 80 * (2 : ℝ) ^ 384 = 130 * (2 : ℝ) ^ 464 := by
              rw [mul_assoc (2 * (65 : ℝ)), ← pow_add]; norm_num
          _ ≤ (2 : ℝ) ^ 8 * (2 : ℝ) ^ 464 := mul_le_mul_of_nonneg_right (by norm_num) (by positivity)
          _ = (2 : ℝ) ^ 472 := by rw [← pow_add]
          _ < (2 : ℝ) ^ 895 := pow_lt_pow_right₀ (by norm_num) (by decide)
      exact_mod_cast h5.trans_lt hlt
    have hdShift_lt : dShift < 2 ^ 20 := by
      have hle := dBabaiMaxBit_le sTopSq Dfn hsTopBd.2 m hDfn_lt895; unfold dShift dBabaiShift; omega
    have hN_lo : ∀ j < m, 2 ^ 76 ≤ ((Dfn j * PI_136) / 2 ^ 384) / sTopSq := fun j hj => by
      have hnp := hN_post sf hInv0 hpass0 j hj
      rw [hsTop_mem] at hnp; exact hnp.1
    have hρ_lb_all : ∀ j < m, (1 : ℝ) / 1240 ≤ Real.sqrt (gsSqR (stateToMat sb m B_init sf) j / ((e.val : ℝ) ^ 2 * det2m)) := by
      let ρ : Fin m → ℝ := fun t => Real.sqrt (gsSqR (stateToMat sb m B_init sf) t.val / ((e.val : ℝ) ^ 2 * det2m))
      have hscale_pos : 0 < (e.val : ℝ) ^ 2 * det2m := by positivity
      have hρ_sq : ∀ t : Fin m, (ρ t) ^ 2 = gsSqR (stateToMat sb m B_init sf) t.val / ((e.val : ℝ) ^ 2 * det2m) := fun t =>
        Real.sq_sqrt (div_nonneg (gsSqR_pos hInv0.2.2.2.2.2.2.1.hdet t.val).le hscale_pos.le)
      have hρ_pos : ∀ t : Fin m, 0 < ρ t := fun t =>
        Real.sqrt_pos.mpr (div_pos (gsSqR_pos hInv0.2.2.2.2.2.2.1.hdet t.val) hscale_pos)
      have hp_posR : (0 : ℝ) < (e.val : ℝ) := by exact_mod_cast hp_pos
      have hρ_det : ∏ t : Fin m, ρ t = 1 / (e.val : ℝ) := by
        have hsq : (∏ t : Fin m, ρ t) ^ 2 = (1 / (e.val : ℝ)) ^ 2 := by
          rw [← Finset.prod_pow]
          have h1 : ∏ t : Fin m, (ρ t) ^ 2 =
              (∏ t ∈ Finset.range m, gsSqR (stateToMat sb m B_init sf) t) / ((e.val : ℝ) ^ 2 * det2m) ^ m := by
            rw [← Fin.prod_univ_eq_prod_range, show ((e.val : ℝ) ^ 2 * det2m) ^ m = ∏ _t : Fin m, ((e.val : ℝ) ^ 2 * det2m) by
              rw [Finset.prod_const, Finset.card_fin], ← Finset.prod_div_distrib]
            exact Finset.prod_congr rfl fun t _ => hρ_sq t
          rw [h1, hprod_eq, mul_pow, ← pow_mul, show 2 * m = 2 * (m - 1) + 2 by omega, pow_add]
          field_simp [hp_posR.ne', hdet2m_pos.ne']
        have hprod_nn : 0 ≤ ∏ t : Fin m, ρ t := Finset.prod_nonneg fun t _ => (hρ_pos t).le
        have hdiff : ((∏ t : Fin m, ρ t) - 1 / (e.val : ℝ)) * ((∏ t : Fin m, ρ t) + 1 / (e.val : ℝ)) = 0 := by
          have : ((∏ t : Fin m, ρ t) - 1 / (e.val : ℝ)) * ((∏ t : Fin m, ρ t) + 1 / (e.val : ℝ)) =
              (∏ t : Fin m, ρ t) ^ 2 - (1 / (e.val : ℝ)) ^ 2 := by ring
          linarith only [hsq, this]
        exact sub_eq_zero.mp ((mul_eq_zero.mp hdiff).resolve_right (by positivity))
      have hρ_ub : ∀ t : Fin m, ρ t ≤ ((dimEntry m).bNum : ℝ) / 10000 := fun t =>
        Real.sqrt_le_iff.mpr ⟨by positivity, (div_le_iff₀ hscale_pos).mpr (by linarith [hub_eq t.val t.isLt])⟩
      have hρ_siegel : ∀ a b : Fin m, a ≤ b → (100 / 136 : ℝ) ^ (b.val - a.val) * (ρ a) ^ 2 ≤ (ρ b) ^ 2 := by
        intro a b hab
        have hstep : ∀ d, a.val + d < m →
            (100 / 136 : ℝ) ^ d * gsSqR (stateToMat sb m B_init sf) a.val ≤ gsSqR (stateToMat sb m B_init sf) (a.val + d) := by
          intro d; induction d with
          | zero => intro _; simp only [pow_zero, one_mul, Nat.add_zero, le_refl]
          | succ d ih =>
            intro hd; have h1 := ih (by omega); have h2 := hlov_eq (a.val + d) (by omega)
            rw [show a.val + (d + 1) = a.val + d + 1 by omega, pow_succ]
            calc (100 / 136 : ℝ) ^ d * (100 / 136 : ℝ) * _ = (100 / 136 : ℝ) * ((100 / 136 : ℝ) ^ d * _) := by ring
              _ ≤ (100 / 136 : ℝ) * gsSqR (stateToMat sb m B_init sf) (a.val + d) := mul_le_mul_of_nonneg_left h1 (by norm_num)
              _ ≤ gsSqR (stateToMat sb m B_init sf) (a.val + d + 1) := by linarith
        have hraw := hstep (b.val - a.val) (by have : a.val ≤ b.val := hab; omega)
        rw [Nat.add_sub_of_le (show a.val ≤ b.val from hab)] at hraw
        rw [hρ_sq a, hρ_sq b, ← mul_div_assoc]; exact div_le_div_of_nonneg_right hraw hscale_pos.le
      have hρ_0 : (1 : ℝ) / 9 ≤ ρ ⟨0, hm1⟩ := by
        have hX_lt : (e.val * e.val * (detSqFp32 + 1)) * 2 ^ 384 < Dfn 0 * 2 ^ (2 * sp + 38) := by
          have hp0 : ((e.val * e.val * (detSqFp32 + 1)) * 2 ^ 384) / 2 ^ (2 * sp + 38) < Dfn 0 := by rw [H.hdet_m] at hpass0; exact hpass0
          have hdm := Nat.div_add_mod ((e.val * e.val * (detSqFp32 + 1)) * 2 ^ 384) (2 ^ (2 * sp + 38))
          have hrm := Nat.mod_lt ((e.val * e.val * (detSqFp32 + 1)) * 2 ^ 384) (Nat.pow_pos (n := 2 * sp + 38) (by decide : 0 < 2))
          have h2 := Nat.mul_le_mul_right (2 ^ (2 * sp + 38)) (show _ / _ + 1 ≤ Dfn 0 from hp0)
          rw [Nat.add_mul, Nat.one_mul, Nat.mul_comm _ (2 ^ (2 * sp + 38))] at h2; omega
        have hXR : (e.val : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) * (2 : ℝ) ^ 384 < (Dfn 0 : ℝ) * (2 : ℝ) ^ (2 * sp + 38) := by
          have : ((e.val * e.val * (detSqFp32 + 1) * 2 ^ 384 : Nat) : ℝ) < ((Dfn 0 * 2 ^ (2 * sp + 38) : Nat) : ℝ) := by exact_mod_cast hX_lt
          simpa only [Nat.cast_mul, Nat.cast_pow, Nat.cast_ofNat, sq] using this
        have hd0_hi : (Dfn 0 : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR (stateToMat sb m B_init sf) 0 / (2 : ℝ) ^ (2 * sp)) := by
          have h2 := (abs_le.mp (hD_eq 0 hm1).2).2; have hsm := herr_192_le 0 (by omega)
          have hnn : 0 ≤ gsSqR (stateToMat sb m B_init sf) 0 / (2 : ℝ) ^ (2 * sp) := div_nonneg (gsSqR_pos hInv0.2.2.2.2.2.2.1.hdet 0).le (by positivity)
          have hsm' := mul_le_mul_of_nonneg_right hsm hnn; linarith only [h2, hsm']
        have hdet_mul : (e.val : ℝ) ^ 2 * det2m * (2 : ℝ) ^ 32 < (e.val : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) := by
          calc _ = (e.val : ℝ) ^ 2 * (det2m * (2 : ℝ) ^ 32) := by ring
            _ < _ := mul_lt_mul_of_pos_left H.hdet_lb (by positivity)
        have h1 : (e.val : ℝ) ^ 2 * det2m * (2 : ℝ) ^ 32 < ((Dfn 0 : ℝ) / (2 : ℝ) ^ 384) * (2 : ℝ) ^ (2 * sp + 38) := by
          have h2384 : (0 : ℝ) < (2 : ℝ) ^ 384 := by positivity
          have hd := div_lt_div_of_pos_right hXR h2384
          have hsimp : (e.val : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) * (2 : ℝ) ^ 384 / (2 : ℝ) ^ 384 =
              (e.val : ℝ) ^ 2 * ((detSqFp32 + 1 : Nat) : ℝ) := by field_simp [h2384.ne']
          rw [hsimp, mul_div_right_comm] at hd
          exact hdet_mul.trans hd
        have hpow : (2 : ℝ) ^ (2 * sp + 38) = (2 : ℝ) ^ (2 * sp) * (64 * (2 : ℝ) ^ 32) := by
          rw [pow_add, show (2 : ℝ) ^ 38 = 64 * (2 : ℝ) ^ 32 by rw [show (38 : Nat) = 6 + 32 by decide, pow_add]; norm_num]
        have h2 := mul_le_mul_of_nonneg_right hd0_hi (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * sp + 38))
        rw [hpow] at h1 h2
        have h3 : (1 + (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR (stateToMat sb m B_init sf) 0 / (2 : ℝ) ^ (2 * sp)) * ((2 : ℝ) ^ (2 * sp) * (64 * (2 : ℝ) ^ 32)) =
            (1 + (2 : ℝ) ^ (-192 : ℤ)) * gsSqR (stateToMat sb m B_init sf) 0 * (64 * (2 : ℝ) ^ 32) := by
          field_simp [(by positivity : (2 : ℝ) ^ (2 * sp) ≠ 0)]
        rw [h3] at h2
        have h4 : (e.val : ℝ) ^ 2 * det2m < 64 * (1 + (2 : ℝ) ^ (-192 : ℤ)) * gsSqR (stateToMat sb m B_init sf) 0 :=
          lt_of_mul_lt_mul_right (by linarith only [lt_of_lt_of_le h1 h2] : (e.val : ℝ) ^ 2 * det2m * (2 : ℝ) ^ 32 <
            (64 * (1 + (2 : ℝ) ^ (-192 : ℤ)) * gsSqR (stateToMat sb m B_init sf) 0) * (2 : ℝ) ^ 32) (by positivity)
        have hsq0 : ((1 : ℝ) / 9) ^ 2 ≤ (ρ ⟨0, hm1⟩) ^ 2 := by
          rw [hρ_sq, le_div_iff₀ hscale_pos]
          have h64 : (64 : ℝ) * (2 : ℝ) ^ (-192 : ℤ) ≤ 17 :=
            (mul_le_mul_of_nonneg_left two_pow_neg192_le (by norm_num : (0 : ℝ) ≤ 64)).trans (by norm_num)
          have hc : (64 : ℝ) * (1 + (2 : ℝ) ^ (-192 : ℤ)) ≤ 81 := by linarith only [h64]
          have hmul := mul_le_mul_of_nonneg_right hc (gsSqR_pos hInv0.2.2.2.2.2.2.1.hdet 0).le
          have h81 : (e.val : ℝ) ^ 2 * det2m ≤ 81 * gsSqR (stateToMat sb m B_init sf) 0 := le_of_lt (h4.trans_le hmul)
          nlinarith only [h81]
        have hdiff : 0 ≤ (ρ ⟨0, hm1⟩ - (1 : ℝ) / 9) * (ρ ⟨0, hm1⟩ + (1 : ℝ) / 9) := by
          have heq : (ρ ⟨0, hm1⟩ - (1 : ℝ) / 9) * (ρ ⟨0, hm1⟩ + (1 : ℝ) / 9) = (ρ ⟨0, hm1⟩) ^ 2 - ((1 : ℝ) / 9) ^ 2 := by ring
          linarith only [hsq0, heq]
        exact le_of_sub_nonneg (nonneg_of_mul_nonneg_left hdiff (by linarith only [hρ_pos ⟨0, hm1⟩]))
      intro j hj
      exact min_rk_dim_super_r9 hm40 hm65 hp_pos hp_lt143 ρ hρ_pos hρ_det hρ_ub hρ_0 hρ_siegel ⟨j, hj⟩
    have hRatio : ∀ i j, i < m → j < m → Dfn i ≤ 2 ^ 26 * Dfn j := fun i j hi hj => by
      have hscale_pos : 0 < (e.val : ℝ) ^ 2 * det2m := by positivity
      have hsm_i := herr_192_le i (by omega)
      have hsm_j := herr_192_le j (by omega)
      suffices hR : (Dfn i : ℝ) ≤ (2 : ℝ) ^ 26 * (Dfn j : ℝ) by exact_mod_cast hR
      have hi_hi : (Dfn i : ℝ) / (2 : ℝ) ^ 384 ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR (stateToMat sb m B_init sf) i / (2 : ℝ) ^ (2 * sp)) := by
        have h2 := (abs_le.mp (hD_eq i hi).2).2
        have hnn : 0 ≤ gsSqR (stateToMat sb m B_init sf) i / (2 : ℝ) ^ (2 * sp) := div_nonneg (gsSqR_pos hInv0.2.2.2.2.2.2.1.hdet i).le (by positivity)
        have hsm' := mul_le_mul_of_nonneg_right hsm_i hnn; linarith only [h2, hsm']
      have hj_lo : (1 - (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR (stateToMat sb m B_init sf) j / (2 : ℝ) ^ (2 * sp)) ≤ (Dfn j : ℝ) / (2 : ℝ) ^ 384 := by
        have h1 := (abs_le.mp (hD_eq j hj).2).1
        have hnn : 0 ≤ gsSqR (stateToMat sb m B_init sf) j / (2 : ℝ) ^ (2 * sp) := div_nonneg (gsSqR_pos hInv0.2.2.2.2.2.2.1.hdet j).le (by positivity)
        have hsm' := mul_le_mul_of_nonneg_right hsm_j hnn; linarith only [h1, hsm']
      have hrat_gs : gsSqR (stateToMat sb m B_init sf) i ≤ (60089 / 10000 * 1240 : ℝ) ^ 2 * gsSqR (stateToMat sb m B_init sf) j := by
        have h1 : ((1 : ℝ) / 1240) ^ 2 ≤ (Real.sqrt (gsSqR (stateToMat sb m B_init sf) j / ((e.val : ℝ) ^ 2 * det2m))) ^ 2 :=
          pow_le_pow_left₀ (by norm_num) (hρ_lb_all j hj) 2
        have h2 : ((1 : ℝ) / 1240) ^ 2 * ((e.val : ℝ) ^ 2 * det2m) ≤ gsSqR (stateToMat sb m B_init sf) j := by
          rw [Real.sq_sqrt (div_nonneg (gsSqR_pos hInv0.2.2.2.2.2.2.1.hdet j).le hscale_pos.le)] at h1
          exact (le_div_iff₀ hscale_pos).mp h1
        have h3 := hD_bmax i hi
        have h4 : (e.val : ℝ) ^ 2 * det2m ≤ (1240 : ℝ) ^ 2 * gsSqR (stateToMat sb m B_init sf) j := by
          have := mul_le_mul_of_nonneg_left h2 (by norm_num : (0 : ℝ) ≤ (1240 : ℝ) ^ 2)
          linarith only [this, show (1240 : ℝ) ^ 2 * (((1 : ℝ) / 1240) ^ 2 * ((e.val : ℝ) ^ 2 * det2m)) = (e.val : ℝ) ^ 2 * det2m by ring]
        calc gsSqR (stateToMat sb m B_init sf) i
            ≤ (60089 / 10000 : ℝ) ^ 2 * ((e.val : ℝ) ^ 2 * det2m) := by linarith only [h3]
          _ ≤ (60089 / 10000 : ℝ) ^ 2 * ((1240 : ℝ) ^ 2 * gsSqR (stateToMat sb m B_init sf) j) :=
              mul_le_mul_of_nonneg_left h4 (by norm_num)
          _ = (60089 / 10000 * 1240 : ℝ) ^ 2 * gsSqR (stateToMat sb m B_init sf) j := by ring
      have hcomb : (Dfn i : ℝ) / (2 : ℝ) ^ 384 ≤ (2 : ℝ) ^ 26 * ((Dfn j : ℝ) / (2 : ℝ) ^ 384) := by
        have h26 : (1 + (2 : ℝ) ^ (-192 : ℤ)) * (60089 / 10000 * 1240 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 26 * (1 - (2 : ℝ) ^ (-192 : ℤ)) := by
          have h1 : (1 + (2 : ℝ) ^ (-192 : ℤ)) ≤ 1001 / 1000 := by linarith only [two_pow_neg192_le]
          have h2 : (999 / 1000 : ℝ) ≤ 1 - (2 : ℝ) ^ (-192 : ℤ) := by linarith only [two_pow_neg192_le]
          have h3 : (1001 / 1000 : ℝ) * (60089 / 10000 * 1240 : ℝ) ^ 2 ≤ (2 : ℝ) ^ 26 * (999 / 1000 : ℝ) := by norm_num
          calc (1 + (2 : ℝ) ^ (-192 : ℤ)) * (60089 / 10000 * 1240 : ℝ) ^ 2
              ≤ (1001 / 1000 : ℝ) * (60089 / 10000 * 1240 : ℝ) ^ 2 := mul_le_mul_of_nonneg_right h1 (by norm_num)
            _ ≤ (2 : ℝ) ^ 26 * (999 / 1000 : ℝ) := h3
            _ ≤ (2 : ℝ) ^ 26 * (1 - (2 : ℝ) ^ (-192 : ℤ)) := mul_le_mul_of_nonneg_left h2 (by norm_num)
        have hg_j := div_le_div_of_nonneg_right hrat_gs (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ (2 * sp))
        have hnn_j : 0 ≤ gsSqR (stateToMat sb m B_init sf) j / (2 : ℝ) ^ (2 * sp) :=
          div_nonneg (gsSqR_pos hInv0.2.2.2.2.2.2.1.hdet j).le (by positivity)
        calc (Dfn i : ℝ) / (2 : ℝ) ^ 384
            ≤ (1 + (2 : ℝ) ^ (-192 : ℤ)) * ((60089 / 10000 * 1240 : ℝ) ^ 2 * (gsSqR (stateToMat sb m B_init sf) j / (2 : ℝ) ^ (2 * sp))) :=
              hi_hi.trans (mul_le_mul_of_nonneg_left (by simpa only [mul_div_assoc] using hg_j) (by positivity))
          _ ≤ (2 : ℝ) ^ 26 * ((1 - (2 : ℝ) ^ (-192 : ℤ)) * (gsSqR (stateToMat sb m B_init sf) j / (2 : ℝ) ^ (2 * sp))) := by
              rw [← mul_assoc, ← mul_assoc]; exact mul_le_mul_of_nonneg_right h26 hnn_j
          _ ≤ (2 : ℝ) ^ 26 * ((Dfn j : ℝ) / (2 : ℝ) ^ 384) := mul_le_mul_of_nonneg_left hj_lo (by positivity)
      have := mul_le_mul_of_nonneg_right hcomb (by positivity : (0 : ℝ) ≤ (2 : ℝ) ^ 384)
      have h2384 : (2 : ℝ) ^ 384 ≠ 0 := by positivity
      field_simp [h2384] at this; linarith
    have hD_ge512 : ∀ j (hj : j < m), 512 ≤ D_b ⟨j, hj⟩ := fun j hj =>
      dBabai_ge_512_of_hN hm1 (lt_of_lt_of_le (by decide) hsTopBd.1) hN_lo hRatio j hj
    have hCs0' : (2 * (sTopSq * 2 ^ 352)) / 2 ^ dShift < 2 ^ 41 := by rwa [← Nat.mul_assoc]
    refine ⟨hx10_0, hdShift_lt, hCs0', hSh0, ?_, ?_, ?_, ?_, ?_, ?_⟩
    · intro j; have hj := hDB0 j.val j.isLt; have h512 := hD_ge512 j.val j.isLt
      exact ⟨hj.1, lt_of_lt_of_le (by decide : 0 < 512) h512, lt_trans hj.2 (by decide)⟩
    · intro r j hrj
      have hmb := hMuB0 j.val r.val j.isLt r.isLt; rw [ite_eq_left (Fin.lt_def.mp hrj)] at hmb
      have hmu_err := hInv0.2.2.2.2.2.2.1.hMU_err j.val r.val j.isLt hrj
      have hmu_b := hInv0.2.2.2.2.2.2.1.hmu j.val r.val j.isLt hrj
      have hsm : 4 * ((1 : ℚ) * (8 : ℚ) ^ r.val / (2 : ℚ) ^ 384) ≤ 1 / 1000 := by
        have h8 : (8 : ℚ) ^ r.val ≤ (2 : ℚ) ^ 192 := by
          rw [show (8 : ℚ) = (2 : ℚ) ^ 3 by norm_num, ← pow_mul]; exact pow_le_pow_right₀ (by norm_num) (by omega)
        calc 4 * ((1 : ℚ) * (8 : ℚ) ^ r.val / (2 : ℚ) ^ 384) ≤ 4 * ((2 : ℚ) ^ 192 / (2 : ℚ) ^ 384) := by
              rw [one_mul]; exact mul_le_mul_of_nonneg_left (div_le_div_of_nonneg_right h8 (by positivity)) (by norm_num)
          _ ≤ 1 / 1000 := by
              have h1 : (2 : ℚ) ^ 192 / (2 : ℚ) ^ 384 = 1 / (2 : ℚ) ^ 192 := by
                rw [show (2 : ℚ) ^ 384 = (2 : ℚ) ^ 192 * (2 : ℚ) ^ 192 by rw [← pow_add]]
                field_simp [(by positivity : (2 : ℚ) ^ 192 ≠ 0)]
              rw [h1]
              have h2 : (4000 : ℚ) ≤ (2 : ℚ) ^ 192 :=
                le_trans (by norm_num : (4000 : ℚ) ≤ (2 : ℚ) ^ 12) (pow_le_pow_right₀ (by norm_num) (by decide : 12 ≤ 192))
              rw [show 4 * (1 / (2 : ℚ) ^ 192) = 4 / (2 : ℚ) ^ 192 by ring, div_le_div_iff₀ (by positivity) (by norm_num)]
              linarith
      have hMU_abs : |(getS sf (muTriAddr sb j.val r.val) 7 : ℚ)| ≤ (6 / 10 : ℚ) * (2 : ℚ) ^ 384 := by
        have htri := abs_sub_abs_le_abs_sub ((getS sf (muTriAddr sb j.val r.val) 7 : ℚ) / (2 : ℚ) ^ 384)
          (gsMuQ (stateToMat sb m B_init sf) j.val r.val (by omega) (by omega))
        have h1 : |(getS sf (muTriAddr sb j.val r.val) 7 : ℚ) / (2 : ℚ) ^ 384| ≤ 6 / 10 := by linarith
        rw [abs_div, abs_of_pos (by positivity : (0 : ℚ) < (2 : ℚ) ^ 384), div_le_iff₀ (by positivity)] at h1; exact h1
      have hMU_bd : -(2 ^ 384 : Int) + 2 ^ 321 ≤ getS sf (muTriAddr sb j.val r.val) 7 ∧
          getS sf (muTriAddr sb j.val r.val) 7 ≤ (2 ^ 384 : Int) - 2 ^ 321 := by
        have hlo : -((6 / 10 : ℚ) * (2 : ℚ) ^ 384) ≤ (getS sf (muTriAddr sb j.val r.val) 7 : ℚ) := (abs_le.mp hMU_abs).1
        have hhi : (getS sf (muTriAddr sb j.val r.val) 7 : ℚ) ≤ (6 / 10 : ℚ) * (2 : ℚ) ^ 384 := (abs_le.mp hMU_abs).2
        have h321_le : (2 : ℚ) ^ 321 ≤ (4 / 10 : ℚ) * (2 : ℚ) ^ 384 := by
          have h10 : (10 : ℚ) ≤ (2 : ℚ) ^ 63 := le_trans (by norm_num : (10 : ℚ) ≤ (2 : ℚ) ^ 4) (pow_le_pow_right₀ (by norm_num) (by decide))
          have h410 : (1 : ℚ) ≤ (4 / 10 : ℚ) * (2 : ℚ) ^ 63 := by linarith only [h10]
          rw [show (2 : ℚ) ^ 384 = (2 : ℚ) ^ 63 * (2 : ℚ) ^ 321 by rw [← pow_add], ← mul_assoc]
          exact le_mul_of_one_le_left (by positivity) h410
        have hb1 : ((-(2 ^ 384 : Int) + 2 ^ 321 : Int) : ℚ) ≤ -((6 / 10 : ℚ) * (2 : ℚ) ^ 384) := by
          have hc : ((-(2 ^ 384 : Int) + 2 ^ 321 : Int) : ℚ) = -(2 : ℚ) ^ 384 + (2 : ℚ) ^ 321 := by push_cast; rfl
          rw [hc]
          have hsum : (6 / 10 : ℚ) * (2 : ℚ) ^ 384 + (2 : ℚ) ^ 321 ≤ (2 : ℚ) ^ 384 := by
            calc (6 / 10 : ℚ) * (2 : ℚ) ^ 384 + (2 : ℚ) ^ 321
                ≤ (6 / 10 : ℚ) * (2 : ℚ) ^ 384 + (4 / 10 : ℚ) * (2 : ℚ) ^ 384 := add_le_add_right h321_le _
              _ = (2 : ℚ) ^ 384 := by ring
          have hle := neg_le_neg (le_sub_iff_add_le.mpr hsum)
          rwa [neg_sub, sub_eq_add_neg, add_comm] at hle
        have hb2 : (6 / 10 : ℚ) * (2 : ℚ) ^ 384 ≤ (((2 ^ 384 : Int) - 2 ^ 321 : Int) : ℚ) := by
          have hc : (((2 ^ 384 : Int) - 2 ^ 321 : Int) : ℚ) = (2 : ℚ) ^ 384 - (2 : ℚ) ^ 321 := by push_cast; rfl
          rw [hc]
          have hsum : (6 / 10 : ℚ) * (2 : ℚ) ^ 384 + (2 : ℚ) ^ 321 ≤ (2 : ℚ) ^ 384 := by
            calc (6 / 10 : ℚ) * (2 : ℚ) ^ 384 + (2 : ℚ) ^ 321
                ≤ (6 / 10 : ℚ) * (2 : ℚ) ^ 384 + (4 / 10 : ℚ) * (2 : ℚ) ^ 384 := add_le_add_right h321_le _
              _ = (2 : ℚ) ^ 384 := by ring
          exact le_sub_iff_add_le.mpr hsum
        exact ⟨by exact_mod_cast hb1.trans hlo, by exact_mod_cast hhi.trans hb2⟩
      have hMb_eq : M_b j r = (getS sf (muTriAddr sb j.val r.val) 7 + (2 : Int) ^ 320) / (2 : Int) ^ 321 := by
        dsimp only [M_b]; rw [ite_eq_left hrj]
      have hbd63 := int_div_bounds_63 (x := getS sf (muTriAddr sb j.val r.val) 7)
        (a := (2 : Int) ^ 384) (b := (2 : Int) ^ 321) (c := (2 : Int) ^ 320)
        (by rw [← pow_add]) (by rw [pow_succ, mul_comm]) (by positivity) hMU_bd.1 hMU_bd.2
      exact ⟨hmb.trans hMb_eq.symm, by rw [hMb_eq]; exact hbd63.1, by rw [hMb_eq]; exact hbd63.2⟩
    · intro l hl
      have hwBuf : BufOk regs fullImage (sb + wCurOff l) m true :=
        scratch_sub_bufOk himg hdataLen hk hkp hp65 hm40 hmk
          (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE; omega)
          (by unfold wCurOff OFF_VEC_SCRATCH VEC_STRIDE REGION_C_OFF; omega)
      have hdisj : sb + wCurOff l + 8 * m ≤ sb + KLEIN_OFF_M ∨ sb + KLEIN_OFF_QCNT + 32 ≤ sb + wCurOff l :=
        Or.inr (by unfold KLEIN_OFF_QCNT wCurOff OFF_VEC_SCRATCH VEC_STRIDE; omega)
      exact hKlein0 (sb + wCurOff l) hwBuf hdisj
    · intro l hl1 hlL
      exact step1_babai_slot_words_ok hm40 hmk hk65 hp_pow_lo hp_pow_hi hp_mode_lt hs0Lo hs0Hi
        H.hdet_lo hdet2m_pos H.hdet_lb H.hdet_ub hInv0.2.2.2.2.2.2.1.hdet
        hprod_eq (fun t ht => (hD_eq t ht).2) hD_bmax hl1 hlL
        (fun j => hD_ge512 j.val j.isLt) hCs0'
    · intro wOut v hver
      exact step3VerifiedVec_hermite_step1 H hp_pos hB_sup_pref hB_sup_last (fun _ => rfl) hInv0 hp_sf hT_sf hver
    · refine ⟨hInv0.2.2.2.2.2.2.1.hdet, hInv0.1, fun r hr hrm => hInv0.2.2.1 r hr (Or.inr hrm),
        (hInv0.2.2.2.2.2.2.2 (by decide)).2.2.2,
        by rwa [H.hdet_m] at hpass0,
        hub_eq, hD_eq,
        fun i hi j hji hik hjk => ⟨hInv0.2.2.2.2.2.2.1.hmu i j hi hji, hInv0.2.2.2.2.2.2.1.hMU_err i j hi hji⟩,
        fun j hj => by have hnp := hN_post sf hInv0 hpass0 j hj; rw [hsTop_mem] at hnp; exact hnp,
        hD_ge512, hρ_lb_all, hp_sf, hT_sf.trans H.hT_eq,
        by rwa [hT_eq0] at hnohit0, hdet0⟩

end Submission.Tower
