import Submission.Math.CohnElkies65.CohnElkiesFast
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Primal Cohn–Elkies Gaussian Mass Bound for Dimension `64` (`PrimalCE64`)

For `n = 64`, proves `λ₁(L) ≥ (2745271/1000000) * |det B|^(1/64) ⇒ ρ_{25/26}(L) ≤ 1 + 162/10` (`primal_ce_n64.json`, exact `16.1700 < 16.2`, `r0 / γ ≈ 0.9302112`).

Uses exact pure-integer Laguerre-polynomial Poisson summation (`CohnElkies.laguerre_poisson_upperTriangular`)
and kernel-decidable Kronecker-packed SOS witnesses (`CohnElkiesFast.checkSosSlimI`), with zero
square roots (`β = s² ⇒ β^(-n/2) = s^(-n) ∈ ℚ`), zero `sorry`, and zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Submission.Math.PrimalCE64

open scoped BigOperators
open Matrix Real
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.CohnElkiesCertFast
open HermiteSVP.Bkz.CohnElkiesFast

/-! ## Section 1: Pure-Integer Primal-CE Certificate Checker & Soundness -/

private structure PrimalCeCertI (d : Nat) where
  sNum : Nat
  sDen : Nat
  r0Num : Nat
  r0Den : Nat
  u0Num : Nat
  u0Den : Nat
  epsNum : Nat
  epsDen : Nat
  scP : Nat
  scQ : Nat
  DScale : Nat
  a : List Int
  P : List Int
  Q : List Int
  wP : SosWitnessSlimI
  wQ : SosWitnessSlimI

private def polySubConst0 (P : List Int) (D : Nat) : List Int :=
  match P with
  | [] => [-(D : Int)]
  | p0 :: ps => (p0 - (D : Int)) :: ps

private theorem polyEvalR_subConst0 (P : List Int) (D : Nat) (u : ℝ) :
    polyEvalR (polySubConst0 P D) u = polyEvalR P u - (D : ℝ) := by
  cases P with
  | nil => simp [polySubConst0, polyEvalR]
  | cons p0 ps =>
    simp only [polySubConst0, polyEvalR, Int.cast_sub, Int.cast_natCast]
    ring

private def checkPrimalCeI {d : Nat} (c : PrimalCeCertI d) : Bool :=
  if 0 < d && 0 < c.sNum && 0 < c.sDen && 0 < c.r0Num && 0 < c.r0Den &&
      0 < c.u0Num && 0 < c.u0Den && 0 < c.epsDen && 0 < c.scP && 0 < c.scQ &&
      0 < c.DScale && 0 < c.a.length then
    match c.P, c.Q with
    | P0 :: _, Q0 :: _ =>
      checkLagPairFast d c.a c.P c.Q &&
      checkSosSlimI (polyShiftScaleNat (polySubConst0 c.P c.DScale) c.u0Num c.u0Den c.scP) c.wP &&
      checkSosSlimI (polyScaleI (-1) (polyShiftScaleNat c.Q 0 1 c.scQ)) c.wQ &&
      decide (c.u0Num * 5000000 * c.sDen ^ 2 * c.r0Den ^ 2 ≤
              c.u0Den * 31415926 * c.sNum ^ 2 * c.r0Num ^ 2) &&
      decide ((c.epsDen : Int) * (((c.sDen ^ d : Nat) : Int) * Q0 -
                ((c.sNum ^ d : Nat) : Int) * P0) ≤
              ((c.epsNum * c.sNum ^ d * c.DScale : Nat) : Int))
    | _, _ => false
  else false

private theorem pi2_gt : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by
  have h := Real.pi_gt_d20
  linarith

private theorem dualCoord_zero' :
    ∀ (m : Nat) (M : Fin m → Fin m → ℝ), dualCoord m M 0 0 = 0
  | 0, _ => by ext i; exact Fin.elim0 i
  | m + 1, M => by
    ext i
    refine Fin.cases ?_ ?_ i
    · simp [dualCoord]
    · intro j
      simp only [dualCoord, Fin.cons_succ]
      have hw : (fun l : Fin m => (0 : Fin (m + 1) → ℤ) l.succ) = 0 := by ext l; rfl
      have hξ : (fun l : Fin m => (0 : Fin (m + 1) → ℝ) l.succ +
          M 0 l.succ * ((((0 : Fin (m + 1) → ℤ) 0 : ℝ) - (0 : Fin (m + 1) → ℝ) 0) / M 0 0)) = 0 := by
        ext l; simp
      rw [hw, hξ, dualCoord_zero' m (tailMat M)]
      rfl

private theorem checkPrimalCeI_upperTriangular_sound {d : Nat} (c : PrimalCeCertI d)
    (hchk : checkPrimalCeI c = true)
    (R : Matrix (Fin d) (Fin d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin d, 0 < R i i)
    (hmin : ∀ z : Fin d → ℤ, z ≠ 0 →
      ((c.r0Num : ℝ) / (c.r0Den : ℝ)) ^ 2 * (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) ≤
        primalSq R z 0) :
    (∑' z : Fin d → ℤ,
      Real.exp (-Real.pi * primalSq R z 0 /
        (((c.sDen : ℝ) / (c.sNum : ℝ)) * (∏ i : Fin d, R i i) ^ ((1 : ℝ) / (d : ℝ))) ^ 2)) ≤
      1 + (c.epsNum : ℝ) / (c.epsDen : ℝ) := by
  unfold checkPrimalCeI at hchk
  split at hchk
  · rename_i hpos
    simp only [Bool.and_eq_true, decide_eq_true_eq] at hpos
    rcases hpos with ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd, hsN⟩, hsD⟩, hr0N⟩, hr0D⟩, hu0N⟩, hu0D⟩, hepsD⟩, hscP⟩, hscQ⟩, hDScale⟩, haLen⟩
    cases hP_cons : c.P with
    | nil => rw [hP_cons] at hchk; simp at hchk
    | cons P0 Ps =>
      cases hQ_cons : c.Q with
      | nil => rw [hP_cons, hQ_cons] at hchk; simp at hchk
      | cons Q0 Qs =>
        rw [hP_cons, hQ_cons] at hchk
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hchk
        rcases hchk with ⟨⟨⟨⟨hlagchk, hchkP⟩, hchkQ⟩, hu0_nat⟩, heps_int⟩
        rw [← hP_cons] at hlagchk hchkP
        rw [← hQ_cons] at hlagchk hchkQ
        let coeffs : Fin c.a.length → ℝ := fun i =>
          ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
        let u0 : ℝ := (c.u0Num : ℝ) / (c.u0Den : ℝ)
        let s : ℝ := (c.sNum : ℝ) / (c.sDen : ℝ)
        let r0 : ℝ := (c.r0Num : ℝ) / (c.r0Den : ℝ)
        have hs_pos : 0 < s := div_pos (by exact_mod_cast hsN) (by exact_mod_cast hsD)
        have hd_posR : (0 : ℝ) < (d : ℝ) := by exact_mod_cast hd
        have hlag_eq : buildLagNat d c.a = (c.P, c.Q) := by
          unfold checkLagPairFast at hlagchk
          simp only [Bool.and_eq_true, beq_iff_eq] at hlagchk
          exact Prod.ext hlagchk.1 hlagchk.2
        have hP_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((d : ℝ) / 2 - 1) k.val u =
              polyEvalR c.P u := fun u => by
          have h1 := (polyEvalR_buildLagNat d c.a u).1
          rw [hlag_eq] at h1
          dsimp only at h1
          rw [h1, polyEvalR_buildLaguerreComb hd false c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hQ_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
              laguerrePoly ((d : ℝ) / 2 - 1) k.val u =
              polyEvalR c.Q u := fun u => by
          have h2 := (polyEvalR_buildLagNat d c.a u).2
          rw [hlag_eq] at h2
          dsimp only at h2
          rw [h2, polyEvalR_buildLaguerreComb hd true c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hP0_val : polyEvalR c.P 0 = (P0 : ℝ) := by simp [hP_cons, polyEvalR]
        have hQ0_val : polyEvalR c.Q 0 = (Q0 : ℝ) := by simp [hQ_cons, polyEvalR]
        have hP_ge : ∀ u : ℝ, u0 ≤ u → (c.DScale : ℝ) ≤ polyEvalR c.P u := by
          intro u hu
          let y : ℝ := (u - u0) / (c.scP : ℝ)
          have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
          have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
          have hsos := checkSosSlimI_sound _ c.wP hchkP y hy_nn
          rw [polyEvalR_shiftScaleNat (polySubConst0 c.P c.DScale) c.u0Num c.u0Den c.scP hu0D y] at hsos
          have harg : ((c.u0Num : ℝ) + (c.u0Den : ℝ) * (c.scP : ℝ) * y) / (c.u0Den : ℝ) = u := by
            have hu0DR : (c.u0Den : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hu0D)
            dsimp only [y, u0]; field_simp [hu0DR, hscPR.ne']; ring
          rw [harg, polyEvalR_subConst0] at hsos
          have hsub_nn := nonneg_of_mul_nonneg_right hsos (pow_pos (by exact_mod_cast hu0D) _)
          linarith
        have hQ_le : ∀ u : ℝ, 0 ≤ u → polyEvalR c.Q u ≤ 0 := by
          intro u hu
          let y : ℝ := u / (c.scQ : ℝ)
          have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
          have hy_nn : 0 ≤ y := div_nonneg hu hscQR.le
          have hsos := checkSosSlimI_sound _ c.wQ hchkQ y hy_nn
          rw [polyEvalR_scale, polyEvalR_shiftScaleNat c.Q 0 1 c.scQ (by decide) y] at hsos
          have harg : (((0 : Nat) : ℝ) + ((1 : Nat) : ℝ) * (c.scQ : ℝ) * y) / ((1 : Nat) : ℝ) = u := by
            dsimp only [y]; push_cast; field_simp [hscQR.ne']; ring
          rw [harg] at hsos
          simp only [Int.cast_neg, Int.cast_one, Nat.cast_one, one_pow, one_mul] at hsos
          linarith
        have hu0_le : u0 ≤ 2 * Real.pi * s ^ 2 * r0 ^ 2 := by
          have hnatR :
              ((c.u0Num * 5000000 * c.sDen ^ 2 * c.r0Den ^ 2 : Nat) : ℝ) ≤
                ((c.u0Den * 31415926 * c.sNum ^ 2 * c.r0Num ^ 2 : Nat) : ℝ) := by
            exact_mod_cast hu0_nat
          push_cast at hnatR
          have h1 : u0 ≤ ((31415926 : ℝ) / 5000000) * s ^ 2 * r0 ^ 2 := by
            dsimp only [u0, s, r0]
            rw [div_pow, div_pow]
            have hden : (0 : ℝ) < (c.u0Den : ℝ) := by exact_mod_cast hu0D
            have hden2 : (0 : ℝ) < 5000000 * (c.sDen : ℝ) ^ 2 * (c.r0Den : ℝ) ^ 2 := by
              have : (0 : ℝ) < (c.sDen : ℝ) := by exact_mod_cast hsD
              have : (0 : ℝ) < (c.r0Den : ℝ) := by exact_mod_cast hr0D
              positivity
            have hrew : (31415926 : ℝ) / 5000000 * ((c.sNum : ℝ) ^ 2 / (c.sDen : ℝ) ^ 2) *
                ((c.r0Num : ℝ) ^ 2 / (c.r0Den : ℝ) ^ 2) =
                (31415926 * (c.sNum : ℝ) ^ 2 * (c.r0Num : ℝ) ^ 2) /
                  (5000000 * (c.sDen : ℝ) ^ 2 * (c.r0Den : ℝ) ^ 2) := by ring
            rw [hrew, div_le_div_iff₀ hden hden2]
            linarith
          have h2 : ((31415926 : ℝ) / 5000000) * s ^ 2 * r0 ^ 2 ≤ 2 * Real.pi * s ^ 2 * r0 ^ 2 :=
            mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_right pi2_gt.le (sq_nonneg s)) (sq_nonneg r0)
          exact h1.trans h2
        let detR : ℝ := ∏ i : Fin d, R i i
        have hdetR_pos : 0 < detR := Finset.prod_pos fun i _ => hdiag i
        let D1 : ℝ := detR ^ ((1 : ℝ) / (d : ℝ))
        have hD1_pos : 0 < D1 := Real.rpow_pos_of_pos hdetR_pos _
        let scale : ℝ := s / D1
        have hscale_pos : 0 < scale := div_pos hs_pos hD1_pos
        let Rt : Fin d → Fin d → ℝ := fun i j => scale * R i j
        have hRt_upper : ∀ i j : Fin d, j < i → Rt i j = 0 := fun i j hij => by
          simp [Rt, hupper hij]
        have hRt_pos : ∀ i : Fin d, 0 < Rt i i := fun i => mul_pos hscale_pos (hdiag i)
        have hRt_det : (∏ i : Fin d, Rt i i) = s ^ d := by
          have hprod : (∏ i : Fin d, Rt i i) = scale ^ d * detR := by
            simp [Rt, detR, Finset.prod_mul_distrib]
          have hD1_pow : D1 ^ d = detR := by
            dsimp only [D1]
            rw [← Real.rpow_natCast, ← Real.rpow_mul hdetR_pos.le,
              one_div_mul_cancel hd_posR.ne', Real.rpow_one]
          rw [hprod]
          dsimp only [scale]
          rw [div_pow, hD1_pow, div_mul_cancel₀ _ hdetR_pos.ne']
        have hRt_primal : ∀ z : Fin d → ℤ,
            primalSq Rt z 0 =
              primalSq R z 0 / (((c.sDen : ℝ) / (c.sNum : ℝ)) * D1) ^ 2 := by
          intro z
          have hmul : primalSq Rt z 0 = scale ^ 2 * primalSq R z 0 := by
            unfold primalSq Rt
            rw [Finset.mul_sum]
            refine Finset.sum_congr rfl fun i _ => ?_
            simp only [Pi.zero_apply, add_zero, mul_assoc, ← Finset.mul_sum, mul_pow]
          rw [hmul]
          dsimp only [scale, s]
          have hsNR : (c.sNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsN)
          have hsDR : (c.sDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsD)
          field_simp [hsNR, hsDR, hD1_pos.ne']
        have hpois := fun k : Fin c.a.length =>
          laguerre_poisson_upperTriangular hd Rt hRt_upper hRt_pos k.val
        have hsumP : Summable (fun z : Fin d → ℤ =>
            polyEvalR c.P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0)) := by
          have heq : (fun z : Fin d → ℤ =>
              polyEvalR c.P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0)) =
              fun z => ∑ k : Fin c.a.length, coeffs k *
                (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rt z 0) *
                  Real.exp (-Real.pi * primalSq Rt z 0)) := by
            ext z; rw [← hP_eq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [heq]
          exact summable_sum fun k _ => (hpois k).1.mul_left _
        have hsumQ : Summable (fun w : Fin d → ℤ =>
            polyEvalR c.Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) := by
          have heq : (fun w : Fin d → ℤ =>
              polyEvalR c.Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) =
              fun w => ∑ k : Fin c.a.length, ((-1 : ℝ) ^ k.val * coeffs k) *
                (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rt w 0) *
                  Real.exp (-Real.pi * dualSq Rt w 0)) := by
            ext w; rw [← hQ_eq, Finset.sum_mul]
            refine Finset.sum_congr rfl fun k _ => by ring
          rw [heq]
          exact summable_sum fun k _ => (hpois k).2.1.mul_left _
        have hPQ_eq :
            (∑' z : Fin d → ℤ,
              polyEvalR c.P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0)) =
            (1 / s ^ d) *
              (∑' w : Fin d → ℤ,
                polyEvalR c.Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) := by
          have hL : (∑' z : Fin d → ℤ,
              polyEvalR c.P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0)) =
              ∑ k : Fin c.a.length, coeffs k * ∑' z : Fin d → ℤ,
                laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rt z 0) *
                  Real.exp (-Real.pi * primalSq Rt z 0) := by
            have heq : (fun z : Fin d → ℤ =>
                polyEvalR c.P (2 * Real.pi * primalSq Rt z 0) * Real.exp (-Real.pi * primalSq Rt z 0)) =
                fun z => ∑ k : Fin c.a.length, coeffs k *
                  (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * primalSq Rt z 0) *
                    Real.exp (-Real.pi * primalSq Rt z 0)) := by
              ext z; rw [← hP_eq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
            rw [heq, Summable.tsum_finsetSum (fun k _ => (hpois k).1.mul_left _)]
            refine Finset.sum_congr rfl fun k _ => tsum_mul_left
          have hR : (∑' w : Fin d → ℤ,
              polyEvalR c.Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) =
              ∑ k : Fin c.a.length, ((-1 : ℝ) ^ k.val * coeffs k) * ∑' w : Fin d → ℤ,
                laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rt w 0) *
                  Real.exp (-Real.pi * dualSq Rt w 0) := by
            have heq : (fun w : Fin d → ℤ =>
                polyEvalR c.Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) =
                fun w => ∑ k : Fin c.a.length, ((-1 : ℝ) ^ k.val * coeffs k) *
                  (laguerrePoly ((d : ℝ) / 2 - 1) k.val (2 * Real.pi * dualSq Rt w 0) *
                    Real.exp (-Real.pi * dualSq Rt w 0)) := by
              ext w; rw [← hQ_eq, Finset.sum_mul]
              refine Finset.sum_congr rfl fun k _ => by ring
            rw [heq, Summable.tsum_finsetSum (fun k _ => (hpois k).2.1.mul_left _)]
            refine Finset.sum_congr rfl fun k _ => tsum_mul_left
          rw [hL, hR, Finset.mul_sum]
          refine Finset.sum_congr rfl fun k _ => ?_
          rw [(hpois k).2.2, hRt_det]; ring
        have hdual_le :
            (∑' w : Fin d → ℤ,
              polyEvalR c.Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0)) ≤
              (Q0 : ℝ) := by
          have hdual0 : dualSq Rt 0 0 = 0 := by simp [dualSq, dualCoord_zero']
          have hpt : ∀ w : Fin d → ℤ,
              polyEvalR c.Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0) ≤
                if w = 0 then (Q0 : ℝ) else 0 := by
            intro w
            split_ifs with hw
            · subst hw; simp [hdual0, hQ0_val]
            · refine mul_nonpos_of_nonpos_of_nonneg (hQ_le _ ?_) (Real.exp_pos _).le
              have : 0 ≤ dualSq Rt w 0 := Finset.sum_nonneg fun _ _ => sq_nonneg _
              positivity
          have hsum_ind : Summable (fun w : Fin d → ℤ => if w = 0 then (Q0 : ℝ) else 0) :=
            summable_of_ne_finset_zero (s := {0}) fun w hw =>
              ite_eq_right (Finset.notMem_singleton.mp hw)
          calc (∑' w : Fin d → ℤ,
                polyEvalR c.Q (2 * Real.pi * dualSq Rt w 0) * Real.exp (-Real.pi * dualSq Rt w 0))
              ≤ ∑' w : Fin d → ℤ, if w = 0 then (Q0 : ℝ) else 0 :=
                hsumQ.tsum_le_tsum hpt hsum_ind
            _ = (Q0 : ℝ) := by simp
        have hgauss_sum : Summable (fun z : Fin d → ℤ => Real.exp (-Real.pi * primalSq Rt z 0)) := by
          have hg := (primal_gaussian_summable_and_le d Rt hRt_upper hRt_pos one_pos 0).1
          simpa only [mul_one] using hg
        have hprimal_ge :
            ((P0 : ℝ) - (c.DScale : ℝ)) +
              (c.DScale : ℝ) * (∑' z : Fin d → ℤ, Real.exp (-Real.pi * primalSq Rt z 0)) ≤
              ∑' z : Fin d → ℤ,
                polyEvalR c.P (2 * Real.pi * primalSq Rt z 0) *
                  Real.exp (-Real.pi * primalSq Rt z 0) := by
          have hD2 : (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) = D1 ^ 2 := by
            dsimp only [D1, detR]
            rw [Finset.prod_pow, ← Real.rpow_natCast (∏ i : Fin d, R i i) 2,
              ← Real.rpow_mul hdetR_pos.le,
              ← Real.rpow_natCast ((∏ i : Fin d, R i i) ^ ((1 : ℝ) / (d : ℝ))) 2,
              ← Real.rpow_mul hdetR_pos.le]
            congr 1; ring
          have hpt : ∀ z : Fin d → ℤ,
              (if z = 0 then (P0 : ℝ) - (c.DScale : ℝ) else 0) +
                (c.DScale : ℝ) * Real.exp (-Real.pi * primalSq Rt z 0) ≤
              polyEvalR c.P (2 * Real.pi * primalSq Rt z 0) *
                Real.exp (-Real.pi * primalSq Rt z 0) := by
            intro z
            split_ifs with hz
            · subst hz
              have h0 : primalSq Rt 0 0 = 0 := by simp [primalSq]
              simp only [h0, mul_zero, Real.exp_zero, mul_one, hP0_val]
              linarith
            · rw [zero_add]
              refine mul_le_mul_of_nonneg_right (hP_ge _ ?_) (Real.exp_pos _).le
              have hz_min := hmin z hz
              rw [hD2] at hz_min
              have hRt_z : primalSq Rt z 0 = s ^ 2 * primalSq R z 0 / D1 ^ 2 := by
                rw [hRt_primal]
                dsimp only [s]
                have hsNR : (c.sNum : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsN)
                have hsDR : (c.sDen : ℝ) ≠ 0 := Nat.cast_ne_zero.mpr (Nat.ne_of_gt hsD)
                field_simp [hsNR, hsDR, hD1_pos.ne']
              rw [hRt_z]
              have hge_r0 : r0 ^ 2 ≤ primalSq R z 0 / D1 ^ 2 :=
                (le_div_iff₀ (sq_pos_of_pos hD1_pos)).mpr (by simpa [r0] using hz_min)
              have hge_2pi : 2 * Real.pi * s ^ 2 * r0 ^ 2 ≤
                  2 * Real.pi * (s ^ 2 * primalSq R z 0 / D1 ^ 2) := by
                have hrew : 2 * Real.pi * (s ^ 2 * primalSq R z 0 / D1 ^ 2) =
                    (2 * Real.pi * s ^ 2) * (primalSq R z 0 / D1 ^ 2) := by ring
                rw [hrew]
                have hcoef : 0 ≤ 2 * Real.pi * s ^ 2 := by positivity
                nlinarith
              exact hu0_le.trans hge_2pi
          have hsum_ind : Summable (fun z : Fin d → ℤ =>
              if z = 0 then (P0 : ℝ) - (c.DScale : ℝ) else 0) :=
            summable_of_ne_finset_zero (s := {0}) fun z hz =>
              ite_eq_right (Finset.notMem_singleton.mp hz)
          have hsum_lhs := hsum_ind.add (hgauss_sum.mul_left (c.DScale : ℝ))
          calc ((P0 : ℝ) - (c.DScale : ℝ)) +
                (c.DScale : ℝ) * (∑' z : Fin d → ℤ, Real.exp (-Real.pi * primalSq Rt z 0))
              = (∑' z : Fin d → ℤ, if z = 0 then (P0 : ℝ) - (c.DScale : ℝ) else 0) +
                  (∑' z : Fin d → ℤ, (c.DScale : ℝ) * Real.exp (-Real.pi * primalSq Rt z 0)) := by
                rw [tsum_mul_left]; simp
            _ = ∑' z : Fin d → ℤ, ((if z = 0 then (P0 : ℝ) - (c.DScale : ℝ) else 0) +
                  (c.DScale : ℝ) * Real.exp (-Real.pi * primalSq Rt z 0)) :=
                (hsum_ind.tsum_add (hgauss_sum.mul_left (c.DScale : ℝ))).symm
            _ ≤ ∑' z : Fin d → ℤ,
                  polyEvalR c.P (2 * Real.pi * primalSq Rt z 0) *
                    Real.exp (-Real.pi * primalSq Rt z 0) :=
                hsum_lhs.tsum_le_tsum hpt hsumP
        have hcomb :
            ((P0 : ℝ) - (c.DScale : ℝ)) +
              (c.DScale : ℝ) * (∑' z : Fin d → ℤ, Real.exp (-Real.pi * primalSq Rt z 0)) ≤
              (1 / s ^ d) * (Q0 : ℝ) := by
          calc _ ≤ _ := hprimal_ge
            _ = (1 / s ^ d) * _ := hPQ_eq
            _ ≤ (1 / s ^ d) * (Q0 : ℝ) :=
                mul_le_mul_of_nonneg_left hdual_le (by positivity)
        have hepsR :
            (c.epsDen : ℝ) * ((c.sDen : ℝ) ^ d * (Q0 : ℝ) - (c.sNum : ℝ) ^ d * (P0 : ℝ)) ≤
              (c.epsNum : ℝ) * (c.sNum : ℝ) ^ d * (c.DScale : ℝ) := by
          have hcast :
              ((((c.epsDen : Int) * (((c.sDen ^ d : Nat) : Int) * Q0 -
                ((c.sNum ^ d : Nat) : Int) * P0)) : Int) : ℝ) ≤
              ((((c.epsNum * c.sNum ^ d * c.DScale : Nat) : Int) : Int) : ℝ) := by
            exact_mod_cast heps_int
          push_cast at hcast
          exact hcast
        have hbound_eps :
            ((1 / s ^ d) * (Q0 : ℝ) - (P0 : ℝ)) / (c.DScale : ℝ) ≤
              (c.epsNum : ℝ) / (c.epsDen : ℝ) := by
          have hDR : (0 : ℝ) < (c.DScale : ℝ) := by exact_mod_cast hDScale
          have heDR : (0 : ℝ) < (c.epsDen : ℝ) := by exact_mod_cast hepsD
          have hsNR : (0 : ℝ) < (c.sNum : ℝ) := by exact_mod_cast hsN
          have hsDR : (0 : ℝ) < (c.sDen : ℝ) := by exact_mod_cast hsD
          rw [div_le_div_iff₀ hDR heDR]
          have hrew : (1 / s ^ d) * (Q0 : ℝ) - (P0 : ℝ) =
              ((c.sDen : ℝ) ^ d * (Q0 : ℝ) - (c.sNum : ℝ) ^ d * (P0 : ℝ)) / (c.sNum : ℝ) ^ d := by
            dsimp only [s]; rw [div_pow]
            field_simp [pow_ne_zero d hsNR.ne', pow_ne_zero d hsDR.ne']
          rw [hrew, div_mul_eq_mul_div, div_le_iff₀ (pow_pos hsNR d)]
          linarith
        have hDR : (0 : ℝ) < (c.DScale : ℝ) := by exact_mod_cast hDScale
        have hfinal :
            (∑' z : Fin d → ℤ, Real.exp (-Real.pi * primalSq Rt z 0)) ≤
              1 + (c.epsNum : ℝ) / (c.epsDen : ℝ) := by
          have h1 : (c.DScale : ℝ) * (∑' z : Fin d → ℤ, Real.exp (-Real.pi * primalSq Rt z 0)) ≤
              (c.DScale : ℝ) + ((1 / s ^ d) * (Q0 : ℝ) - (P0 : ℝ)) := by linarith
          have h2 : (∑' z : Fin d → ℤ, Real.exp (-Real.pi * primalSq Rt z 0)) ≤
              1 + ((1 / s ^ d) * (Q0 : ℝ) - (P0 : ℝ)) / (c.DScale : ℝ) := by
            rw [← mul_le_mul_iff_right₀ hDR, mul_add, mul_one, mul_div_cancel₀ _ hDR.ne']
            exact h1
          linarith
        refine le_trans (le_of_eq ?_) hfinal
        refine tsum_congr fun z => ?_
        rw [hRt_primal z]
        congr 1
        dsimp only [D1, detR]
        ring
  · simp at hchk

private theorem exists_upperTriangular_gram' {k : ℕ} (B : Matrix (Fin k) (Fin k) ℝ)
    (hdet : B.det ≠ 0) :
    ∃ R : Matrix (Fin k) (Fin k) ℝ,
      R.IsUpperTriangular ∧ (∀ i : Fin k, 0 < R i i) ∧ Rᵀ * R = Bᵀ * B := by
  have hinj : Function.Injective B.mulVec := Matrix.mulVec_injective_of_det_ne_zero hdet
  have hS : (Bᵀ * B).PosDef := by
    simpa [Matrix.conjTranspose_eq_transpose_of_trivial] using
      Matrix.PosDef.conjTranspose_mul_self B hinj
  let L : Matrix (Fin k) (Fin k) ℝ := LDL.lower hS
  let d : Fin k → ℝ := LDL.diagEntries hS
  have hL_lower : L.IsLowerTriangular := LDL.isLowerTriangular_lower hS
  have hLDL : L * Matrix.diagonal d * Lᵀ = Bᵀ * B := by
    simpa [L, d, LDL.diag, Matrix.conjTranspose_eq_transpose_of_trivial] using LDL.lower_conj_diag hS
  have hL_mul_inv : LDL.lowerInv hS * L = 1 := by
    dsimp only [L, LDL.lower]
    exact Matrix.mul_inv_of_invertible (LDL.lowerInv hS)
  have hd_pos : ∀ i : Fin k, 0 < d i := by
    intro i
    let v : Fin k → ℝ := LDL.lowerInv hS i
    have hv_ne : v ≠ 0 := by
      intro hv0
      have h1 : (LDL.lowerInv hS * L) i i = 1 := by simp [hL_mul_inv]
      have h0 : (LDL.lowerInv hS * L) i i = 0 := by
        rw [Matrix.mul_apply]
        refine Finset.sum_eq_zero fun j _ => ?_
        have : LDL.lowerInv hS i j = 0 := congrFun hv0 j
        rw [this, zero_mul]
      linarith
    have hval : d i = v ⬝ᵥ ((Bᵀ * B) *ᵥ v) := by
      change inner ℝ (WithLp.toLp 2 (star v)) (WithLp.toLp 2 ((Bᵀ * B) *ᵥ star v)) = _
      rw [EuclideanSpace.inner_toLp_toLp]
      simp [star_trivial, dotProduct_comm]
    rw [hval]
    exact hS.dotProduct_mulVec_pos hv_ne
  have hL_diag_ne : ∀ i : Fin k, L i i ≠ 0 := by
    have hdet_ne : L.det ≠ 0 := by
      intro h0
      have h1 : (LDL.lowerInv hS * L).det = 1 := by rw [hL_mul_inv, Matrix.det_one]
      rw [Matrix.det_mul, h0, mul_zero] at h1
      exact zero_ne_one h1
    rw [Matrix.det_of_isLowerTriangular L hL_lower] at hdet_ne
    exact fun i => Finset.prod_ne_zero_iff.mp hdet_ne i (Finset.mem_univ i)
  let sgn : Fin k → ℝ := fun i => if 0 < L i i then 1 else -1
  let Dsqrt : Matrix (Fin k) (Fin k) ℝ := Matrix.diagonal (fun i => sgn i * Real.sqrt (d i))
  let R : Matrix (Fin k) (Fin k) ℝ := Dsqrt * Lᵀ
  refine ⟨R, ?_, ?_, ?_⟩
  · intro i j hij
    simp only [R, Dsqrt, Matrix.diagonal_mul, Matrix.transpose_apply]
    rw [hL_lower hij, mul_zero]
  · intro i
    simp only [R, Dsqrt, Matrix.diagonal_mul, Matrix.transpose_apply, sgn]
    have hsqrt : 0 < Real.sqrt (d i) := Real.sqrt_pos.mpr (hd_pos i)
    have hne : L i i ≠ 0 := hL_diag_ne i
    split_ifs with hpos
    · positivity
    · have hneg : L i i < 0 := lt_of_le_of_ne (not_lt.mp hpos) hne
      nlinarith
  · have hDsq : Dsqrtᵀ * Dsqrt = Matrix.diagonal d := by
      simp only [Dsqrt, Matrix.diagonal_transpose, Matrix.diagonal_mul_diagonal]
      congr 1; ext i
      have hsgn : sgn i * sgn i = 1 := by dsimp only [sgn]; split_ifs <;> norm_num
      have hsq : Real.sqrt (d i) * Real.sqrt (d i) = d i := Real.mul_self_sqrt (hd_pos i).le
      calc (sgn i * Real.sqrt (d i)) * (sgn i * Real.sqrt (d i))
          = (sgn i * sgn i) * (Real.sqrt (d i) * Real.sqrt (d i)) := by ring
        _ = d i := by rw [hsgn, hsq, one_mul]
    calc Rᵀ * R
        = (L * Dsqrtᵀ) * (Dsqrt * Lᵀ) := by
          simp only [R, Matrix.transpose_mul, Matrix.transpose_transpose]
      _ = L * (Dsqrtᵀ * Dsqrt) * Lᵀ := by simp only [Matrix.mul_assoc]
      _ = L * Matrix.diagonal d * Lᵀ := by rw [hDsq]
      _ = Bᵀ * B := hLDL

private theorem checkPrimalCeI_sound {d : Nat} (c : PrimalCeCertI d)
    (hchk : checkPrimalCeI c = true)
    (B : Matrix (Fin d) (Fin d) ℝ) (hdet : B.det ≠ 0)
    (hmin : ∀ z : Fin d → ℤ, z ≠ 0 →
      ((c.r0Num : ℝ) / (c.r0Den : ℝ)) ^ 2 * |B.det| ^ ((2 : ℝ) / (d : ℝ)) ≤
        ∑ i : Fin d, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) :
    (∑' z : Fin d → ℤ,
      Real.exp (-Real.pi * (∑ i : Fin d, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) /
        (((c.sDen : ℝ) / (c.sNum : ℝ)) * |B.det| ^ ((1 : ℝ) / (d : ℝ))) ^ 2)) ≤
      1 + (c.epsNum : ℝ) / (c.epsDen : ℝ) := by
  obtain ⟨R, hupper, hdiag, hgram⟩ := exists_upperTriangular_gram' B hdet
  have hnorm_eq : ∀ z : Fin d → ℤ,
      (∑ i : Fin d, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) = primalSq R z 0 := by
    intro z
    let x : Fin d → ℝ := fun j => (z j : ℝ)
    have hB : (∑ i : Fin d, (B.mulVec x i) ^ 2) = x ⬝ᵥ ((Bᵀ * B) *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    have hR : (∑ i : Fin d, (R.mulVec x i) ^ 2) = x ⬝ᵥ ((Rᵀ * R) *ᵥ x) := by
      rw [← Matrix.mulVec_mulVec, Matrix.dotProduct_mulVec, Matrix.vecMul_transpose]
      simp [dotProduct, sq]
    have hR_primal : (∑ i : Fin d, (R.mulVec x i) ^ 2) = primalSq R z 0 := by
      unfold primalSq
      refine Finset.sum_congr rfl fun i _ => ?_
      simp [Matrix.mulVec, dotProduct, x]
    rw [hB, ← hgram, ← hR, hR_primal]
  have hprod_eq : (∏ i : Fin d, R i i) = |B.det| := by
    have hdetR : R.det = ∏ i : Fin d, R i i := Matrix.det_of_isUpperTriangular hupper
    have hdetG : (Rᵀ * R).det = (Bᵀ * B).det := congrArg Matrix.det hgram
    rw [Matrix.det_mul, Matrix.det_transpose, Matrix.det_mul, Matrix.det_transpose,
      hdetR, ← sq, ← sq, ← sq_abs B.det] at hdetG
    have hprod_nn : 0 ≤ ∏ i : Fin d, R i i := Finset.prod_nonneg fun i _ => (hdiag i).le
    nlinarith [abs_nonneg B.det]
  have hprod2_eq : (∏ i : Fin d, R i i ^ 2) ^ ((1 : ℝ) / (d : ℝ)) =
      |B.det| ^ ((2 : ℝ) / (d : ℝ)) := by
    rw [Finset.prod_pow, hprod_eq, ← Real.rpow_natCast |B.det| 2, ← Real.rpow_mul (abs_nonneg _)]
    congr 1; ring
  have hmain := checkPrimalCeI_upperTriangular_sound c hchk R hupper hdiag (by
    intro z hz
    rw [hprod2_eq, ← hnorm_eq z]
    exact hmin z hz)
  refine le_trans (le_of_eq ?_) hmain
  refine tsum_congr fun z => ?_
  rw [hnorm_eq z, hprod_eq]

/-! ## Section 2: Certified Dimension-`64` Certificate Data & Main Theorem -/

private def primalCeCert_64 : PrimalCeCertI 64 :=
  ⟨26, 25, 2745271, 1000000, 512173, 10000, 162, 10, 50, 50, 29013282115748184634113567324810477368770560000000000000,
   [-2613513943337693459622979293795354205272559646146560000000, -35834009576348308409671553388128339596577662304256000000, 1876978639430145966379210637086260068832969228288000000, 25629082281846459828853669077114207489490944000000000, -665726398087607327034319666809411539980989235200000, -9520058809376170469632894048032820938198220800000, 150907672329178721495292659314863330715238400000, 2334027232131465688530884379625047824793600000, -24168695319164556357248121540892950528000000, -417977813111252700098420106892148736000000, 2834823960977265422896732869828280320000, 57206333601965104736689527246028800000, -243698571872280030196822871900160000, -6124919888654942916496337141760000, 14527054335556185470502174720000, 515393128226655338050879488000, -479480859460720107454464000, -33810888586679726505984000, -5624347683322368000000, 1682082924662238658560, 1562960618019440640, -60337757919479040, -78624799545600, 1402991645440, 1522642576, -16858134],
   [-469148288221440574213594038206545186082877050191872000000, -27115427679392620519899983292927350059536702504960000000, -4678359125949243631464847621072875761208869781504000000, 271063937809968634665932946518737869004842467328000000, -36212420167174203579394136748932985852588667699200000, 3281069672043613342768514938646037132969246720000000, -230357349587780925251111201180061375293030400000000, 13724022545408444275902112212930647182383513600000, -683184705750801184254257240759826391656038400000, 30010368077460319505664829924081166639431680000, -1234242863307217661609709802280549319966720000, 48793182995185331769106528767740529868800000, -1815012714064535670648129000956252651520000, 60235987389799724596297837616289546240000, -1699520162521729007549002614023651328000, 39547025388254943027504438388457472000, -745149704421257246481412024958976000, 11219676964670721902464009764864000, -133413360459680277703365230592000, 1236951777231219786915659120640, -8798623669004643330655518720, 46927265055156409278136320, -181159440711500735447040, 477185087104205455360, -766385451941494784, 565665110949888],
   [-29019084772171334271040390038275439464244314112000000, -14863447398665136220530959111019634725426579898368000000, 78648125403700530323147368282130460752247521280000000, -276111020617448838365557369983301301605622611968000000, 37404441889720078772376116246506242262734943027200000, -5059843527554121076711754460070876047858047385600000, 526952055249496364530947739264523131018857676800000, -44226635220664366034133566694828311428517068800000, 3039205694628440930858521301368928326385664000000, -172019243760033132717449523173434111285002240000, 8077397329157953243249733761756385079459840000, -315954615361362765088208885629055548784640000, 10315146195270186417426540344704751370240000, -281118222178861024407963510786993684480000, 6383504352928102410343870769456480256000, -120308361016392431084621361517166592000, 1870544878780485594762625356398592000, -23788189956897468633805190332416000, 244626326084043689447814856704000, -2004063576479009629407490867200, 12825794524395420790491709440, -62435838538977307420262400, 222380536052028046049280, -544625744049445273600, 817476858718191616, -565665110949888],
   ⟨1329227995784915872903807060280344576, [727424158067, -5941936693734, 17954979482290, -26258943237969, 19892953057843, -7480276946950, 1099511627776], [80998761890, -522757898259, 1190119836835, -1221818313263, 574334560206, -100004216801], [2782011396474770836470695084656856132617444796721303502561686581730819926486311835541306554016333244000000000000000000000000000000000000000000000000000000000000000000, 85967911838775496736758874568654494394269193453773153085655581939561150630947965879329221147434299320000000000000000000000000000000000000000000000000000000000000000000000, 790811155041076072375985109726316577382740399828320158075504698492905964517896256939862040261157440500000000000000000000000000000000000000000000000000000000000000000000000, 3428506378421750371262839626315159920489817971433346803162756232598876315936614720278021040898223876000000000000000000000000000000000000000000000000000000000000000000000000, 9257420306500032766742359592042774545198484921365952913620264125510358218441450629559560872262750699000000000000000000000000000000000000000000000000000000000000000000000000, 17327130884048183337904692267901725820376080203197937577595592943104996294497904136625088587136472340000000000000000000000000000000000000000000000000000000000000000000000000, 23665325787107963348127297570408864512353277533067137152672599503753578294781403298617480900667494670000000000000000000000000000000000000000000000000000000000000000000000000, 24162524291662482069207180524176133835142712231786436794672755815294065194374316517748940555962765250000000000000000000000000000000000000000000000000000000000000000000000000, 18562611431206090132292241680015445917596734030654755134234742012169617322252113882887603961261547050000000000000000000000000000000000000000000000000000000000000000000000000, 10636685701637684599076663229074748301680689266380979275588944419051907056302910245362833347007336990000000000000000000000000000000000000000000000000000000000000000000000000, 4427776116374043094209184078644360422257213979293939545807353201755010542262558189007438943301433351000000000000000000000000000000000000000000000000000000000000000000000000, 1269221102651716759417570818946653893701577418488830742781995813914338989937934618642008115291228547000000000000000000000000000000000000000000000000000000000000000000000000, 224623273899776983160408618345100167740422703952687753860725880169459947337678038005568756049766067100000000000000000000000000000000000000000000000000000000000000000000000, 18535714355447598972343162128542159506207104424292556488275593502533413447937383419894814008792437080000000000000000000000000000000000000000000000000000000000000000000000]⟩,
   ⟨5708990770823839524233143877797980545530986496, [364148373918285948, 6120440658481191565, -34805751096875912530, 62757789051808272328, -43795526369427035509, -3976953092424954938, 26594771294741812805, -18534539711855342077, 6195897437662294622, -1048894910011138807, 72057594037927936], [-1316809785520760731, 8348484327708378179, -5705434847692535364, -35283428134904807926, 86548858091502968551, -89527093226455003456, 50545601794132178180, -16188017579968683972, 2759332511097433497, -194214853468148899], [88755165951027082553226831354260817746804258519688659543151956, 2273833756238825319835931702276054051786353163681291284617532623338, 20747686935315064526115034686946968437436592722743903902081524764263, 182460863847540877031303943907775062034525027051495652944091089011923, 388272331934799117738113773551711948956544742586536483176700393391744, 1853571435560587518525248689731854586908480061868101347007244512659491]⟩⟩

private theorem primalCeCert_64_ok : checkPrimalCeI primalCeCert_64 = true := by
  decide

/-- **Primal Cohn–Elkies Theorem for `n = 64` (`dim65-spec.md §8.2`)**:
for any invertible `B : Matrix (Fin 64) (Fin 64) ℝ` with minimum nonzero lattice vector length
`λ₁(L) ≥ ((2745271 : ℝ) / 1000000) * |det B|^(1/64)`, the lattice Gaussian mass at normalized scale `((25 : ℝ) / 26)`
satisfies `ρ_{((25 : ℝ) / 26)}(L / |det B|^(1/64)) ≤ 1 + ((162 : ℝ) / 10)`. -/
theorem primal_ce_64
    (B : Matrix (Fin 64) (Fin 64) ℝ) (hdet : B.det ≠ 0)
    (hmin : ∀ z : Fin 64 → ℤ, z ≠ 0 →
      (((2745271 : ℝ) / 1000000)) ^ 2 * |B.det| ^ ((2 : ℝ) / (64 : ℝ)) ≤
        ∑ i : Fin 64, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) :
    (∑' z : Fin 64 → ℤ,
      Real.exp (-Real.pi * (∑ i : Fin 64, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) /
        (((25 : ℝ) / 26) * |B.det| ^ ((1 : ℝ) / (64 : ℝ))) ^ 2)) ≤
      1 + ((162 : ℝ) / 10) := by
  have hr0_eq : ((primalCeCert_64.r0Num : ℝ) / (primalCeCert_64.r0Den : ℝ)) =
      ((2745271 : ℝ) / 1000000) := by
    change ((2745271 : ℕ) : ℝ) / ((1000000 : ℕ) : ℝ) = _; norm_num
  have hs_eq : ((primalCeCert_64.sDen : ℝ) / (primalCeCert_64.sNum : ℝ)) = (25 : ℝ) / 26 := by
    change ((25 : ℕ) : ℝ) / ((26 : ℕ) : ℝ) = _; norm_num
  have heps_eq : ((primalCeCert_64.epsNum : ℝ) / (primalCeCert_64.epsDen : ℝ)) = (162 : ℝ) / 10 := by
    change ((162 : ℕ) : ℝ) / ((10 : ℕ) : ℝ) = _; norm_num
  have h := checkPrimalCeI_sound primalCeCert_64 primalCeCert_64_ok B hdet (by
    intro z hz
    rw [hr0_eq]
    exact hmin z hz)
  rw [hs_eq, heps_eq] at h
  exact h

/-- Unit-determinant specialization (`|B.det| = 1`) of `primal_ce_64` at the exact
`primal_ce_n64.json` radius `r0 = 2745271 / 1000000` (`≈ 0.9302112 * γ`). -/
theorem primal_ce_64_unit
    (B : Matrix (Fin 64) (Fin 64) ℝ) (hdet : |B.det| = 1)
    (hmin : ∀ z : Fin 64 → ℤ, z ≠ 0 →
      ((2745271 : ℝ) / 1000000) ^ 2 ≤
        ∑ i : Fin 64, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) :
    (∑' z : Fin 64 → ℤ,
      Real.exp (-Real.pi * (∑ i : Fin 64, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) /
        ((25 : ℝ) / 26) ^ 2)) ≤ 1 + (162 : ℝ) / 10 := by
  have hne : B.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; norm_num at hdet
  have h := primal_ce_64 B hne (by
    intro z hz
    have h1 := hmin z hz
    rw [hdet, Real.one_rpow, mul_one]
    exact h1)
  simpa [hdet, Real.one_rpow] using h

end Submission.Math.PrimalCE64
