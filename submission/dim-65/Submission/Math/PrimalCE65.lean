import Submission.Math.CohnElkies65.CohnElkiesFast
import Mathlib.Analysis.Matrix.LDL
import Mathlib.Analysis.Real.Pi.Bounds
import Mathlib.Tactic.FieldSimp
import Mathlib.Tactic.Linarith
import Mathlib.Tactic.NormNum
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-!
# Certified Primal Cohn–Elkies Gaussian Mass Bound for Dimension `65` (`PrimalCE65`)

For `n = 65`, proves `λ₁(L) ≥ (93/100) * (2951135/1000000) * |det B|^(1/65) ⇒ ρ_{20/21}(L) ≤ 1 + 16` (exact `15.5875 < 16`).

Uses exact pure-integer Laguerre-polynomial Poisson summation (`CohnElkies.laguerre_poisson_upperTriangular`)
and kernel-decidable Kronecker-packed SOS witnesses (`CohnElkiesFast.checkSosSlimI`), with zero
square roots (`β = s² ⇒ β^(-n/2) = s^(-n) ∈ ℚ`), zero `sorry`, and zero `native_decide`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 4000000

namespace Submission.Math.PrimalCE65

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

/-! ## Section 2: Certified Dimension-`65` Certificate Data & Main Theorem -/

private def primalCeCert_65 : PrimalCeCertI 65 :=
  ⟨21, 20, 274455555, 100000000, 260899, 5000, 16, 1, 50, 50, 38788528605185016643148574805992538113190673906250000000,
   [-3784595424955635218618443905398863501156225827188034468750, -45522371251015687205803740637882302841538126063021193750, 2755778792781545579510028692705937754470276798216496875, 32170776259318394443718740261751479441736342854153125, -992054006574444274328895074450726376725926826446875, -11872394853848027494419188391231749608195597490625, 229655704947959176238258637571343982258032628375, 2900469322036670386300391166383918663596666125, -37955937074934874537488628704816227732673375, -518890841272986751609202954639528616560625, 4685169330827970734759453732289021520500, 71125061051839982880592669656627590850, -439784701114710218470044192487486350, -7650775592613350384715618065600625, 31141884290164493520019586593275, 649700047225993494521698018650, -1601365193996832675734268330, -43281824443796604589515900, 53366813940691871182080, 2205940896086539415580, -725269439124719055, -81954420969102138, -20289678517272, 1998706379136, 814451681, -24970954],
   [-604625615245772506884122694892086544026121134847431093750, -35890605289426253264694297726040612747745495044336743750, -5905816283776717528161639032951205612745124660045287500, 304890074815474792487954855017443297328010831221200000, -44085810777647304969030647461502610379474149254850000, 4299712611994617149684587987863823495036491938700000, -351124762203797476852006672099743938994468826680000, 25851181994748352712426334715785944092171118544000, -1660433463147560103784079370519028127837587296000, 93590628292460070456982371055076651345357568000, -4589315749587827326537821998485332017965440000, 193157648564692672419325978214934432133632000, -6902156107841024968977937773702870986342400, 207314210706543459705257596014812446924800, -5186979651167923810947357313505315635200, 107191565738763980607604153610094182400, -1813200073101226276194375571075891200, 24847892856589747778084695139942400, -272584784556013041545406382080000, 2359906098465840462142447288320, -15835153817155093687157391360, 80337973997268926893916160, -297005927501020847407104, 753253353724827402240, -1169849994606280704, 837886177968128],
   [-193942643025925083215742874029962690565953369531250000, -22735488702704183670114450765345409745715697141625231250, 232919875373441290194279522366311050196135214085012500, -412728416938482069597830712944444530832091900865200000, 55325551913307859306421857157835022334343701956050000, -7380612789497661402440295815802745621756059410700000, 762233967037468750768258210280798284891529133624000, -63530060868575817044571055103353407841758004944000, 4340239723983172857710746627725325539770903328000, -244442247855140811862041931808956798976240640000, 11429761939294129081930547624513803109143680000, -445516959631168397488475234620579223724134400, 14504123107787491683331044620495591251353600, -394449512858521731731975884470648913305600, 8944935569198088739639948352761281331200, -168494626242367384238265856814958182400, 2620722490877988114755511825804165120, -33373860113487256438386386605178880, 344039838686325788214613966848000, -2828648489638662647148655411200, 18190306837611418452508016640, -89088593170637680778674176, 319650373893233081057280, -789654867169964457984, 1197178458153680896, -837886177968128],
   ⟨1329227995784915872903807060280344576, [742880616868, -6076090304604, 18337396895974, -26727539225047, 20147576589479, -7530456349016, 1099511627776], [172993954445, -1109260202450, 2508484702328, -2557394835078, 1193602866374, -206345843213], [530214442831868445640796960474969509011951601432744627987029670442596712963492114981690469494539771900000000000000000000000000000000000000000000000000000000000, 3461258514138413840366036000741249362197726399479718423993182938159707024496726025393857071330949069000000000000000000000000000000000000000000000000000000000000000, 31807194157153523500432396637635194663022792091060936088537686429762140057916324627634990799849320230000000000000000000000000000000000000000000000000000000000000000, 137902996244518842695431634451636093819047227712533517632264722394253303035356063611925385300987050900000000000000000000000000000000000000000000000000000000000000000, 372727170402263218232034483635298696708106967914885294120410016446518858670403251386746815427954616500000000000000000000000000000000000000000000000000000000000000000, 699107762088680401600722489514057756909395577349475829807672731275428990245899549338099995041071498900000000000000000000000000000000000000000000000000000000000000000, 958136905835762990964690727251988383332950687403002092980097126257879584881077247401149349297502477400000000000000000000000000000000000000000000000000000000000000000, 983219837330669839811897005837788386378076296342823062034318607870419514425184197680203929777104326600000000000000000000000000000000000000000000000000000000000000000, 760613873241662954011958057422421493177912958181833697978508838413369554567851805886147286124111108600000000000000000000000000000000000000000000000000000000000000000, 439856034008480963920334613080333308938957463268130267854189945040397775211564377240614400837579552900000000000000000000000000000000000000000000000000000000000000000, 185257776017846628309737131403234215415077458949231698563914714110576307665686222876534376044934254100000000000000000000000000000000000000000000000000000000000000000, 53884957184316142353255102090822033023164305678989644946740750260568025250463869561402504114149049540000000000000000000000000000000000000000000000000000000000000000, 9707598634063005928874585520150459738381425861420010134497017379261138067640847459528303912702046271000000000000000000000000000000000000000000000000000000000000000, 818248220644018598667089258030618715964558117563789842617675116601098995726767368788603443517674964600000000000000000000000000000000000000000000000000000000000000]⟩,
   ⟨5708990770823839524233143877797980545530986496, [395825065374512411, 5762938173736514589, -33894889514898323217, 62256725153320793813, -44933817198937156310, -1810037990956378045, 24950496569396651334, -17876366937800116765, 6058776730815668495, -1037154408217818363, 72057594037927936], [-1285204548751327846, 8362939462432025189, -6564207279307158876, -32765837639660566785, 83341617597852870614, -87436138199581233952, 49893716058888682579, -16147764416856424379, 2784722320038362432, -198695750467319687], [612253641070732506143416074683636208793758010266030879017527406, 3594393504796470395116044059508567060725867861450032966810036173182, 31787748988751074099566965326534558004575538428364940920346303634592, 275425865750381802895932299406125133486664195249469260871449233128669, 578379493026783906780709847934230877562956008136998950540183040849099, 2745585427965931883193653882005125605167164639113859442976013279924352]⟩⟩

private theorem primalCeCert_65_ok : checkPrimalCeI primalCeCert_65 = true := by
  decide

/-- **Primal Cohn–Elkies Theorem for `n = 65` (`dim65-spec.md §8.2`)**:
for any invertible `B : Matrix (Fin 65) (Fin 65) ℝ` with minimum nonzero lattice vector length
`λ₁(L) ≥ ((93 : ℝ) / 100) * ((2951135 : ℝ) / 1000000) * |det B|^(1/65)`, the lattice Gaussian mass at normalized scale `((20 : ℝ) / 21)`
satisfies `ρ_{((20 : ℝ) / 21)}(L / |det B|^(1/65)) ≤ 1 + (16 : ℝ)`. -/
theorem primal_ce_65
    (B : Matrix (Fin 65) (Fin 65) ℝ) (hdet : B.det ≠ 0)
    (hmin : ∀ z : Fin 65 → ℤ, z ≠ 0 →
      (((93 : ℝ) / 100) * ((2951135 : ℝ) / 1000000)) ^ 2 * |B.det| ^ ((2 : ℝ) / (65 : ℝ)) ≤
        ∑ i : Fin 65, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) :
    (∑' z : Fin 65 → ℤ,
      Real.exp (-Real.pi * (∑ i : Fin 65, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) /
        (((20 : ℝ) / 21) * |B.det| ^ ((1 : ℝ) / (65 : ℝ))) ^ 2)) ≤
      1 + (16 : ℝ) := by
  have hr0_eq : ((primalCeCert_65.r0Num : ℝ) / (primalCeCert_65.r0Den : ℝ)) =
      ((93 : ℝ) / 100) * ((2951135 : ℝ) / 1000000) := by
    change ((274455555 : ℕ) : ℝ) / ((100000000 : ℕ) : ℝ) = _; norm_num
  have hs_eq : ((primalCeCert_65.sDen : ℝ) / (primalCeCert_65.sNum : ℝ)) = (20 : ℝ) / 21 := by
    change ((20 : ℕ) : ℝ) / ((21 : ℕ) : ℝ) = _; norm_num
  have heps_eq : ((primalCeCert_65.epsNum : ℝ) / (primalCeCert_65.epsDen : ℝ)) = (16 : ℝ) := by
    change ((16 : ℕ) : ℝ) / ((1 : ℕ) : ℝ) = _; norm_num
  have h := checkPrimalCeI_sound primalCeCert_65 primalCeCert_65_ok B hdet (by
    intro z hz
    rw [hr0_eq]
    exact hmin z hz)
  rw [hs_eq, heps_eq] at h
  exact h

/-- Unit-determinant specialization (`|B.det| = 1`) of `primal_ce_65`. -/
theorem primal_ce_65_unit
    (B : Matrix (Fin 65) (Fin 65) ℝ) (hdet : |B.det| = 1)
    (hmin : ∀ z : Fin 65 → ℤ, z ≠ 0 →
      (((93 : ℝ) / 100) * ((2951135 : ℝ) / 1000000)) ^ 2 ≤
        ∑ i : Fin 65, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) :
    (∑' z : Fin 65 → ℤ,
      Real.exp (-Real.pi * (∑ i : Fin 65, (B.mulVec (fun j => (z j : ℝ)) i) ^ 2) /
        ((20 : ℝ) / 21) ^ 2)) ≤ 1 + (16 : ℝ) := by
  have hne : B.det ≠ 0 := by intro h0; rw [h0, abs_zero] at hdet; norm_num at hdet
  have h := primal_ce_65 B hne (by
    intro z hz
    have h1 := hmin z hz
    rw [hdet, Real.one_rpow, mul_one]
    exact h1)
  simpa [hdet, Real.one_rpow] using h

end Submission.Math.PrimalCE65
