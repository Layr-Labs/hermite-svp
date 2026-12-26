import Submission.BkzMath.CohnElkiesFast
import Submission.BkzMath.DelsarteZubrilinaCert

/-!
# Fast Pure-`Nat` Kernel Bridge for High-Degree Delsarte–Zubrilina (`GDZ-Lat`, `K ≤ 135`)

Combines `CohnElkiesFast` (`buildLagNat`, `polyShiftScaleNat`, `polyMobiusNat`) with
`DelsarteZubrilinaCert` (`checkDZBinI`, `checkDZMetaI`) and `DelsarteZubrilina`
(`delsarte_zubrilina_upperTriangular`) so degree-127..135 `GDZ-Lat` certificates (`d = 96`,
`d = 132`, etc.) verify in seconds inside Lean's kernel via GMP `Nat` arithmetic with zero
`sorry`, zero `native_decide`, and strictly `[propext, Classical.choice, Quot.sound]`.
-/

set_option autoImplicit false
set_option maxRecDepth 32768
set_option maxHeartbeats 2400000

namespace HermiteSVP.Bkz.DelsarteZubFast

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.CohnElkiesCert
open HermiteSVP.Bkz.CohnElkiesFast
open HermiteSVP.Bkz.DelsarteSpherical
open HermiteSVP.Bkz.DelsarteZubrilina
open HermiteSVP.Bkz.DelsarteZubrilinaCert

private theorem pi_gt_dz_fast : ((15707963 : ℝ) / 5000000) < Real.pi := by
  have h := Real.pi_gt_d20
  linarith

private theorem expSeriesGo_spec_fast (xNum xDen : Nat) (hxDen : 0 < xDen) :
    ∀ (rem t xPow num den : Nat),
      1 ≤ t →
      xPow = xNum ^ (t - 1) →
      den = (t - 1).factorial * xDen ^ (t - 1) →
      let res := expSeriesGo xNum xDen rem t xPow num den
      0 < res.2 ∧
      (res.1 : ℝ) / (res.2 : ℝ) =
        (num : ℝ) / (den : ℝ) +
          ∑ j ∈ Finset.range rem,
            ((xNum : ℝ) / (xDen : ℝ)) ^ (t + j) / ((t + j).factorial : ℝ)
  | 0, t, xPow, num, den, _, _, hden => by
      refine ⟨?_, by simp [expSeriesGo]⟩
      simp only [expSeriesGo]; rw [hden]
      exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hxDen)
  | rem + 1, t, xPow, num, den, ht, hxPow, hden => by
      simp only [expSeriesGo]
      have hxPow' : xPow * xNum = xNum ^ (t + 1 - 1) := by
        rw [hxPow, Nat.add_sub_cancel, ← pow_succ, Nat.sub_add_cancel ht]
      have hden' : den * (t * xDen) = (t + 1 - 1).factorial * xDen ^ (t + 1 - 1) := by
        rw [hden, Nat.add_sub_cancel]
        have hfac : t * (t - 1).factorial = t.factorial := by
          cases t with
          | zero => omega
          | succ k => simp [Nat.factorial_succ]
        have hpow : xDen ^ (t - 1) * xDen = xDen ^ t := by
          rw [← pow_succ, Nat.sub_add_cancel ht]
        calc
          (t - 1).factorial * xDen ^ (t - 1) * (t * xDen)
              = (t * (t - 1).factorial) * (xDen ^ (t - 1) * xDen) := by ring
          _ = t.factorial * xDen ^ t := by rw [hfac, hpow]
      have ih := expSeriesGo_spec_fast xNum xDen hxDen rem (t + 1) (xPow * xNum)
        (num * (t * xDen) + xPow * xNum) (den * (t * xDen)) (by omega) hxPow' hden'
      refine ⟨ih.1, ?_⟩
      rw [ih.2, Finset.sum_range_succ']
      have hden_pos : 0 < den := by
        rw [hden]; exact Nat.mul_pos (Nat.factorial_pos _) (Nat.pow_pos hxDen)
      have hfac_pos : 0 < t * xDen := Nat.mul_pos (by omega) hxDen
      have hdenR : (den : ℝ) ≠ 0 := by exact_mod_cast hden_pos.ne'
      have hfacR : ((t * xDen : Nat) : ℝ) ≠ 0 := by exact_mod_cast hfac_pos.ne'
      have hstep :
          ((num * (t * xDen) + xPow * xNum : Nat) : ℝ) / ((den * (t * xDen) : Nat) : ℝ) =
            (num : ℝ) / (den : ℝ) + ((xNum : ℝ) / (xDen : ℝ)) ^ t / (t.factorial : ℝ) := by
        have h1 :
            ((num * (t * xDen) + xPow * xNum : Nat) : ℝ) / ((den * (t * xDen) : Nat) : ℝ) =
              (num : ℝ) / (den : ℝ) + ((xPow * xNum : Nat) : ℝ) / ((den * (t * xDen) : Nat) : ℝ) := by
          push_cast; field_simp [hdenR, hfacR]
        rw [h1]; congr 1
        rw [hxPow', hden', Nat.add_sub_cancel]
        have hxDenR : (xDen : ℝ) ≠ 0 := by exact_mod_cast hxDen.ne'
        have htfacR : (t.factorial : ℝ) ≠ 0 := by exact_mod_cast (Nat.factorial_ne_zero t)
        push_cast; rw [div_pow]; field_simp [pow_ne_zero t hxDenR, htfacR]
      rw [hstep]
      have hsum :
          ∑ j ∈ Finset.range rem, ((xNum : ℝ) / (xDen : ℝ)) ^ (t + 1 + j) / ((t + 1 + j).factorial : ℝ) =
            ∑ j ∈ Finset.range rem, ((xNum : ℝ) / (xDen : ℝ)) ^ (t + (j + 1)) / ((t + (j + 1)).factorial : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => by
          have : t + 1 + j = t + (j + 1) := by omega
          rw [this]
      rw [hsum, Nat.add_zero]; ring

private theorem expSeriesNumDen_le_exp_fast (xNum xDen K : Nat) (hxDen : 0 < xDen) (hK : 0 < K) :
    let res := expSeriesNumDen xNum xDen K
    0 < res.2 ∧ (res.1 : ℝ) / (res.2 : ℝ) ≤ Real.exp ((xNum : ℝ) / (xDen : ℝ)) := by
  cases K with
  | zero => omega
  | succ K' =>
    have h := expSeriesGo_spec_fast xNum xDen hxDen K' 1 1 1 1 le_rfl (by simp) (by simp)
    refine ⟨h.1, ?_⟩
    dsimp only [expSeriesNumDen]; rw [h.2]
    have hsum :
        (1 : ℝ) / (1 : ℝ) +
          ∑ j ∈ Finset.range K', ((xNum : ℝ) / (xDen : ℝ)) ^ (1 + j) / ((1 + j).factorial : ℝ) =
        ∑ t ∈ Finset.range (K' + 1), ((xNum : ℝ) / (xDen : ℝ)) ^ t / (t.factorial : ℝ) := by
      rw [Finset.sum_range_succ']
      simp only [pow_zero, Nat.factorial_zero, Nat.cast_one, div_one]
      have hsh :
          ∑ j ∈ Finset.range K', ((xNum : ℝ) / (xDen : ℝ)) ^ (1 + j) / ((1 + j).factorial : ℝ) =
            ∑ j ∈ Finset.range K', ((xNum : ℝ) / (xDen : ℝ)) ^ (j + 1) / ((j + 1).factorial : ℝ) := by
        refine Finset.sum_congr rfl fun j _ => by rw [Nat.add_comm]
      rw [hsh]; ring
    simp only [Nat.cast_one]; rw [hsum]
    exact Real.sum_le_exp_of_nonneg (by positivity) (K' + 1)

private theorem isStrictlyInc_step_fast :
    ∀ (l : List Nat), isStrictlyInc l = true →
      ∀ i : Nat, i + 1 < l.length → l.getD i 0 < l.getD (i + 1) 0
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | x :: y :: rest, h, 0, _ => by
      simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h; simpa using h.1
  | x :: y :: rest, h, i + 1, hi => by
      simp only [isStrictlyInc, Bool.and_eq_true, decide_eq_true_eq] at h
      exact isStrictlyInc_step_fast (y :: rest) h.2 i (by simp only [List.length_cons] at hi ⊢; omega)

private theorem isAntitoneList_step_fast :
    ∀ (l : List Nat), isAntitoneList l = true →
      ∀ i : Nat, i + 1 < l.length → l.getD (i + 1) 0 ≤ l.getD i 0
  | [], _, _, hi => by simp at hi
  | [_], _, _, hi => by simp at hi
  | x :: y :: rest, h, 0, _ => by
      simp only [isAntitoneList, Bool.and_eq_true, decide_eq_true_eq] at h; simpa using h.1
  | x :: y :: rest, h, i + 1, hi => by
      simp only [isAntitoneList, Bool.and_eq_true, decide_eq_true_eq] at h
      exact isAntitoneList_step_fast (y :: rest) h.2 i (by simp only [List.length_cons] at hi ⊢; omega)

private theorem isAntitoneList_le_fast {l : List Nat} (h : isAntitoneList l = true) :
    ∀ {i j : Nat}, i ≤ j → j < l.length → l.getD j 0 ≤ l.getD i 0 := by
  intro i j hij hj
  induction hij with
  | refl => exact le_rfl
  | @step m hm ih => exact (isAntitoneList_step_fast l h m hj).trans (ih (by omega))

private theorem sumRangeAux_eq_fast (f : Nat → Nat) :
    ∀ (rem start acc : Nat),
      sumRangeAux f rem start acc = acc + ∑ j ∈ Finset.range rem, f (start + j)
  | 0, _, acc => by simp [sumRangeAux]
  | rem + 1, start, acc => by
      simp only [sumRangeAux]
      rw [sumRangeAux_eq_fast f rem (start + 1) (acc + f start), Finset.sum_range_succ']
      have hsh : ∑ j ∈ Finset.range rem, f (start + 1 + j) =
          ∑ j ∈ Finset.range rem, f (start + (j + 1)) := by
        refine Finset.sum_congr rfl fun j _ => by congr 1; omega
      rw [hsh, Nat.add_zero]; omega

private theorem sumRange_eq_fast (n : Nat) (f : Nat → Nat) :
    sumRange n f = ∑ i ∈ Finset.range n, f i := by
  unfold sumRange; rw [sumRangeAux_eq_fast]; simp

/-- **Fast Pure-`Nat` Master Soundness Theorem (`GDZ-Lat`, `K ≤ 135`)**:
uses `CohnElkiesFast.checkLagPairFast`, `polyShiftScaleNat`, and `polyMobiusNat` for the
high-degree Laguerre/tail/dual checks, while keeping `checkDZBinI` (`O(N²)` Horner Möbius) per bin. -/
theorem checkDelsarteZubCertFastI_sound (c : DelsarteZubCertI) (P Q : List Int) (gNum gDen : Nat)
    (hlag : checkLagPairFast c.d c.a P Q = true)
    (hMeta : checkDZMetaI c (P.headD 0) (Q.headD 0) gNum gDen = true)
    (hchkP : checkSosI (polyScaleI (-1) (polyShiftScaleNat P
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen) c.scP)) c.wP = true)
    (hchkQR : checkSosI (polyShiftScaleNat Q
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen) c.scQ) c.wQR = true)
    (hchkQL : checkSosI (polyMobiusNat Q
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen)) c.wQL = true)
    (hBins : ∀ b, b < c.gamNums.length → checkDZBinI c P b = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  unfold checkDZMetaI at hMeta
  simp only [] at hMeta
  set M := c.gamNums.length
  split at hMeta
  · rename_i hshape
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hshape
    rcases hshape with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd2, htau0N⟩, htau0D⟩, heDen⟩, hMpos⟩,
        heNumsLen⟩, hrNumsLen⟩, hwBinsLen⟩, hpairCapsLen⟩, hdCertsLen⟩,
        hscP⟩, hscQ⟩, hgamDen⟩, hrDen⟩, hgDen⟩, hexpSplit⟩, hexpTerms⟩, haLen⟩
    have hd1 : 1 ≤ c.d := by omega
    have hd0 : 0 < c.d := by omega
    set eM := c.eNums.getD M 0
    split at hMeta
    · rename_i hpart
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart
      rcases hpart with ⟨⟨⟨he0, heM_le2⟩, heInc⟩, hrAnti⟩
      set P0 := P.headD 0
      set Q0 := Q.headD 0
      split at hMeta
      · rename_i hPQ0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hPQ0 hMeta
        rcases hPQ0 with ⟨hP0_pos, hQ0_pos⟩
        simp only [checkLagPairFast, Bool.and_eq_true, beq_iff_eq] at hlag
        rcases hlag with ⟨hP_list, hQ_list⟩
        have htau0DR : (0 : ℝ) < (c.tau0Den : ℝ) := by exact_mod_cast htau0D
        have heDenR : (0 : ℝ) < (c.eDen : ℝ) := by exact_mod_cast heDen
        have hrDenR : (0 : ℝ) < (c.rDen : ℝ) := by exact_mod_cast hrDen
        have hgamDenR : (0 : ℝ) < (c.gamDen : ℝ) := by exact_mod_cast hgamDen
        set tDen : Nat := c.tau0Den * c.eDen
        have htDen : 0 < tDen := Nat.mul_pos htau0D heDen
        have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
        let τ0 : ℝ := (c.tau0Num : ℝ) / (c.tau0Den : ℝ)
        have hτ0_pos : 0 < τ0 := div_pos (by exact_mod_cast htau0N) htau0DR
        let E : Fin (M + 1) → ℝ := fun k => (c.eNums.getD k.val 0 : ℝ) / (c.eDen : ℝ)
        have heNums_lt : ∀ i j : Nat, i < j → j < M + 1 →
            c.eNums.getD i 0 < c.eNums.getD j 0 := by
          intro i j hij hj
          induction j with
          | zero => omega
          | succ j ih =>
            have hstep := isStrictlyInc_step_fast c.eNums heInc j (by omega)
            by_cases h : i = j
            · subst h; exact hstep
            · exact (ih (by omega) (by omega)).trans hstep
        have hE_mono : StrictMono E := by
          intro i j hij; dsimp only [E]
          exact div_lt_div_of_pos_right (by exact_mod_cast heNums_lt i.val j.val hij j.isLt) heDenR
        have hE0 : E ⟨0, Nat.zero_lt_succ M⟩ = 1 := by
          dsimp only [E]; rw [he0, div_self heDenR.ne']
        have hEM_le : E ⟨M, Nat.lt_succ_self M⟩ ≤ 2 := by
          dsimp only [E]; rw [div_le_iff₀ heDenR]
          have : (eM : ℝ) ≤ ((2 * c.eDen : Nat) : ℝ) := by exact_mod_cast heM_le2
          push_cast at this; linarith
        let g : Fin M → ℝ := fun b => (c.rNums.getD b.val 0 : ℝ) / (c.rDen : ℝ)
        have hg_nn : ∀ b : Fin M, 0 ≤ g b := fun b => div_nonneg (Nat.cast_nonneg _) hrDenR.le
        have hg_anti : ∀ b₁ b₂ : Fin M, b₁ ≤ b₂ → g b₂ ≤ g b₁ := by
          intro b₁ b₂ hle; dsimp only [g]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast isAntitoneList_le_fast hrAnti hle (by omega)) hrDenR.le
        have hg_diff_eq : ∀ b : Fin M,
            g b - gExt g (b.val + 1) =
              ((c.rNums.getD b.val 0 - c.rNums.getD (b.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
          intro b; dsimp only [g, gExt]
          split_ifs with hlt
          · have hstep : c.rNums.getD (b.val + 1) 0 ≤ c.rNums.getD b.val 0 :=
              isAntitoneList_le_fast hrAnti (Nat.le_succ b.val) (by omega)
            rw [Nat.cast_sub hstep, sub_div]
          · have h0 : c.rNums.getD (b.val + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [h0, Nat.sub_zero, sub_zero]
        let pairCaps : Fin M → Nat := fun b => c.pairCaps.getD b.val 0
        have hpairCap : ∀ (b : Fin M) (N : Nat) (u : Fin N → Fin c.d → ℝ),
            (∀ i : Fin N, ∑ a : Fin c.d, (u i a) ^ 2 = 1) →
            (∀ i j : Fin N, i ≠ j → (∑ a : Fin c.d, u i a * u j a) ^ 2 ≤ (1 - 1 / (2 * E b.succ)) ^ 2) →
            N ≤ pairCaps b := by
          intro b N u hu_norm hu_ip
          have hbin := hBins b.val b.isLt
          unfold checkDZBinI at hbin
          simp only [Bool.and_eq_true] at hbin
          have hdelChk := hbin.2
          set eHi : Nat := c.eNums.getD (b.val + 1) 0
          have heHi_gt : c.eDen < eHi := by
            have := heNums_lt 0 (b.val + 1) (by omega) (by omega)
            rw [he0] at this; exact this
          have hcos_eq :
              (1 - 1 / (2 * E b.succ)) ^ 2 =
                (((2 * eHi - c.eDen) * (2 * eHi - c.eDen) : Nat) : ℝ) /
                  (((2 * eHi) * (2 * eHi) : Nat) : ℝ) := by
            have heHiR : (0 : ℝ) < (eHi : ℝ) := by exact_mod_cast (by omega : 0 < eHi)
            have hsub : ((2 * eHi - c.eDen : Nat) : ℝ) = 2 * (eHi : ℝ) - (c.eDen : ℝ) := by
              rw [Nat.cast_sub (by omega)]; push_cast; rfl
            have hc1 : 1 - 1 / (2 * E b.succ) = ((2 * eHi - c.eDen : Nat) : ℝ) / (2 * (eHi : ℝ)) := by
              have hEb : E b.succ = (eHi : ℝ) / (c.eDen : ℝ) := by
                dsimp only [E, eHi]; rw [Fin.val_succ]
              rw [hEb, hsub]; field_simp [heHiR.ne', heDenR.ne']
            rw [hc1, div_pow]; push_cast; ring
          have hu_ip' : ∀ i j : Fin N, i ≠ j →
              (∑ a : Fin c.d, u i a * u j a) ^ 2 ≤
                (((2 * eHi - c.eDen) * (2 * eHi - c.eDen) : Nat) : ℝ) /
                  (((2 * eHi) * (2 * eHi) : Nat) : ℝ) := by
            intro i j hij; rw [← hcos_eq]; exact hu_ip i j hij
          exact checkDelsarteAntiI_sound _ hdelChk u hu_norm hu_ip'
        let coeffs : Fin c.a.length → ℝ := fun i =>
          ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
        have hP_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR P u := fun u => by
          rw [← hP_list, (polyEvalR_buildLagNat c.d c.a u).1, polyEvalR_buildLaguerreComb hd1 false c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hQ_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR Q u := fun u => by
          rw [← hQ_list, (polyEvalR_buildLagNat c.d c.a u).2, polyEvalR_buildLaguerreComb hd1 true c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hP0_val : polyEvalR P 0 = (P0 : ℝ) := by
          cases hP : P with
          | nil => simp [P0, hP, polyEvalR]
          | cons a as => simp [P0, hP, polyEvalR]
        have hQ0_val : polyEvalR Q 0 = (Q0 : ℝ) := by
          cases hQ : Q with
          | nil => simp [Q0, hQ, polyEvalR]
          | cons a as => simp [Q0, hQ, polyEvalR]
        have hP0R : 0 < (P0 : ℝ) := by exact_mod_cast hP0_pos
        have hQ0R : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
        let tauM : ℝ := τ0 * E ⟨M, Nat.lt_succ_self M⟩
        have htauM_eq : tauM = ((c.tau0Num * eM : Nat) : ℝ) / (tDen : ℝ) := by
          dsimp only [tauM, τ0, E, tDen]; push_cast; field_simp [htau0DR.ne', heDenR.ne']; ring
        have hP_tail : ∀ u : ℝ, τ0 * E ⟨M, Nat.lt_succ_self M⟩ ≤ u →
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u ≤ 0 := by
          intro u hu; rw [hP_eq u]
          let y : ℝ := (u - tauM) / (c.scP : ℝ)
          have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
          have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
          have hsos := checkSosI_sound _ c.wP hchkP y hy_nn
          rw [polyEvalR_scale, polyEvalR_shiftScaleNat P (c.tau0Num * eM) tDen c.scP htDen y] at hsos
          have hu_eq : (((c.tau0Num * eM : Nat) : ℝ) + (tDen : ℝ) * (c.scP : ℝ) * y) / (tDen : ℝ) = u := by
            dsimp only [y]; rw [htauM_eq]; field_simp [htDenR.ne', hscPR.ne']; ring
          rw [hu_eq] at hsos
          have hdenPow : (0 : ℝ) < (tDen : ℝ) ^ (P.length - 1) := pow_pos htDenR _
          have hneg : 0 ≤ -(polyEvalR P u) := by
            have : 0 ≤ (tDen : ℝ) ^ (P.length - 1) * (-polyEvalR P u) := by
              simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
            exact nonneg_of_mul_nonneg_right this hdenPow
          linarith
        have hQ_ge : ∀ u : ℝ, 0 ≤ u →
            0 ≤ ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
              laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
          intro u hu; rw [hQ_eq u]
          by_cases hu_ge : tauM ≤ u
          · let y : ℝ := (u - tauM) / (c.scQ : ℝ)
            have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
            have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
            have hsos := checkSosI_sound _ c.wQR hchkQR y hy_nn
            rw [polyEvalR_shiftScaleNat Q (c.tau0Num * eM) tDen c.scQ htDen y] at hsos
            have hu_eq : (((c.tau0Num * eM : Nat) : ℝ) + (tDen : ℝ) * (c.scQ : ℝ) * y) / (tDen : ℝ) = u := by
              dsimp only [y]; rw [htauM_eq]; field_simp [htDenR.ne', hscQR.ne']; ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos htDenR _)
          · have hu_lt : u < tauM := not_le.mp hu_ge
            let t : ℝ := u / (tauM - u)
            have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
            have hsos := checkSosI_sound _ c.wQL hchkQL t ht_nn
            rw [polyEvalR_mobiusNat Q (c.tau0Num * eM) tDen htDen ht_nn] at hsos
            have hu_eq : (((c.tau0Num * eM : Nat) : ℝ) * t) / ((tDen : ℝ) * (1 + t)) = u := by
              have h1t : 1 + t ≠ 0 := by linarith
              have h1 : (((c.tau0Num * eM : Nat) : ℝ) * t) / ((tDen : ℝ) * (1 + t)) =
                  tauM * t / (1 + t) := by rw [htauM_eq]; field_simp [htDenR.ne', h1t]
              rw [h1, div_eq_iff h1t]; dsimp only [t]
              have hsub : tauM - u ≠ 0 := by linarith
              field_simp [hsub]; ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos htDenR (by linarith)) _)
        have hP_bin : ∀ (b : Fin M) (u : ℝ), τ0 * E b.castSucc ≤ u → u ≤ τ0 * E b.succ →
            (∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u) *
              Real.exp (-u / 2) ≤ g b := by
          intro b u hlo hhi; rw [hP_eq u]
          have hbin := hBins b.val b.isLt
          unfold checkDZBinI at hbin
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbin
          rcases hbin with ⟨⟨hbinSos, hbinExp⟩, _⟩
          set lo : Nat := c.tau0Num * c.eNums.getD b.val 0
          set hi : Nat := c.tau0Num * c.eNums.getD (b.val + 1) 0
          set gamNum : Nat := c.gamNums.getD b.val 0
          set rNum : Nat := c.rNums.getD b.val 0
          set Hb : List Int := binPolyI P lo tDen gamNum c.gamDen
          have htauLo_eq : τ0 * E b.castSucc = (lo : ℝ) / (tDen : ℝ) := by
            dsimp only [τ0, E, lo, tDen]; rw [Fin.val_castSucc]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
          have htauHi_eq : τ0 * E b.succ = (hi : ℝ) / (tDen : ℝ) := by
            dsimp only [τ0, E, hi, tDen]; rw [Fin.val_succ]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
          have hlo_lt_hi_nat : lo < hi :=
            Nat.mul_lt_mul_of_pos_left (heNums_lt b.val (b.val + 1) (Nat.lt_succ_self _) (by omega)) htau0N
          have hHb_nonneg : 0 ≤ polyEvalR Hb u :=
            checkIntervalNonnegI_sound Hb lo hi tDen (c.wBins.getD b.val ⟨0, [], [], [], []⟩)
              htDen hlo_lt_hi_nat hbinSos u (htauLo_eq ▸ hlo) (htauHi_eq ▸ hhi)
          have hHb_eval :
              polyEvalR Hb u =
                8 * (tDen : ℝ) ^ 2 *
                  ((gamNum : ℝ) * (1 + (u - (lo : ℝ) / (tDen : ℝ)) / 2 +
                      ((u - (lo : ℝ) / (tDen : ℝ)) / 2) ^ 2 / 2) -
                    (c.gamDen : ℝ) * polyEvalR P u) := by
            dsimp only [Hb, binPolyI]
            rw [polyEvalR_add, polyEvalR_scale, polyEvalR_scale]
            simp only [polyEvalR, mul_zero, add_zero]
            push_cast; field_simp [htDenR.ne']; ring
          rw [hHb_eval] at hHb_nonneg
          have hinner :
              (c.gamDen : ℝ) * polyEvalR P u ≤
                (gamNum : ℝ) * (1 + (u - (lo : ℝ) / (tDen : ℝ)) / 2 +
                  ((u - (lo : ℝ) / (tDen : ℝ)) / 2) ^ 2 / 2) := by
            have := nonneg_of_mul_nonneg_right hHb_nonneg (by positivity : (0 : ℝ) < 8 * (tDen : ℝ) ^ 2)
            linarith
          let w : ℝ := (u - (lo : ℝ) / (tDen : ℝ)) / 2
          have hw_nn : 0 ≤ w := by rw [htauLo_eq] at hlo; dsimp only [w]; linarith
          have hquad_le_exp : 1 + w + w ^ 2 / 2 ≤ Real.exp w := by
            have h := Real.sum_le_exp_of_nonneg hw_nn 3
            simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
              pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
              Nat.factorial_two, Nat.cast_ofNat] at h
            linarith
          have hP_le_gam : polyEvalR P u ≤ ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp w := by
            rw [← mul_div_right_comm, le_div_iff₀ hgamDenR]
            have h1 := mul_le_mul_of_nonneg_left hquad_le_exp (Nat.cast_nonneg gamNum)
            change (c.gamDen : ℝ) * polyEvalR P u ≤ (gamNum : ℝ) * (1 + w + w ^ 2 / 2) at hinner
            linarith
          have hPexp_le : polyEvalR P u * Real.exp (-u / 2) ≤
              ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) := by
            calc
              polyEvalR P u * Real.exp (-u / 2)
                  ≤ ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp w * Real.exp (-u / 2) :=
                    mul_le_mul_of_nonneg_right hP_le_gam (Real.exp_pos _).le
              _ = ((gamNum : ℝ) / (c.gamDen : ℝ)) * (Real.exp w * Real.exp (-u / 2)) := by ring
              _ = ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) := by
                    rw [← Real.exp_add]; congr 2; dsimp only [w]; ring
          set xDen : Nat := 2 * tDen * c.expSplit
          have hxDen : 0 < xDen := Nat.mul_pos (Nat.mul_pos (by norm_num) htDen) hexpSplit
          have hexpSpec := expSeriesNumDen_le_exp_fast lo xDen c.expTerms hxDen hexpTerms
          set eN : Nat := (expSeriesNumDen lo xDen c.expTerms).1
          set eD : Nat := (expSeriesNumDen lo xDen c.expTerms).2
          have heD_pos : (0 : ℝ) < (eD : ℝ) := by exact_mod_cast hexpSpec.1
          have hpow_exp : ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit ≤ Real.exp (((lo : ℝ) / (tDen : ℝ)) / 2) := by
            have h1 : ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit ≤ (Real.exp ((lo : ℝ) / (xDen : ℝ))) ^ c.expSplit :=
              pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) heD_pos.le) hexpSpec.2 c.expSplit
            refine h1.trans_eq ?_
            rw [← Real.exp_nat_mul]; congr 1; dsimp only [xDen]
            have hexpSplitR : (c.expSplit : ℝ) ≠ 0 := by exact_mod_cast hexpSplit.ne'
            push_cast; field_simp [htDenR.ne', hexpSplitR]
          have hgam_le_g :
              ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((lo : ℝ) / (tDen : ℝ)) / 2) ≤ g b := by
            dsimp only [g]
            have hcast :
                (gamNum : ℝ) * (c.rDen : ℝ) * (eD : ℝ) ^ c.expSplit ≤
                  (rNum : ℝ) * (c.gamDen : ℝ) * (eN : ℝ) ^ c.expSplit := by
              have h' : ((gamNum * c.rDen * eD ^ c.expSplit : Nat) : ℝ) ≤
                  ((rNum * c.gamDen * eN ^ c.expSplit : Nat) : ℝ) := by exact_mod_cast hbinExp
              push_cast at h'; exact h'
            have hdiv : (gamNum : ℝ) / (c.gamDen : ℝ) ≤
                ((rNum : ℝ) / (c.rDen : ℝ)) * ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit := by
              rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hgamDenR (mul_pos hrDenR (pow_pos heD_pos _))]
              linarith
            have hmul := mul_le_mul_of_nonneg_right
              (hdiv.trans (mul_le_mul_of_nonneg_left hpow_exp (div_nonneg (Nat.cast_nonneg _) hrDenR.le)))
              (Real.exp_pos (-((lo : ℝ) / (tDen : ℝ)) / 2)).le
            refine hmul.trans_eq ?_
            rw [mul_assoc, ← Real.exp_add]
            have : ((lo : ℝ) / (tDen : ℝ)) / 2 + -((lo : ℝ) / (tDen : ℝ)) / 2 = 0 := by ring
            rw [this, Real.exp_zero, mul_one]
          exact hPexp_le.trans hgam_le_g
        have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
        obtain ⟨v, hv_ne, hv_le⟩ := delsarte_zubrilina_upperTriangular hd2 R hR_upper' hdiag coeffs hτ0_pos
          hMpos E hE0 hE_mono hEM_le g hg_nn hg_anti pairCaps hpairCap
          (by rw [hP_eq, hP0_val]; exact hP0R)
          (by rw [hQ_eq, hQ0_val]; exact hQ0R)
          hQ_ge hP_bin hP_tail
        rw [hP_eq 0, hQ_eq 0, hP0_val, hQ0_val] at hv_le
        have hprimal_eq : primalSq R v 0 =
            ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
          unfold primalSq
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; simp only [Pi.zero_apply, add_zero]
          exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
            have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
            rw [hR_upper' i j hij, zero_mul]).symm
        set kappaNum : Nat := sumRange M fun b =>
          (c.rNums.getD b 0 - c.rNums.getD (b + 1) 0) * c.pairCaps.getD b 0
        set pEff : Nat := P0.toNat * c.rDen + 2 * kappaNum
        set qEff : Nat := Q0.toNat * c.rDen
        have hkap_eq :
            (∑ b : Fin M, (g b - gExt g (b.val + 1)) * (pairCaps b : ℝ)) =
              (kappaNum : ℝ) / (c.rDen : ℝ) := by
          dsimp only [kappaNum, pairCaps]
          rw [sumRange_eq_fast, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ => by rw [hg_diff_eq b]; push_cast; ring
        have hP0_toNat : ((P0.toNat : Nat) : ℝ) = (P0 : ℝ) := by
          have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le
          exact_mod_cast this
        have hQ0_toNat : ((Q0.toNat : Nat) : ℝ) = (Q0 : ℝ) := by
          have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le
          exact_mod_cast this
        have hratio_eq :
            ((P0 : ℝ) + 2 * ∑ b : Fin M, (g b - gExt g (b.val + 1)) * (pairCaps b : ℝ)) / (Q0 : ℝ) =
              (pEff : ℝ) / (qEff : ℝ) := by
          rw [hkap_eq]; dsimp only [pEff, qEff]; push_cast; rw [hP0_toNat, hQ0_toNat]
          field_simp [hrDenR.ne', hQ0R.ne']
        have hqEff_pos : (0 : ℝ) < (qEff : ℝ) := by
          dsimp only [qEff]; push_cast; rw [hQ0_toNat]; exact mul_pos hQ0R hrDenR
        have hconst_le :
            (τ0 / (2 * Real.pi)) *
              (((P0 : ℝ) + 2 * ∑ b : Fin M, (g b - gExt g (b.val + 1)) * (pairCaps b : ℝ)) /
                (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
            (gNum : ℝ) / (gDen : ℝ) := by
          rw [hratio_eq]
          have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by have := pi_gt_dz_fast; linarith
          have htau0_pi_le : τ0 / (2 * Real.pi) ≤
              ((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926) := by
            dsimp only [τ0]
            have h1 : (c.tau0Num : ℝ) / (c.tau0Den : ℝ) / (2 * Real.pi) ≤
                (c.tau0Num : ℝ) / (c.tau0Den : ℝ) / ((31415926 : ℝ) / 5000000) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
            refine h1.trans_eq ?_; field_simp [htau0DR.ne']
          have hnatR :
              (c.tau0Num : ℝ) ^ c.d * (5000000 : ℝ) ^ c.d * (pEff : ℝ) ^ 2 * (gDen : ℝ) ^ c.d ≤
              (c.tau0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d * (qEff : ℝ) ^ 2 * (gNum : ℝ) ^ c.d := by
            have hcast :
                ((c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d : Nat) : ℝ) ≤
                ((c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gNum ^ c.d : Nat) : ℝ) := by
              exact_mod_cast hMeta
            push_cast at hcast; exact hcast
          have hpow_le :
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d ≤
              ((gNum : ℝ) / (gDen : ℝ)) ^ c.d := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
            have hdR : (c.d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd0)
            have hexp : (2 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 2 := by field_simp [hdR]
            rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
            rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
            have hden1 : (0 : ℝ) < (c.tau0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d := by positivity
            have hden2 : (0 : ℝ) < (qEff : ℝ) ^ 2 := by positivity
            have hden3 : (0 : ℝ) < (gDen : ℝ) ^ c.d := by positivity
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
            linarith
          have hstep1 :
              (τ0 / (2 * Real.pi)) * ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926)) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) :=
            mul_le_mul_of_nonneg_right htau0_pi_le (by positivity)
          have hstep2 :
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926)) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
              (gNum : ℝ) / (gDen : ℝ) := by
            by_contra hgt; push Not at hgt
            have := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hd0)
            linarith
          exact hstep1.trans hstep2
        have hdet_nn : 0 ≤ (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) :=
          Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _
        refine ⟨v, hv_ne, ?_⟩
        rw [← hprimal_eq]
        exact hv_le.trans (mul_le_mul_of_nonneg_right hconst_le hdet_nn)
      · simp at hMeta
    · simp at hMeta
  · simp at hMeta

/-- Reduced-denominator single-bin checker (`binLo / binDen = τ₀ E_b`, `binHi / binDen = τ₀ E_{b+1}`),
avoiding `tDen^N` integer blowup inside `polyMobiusIntervalI` on high-degree certificates. -/
def checkDZBinFastI (c : DelsarteZubCertI) (P : List Int) (b binLo binHi binDen : Nat) : Bool :=
  let tDen := c.tau0Den * c.eDen
  let eLo := c.eNums.getD b 0
  let eHi := c.eNums.getD (b + 1) 0
  if decide (0 < binDen) &&
     (binLo * tDen == c.tau0Num * eLo * binDen) &&
     (binHi * tDen == c.tau0Num * eHi * binDen) then
    let gamNum := c.gamNums.getD b 0
    let rNum := c.rNums.getD b 0
    let Hb := binPolyI P binLo binDen gamNum c.gamDen
    let w := c.wBins.getD b ⟨0, [], [], [], []⟩
    let binOk :=
      if w.M == 0 then checkIntervalNonnegNat Hb binLo binHi binDen
      else checkSosI (polyMobiusIntervalI Hb binLo binHi binDen) w
    let (eN, eD) := expSeriesNumDen binLo (2 * binDen * c.expSplit) c.expTerms
    let cNum := 2 * eHi - c.eDen
    let cDen := 2 * eHi
    let dcert := c.delsarteCerts.getD b ⟨[], ⟨0, [], [], [], []⟩⟩
    let pairCap := c.pairCaps.getD b 0
    binOk &&
    decide (gamNum * c.rDen * eD ^ c.expSplit ≤ rNum * c.gamDen * eN ^ c.expSplit) &&
    checkDelsarteAntiI c.d (cNum * cNum) (cDen * cDen) pairCap dcert
  else false

/-- **Reduced-Denominator Fast Pure-`Nat` Master Soundness Theorem (`GDZ-Lat`, `K ≤ 135`)**:
accepts reduced `(tauMNum, tauMDen)` (e.g., `75 / 1` instead of `4791960 / 64000`) for
`polyShiftScaleNat` / `polyMobiusNat` and reduced `(binLo, binHi, binDen)` per bin, cutting
Lean kernel `decide` time by `100×` while keeping identical mathematical soundness. -/
theorem checkDelsarteZubCertFastReducedI_sound (c : DelsarteZubCertI) (P Q : List Int)
    (gNum gDen tauMNum tauMDen : Nat)
    (hlag : checkLagPairFast c.d c.a P Q = true)
    (hMeta : checkDZMetaI c (P.headD 0) (Q.headD 0) gNum gDen = true)
    (htauM : (decide (0 < tauMDen) &&
      (tauMNum * (c.tau0Den * c.eDen) == c.tau0Num * c.eNums.getD c.gamNums.length 0 * tauMDen)) = true)
    (hchkP : checkSosI (polyScaleI (-1) (polyShiftScaleNat P tauMNum tauMDen c.scP)) c.wP = true)
    (hchkQR : checkSosI (polyShiftScaleNat Q tauMNum tauMDen c.scQ) c.wQR = true)
    (hchkQL : checkSosOrNonnegI (polyMobiusNat Q tauMNum tauMDen) c.wQL = true)
    (hBins : ∀ b, b < c.gamNums.length →
      ∃ binLo binHi binDen, checkDZBinFastI c P b binLo binHi binDen = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  unfold checkDZMetaI at hMeta
  simp only [] at hMeta
  set M := c.gamNums.length
  split at hMeta
  · rename_i hshape
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hshape
    rcases hshape with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd2, htau0N⟩, htau0D⟩, heDen⟩, hMpos⟩,
        heNumsLen⟩, hrNumsLen⟩, hwBinsLen⟩, hpairCapsLen⟩, hdCertsLen⟩,
        hscP⟩, hscQ⟩, hgamDen⟩, hrDen⟩, hgDen⟩, hexpSplit⟩, hexpTerms⟩, haLen⟩
    have hd1 : 1 ≤ c.d := by omega
    have hd0 : 0 < c.d := by omega
    set eM := c.eNums.getD M 0
    split at hMeta
    · rename_i hpart
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart
      rcases hpart with ⟨⟨⟨he0, heM_le2⟩, heInc⟩, hrAnti⟩
      set P0 := P.headD 0
      set Q0 := Q.headD 0
      split at hMeta
      · rename_i hPQ0
        simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hPQ0 hMeta htauM
        rcases hPQ0 with ⟨hP0_pos, hQ0_pos⟩
        rcases htauM with ⟨htauMDen_pos, htauM_mul⟩
        simp only [checkLagPairFast, Bool.and_eq_true, beq_iff_eq] at hlag
        rcases hlag with ⟨hP_list, hQ_list⟩
        have htau0DR : (0 : ℝ) < (c.tau0Den : ℝ) := by exact_mod_cast htau0D
        have heDenR : (0 : ℝ) < (c.eDen : ℝ) := by exact_mod_cast heDen
        have hrDenR : (0 : ℝ) < (c.rDen : ℝ) := by exact_mod_cast hrDen
        have hgamDenR : (0 : ℝ) < (c.gamDen : ℝ) := by exact_mod_cast hgamDen
        set tDen : Nat := c.tau0Den * c.eDen
        have htDen : 0 < tDen := Nat.mul_pos htau0D heDen
        have htDenR : (0 : ℝ) < (tDen : ℝ) := by exact_mod_cast htDen
        have htauMDenR : (0 : ℝ) < (tauMDen : ℝ) := by exact_mod_cast htauMDen_pos
        let τ0 : ℝ := (c.tau0Num : ℝ) / (c.tau0Den : ℝ)
        have hτ0_pos : 0 < τ0 := div_pos (by exact_mod_cast htau0N) htau0DR
        let E : Fin (M + 1) → ℝ := fun k => (c.eNums.getD k.val 0 : ℝ) / (c.eDen : ℝ)
        have heNums_lt : ∀ i j : Nat, i < j → j < M + 1 →
            c.eNums.getD i 0 < c.eNums.getD j 0 := by
          intro i j hij hj
          induction j with
          | zero => omega
          | succ j ih =>
            have hstep := isStrictlyInc_step_fast c.eNums heInc j (by omega)
            by_cases h : i = j
            · subst h; exact hstep
            · exact (ih (by omega) (by omega)).trans hstep
        have hE_mono : StrictMono E := by
          intro i j hij; dsimp only [E]
          exact div_lt_div_of_pos_right (by exact_mod_cast heNums_lt i.val j.val hij j.isLt) heDenR
        have hE0 : E ⟨0, Nat.zero_lt_succ M⟩ = 1 := by
          dsimp only [E]; rw [he0, div_self heDenR.ne']
        have hEM_le : E ⟨M, Nat.lt_succ_self M⟩ ≤ 2 := by
          dsimp only [E]; rw [div_le_iff₀ heDenR]
          have : (eM : ℝ) ≤ ((2 * c.eDen : Nat) : ℝ) := by exact_mod_cast heM_le2
          push_cast at this; linarith
        let g : Fin M → ℝ := fun b => (c.rNums.getD b.val 0 : ℝ) / (c.rDen : ℝ)
        have hg_nn : ∀ b : Fin M, 0 ≤ g b := fun b => div_nonneg (Nat.cast_nonneg _) hrDenR.le
        have hg_anti : ∀ b₁ b₂ : Fin M, b₁ ≤ b₂ → g b₂ ≤ g b₁ := by
          intro b₁ b₂ hle; dsimp only [g]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast isAntitoneList_le_fast hrAnti hle (by omega)) hrDenR.le
        have hg_diff_eq : ∀ b : Fin M,
            g b - gExt g (b.val + 1) =
              ((c.rNums.getD b.val 0 - c.rNums.getD (b.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
          intro b; dsimp only [g, gExt]
          split_ifs with hlt
          · have hstep : c.rNums.getD (b.val + 1) 0 ≤ c.rNums.getD b.val 0 :=
              isAntitoneList_le_fast hrAnti (Nat.le_succ b.val) (by omega)
            rw [Nat.cast_sub hstep, sub_div]
          · have h0 : c.rNums.getD (b.val + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [h0, Nat.sub_zero, sub_zero]
        let pairCaps : Fin M → Nat := fun b => c.pairCaps.getD b.val 0
        have hpairCap : ∀ (b : Fin M) (N : Nat) (u : Fin N → Fin c.d → ℝ),
            (∀ i : Fin N, ∑ a : Fin c.d, (u i a) ^ 2 = 1) →
            (∀ i j : Fin N, i ≠ j → (∑ a : Fin c.d, u i a * u j a) ^ 2 ≤ (1 - 1 / (2 * E b.succ)) ^ 2) →
            N ≤ pairCaps b := by
          intro b N u hu_norm hu_ip
          obtain ⟨binLo, binHi, binDen, hbin⟩ := hBins b.val b.isLt
          unfold checkDZBinFastI at hbin
          simp only [] at hbin
          split at hbin
          · simp only [Bool.and_eq_true] at hbin
            have hdelChk := hbin.2
            set eHi : Nat := c.eNums.getD (b.val + 1) 0
            have heHi_gt : c.eDen < eHi := by
              have := heNums_lt 0 (b.val + 1) (by omega) (by omega)
              rw [he0] at this; exact this
            have hcos_eq :
                (1 - 1 / (2 * E b.succ)) ^ 2 =
                  (((2 * eHi - c.eDen) * (2 * eHi - c.eDen) : Nat) : ℝ) /
                    (((2 * eHi) * (2 * eHi) : Nat) : ℝ) := by
              have heHiR : (0 : ℝ) < (eHi : ℝ) := by exact_mod_cast (by omega : 0 < eHi)
              have hsub : ((2 * eHi - c.eDen : Nat) : ℝ) = 2 * (eHi : ℝ) - (c.eDen : ℝ) := by
                rw [Nat.cast_sub (by omega)]; push_cast; rfl
              have hc1 : 1 - 1 / (2 * E b.succ) = ((2 * eHi - c.eDen : Nat) : ℝ) / (2 * (eHi : ℝ)) := by
                have hEb : E b.succ = (eHi : ℝ) / (c.eDen : ℝ) := by
                  dsimp only [E, eHi]; rw [Fin.val_succ]
                rw [hEb, hsub]; field_simp [heHiR.ne', heDenR.ne']
              rw [hc1, div_pow]; push_cast; ring
            have hu_ip' : ∀ i j : Fin N, i ≠ j →
                (∑ a : Fin c.d, u i a * u j a) ^ 2 ≤
                  (((2 * eHi - c.eDen) * (2 * eHi - c.eDen) : Nat) : ℝ) /
                    (((2 * eHi) * (2 * eHi) : Nat) : ℝ) := by
              intro i j hij; rw [← hcos_eq]; exact hu_ip i j hij
            exact checkDelsarteAntiI_sound _ hdelChk u hu_norm hu_ip'
          · simp at hbin
        let coeffs : Fin c.a.length → ℝ := fun i =>
          ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
        have hP_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR P u := fun u => by
          rw [← hP_list, (polyEvalR_buildLagNat c.d c.a u).1, polyEvalR_buildLaguerreComb hd1 false c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hQ_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR Q u := fun u => by
          rw [← hQ_list, (polyEvalR_buildLagNat c.d c.a u).2, polyEvalR_buildLaguerreComb hd1 true c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hP0_val : polyEvalR P 0 = (P0 : ℝ) := by
          cases hP : P with
          | nil => simp [P0, hP, polyEvalR]
          | cons a as => simp [P0, hP, polyEvalR]
        have hQ0_val : polyEvalR Q 0 = (Q0 : ℝ) := by
          cases hQ : Q with
          | nil => simp [Q0, hQ, polyEvalR]
          | cons a as => simp [Q0, hQ, polyEvalR]
        have hP0R : 0 < (P0 : ℝ) := by exact_mod_cast hP0_pos
        have hQ0R : 0 < (Q0 : ℝ) := by exact_mod_cast hQ0_pos
        let tauM : ℝ := τ0 * E ⟨M, Nat.lt_succ_self M⟩
        have htauM_eq : tauM = (tauMNum : ℝ) / (tauMDen : ℝ) := by
          have h1 : tauM = ((c.tau0Num * eM : Nat) : ℝ) / (tDen : ℝ) := by
            dsimp only [tauM, τ0, E, tDen]; push_cast; field_simp [htau0DR.ne', heDenR.ne']; ring
          rw [h1, div_eq_div_iff htDenR.ne' htauMDenR.ne']
          have hmR : ((tauMNum * (c.tau0Den * c.eDen) : Nat) : ℝ) =
              ((c.tau0Num * eM * tauMDen : Nat) : ℝ) := by exact_mod_cast htauM_mul
          dsimp only [tDen]
          push_cast at hmR ⊢; linarith
        have hP_tail : ∀ u : ℝ, τ0 * E ⟨M, Nat.lt_succ_self M⟩ ≤ u →
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u ≤ 0 := by
          intro u hu; rw [hP_eq u]
          let y : ℝ := (u - tauM) / (c.scP : ℝ)
          have hscPR : (0 : ℝ) < (c.scP : ℝ) := by exact_mod_cast hscP
          have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscPR.le
          have hsos := checkSosI_sound _ c.wP hchkP y hy_nn
          rw [polyEvalR_scale, polyEvalR_shiftScaleNat P tauMNum tauMDen c.scP htauMDen_pos y] at hsos
          have hu_eq : ((tauMNum : ℝ) + (tauMDen : ℝ) * (c.scP : ℝ) * y) / (tauMDen : ℝ) = u := by
            dsimp only [y]; rw [htauM_eq]; field_simp [htauMDenR.ne', hscPR.ne']; ring
          rw [hu_eq] at hsos
          have hdenPow : (0 : ℝ) < (tauMDen : ℝ) ^ (P.length - 1) := pow_pos htauMDenR _
          have hneg : 0 ≤ -(polyEvalR P u) := by
            have : 0 ≤ (tauMDen : ℝ) ^ (P.length - 1) * (-polyEvalR P u) := by
              simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
            exact nonneg_of_mul_nonneg_right this hdenPow
          linarith
        have hQ_ge : ∀ u : ℝ, 0 ≤ u →
            0 ≤ ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k *
              laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u := by
          intro u hu; rw [hQ_eq u]
          by_cases hu_ge : tauM ≤ u
          · let y : ℝ := (u - tauM) / (c.scQ : ℝ)
            have hscQR : (0 : ℝ) < (c.scQ : ℝ) := by exact_mod_cast hscQ
            have hy_nn : 0 ≤ y := div_nonneg (by linarith) hscQR.le
            have hsos := checkSosI_sound _ c.wQR hchkQR y hy_nn
            rw [polyEvalR_shiftScaleNat Q tauMNum tauMDen c.scQ htauMDen_pos y] at hsos
            have hu_eq : ((tauMNum : ℝ) + (tauMDen : ℝ) * (c.scQ : ℝ) * y) / (tauMDen : ℝ) = u := by
              dsimp only [y]; rw [htauM_eq]; field_simp [htauMDenR.ne', hscQR.ne']; ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos htauMDenR _)
          · have hu_lt : u < tauM := not_le.mp hu_ge
            let t : ℝ := u / (tauM - u)
            have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
            have hsos := checkSosOrNonnegI_sound _ c.wQL hchkQL t ht_nn
            rw [polyEvalR_mobiusNat Q tauMNum tauMDen htauMDen_pos ht_nn] at hsos
            have hu_eq : ((tauMNum : ℝ) * t) / ((tauMDen : ℝ) * (1 + t)) = u := by
              have h1t : 1 + t ≠ 0 := by linarith
              have h1 : ((tauMNum : ℝ) * t) / ((tauMDen : ℝ) * (1 + t)) =
                  tauM * t / (1 + t) := by rw [htauM_eq]; field_simp [htauMDenR.ne', h1t]
              rw [h1, div_eq_iff h1t]; dsimp only [t]
              have hsub : tauM - u ≠ 0 := by linarith
              field_simp [hsub]; ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos htauMDenR (by linarith)) _)
        have hP_bin : ∀ (b : Fin M) (u : ℝ), τ0 * E b.castSucc ≤ u → u ≤ τ0 * E b.succ →
            (∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u) *
              Real.exp (-u / 2) ≤ g b := by
          intro b u hlo hhi; rw [hP_eq u]
          obtain ⟨binLo, binHi, binDen, hbin⟩ := hBins b.val b.isLt
          unfold checkDZBinFastI at hbin
          simp only [] at hbin
          split at hbin
          · rename_i hred
            simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hred hbin
            rcases hred with ⟨⟨hbinDen_pos, hlo_mul⟩, hhi_mul⟩
            rcases hbin with ⟨⟨hbinSos, hbinExp⟩, _⟩
            have hbinDenR : (0 : ℝ) < (binDen : ℝ) := by exact_mod_cast hbinDen_pos
            set gamNum : Nat := c.gamNums.getD b.val 0
            set rNum : Nat := c.rNums.getD b.val 0
            set Hb : List Int := binPolyI P binLo binDen gamNum c.gamDen
            have htauLo_eq : τ0 * E b.castSucc = (binLo : ℝ) / (binDen : ℝ) := by
              have h1 : τ0 * E b.castSucc = ((c.tau0Num * c.eNums.getD b.val 0 : Nat) : ℝ) / (tDen : ℝ) := by
                dsimp only [τ0, E, tDen]; rw [Fin.val_castSucc]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
              rw [h1, div_eq_div_iff htDenR.ne' hbinDenR.ne']
              have hmR : ((binLo * (c.tau0Den * c.eDen) : Nat) : ℝ) =
                  ((c.tau0Num * c.eNums.getD b.val 0 * binDen : Nat) : ℝ) := by exact_mod_cast hlo_mul
              dsimp only [tDen]; push_cast at hmR ⊢; linarith
            have htauHi_eq : τ0 * E b.succ = (binHi : ℝ) / (binDen : ℝ) := by
              have h1 : τ0 * E b.succ = ((c.tau0Num * c.eNums.getD (b.val + 1) 0 : Nat) : ℝ) / (tDen : ℝ) := by
                dsimp only [τ0, E, tDen]; rw [Fin.val_succ]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
              rw [h1, div_eq_div_iff htDenR.ne' hbinDenR.ne']
              have hmR : ((binHi * (c.tau0Den * c.eDen) : Nat) : ℝ) =
                  ((c.tau0Num * c.eNums.getD (b.val + 1) 0 * binDen : Nat) : ℝ) := by exact_mod_cast hhi_mul
              dsimp only [tDen]; push_cast at hmR ⊢; linarith
            have hlo_lt_hi_nat : binLo < binHi := by
              have h1 : c.tau0Num * c.eNums.getD b.val 0 * binDen <
                  c.tau0Num * c.eNums.getD (b.val + 1) 0 * binDen :=
                Nat.mul_lt_mul_of_pos_right
                  (Nat.mul_lt_mul_of_pos_left (heNums_lt b.val (b.val + 1) (Nat.lt_succ_self _) (by omega)) htau0N)
                  hbinDen_pos
              rw [← hlo_mul, ← hhi_mul] at h1
              exact Nat.lt_of_mul_lt_mul_right h1
            have hHb_nonneg : 0 ≤ polyEvalR Hb u := by
              split at hbinSos
              · exact checkIntervalNonnegNat_sound Hb binLo binHi binDen hbinDen_pos hlo_lt_hi_nat
                  hbinSos u (htauLo_eq ▸ hlo) (htauHi_eq ▸ hhi)
              · exact checkIntervalNonnegI_sound Hb binLo binHi binDen
                  (c.wBins.getD b.val ⟨0, [], [], [], []⟩)
                  hbinDen_pos hlo_lt_hi_nat hbinSos u (htauLo_eq ▸ hlo) (htauHi_eq ▸ hhi)
            have hHb_eval :
                polyEvalR Hb u =
                  8 * (binDen : ℝ) ^ 2 *
                    ((gamNum : ℝ) * (1 + (u - (binLo : ℝ) / (binDen : ℝ)) / 2 +
                        ((u - (binLo : ℝ) / (binDen : ℝ)) / 2) ^ 2 / 2) -
                      (c.gamDen : ℝ) * polyEvalR P u) := by
              dsimp only [Hb, binPolyI]
              rw [polyEvalR_add, polyEvalR_scale, polyEvalR_scale]
              simp only [polyEvalR, mul_zero, add_zero]
              push_cast; field_simp [hbinDenR.ne']; ring
            rw [hHb_eval] at hHb_nonneg
            have hinner :
                (c.gamDen : ℝ) * polyEvalR P u ≤
                  (gamNum : ℝ) * (1 + (u - (binLo : ℝ) / (binDen : ℝ)) / 2 +
                    ((u - (binLo : ℝ) / (binDen : ℝ)) / 2) ^ 2 / 2) := by
              have := nonneg_of_mul_nonneg_right hHb_nonneg (by positivity : (0 : ℝ) < 8 * (binDen : ℝ) ^ 2)
              linarith
            let w : ℝ := (u - (binLo : ℝ) / (binDen : ℝ)) / 2
            have hw_nn : 0 ≤ w := by rw [htauLo_eq] at hlo; dsimp only [w]; linarith
            have hquad_le_exp : 1 + w + w ^ 2 / 2 ≤ Real.exp w := by
              have h := Real.sum_le_exp_of_nonneg hw_nn 3
              simp only [Finset.sum_range_succ, Finset.range_zero, Finset.sum_empty, zero_add,
                pow_zero, Nat.factorial_zero, Nat.cast_one, div_one, pow_one, Nat.factorial_one,
                Nat.factorial_two, Nat.cast_ofNat] at h
              linarith
            have hP_le_gam : polyEvalR P u ≤ ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp w := by
              rw [← mul_div_right_comm, le_div_iff₀ hgamDenR]
              have h1 := mul_le_mul_of_nonneg_left hquad_le_exp (Nat.cast_nonneg gamNum)
              change (c.gamDen : ℝ) * polyEvalR P u ≤ (gamNum : ℝ) * (1 + w + w ^ 2 / 2) at hinner
              linarith
            have hPexp_le : polyEvalR P u * Real.exp (-u / 2) ≤
                ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((binLo : ℝ) / (binDen : ℝ)) / 2) := by
              calc
                polyEvalR P u * Real.exp (-u / 2)
                    ≤ ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp w * Real.exp (-u / 2) :=
                      mul_le_mul_of_nonneg_right hP_le_gam (Real.exp_pos _).le
                _ = ((gamNum : ℝ) / (c.gamDen : ℝ)) * (Real.exp w * Real.exp (-u / 2)) := by ring
                _ = ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((binLo : ℝ) / (binDen : ℝ)) / 2) := by
                      rw [← Real.exp_add]; congr 2; dsimp only [w]; ring
            set xDen : Nat := 2 * binDen * c.expSplit
            have hxDen : 0 < xDen := Nat.mul_pos (Nat.mul_pos (by norm_num) hbinDen_pos) hexpSplit
            have hexpSpec := expSeriesNumDen_le_exp_fast binLo xDen c.expTerms hxDen hexpTerms
            set eN : Nat := (expSeriesNumDen binLo xDen c.expTerms).1
            set eD : Nat := (expSeriesNumDen binLo xDen c.expTerms).2
            have heD_pos : (0 : ℝ) < (eD : ℝ) := by exact_mod_cast hexpSpec.1
            have hpow_exp : ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit ≤ Real.exp (((binLo : ℝ) / (binDen : ℝ)) / 2) := by
              have h1 : ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit ≤ (Real.exp ((binLo : ℝ) / (xDen : ℝ))) ^ c.expSplit :=
                pow_le_pow_left₀ (div_nonneg (Nat.cast_nonneg _) heD_pos.le) hexpSpec.2 c.expSplit
              refine h1.trans_eq ?_
              rw [← Real.exp_nat_mul]; congr 1; dsimp only [xDen]
              have hexpSplitR : (c.expSplit : ℝ) ≠ 0 := by exact_mod_cast hexpSplit.ne'
              push_cast; field_simp [hbinDenR.ne', hexpSplitR]
            have hgam_le_g :
                ((gamNum : ℝ) / (c.gamDen : ℝ)) * Real.exp (-((binLo : ℝ) / (binDen : ℝ)) / 2) ≤ g b := by
              dsimp only [g]
              have hcast :
                  (gamNum : ℝ) * (c.rDen : ℝ) * (eD : ℝ) ^ c.expSplit ≤
                    (rNum : ℝ) * (c.gamDen : ℝ) * (eN : ℝ) ^ c.expSplit := by
                have h' : ((gamNum * c.rDen * eD ^ c.expSplit : Nat) : ℝ) ≤
                    ((rNum * c.gamDen * eN ^ c.expSplit : Nat) : ℝ) := by exact_mod_cast hbinExp
                push_cast at h'; exact h'
              have hdiv : (gamNum : ℝ) / (c.gamDen : ℝ) ≤
                  ((rNum : ℝ) / (c.rDen : ℝ)) * ((eN : ℝ) / (eD : ℝ)) ^ c.expSplit := by
                rw [div_pow, div_mul_div_comm, div_le_div_iff₀ hgamDenR (mul_pos hrDenR (pow_pos heD_pos _))]
                linarith
              have hmul := mul_le_mul_of_nonneg_right
                (hdiv.trans (mul_le_mul_of_nonneg_left hpow_exp (div_nonneg (Nat.cast_nonneg _) hrDenR.le)))
                (Real.exp_pos (-((binLo : ℝ) / (binDen : ℝ)) / 2)).le
              refine hmul.trans_eq ?_
              rw [mul_assoc, ← Real.exp_add]
              have : ((binLo : ℝ) / (binDen : ℝ)) / 2 + -((binLo : ℝ) / (binDen : ℝ)) / 2 = 0 := by ring
              rw [this, Real.exp_zero, mul_one]
            exact hPexp_le.trans hgam_le_g
          · simp at hbin
        have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
        obtain ⟨v, hv_ne, hv_le⟩ := delsarte_zubrilina_upperTriangular hd2 R hR_upper' hdiag coeffs hτ0_pos
          hMpos E hE0 hE_mono hEM_le g hg_nn hg_anti pairCaps hpairCap
          (by rw [hP_eq, hP0_val]; exact hP0R)
          (by rw [hQ_eq, hQ0_val]; exact hQ0R)
          hQ_ge hP_bin hP_tail
        rw [hP_eq 0, hQ_eq 0, hP0_val, hQ0_val] at hv_le
        have hprimal_eq : primalSq R v 0 =
            ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 := by
          unfold primalSq
          refine Finset.sum_congr rfl fun i _ => ?_
          congr 1; simp only [Pi.zero_apply, add_zero]
          exact (Finset.sum_subset (Finset.subset_univ (Finset.Ici i)) fun j _ hj => by
            have hij : j < i := not_le.mp (by simpa [Finset.mem_Ici] using hj)
            rw [hR_upper' i j hij, zero_mul]).symm
        set kappaNum : Nat := sumRange M fun b =>
          (c.rNums.getD b 0 - c.rNums.getD (b + 1) 0) * c.pairCaps.getD b 0
        set pEff : Nat := P0.toNat * c.rDen + 2 * kappaNum
        set qEff : Nat := Q0.toNat * c.rDen
        have hkap_eq :
            (∑ b : Fin M, (g b - gExt g (b.val + 1)) * (pairCaps b : ℝ)) =
              (kappaNum : ℝ) / (c.rDen : ℝ) := by
          dsimp only [kappaNum, pairCaps]
          rw [sumRange_eq_fast, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun b _ => by rw [hg_diff_eq b]; push_cast; ring
        have hP0_toNat : ((P0.toNat : Nat) : ℝ) = (P0 : ℝ) := by
          have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le
          exact_mod_cast this
        have hQ0_toNat : ((Q0.toNat : Nat) : ℝ) = (Q0 : ℝ) := by
          have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le
          exact_mod_cast this
        have hratio_eq :
            ((P0 : ℝ) + 2 * ∑ b : Fin M, (g b - gExt g (b.val + 1)) * (pairCaps b : ℝ)) / (Q0 : ℝ) =
              (pEff : ℝ) / (qEff : ℝ) := by
          rw [hkap_eq]; dsimp only [pEff, qEff]; push_cast; rw [hP0_toNat, hQ0_toNat]
          field_simp [hrDenR.ne', hQ0R.ne']
        have hqEff_pos : (0 : ℝ) < (qEff : ℝ) := by
          dsimp only [qEff]; push_cast; rw [hQ0_toNat]; exact mul_pos hQ0R hrDenR
        have hconst_le :
            (τ0 / (2 * Real.pi)) *
              (((P0 : ℝ) + 2 * ∑ b : Fin M, (g b - gExt g (b.val + 1)) * (pairCaps b : ℝ)) /
                (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
            (gNum : ℝ) / (gDen : ℝ) := by
          rw [hratio_eq]
          have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by have := pi_gt_dz_fast; linarith
          have htau0_pi_le : τ0 / (2 * Real.pi) ≤
              ((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926) := by
            dsimp only [τ0]
            have h1 : (c.tau0Num : ℝ) / (c.tau0Den : ℝ) / (2 * Real.pi) ≤
                (c.tau0Num : ℝ) / (c.tau0Den : ℝ) / ((31415926 : ℝ) / 5000000) :=
              div_le_div_of_nonneg_left (by positivity) (by norm_num) hpi2.le
            refine h1.trans_eq ?_; field_simp [htau0DR.ne']
          have hnatR :
              (c.tau0Num : ℝ) ^ c.d * (5000000 : ℝ) ^ c.d * (pEff : ℝ) ^ 2 * (gDen : ℝ) ^ c.d ≤
              (c.tau0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d * (qEff : ℝ) ^ 2 * (gNum : ℝ) ^ c.d := by
            have hcast :
                ((c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d : Nat) : ℝ) ≤
                ((c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gNum ^ c.d : Nat) : ℝ) := by
              exact_mod_cast hMeta
            push_cast at hcast; exact hcast
          have hpow_le :
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ))) ^ c.d ≤
              ((gNum : ℝ) / (gDen : ℝ)) ^ c.d := by
            rw [mul_pow, ← Real.rpow_natCast (_ ^ _), ← Real.rpow_mul (by positivity)]
            have hdR : (c.d : ℝ) ≠ 0 := by exact_mod_cast (Nat.ne_of_gt hd0)
            have hexp : (2 : ℝ) / (c.d : ℝ) * (c.d : ℝ) = 2 := by field_simp [hdR]
            rw [hexp, show (2 : ℝ) = ((2 : Nat) : ℝ) by norm_num, Real.rpow_natCast]
            rw [div_pow, div_pow, div_pow, mul_pow, mul_pow]
            have hden1 : (0 : ℝ) < (c.tau0Den : ℝ) ^ c.d * (31415926 : ℝ) ^ c.d := by positivity
            have hden2 : (0 : ℝ) < (qEff : ℝ) ^ 2 := by positivity
            have hden3 : (0 : ℝ) < (gDen : ℝ) ^ c.d := by positivity
            rw [div_mul_div_comm, div_le_div_iff₀ (mul_pos hden1 hden2) hden3]
            linarith
          have hstep1 :
              (τ0 / (2 * Real.pi)) * ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926)) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) :=
            mul_le_mul_of_nonneg_right htau0_pi_le (by positivity)
          have hstep2 :
              (((c.tau0Num : ℝ) * 5000000) / ((c.tau0Den : ℝ) * 31415926)) *
                ((pEff : ℝ) / (qEff : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
              (gNum : ℝ) / (gDen : ℝ) := by
            by_contra hgt; push Not at hgt
            have := pow_lt_pow_left₀ hgt (by positivity) (Nat.ne_of_gt hd0)
            linarith
          exact hstep1.trans hstep2
        have hdet_nn : 0 ≤ (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) :=
          Real.rpow_nonneg (Finset.prod_nonneg fun _ _ => sq_nonneg _) _
        refine ⟨v, hv_ne, ?_⟩
        rw [← hprimal_eq]
        exact hv_le.trans (mul_le_mul_of_nonneg_right hconst_le hdet_nn)
      · simp at hMeta
    · simp at hMeta
  · simp at hMeta

end HermiteSVP.Bkz.DelsarteZubFast
