import Submission.BkzMath.JointDZ
import Submission.BkzMath.ZubrilinaCert

/-!
# Pure-Integer Sum-of-Squares Certificate Verifier for Joint Delsarte–Zubrilina (`Joint-DZ`)

Combines `ZubrilinaCert`'s pure-integer `2Λ` parity-coset counting checkers (`checkBCap`,
`checkACap`, `binPolyI`, `expSeriesNumDen`) with `DelsarteSpherical.checkDelsarteAntiI` on the
short radial bins `0 ≤ j < J` (using `Option DelsarteAntiCertI` so high short bins where
Delsarte exceeds `2^d - 1` fall back to the free `2^d - 1` parity-injection cap).

Provides both `checkJointDZCertI_sound` and the fast split-kernel wrapper
`checkJointDZCertI_sound_split` matching the exact matrix signature of `checkCeCertI_sound`.
-/

set_option autoImplicit false
set_option maxRecDepth 16384
set_option maxHeartbeats 1600000

namespace HermiteSVP.Bkz.JointDZCert

open scoped BigOperators Nat
open HermiteSVP.Bkz.CohnElkies
open HermiteSVP.Bkz.CohnElkiesCert
open HermiteSVP.Bkz.DelsarteSpherical
open HermiteSVP.Bkz.Zubrilina
open HermiteSVP.Bkz.ZubrilinaCert
open HermiteSVP.Bkz.JointDZ

structure JointDZCertI where
  d : Nat
  tau0Num : Nat
  tau0Den : Nat
  eDen : Nat
  eNums : List Nat                                -- length M + 1, eNums[0] = eDen, eNums[J] = 2*eDen
  J : Nat                                         -- 0 < J < M
  scP : Nat
  scQ : Nat
  a : List Int                                    -- Laguerre coefficients
  gamDen : Nat                                    -- > 0
  gamNums : List Nat                              -- length M
  rDen : Nat                                      -- > 0
  rNums : List Nat                                -- length M (antitone for b ≥ J)
  expSplit : Nat                                  -- m ≥ 1
  expTerms : Nat                                  -- K ≥ 1
  bCaps : List Nat                                -- length M - J
  aCaps : List (List Nat)                         -- J lists each of length M - J
  kappaEmptyNum : Nat                             -- numerator of κ_∅ = kappaEmptyNum / rDen
  deltaNums : List Nat                            -- length J, antitone: κ_j ≤ κ_∅ + Δ_j
  shortCaps : List Nat                            -- length J: pair cap on [1, E_{j+1})
  shortCerts : List (Option DelsarteAntiCertI)    -- length J: `some` Delsarte cert or `none` (uses 2^d - 1)
  wP : SosWitnessI
  wQR : SosWitnessI
  wQL : SosWitnessI
  wBins : List SosWitnessI                        -- length M

/-- Single-bin height + exponential check (pre-evaluated `P`). -/
def checkJointDZBinI (c : JointDZCertI) (P : List Int) (b : Nat) : Bool :=
  let tDen := c.tau0Den * c.eDen
  let lo := c.tau0Num * c.eNums.getD b 0
  let hi := c.tau0Num * c.eNums.getD (b + 1) 0
  let gamNum := c.gamNums.getD b 0
  let rNum := c.rNums.getD b 0
  let Hb := binPolyI P lo tDen gamNum c.gamDen
  let Fb := ZubrilinaCert.polyMobiusIntervalI Hb lo hi tDen
  let w := c.wBins.getD b ⟨0, [], [], [], []⟩
  let (eN, eD) := expSeriesNumDen lo (2 * tDen * c.expSplit) c.expTerms
  checkSosI Fb w &&
  decide (gamNum * c.rDen * eD ^ c.expSplit ≤ rNum * c.gamDen * eN ^ c.expSplit)

/-- Single short-shell antipodal cap check (Delsarte LP cert if `some`, or `2^d - 1 ≤ cap` if `none`). -/
def checkJointDZShortCapI (c : JointDZCertI) (j : Nat) : Bool :=
  let cap := c.shortCaps.getD j 0
  match c.shortCerts.getD j none with
  | none => decide (2 ^ c.d - 1 ≤ cap)
  | some dcert =>
    let eHi := c.eNums.getD (j + 1) 0
    let cNum := 2 * eHi - c.eDen
    let cDen := 2 * eHi
    checkDelsarteAntiI c.d (cNum * cNum) (cDen * cDen) cap dcert

/-- Pure-`Int`/`Nat` Joint Delsarte–Zubrilina verifier (`decide`-friendly, zero `Rat`/`gcd`). -/
def checkJointDZCertI (c : JointDZCertI) (gNum gDen : Nat) : Bool :=
  let M := c.gamNums.length
  if decide (2 ≤ c.d) &&
     decide (0 < c.tau0Num) && decide (0 < c.tau0Den) && decide (0 < c.eDen) &&
     decide (0 < c.J) && decide (c.J < M) &&
     (c.eNums.length == M + 1) &&
     (c.rNums.length == M) &&
     (c.wBins.length == M) &&
     (c.bCaps.length == M - c.J) &&
     (c.aCaps.length == c.J) &&
     (c.deltaNums.length == c.J) &&
     (c.shortCaps.length == c.J) &&
     (c.shortCerts.length == c.J) &&
     decide (0 < c.scP) && decide (0 < c.scQ) &&
     decide (0 < c.gamDen) && decide (0 < c.rDen) && decide (0 < gDen) &&
     decide (0 < c.expSplit) && decide (0 < c.expTerms) &&
     decide (0 < c.a.length) then
    let eM := c.eNums.getD M 0
    if (c.eNums.getD 0 0 == c.eDen) &&
       (c.eNums.getD c.J 0 == 2 * c.eDen) &&
       decide (eM < 4 * c.eDen) &&
       isStrictlyInc c.eNums &&
       isAntitoneList (c.rNums.drop c.J) &&
       isAntitoneList c.deltaNums &&
       decide (c.d * (eM - 2 * c.eDen) * (eM - 2 * c.eDen) < eM * eM) then
      let P := buildLaguerreComb c.d false c.a
      let Q := buildLaguerreComb c.d true c.a
      let P0 := P.headD 0
      let Q0 := Q.headD 0
      if decide (0 < P0) && decide (0 < Q0) then
        let tDen := c.tau0Den * c.eDen
        let tauMNum := c.tau0Num * eM
        let FP := polyScaleI (-1) (polyShiftScaleI P tauMNum tDen c.scP)
        let FQR := polyShiftScaleI Q tauMNum tDen c.scQ
        let FQL := polyMobiusLeftI Q tauMNum tDen
        let okBins := allRange M (checkJointDZBinI c P)
        let okShortCaps := allRange c.J (checkJointDZShortCapI c)
        let tailLen := M - c.J
        let okBCaps := allRange tailLen fun idx =>
          checkBCap c.d c.eDen (c.eNums.getD (c.J + idx + 1) 0) (c.bCaps.getD idx 0)
        let okACaps := allRange c.J fun j =>
          let row := c.aCaps.getD j []
          (row.length == tailLen) &&
          allRange tailLen fun idx =>
            checkACap c.d c.eDen (c.eNums.getD (j + 1) 0) (c.eNums.getD (c.J + idx + 1) 0)
              (c.bCaps.getD idx 0) (row.getD idx 0)
        let rDiff : Nat → Nat := fun b => c.rNums.getD b 0 - c.rNums.getD (b + 1) 0
        let kappaEmptyCalc := sumRange tailLen fun idx =>
          rDiff (c.J + idx) * c.bCaps.getD idx 0
        let okKappaShort := allRange c.J fun j =>
          let row := c.aCaps.getD j []
          let kj := c.rNums.getD j 0 + sumRange tailLen fun idx =>
            rDiff (c.J + idx) * row.getD idx 0
          decide (kj ≤ c.kappaEmptyNum + c.deltaNums.getD j 0)
        let shortSum := sumRange c.J fun j =>
          (c.deltaNums.getD j 0 - c.deltaNums.getD (j + 1) 0) * c.shortCaps.getD j 0
        let totalBonusNum := (2 ^ c.d - 1) * c.kappaEmptyNum + shortSum
        let pEff := P0.toNat * c.rDen + 2 * totalBonusNum
        let qEff := Q0.toNat * c.rDen
        checkSosI FP c.wP &&
        checkSosI FQR c.wQR &&
        checkSosI FQL c.wQL &&
        okBins &&
        okShortCaps &&
        okBCaps &&
        okACaps &&
        decide (kappaEmptyCalc ≤ c.kappaEmptyNum) &&
        okKappaShort &&
        decide (c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d ≤
                c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gNum ^ c.d)
      else false
    else false
  else false

/-- **Master Soundness Theorem (`Joint-DZ`)**: any pure-integer certificate passing `checkJointDZCertI`
yields a formal upper-triangular Hermite constant bound `γ_d ≤ gNum / gDen`. -/
theorem checkJointDZCertI_sound (c : JointDZCertI) (gNum gDen : Nat)
    (hchk : checkJointDZCertI c gNum gDen = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) := by
  unfold checkJointDZCertI at hchk
  simp only [] at hchk
  set M := c.gamNums.length
  split at hchk
  · rename_i hshape
    simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hshape
    rcases hshape with
      ⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨⟨hd2, htau0N⟩, htau0D⟩, heDen⟩, hJpos⟩, hJM⟩,
        heNumsLen⟩, hrNumsLen⟩, hwBinsLen⟩, hbCapsLen⟩, haCapsLen⟩,
        hdeltaLen⟩, hshortCapsLen⟩, hshortCertsLen⟩,
        hscP⟩, hscQ⟩, hgamDen⟩, hrDen⟩, hgDen⟩, hexpSplit⟩, hexpTerms⟩, haLen⟩
    have hd1 : 1 ≤ c.d := by omega
    have hd0 : 0 < c.d := by omega
    set eM := c.eNums.getD M 0
    split at hchk
    · rename_i hpart
      simp only [Bool.and_eq_true, decide_eq_true_eq, beq_iff_eq] at hpart
      rcases hpart with ⟨⟨⟨⟨⟨⟨he0, heJ⟩, heM_lt4⟩, heInc⟩, hrAnti⟩, hdeltaAnti⟩, heM_welchN⟩
      set P := buildLaguerreComb c.d false c.a
      set Q := buildLaguerreComb c.d true c.a
      set P0 := P.headD 0
      set Q0 := Q.headD 0
      split at hchk
      · rename_i hPQ0
        simp only [Bool.and_eq_true, decide_eq_true_eq] at hPQ0 hchk
        rcases hPQ0 with ⟨hP0_pos, hQ0_pos⟩
        rcases hchk with
          ⟨⟨⟨⟨⟨⟨⟨⟨⟨hchkP, hchkQR⟩, hchkQL⟩, hokBins⟩, hokShortCaps⟩, hokBCaps⟩, hokACaps⟩,
            hkapEmptyN⟩, hokKapShort⟩, hboundNat⟩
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
            have hstep := isStrictlyInc_step c.eNums heInc j (by omega)
            by_cases h : i = j
            · subst h; exact hstep
            · exact (ih (by omega) (by omega)).trans hstep
        have hE_mono : StrictMono E := by
          intro i j hij; dsimp only [E]
          exact div_lt_div_of_pos_right (by exact_mod_cast heNums_lt i.val j.val hij j.isLt) heDenR
        have hE0 : E ⟨0, Nat.zero_lt_succ M⟩ = 1 := by dsimp only [E]; rw [he0, div_self heDenR.ne']
        have hEJ : E ⟨c.J, by omega⟩ = 2 := by
          dsimp only [E]; rw [heJ]; push_cast; field_simp [heDenR.ne']
        have hEM_lt : E ⟨M, Nat.lt_succ_self M⟩ < 4 := by
          dsimp only [E]; rw [div_lt_iff₀ heDenR]
          have : (eM : ℝ) < ((4 * c.eDen : Nat) : ℝ) := by exact_mod_cast heM_lt4
          push_cast at this; linarith
        have heM_gt2 : 2 * c.eDen < eM := by
          have := heNums_lt c.J M hJM (Nat.lt_succ_self M); rw [heJ] at this; exact this
        have hEM_welch : (c.d : ℝ) * (zubC (E ⟨M, Nat.lt_succ_self M⟩)) ^ 2 < 1 := by
          dsimp only [E, zubC]
          have heMR : (0 : ℝ) < (eM : ℝ) := by exact_mod_cast (by omega : 0 < eM)
          have hsub : ((eM - 2 * c.eDen : Nat) : ℝ) = (eM : ℝ) - 2 * (c.eDen : ℝ) := by
            rw [Nat.cast_sub (by omega)]; push_cast; rfl
          have hc_eq : 1 - 2 / ((eM : ℝ) / (c.eDen : ℝ)) =
              ((eM - 2 * c.eDen : Nat) : ℝ) / (eM : ℝ) := by
            rw [hsub]; field_simp [heMR.ne', heDenR.ne']
          rw [hc_eq, div_pow, mul_div_assoc', div_lt_one (pow_pos heMR 2)]
          have hcast : ((c.d * (eM - 2 * c.eDen) * (eM - 2 * c.eDen) : Nat) : ℝ) <
              ((eM * eM : Nat) : ℝ) := by exact_mod_cast heM_welchN
          push_cast at hcast; linarith
        let g : Fin M → ℝ := fun b => (c.rNums.getD b.val 0 : ℝ) / (c.rDen : ℝ)
        have hg_nn : ∀ b : Fin M, 0 ≤ g b := fun b => div_nonneg (Nat.cast_nonneg _) hrDenR.le
        have hg_anti : ∀ b₁ b₂ : Fin M, c.J ≤ b₁.val → b₁ ≤ b₂ → g b₂ ≤ g b₁ := by
          intro b₁ b₂ hb₁ hle; dsimp only [g]
          refine div_le_div_of_nonneg_right ?_ hrDenR.le
          have hdrop := isAntitoneList_le hrAnti (i := b₁.val - c.J) (j := b₂.val - c.J)
            (by omega) (by rw [List.length_drop, hrNumsLen]; omega)
          rw [getD_drop, getD_drop, Nat.add_sub_cancel' hb₁, Nat.add_sub_cancel' (hb₁.trans hle)] at hdrop
          exact_mod_cast hdrop
        let κEmpty : ℝ := (c.kappaEmptyNum : ℝ) / (c.rDen : ℝ)
        have hκEmpty_nn : 0 ≤ κEmpty := div_nonneg (Nat.cast_nonneg _) hrDenR.le
        let Δ : Fin c.J → ℝ := fun j => (c.deltaNums.getD j.val 0 : ℝ) / (c.rDen : ℝ)
        have hΔ_nn : ∀ j : Fin c.J, 0 ≤ Δ j := fun j => div_nonneg (Nat.cast_nonneg _) hrDenR.le
        have hΔ_anti : ∀ j₁ j₂ : Fin c.J, j₁ ≤ j₂ → Δ j₂ ≤ Δ j₁ := by
          intro j₁ j₂ hle; dsimp only [Δ]
          exact div_le_div_of_nonneg_right
            (by exact_mod_cast isAntitoneList_le hdeltaAnti hle (by omega)) hrDenR.le
        have hΔ_diff_eq : ∀ j : Fin c.J,
            Δ j - Zubrilina.gExt Δ (j.val + 1) =
              ((c.deltaNums.getD j.val 0 - c.deltaNums.getD (j.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
          intro j; dsimp only [Δ, Zubrilina.gExt]
          split_ifs with hlt
          · have hstep : c.deltaNums.getD (j.val + 1) 0 ≤ c.deltaNums.getD j.val 0 :=
              isAntitoneList_le hdeltaAnti (Nat.le_succ j.val) (by omega)
            rw [Nat.cast_sub hstep, sub_div]
          · have h0 : c.deltaNums.getD (j.val + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [h0, Nat.sub_zero, sub_zero]
        have hg_diff_eq : ∀ b : Fin M, c.J ≤ b.val →
            g b - Zubrilina.gExt g (b.val + 1) =
              ((c.rNums.getD b.val 0 - c.rNums.getD (b.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
          intro b hbJ; dsimp only [g, Zubrilina.gExt]
          split_ifs with hlt
          · have hstep : c.rNums.getD (b.val + 1) 0 ≤ c.rNums.getD b.val 0 := by
              have hdrop := isAntitoneList_le hrAnti (i := b.val - c.J) (j := b.val + 1 - c.J)
                (by omega) (by rw [List.length_drop, hrNumsLen]; omega)
              rw [getD_drop, getD_drop, Nat.add_sub_cancel' hbJ, Nat.add_sub_cancel' (by omega)] at hdrop
              exact hdrop
            rw [Nat.cast_sub hstep, sub_div]
          · have h0 : c.rNums.getD (b.val + 1) 0 = 0 := by
              rw [List.getD_eq_getElem?_getD, List.getElem?_eq_none (by omega)]; rfl
            rw [h0, Nat.sub_zero, sub_zero]
        have hBCap_le : ∀ (idx : Nat) (_hidx : idx < M - c.J),
            zubB c.d (E ⟨c.J + idx + 1, by omega⟩) ≤ c.bCaps.getD idx 0 := by
          intro idx hidx
          have hchkB := allRange_true hokBCaps idx hidx
          have hs_gt2 : 2 * c.eDen < c.eNums.getD (c.J + idx + 1) 0 := by
            have := heNums_lt c.J (c.J + idx + 1) (by omega) (by omega); rw [heJ] at this; exact this
          exact checkBCap_sound hd1 heDen hs_gt2 hchkB
        have hACap_le : ∀ (j : Nat) (_hj : j < c.J) (idx : Nat) (_hidx : idx < M - c.J),
            zubA c.d (E ⟨j + 1, by omega⟩) (E ⟨c.J + idx + 1, by omega⟩) ≤
              (c.aCaps.getD j []).getD idx 0 := by
          intro j hj idx hidx
          have hrow := allRange_true hokACaps j hj
          simp only [Bool.and_eq_true, beq_iff_eq] at hrow
          have hchkA := allRange_true hrow.2 idx hidx
          have ha_pos : 0 < c.eNums.getD (j + 1) 0 := by
            have := heNums_lt 0 (j + 1) (by omega) (by omega); rw [he0] at this; omega
          have hs_gt2 : 2 * c.eDen < c.eNums.getD (c.J + idx + 1) 0 := by
            have := heNums_lt c.J (c.J + idx + 1) (by omega) (by omega); rw [heJ] at this; exact this
          exact checkACap_sound hd2 heDen ha_pos hs_gt2 (hBCap_le idx hidx) hchkA
        have hreindex_tail : ∀ (F : Fin M → ℝ),
            (∑ b : Fin M, if c.J ≤ b.val then F b else 0) =
              ∑ idx : Fin (M - c.J), F ⟨c.J + idx.val, by omega⟩ := by
          intro F; rw [← Finset.sum_filter]
          refine Finset.sum_bij'
            (fun (b : Fin M) hb => ⟨b.val - c.J, by have := (Finset.mem_filter.mp hb).2; omega⟩)
            (fun idx _ => ⟨c.J + idx.val, by omega⟩)
            (fun _ _ => Finset.mem_univ _)
            (fun idx _ => Finset.mem_filter.mpr ⟨Finset.mem_univ _, by simp⟩)
            (fun b hb => by have := (Finset.mem_filter.mp hb).2; ext; dsimp; omega)
            (fun idx _ => by ext; dsimp; omega)
            (fun b hb => by have := (Finset.mem_filter.mp hb).2; congr 1; ext; dsimp; omega)
        have hκEmpty_le : zubKappaEmpty c.d c.J E g ≤ κEmpty := by
          unfold zubKappaEmpty; rw [hreindex_tail]
          have hstep :
              (∑ idx : Fin (M - c.J),
                  (g ⟨c.J + idx.val, by omega⟩ - Zubrilina.gExt g (c.J + idx.val + 1)) *
                    (zubB c.d (E ⟨c.J + idx.val + 1, by omega⟩) : ℝ)) ≤
                (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    ((c.bCaps.getD idx.val 0 : Nat) : ℝ)) := by
            refine Finset.sum_le_sum fun idx _ => ?_
            rw [hg_diff_eq ⟨c.J + idx.val, by omega⟩ (by simp)]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hrDenR.le)
            exact_mod_cast hBCap_le idx.val idx.isLt
          refine hstep.trans ?_
          have hsum_eq :
              (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    ((c.bCaps.getD idx.val 0 : Nat) : ℝ)) =
                ((sumRange (M - c.J) fun idx =>
                    (c.rNums.getD (c.J + idx) 0 - c.rNums.getD (c.J + idx + 1) 0) * c.bCaps.getD idx 0 : Nat) : ℝ) /
                  (c.rDen : ℝ) := by
            rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Finset.sum_div]
            refine Finset.sum_congr rfl fun idx _ => by push_cast; ring
          rw [hsum_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hkapEmptyN) hrDenR.le
        have hκShort_le : ∀ j : Fin c.J,
            zubKappaShort c.d c.J E g ⟨j.val, by omega⟩ ≤ κEmpty + Δ j := by
          intro j
          have hkapJ := allRange_true hokKapShort j.val j.isLt
          simp only [decide_eq_true_eq] at hkapJ
          unfold zubKappaShort; rw [hreindex_tail]
          have hstep :
              g ⟨j.val, by omega⟩ + (∑ idx : Fin (M - c.J),
                  (g ⟨c.J + idx.val, by omega⟩ - Zubrilina.gExt g (c.J + idx.val + 1)) *
                    (zubA c.d (E ⟨j.val + 1, by omega⟩) (E ⟨c.J + idx.val + 1, by omega⟩) : ℝ)) ≤
                g ⟨j.val, by omega⟩ + (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    (((c.aCaps.getD j.val []).getD idx.val 0 : Nat) : ℝ)) := by
            refine add_le_add (le_refl _) (Finset.sum_le_sum fun idx _ => ?_)
            rw [hg_diff_eq ⟨c.J + idx.val, by omega⟩ (by simp)]
            refine mul_le_mul_of_nonneg_left ?_ (div_nonneg (Nat.cast_nonneg _) hrDenR.le)
            exact_mod_cast hACap_le j.val j.isLt idx.val idx.isLt
          refine hstep.trans ?_
          have hsum_eq :
              g ⟨j.val, by omega⟩ + (∑ idx : Fin (M - c.J),
                  (((c.rNums.getD (c.J + idx.val) 0 - c.rNums.getD (c.J + idx.val + 1) 0 : Nat) : ℝ) / (c.rDen : ℝ)) *
                    (((c.aCaps.getD j.val []).getD idx.val 0 : Nat) : ℝ)) =
                ((c.rNums.getD j.val 0 + sumRange (M - c.J) fun idx =>
                    (c.rNums.getD (c.J + idx) 0 - c.rNums.getD (c.J + idx + 1) 0) *
                      (c.aCaps.getD j.val []).getD idx 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
            dsimp only [g]
            rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_add, Nat.cast_sum, add_div, Finset.sum_div]
            congr 1; refine Finset.sum_congr rfl fun idx _ => by push_cast; ring
          rw [hsum_eq]
          have hrhs_eq : κEmpty + Δ j =
              ((c.kappaEmptyNum + c.deltaNums.getD j.val 0 : Nat) : ℝ) / (c.rDen : ℝ) := by
            dsimp only [κEmpty, Δ]; rw [Nat.cast_add, add_div]
          rw [hrhs_eq]
          exact div_le_div_of_nonneg_right (by exact_mod_cast hkapJ) hrDenR.le
        let shortCaps : Fin c.J → Nat := fun j => c.shortCaps.getD j.val 0
        have hshortCap : ∀ (j : Fin c.J) (N : Nat) (u : Fin N → Fin c.d → ℝ),
            (∀ i : Fin N, ∑ a : Fin c.d, (u i a) ^ 2 = 1) →
            (∀ i l : Fin N, i ≠ l →
              (∑ a : Fin c.d, u i a * u l a) ^ 2 ≤ (1 - 1 / (2 * E ⟨j.val + 1, by omega⟩)) ^ 2) →
            N ≤ 2 ^ c.d - 1 →
            N ≤ shortCaps j := by
          intro j N u hu_norm hu_ip hNpar
          have hchkS := allRange_true hokShortCaps j.val j.isLt
          unfold checkJointDZShortCapI at hchkS
          dsimp only [shortCaps]
          cases hopt : c.shortCerts.getD j.val none with
          | none =>
            rw [hopt] at hchkS
            simp only [decide_eq_true_eq] at hchkS
            exact hNpar.trans hchkS
          | some dcert =>
            rw [hopt] at hchkS
            dsimp only at hchkS
            set eHi : Nat := c.eNums.getD (j.val + 1) 0
            have heHi_gt : c.eDen < eHi := by
              have := heNums_lt 0 (j.val + 1) (by omega) (by omega); rw [he0] at this; exact this
            have hcos_eq :
                (1 - 1 / (2 * E ⟨j.val + 1, by omega⟩)) ^ 2 =
                  (((2 * eHi - c.eDen) * (2 * eHi - c.eDen) : Nat) : ℝ) /
                    (((2 * eHi) * (2 * eHi) : Nat) : ℝ) := by
              have heHiR : (0 : ℝ) < (eHi : ℝ) := by exact_mod_cast (by omega : 0 < eHi)
              have hsub : ((2 * eHi - c.eDen : Nat) : ℝ) = 2 * (eHi : ℝ) - (c.eDen : ℝ) := by
                rw [Nat.cast_sub (by omega)]; push_cast; rfl
              have hc1 : 1 - 1 / (2 * E ⟨j.val + 1, by omega⟩) =
                  ((2 * eHi - c.eDen : Nat) : ℝ) / (2 * (eHi : ℝ)) := by
                change 1 - 1 / (2 * ((eHi : ℝ) / (c.eDen : ℝ))) = _
                rw [hsub]; field_simp [heHiR.ne', heDenR.ne']; try ring
              rw [hc1, div_pow]; push_cast; ring
            have hu_ip' : ∀ i l : Fin N, i ≠ l →
                (∑ a : Fin c.d, u i a * u l a) ^ 2 ≤
                  (((2 * eHi - c.eDen) * (2 * eHi - c.eDen) : Nat) : ℝ) /
                    (((2 * eHi) * (2 * eHi) : Nat) : ℝ) := by
              intro i l hil; rw [← hcos_eq]; exact hu_ip i l hil
            exact checkDelsarteAntiI_sound dcert hchkS u hu_norm hu_ip'
        -- Laguerre polynomial setup
        let coeffs : Fin c.a.length → ℝ := fun i =>
          ((c.a[i.val] : Int) : ℝ) * ((2 ^ i.val * i.val.factorial : Nat) : ℝ)
        have hP_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR P u := fun u => by
          rw [polyEvalR_buildLaguerreComb hd1 false c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hQ_eq : ∀ u : ℝ,
            ∑ k : Fin c.a.length, (-1 : ℝ) ^ k.val * coeffs k * laguerrePoly ((c.d : ℝ) / 2 - 1) k.val u =
              polyEvalR Q u := fun u => by
          rw [polyEvalR_buildLaguerreComb hd1 true c.a u]
          refine Finset.sum_congr rfl fun k _ => by simp [coeffs]
        have hP0_val : polyEvalR P 0 = (P0 : ℝ) := polyEvalR_zero P
        have hQ0_val : polyEvalR Q 0 = (Q0 : ℝ) := polyEvalR_zero Q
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
          rw [polyEvalR_scale, polyEvalR_shiftScaleI P (c.tau0Num * eM) tDen c.scP htDen y] at hsos
          have hu_eq : (((c.tau0Num * eM : Nat) : ℝ) + (tDen : ℝ) * (c.scP : ℝ) * y) / (tDen : ℝ) = u := by
            dsimp only [y]; rw [htauM_eq]; field_simp [htDenR.ne', hscPR.ne']; ring
          rw [hu_eq] at hsos
          have hneg : 0 ≤ -(polyEvalR P u) := by
            have : 0 ≤ (tDen : ℝ) ^ (P.length - 1) * (-polyEvalR P u) := by
              simp only [Int.cast_neg, Int.cast_one] at hsos; linarith
            exact nonneg_of_mul_nonneg_right this (pow_pos htDenR _)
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
            rw [polyEvalR_shiftScaleI Q (c.tau0Num * eM) tDen c.scQ htDen y] at hsos
            have hu_eq : (((c.tau0Num * eM : Nat) : ℝ) + (tDen : ℝ) * (c.scQ : ℝ) * y) / (tDen : ℝ) = u := by
              dsimp only [y]; rw [htauM_eq]; field_simp [htDenR.ne', hscQR.ne']; ring
            rw [hu_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos htDenR _)
          · have hu_lt : u < tauM := not_le.mp hu_ge
            let t : ℝ := u / (tauM - u)
            have ht_nn : 0 ≤ t := div_nonneg hu (by linarith)
            have hsos := checkSosI_sound _ c.wQL hchkQL t ht_nn
            rw [polyEvalR_mobiusLeftI Q (c.tau0Num * eM) tDen htDen ht_nn] at hsos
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
          have hbin := allRange_true hokBins b.val b.isLt
          unfold checkJointDZBinI at hbin
          simp only [Bool.and_eq_true, decide_eq_true_eq] at hbin
          rcases hbin with ⟨hbinSos, hbinExp⟩
          set lo : Nat := c.tau0Num * c.eNums.getD b.val 0
          set hi : Nat := c.tau0Num * c.eNums.getD (b.val + 1) 0
          set gamNum : Nat := c.gamNums.getD b.val 0
          set rNum : Nat := c.rNums.getD b.val 0
          set Hb : List Int := binPolyI P lo tDen gamNum c.gamDen
          have htauLo_eq : τ0 * E b.castSucc = (lo : ℝ) / (tDen : ℝ) := by
            dsimp only [τ0, E, lo, tDen]; rw [Fin.val_castSucc]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
          have htauHi_eq : τ0 * E b.succ = (hi : ℝ) / (tDen : ℝ) := by
            dsimp only [τ0, E, hi, tDen]; rw [Fin.val_succ]; push_cast; field_simp [htau0DR.ne', heDenR.ne']
          have hlo_lt_hi : (lo : ℝ) / (tDen : ℝ) < (hi : ℝ) / (tDen : ℝ) := by
            rw [← htauLo_eq, ← htauHi_eq]
            exact mul_lt_mul_of_pos_left
              (hE_mono (show b.castSucc < b.succ by change b.val < b.val + 1; omega)) hτ0_pos
          have hHb_halfOpen : ∀ t : ℝ, (lo : ℝ) / (tDen : ℝ) ≤ t → t < (hi : ℝ) / (tDen : ℝ) →
              0 ≤ polyEvalR Hb t := by
            intro t htlo hthi
            let y : ℝ := (t - (lo : ℝ) / (tDen : ℝ)) / ((hi : ℝ) / (tDen : ℝ) - t)
            have hy_nn : 0 ≤ y := div_nonneg (by linarith) (by linarith)
            have hsos := checkSosI_sound _ (c.wBins.getD b.val ⟨0, [], [], [], []⟩) hbinSos y hy_nn
            rw [ZubrilinaCert.polyEvalR_mobiusIntervalI Hb lo hi tDen htDen hy_nn] at hsos
            have ht_eq : ((lo : ℝ) + (hi : ℝ) * y) / ((tDen : ℝ) * (1 + y)) = t := by
              have h1y : 1 + y ≠ 0 := by linarith
              have hsub : (hi : ℝ) / (tDen : ℝ) - t ≠ 0 := by linarith
              have hsub2 : (hi : ℝ) - t * (tDen : ℝ) ≠ 0 := by
                have := (lt_div_iff₀ htDenR).mp hthi; linarith
              rw [div_eq_iff (mul_ne_zero htDenR.ne' h1y)]; dsimp only [y]
              field_simp [htDenR.ne', hsub, hsub2, h1y]; ring
            rw [ht_eq] at hsos
            exact nonneg_of_mul_nonneg_right hsos (pow_pos (mul_pos htDenR (by linarith)) _)
          have hHb_nonneg : 0 ≤ polyEvalR Hb u := by
            rw [htauLo_eq] at hlo; rw [htauHi_eq] at hhi
            by_cases hlt : u < (hi : ℝ) / (tDen : ℝ)
            · exact hHb_halfOpen u hlo hlt
            · by_contra hneg; push Not at hneg
              have hcont := (ZubrilinaCert.continuous_polyEvalR Hb).continuousAt (x := u)
              rw [Metric.continuousAt_iff] at hcont
              obtain ⟨δ, hδ_pos, hδ⟩ := hcont (-polyEvalR Hb u) (by linarith)
              let step : ℝ := min (δ / 2) (((hi : ℝ) / (tDen : ℝ) - (lo : ℝ) / (tDen : ℝ)) / 2)
              have hstep_pos : 0 < step := lt_min (by linarith) (by linarith)
              have hstep_ltδ : step < δ := lt_of_le_of_lt (min_le_left _ _) (by linarith)
              have hstep_le : step ≤ (hi : ℝ) / (tDen : ℝ) - (lo : ℝ) / (tDen : ℝ) :=
                (min_le_right _ _).trans (by linarith)
              let u' : ℝ := u - step
              have hdist : dist u' u < δ := by
                rw [Real.dist_eq, show u' - u = -step by dsimp only [u']; ring, abs_neg, abs_of_pos hstep_pos]
                exact hstep_ltδ
              have hclose := hδ hdist; rw [Real.dist_eq] at hclose
              have hu'_neg : polyEvalR Hb u' < 0 := by have := (abs_lt.mp hclose).2; linarith
              have hu'_nn : 0 ≤ polyEvalR Hb u' :=
                hHb_halfOpen u' (by dsimp only [u']; linarith) (by dsimp only [u']; linarith)
              linarith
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
          have hexpSpec := expSeriesNumDen_le_exp lo xDen c.expTerms hxDen hexpTerms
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
        -- Invoke `joint_dz_upperTriangular`
        have hR_upper' : ∀ i j : Fin c.d, j < i → R i j = 0 := fun i j hij => hupper hij
        obtain ⟨v, hv_ne, hv_le⟩ := joint_dz_upperTriangular hd2 R hR_upper' hdiag coeffs hτ0_pos
          hJpos hJM E hE0 hE_mono hEJ hEM_lt hEM_welch g hg_nn hg_anti
          hκEmpty_nn hκEmpty_le Δ hΔ_nn hΔ_anti hκShort_le shortCaps hshortCap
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
        -- Certify the final density bound
        set shortSum : Nat := sumRange c.J fun j =>
          (c.deltaNums.getD j 0 - c.deltaNums.getD (j + 1) 0) * c.shortCaps.getD j 0
        set totalBonusNum : Nat := (2 ^ c.d - 1) * c.kappaEmptyNum + shortSum
        set pEff : Nat := P0.toNat * c.rDen + 2 * totalBonusNum
        set qEff : Nat := Q0.toNat * c.rDen
        have hshort_eq :
            (∑ j : Fin c.J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) * (shortCaps j : ℝ)) =
              (shortSum : ℝ) / (c.rDen : ℝ) := by
          dsimp only [shortSum, shortCaps]
          rw [sumRange_eq, ← Fin.sum_univ_eq_sum_range, Nat.cast_sum, Finset.sum_div]
          refine Finset.sum_congr rfl fun j _ => by rw [hΔ_diff_eq j]; push_cast; ring
        have hP0_toNat : ((P0.toNat : Nat) : ℝ) = (P0 : ℝ) := by
          have : (P0.toNat : Int) = P0 := Int.toNat_of_nonneg hP0_pos.le; exact_mod_cast this
        have hQ0_toNat : ((Q0.toNat : Nat) : ℝ) = (Q0 : ℝ) := by
          have : (Q0.toNat : Int) = Q0 := Int.toNat_of_nonneg hQ0_pos.le; exact_mod_cast this
        have hratio_eq :
            ((P0 : ℝ) + 2 * (((2 ^ c.d - 1 : Nat) : ℝ) * κEmpty +
              ∑ j : Fin c.J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) * (shortCaps j : ℝ))) / (Q0 : ℝ) =
              (pEff : ℝ) / (qEff : ℝ) := by
          rw [hshort_eq]; dsimp only [pEff, qEff, totalBonusNum, κEmpty]
          push_cast; rw [hP0_toNat, hQ0_toNat]
          field_simp [hrDenR.ne', hQ0R.ne']
        have hqEff_pos : (0 : ℝ) < (qEff : ℝ) := by
          dsimp only [qEff]; push_cast; rw [hQ0_toNat]; exact mul_pos hQ0R hrDenR
        have hconst_le :
            (τ0 / (2 * Real.pi)) *
              (((P0 : ℝ) + 2 * (((2 ^ c.d - 1 : Nat) : ℝ) * κEmpty +
                ∑ j : Fin c.J, (Δ j - Zubrilina.gExt Δ (j.val + 1)) * (shortCaps j : ℝ))) /
                (Q0 : ℝ)) ^ ((2 : ℝ) / (c.d : ℝ)) ≤
            (gNum : ℝ) / (gDen : ℝ) := by
          rw [hratio_eq]
          have hpi2 : ((31415926 : ℝ) / 5000000) < 2 * Real.pi := by have := pi_gt_zub; linarith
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
              exact_mod_cast hboundNat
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
      · simp at hchk
    · simp at hchk
  · simp at hchk

/-! ## Split-Proof Fast Kernel Wrapper (`checkJointDZCertI_sound_split`) -/

def checkJointDZMetaI (c : JointDZCertI) (P0 Q0 : Int) (gNum gDen : Nat) : Bool :=
  let M := c.gamNums.length
  if decide (2 ≤ c.d) &&
     decide (0 < c.tau0Num) && decide (0 < c.tau0Den) && decide (0 < c.eDen) &&
     decide (0 < c.J) && decide (c.J < M) &&
     (c.eNums.length == M + 1) &&
     (c.rNums.length == M) &&
     (c.wBins.length == M) &&
     (c.bCaps.length == M - c.J) &&
     (c.aCaps.length == c.J) &&
     (c.deltaNums.length == c.J) &&
     (c.shortCaps.length == c.J) &&
     (c.shortCerts.length == c.J) &&
     decide (0 < c.scP) && decide (0 < c.scQ) &&
     decide (0 < c.gamDen) && decide (0 < c.rDen) && decide (0 < gDen) &&
     decide (0 < c.expSplit) && decide (0 < c.expTerms) &&
     decide (0 < c.a.length) then
    let eM := c.eNums.getD M 0
    if (c.eNums.getD 0 0 == c.eDen) &&
       (c.eNums.getD c.J 0 == 2 * c.eDen) &&
       decide (eM < 4 * c.eDen) &&
       isStrictlyInc c.eNums &&
       isAntitoneList (c.rNums.drop c.J) &&
       isAntitoneList c.deltaNums &&
       decide (c.d * (eM - 2 * c.eDen) * (eM - 2 * c.eDen) < eM * eM) then
      if decide (0 < P0) && decide (0 < Q0) then
        let tailLen := M - c.J
        let okBCaps := allRange tailLen fun idx =>
          checkBCap c.d c.eDen (c.eNums.getD (c.J + idx + 1) 0) (c.bCaps.getD idx 0)
        let okACaps := allRange c.J fun j =>
          let row := c.aCaps.getD j []
          (row.length == tailLen) &&
          allRange tailLen fun idx =>
            checkACap c.d c.eDen (c.eNums.getD (j + 1) 0) (c.eNums.getD (c.J + idx + 1) 0)
              (c.bCaps.getD idx 0) (row.getD idx 0)
        let rDiff : Nat → Nat := fun b => c.rNums.getD b 0 - c.rNums.getD (b + 1) 0
        let kappaEmptyCalc := sumRange tailLen fun idx =>
          rDiff (c.J + idx) * c.bCaps.getD idx 0
        let okKappaShort := allRange c.J fun j =>
          let row := c.aCaps.getD j []
          let kj := c.rNums.getD j 0 + sumRange tailLen fun idx =>
            rDiff (c.J + idx) * row.getD idx 0
          decide (kj ≤ c.kappaEmptyNum + c.deltaNums.getD j 0)
        let shortSum := sumRange c.J fun j =>
          (c.deltaNums.getD j 0 - c.deltaNums.getD (j + 1) 0) * c.shortCaps.getD j 0
        let totalBonusNum := (2 ^ c.d - 1) * c.kappaEmptyNum + shortSum
        let pEff := P0.toNat * c.rDen + 2 * totalBonusNum
        let qEff := Q0.toNat * c.rDen
        okBCaps &&
        okACaps &&
        decide (kappaEmptyCalc ≤ c.kappaEmptyNum) &&
        okKappaShort &&
        decide (c.tau0Num ^ c.d * 5000000 ^ c.d * pEff ^ 2 * gDen ^ c.d ≤
                c.tau0Den ^ c.d * 31415926 ^ c.d * qEff ^ 2 * gNum ^ c.d)
      else false
    else false
  else false

theorem checkJointDZCertI_of_split (c : JointDZCertI) (P Q : List Int) (gNum gDen : Nat)
    (hP_eq : buildLaguerreComb c.d false c.a = P)
    (hQ_eq : buildLaguerreComb c.d true c.a = Q)
    (hMeta : checkJointDZMetaI c (P.headD 0) (Q.headD 0) gNum gDen = true)
    (hP : checkSosI (polyScaleI (-1) (polyShiftScaleI P
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen) c.scP)) c.wP = true)
    (hQR : checkSosI (polyShiftScaleI Q
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen) c.scQ) c.wQR = true)
    (hQL : checkSosI (polyMobiusLeftI Q
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen)) c.wQL = true)
    (hBins : ∀ b, b < c.gamNums.length → checkJointDZBinI c P b = true)
    (hShort : ∀ j, j < c.J → checkJointDZShortCapI c j = true) :
    checkJointDZCertI c gNum gDen = true := by
  unfold checkJointDZCertI
  unfold checkJointDZMetaI at hMeta
  simp only [] at hMeta ⊢
  split at hMeta
  · rename_i h1
    rw [if_pos h1]
    split at hMeta
    · rename_i h2
      rw [if_pos h2, hP_eq, hQ_eq]
      split at hMeta
      · rename_i h3
        rw [if_pos h3]
        have hokBins : allRange c.gamNums.length (checkJointDZBinI c P) = true :=
          allRange_of_forall hBins
        have hokShort : allRange c.J (checkJointDZShortCapI c) = true :=
          allRange_of_forall hShort
        simp only [Bool.and_eq_true] at hMeta ⊢
        rcases hMeta with ⟨⟨⟨⟨hB, hA⟩, hKE⟩, hKS⟩, hFin⟩
        exact ⟨⟨⟨⟨⟨⟨⟨⟨⟨hP, hQR⟩, hQL⟩, hokBins⟩, hokShort⟩, hB⟩, hA⟩, hKE⟩, hKS⟩, hFin⟩
      · simp at hMeta
    · simp at hMeta
  · simp at hMeta

theorem checkJointDZCertI_sound_split (c : JointDZCertI) (P Q : List Int) (gNum gDen : Nat)
    (hP_eq : buildLaguerreComb c.d false c.a = P)
    (hQ_eq : buildLaguerreComb c.d true c.a = Q)
    (hMeta : checkJointDZMetaI c (P.headD 0) (Q.headD 0) gNum gDen = true)
    (hP : checkSosI (polyScaleI (-1) (polyShiftScaleI P
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen) c.scP)) c.wP = true)
    (hQR : checkSosI (polyShiftScaleI Q
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen) c.scQ) c.wQR = true)
    (hQL : checkSosI (polyMobiusLeftI Q
        (c.tau0Num * c.eNums.getD c.gamNums.length 0) (c.tau0Den * c.eDen)) c.wQL = true)
    (hBins : ∀ b, b < c.gamNums.length → checkJointDZBinI c P b = true)
    (hShort : ∀ j, j < c.J → checkJointDZShortCapI c j = true)
    (R : _root_.Matrix (Fin c.d) (Fin c.d) ℝ)
    (hupper : R.IsUpperTriangular) (hdiag : ∀ i : Fin c.d, 0 < R i i) :
    ∃ v : Fin c.d → ℤ, v ≠ 0 ∧
      ∑ i : Fin c.d, (∑ j ∈ Finset.Ici i, R i j * (v j : ℝ)) ^ 2 ≤
        ((gNum : ℝ) / (gDen : ℝ)) * (∏ i : Fin c.d, R i i ^ 2) ^ ((1 : ℝ) / (c.d : ℝ)) :=
  checkJointDZCertI_sound c gNum gDen
    (checkJointDZCertI_of_split c P Q gNum gDen hP_eq hQ_eq hMeta hP hQR hQL hBins hShort) R hupper hdiag

end HermiteSVP.Bkz.JointDZCert
